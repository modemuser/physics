#!/usr/bin/env python3
"""Scoreboard builder for 'Where it stands' on the homepage and the five dataset pages.

Reads exclusively from `physics.observer.scoreboard` (`table()` and `summary()`) plus package metadata
for data editions (`physics.data.codata`, `physics.data.pdg`, `physics.data.nist`,
`physics.data.iaea`, `physics.data.planck`, `physics.observer.si`). Never computes or fabricates physics.
"""
from __future__ import annotations

import ast
import collections
import csv
import html
import importlib
import json
import math
import os
import re
import unicodedata
from typing import Any

from physics.observer import si
from physics.data import codata
from physics.data import nist as AM
from physics.data import iaea as NM
from physics.observer.particles import pdg_views as PV
from physics.data import pdg as PM
from physics.data import planck as SM
import site_common
from site_common import REPO_URL
from book_pages import book_href  # the book is a page per chapter: links go to the page holding the anchor
from site_words import sw, sw_html

CLASSES: tuple[str, ...] = ("within error", "close", "missed", "input", "not yet")
CLASS_SHORT: dict[str, str] = {
    "within error": "within error",
    "close": "close",
    "missed": "missed",
    "input": "input",
    "not yet": "not yet",
}
CLASS_CSS: dict[str, str] = {
    "within error": "within",
    "close": "close",
    "missed": "missed",
    "input": "input",
    "not yet": "notyet",
}


def diverging_t(relative: float | None, scale_max: float = 1.0) -> float | None:
    """Map signed relative deviation to [-1, 1] using symmetric signed-log scaled to dataset p95."""
    if relative is None:
        return None
    r = float(relative)
    if not math.isfinite(r):
        return None
    if r == 0.0:
        return 0.0
    smax = max(float(scale_max), 1e-6)
    knee = smax / 10.0
    sgn = 1.0 if r > 0.0 else -1.0
    mag = min(1.0, math.log1p(abs(r) / knee) / math.log1p(10.0))
    return sgn * mag


def _fmt_rel(val: float | None) -> str:
    if val is None or not math.isfinite(float(val)):
        return "—"
    v = abs(float(val))
    if v == 0.0:
        return "0"
    return f"{v:.2g}"


def _fmt_pct(val: float | None) -> str:
    if val is None or not math.isfinite(float(val)):
        return "—"
    pct = abs(float(val)) * 100.0
    if pct == 0.0:
        return "0%"
    if pct >= 99.5:
        return f"{pct:.0f}%"
    if pct >= 10.0:
        return f"{pct:.1f}%"
    if pct >= 0.1:
        return f"{pct:.2f}%"
    if pct >= 0.01:
        return f"{pct:.3f}%"
    if pct >= 1e-4:
        return f"{pct:.2g}%"
    return f"{pct:.2e}%"


def _percentile(sorted_vals: list[float], q: float) -> float:
    if not sorted_vals:
        return 1.0
    if len(sorted_vals) == 1:
        return float(sorted_vals[0])
    pos = max(0.0, min(1.0, float(q))) * (len(sorted_vals) - 1)
    lo = int(math.floor(pos))
    hi = min(len(sorted_vals) - 1, lo + 1)
    frac = pos - lo
    return float(sorted_vals[lo]) * (1.0 - frac) + float(sorted_vals[hi]) * frac


def _empty_spread() -> dict[str, Any]:
    smax = 1.0
    return {
        "compared": 0,
        "median": None,
        "within_1pct": 0,
        "within_01pct": 0,
        "p95": smax,
        "scale_max": smax,
        "scale_mid": (smax / 10.0) * (math.sqrt(11.0) - 1.0),
    }


def _compute_spread(entries: list[dict[str, Any]], summary: dict[str, int]) -> dict[str, Any]:
    comp_rows = [
        e for e in entries
        if e.get("class") in ("within error", "close", "missed")
        and isinstance(e.get("relative"), (int, float))
        and math.isfinite(float(e["relative"]))
    ]
    abs_all = sorted(abs(float(e["relative"])) for e in comp_rows)
    abs_nonlim = sorted(abs(float(e["relative"])) for e in comp_rows if not e.get("is_limit"))
    compared = int(summary.get("within error", 0)) + int(summary.get("close", 0)) + int(summary.get("missed", 0))
    med = _percentile(abs_all, 0.5) if abs_all else None
    w1 = sum(1 for v in abs_all if v <= 0.01)
    w01 = sum(1 for v in abs_all if v <= 0.001)
    p95_src = abs_nonlim if abs_nonlim else abs_all
    p95 = _percentile(p95_src, 0.95) if p95_src else 1.0
    scale_max = max(float(p95), 1e-6)
    scale_mid = (scale_max / 10.0) * (math.sqrt(11.0) - 1.0)
    return {
        "compared": compared,
        "median": med,
        "within_1pct": w1,
        "within_01pct": w01,
        "p95": p95,
        "scale_max": scale_max,
        "scale_mid": scale_mid,
    }


DATASETS: tuple[str, ...] = site_common.DATASETS   # one order for the tiles and the Status menu
HF_IONIZATION_LAW: str = "physics.observer.atoms.field.hartree_fock.first_ionization"

DATASET_META: dict[str, dict[str, str]] = {
    "pdg": {
        "label": sw("sb.ds_pdg_label"),
        "title": sw("sb.ds_pdg_title"),
        "layout": "particle-families",
        "subtitle": sw("sb.ds_pdg_sub"),
    },
    "iaea": {
        "label": sw("sb.ds_iaea_label"),
        "title": sw("sb.ds_iaea_title"),
        "layout": "nuclide-chart",
        "subtitle": sw("sb.ds_iaea_sub"),
    },
    "nist": {
        "label": sw("sb.ds_nist_label"),
        "title": sw("sb.ds_nist_title"),
        "layout": "periodic-table",
        "subtitle": sw("sb.ds_nist_sub"),
    },
    "codata": {
        "label": sw("sb.ds_codata_label"),
        "title": sw("sb.ds_codata_title"),
        "layout": "constant-grid",
        "subtitle": sw("sb.ds_codata_sub"),
    },
    "planck": {
        "label": sw("sb.ds_planck_label"),
        "title": sw("sb.ds_planck_title"),
        "layout": "parameter-row",
        "subtitle": sw("sb.ds_planck_sub"),
    },
}

PDG_FAMILY_ORDER: tuple[str, ...] = (
    "leptons",
    "quarks",
    "gauge and Higgs bosons",
    "mesons",
    "baryons",
)
CODATA_KIND_ORDER: tuple[str, ...] = (
    "SI defining",
    "universal",
    "electromagnetic",
    "atomic and nuclear",
    "physico-chemical",
)

SI_DEFINING_NAMES: frozenset[str] = frozenset({
    "hyperfine transition frequency of Cs-133",
    "speed of light in vacuum",
    "Planck constant",
    "elementary charge",
    "Boltzmann constant",
    "Avogadro constant",
    "luminous efficacy",
})

_CODATA_PHYSCHEM_KEYS: tuple[str, ...] = (
    "faraday", "avogadro", "boltzmann", "molar", "gas constant",
    "loschmidt", "sackur", "wien", "standard acceleration",
    "standard atmosphere", "standard-state", "kelvin", "celsius", "luminous",
)
_CODATA_UNIV_KEYS: tuple[str, ...] = (
    "speed of light", "planck constant", "reduced planck",
    "newtonian constant", "fine-structure", "weak mixing",
    "stefan-boltzmann", "characteristic impedance",
    "vacuum electric", "vacuum magnetic", "first radiation",
    "second radiation", "planck mass", "planck length",
    "planck time", "planck temperature", "planck charge",
)
_CODATA_EM_KEYS: tuple[str, ...] = (
    "elementary charge", "bohr magneton", "nuclear magneton",
    "conductance quantum", "josephson", "von klitzing",
    "magnetic flux", "mag. mom.", "gyromagnetic", "shielded",
    "magnetic moment", "g-factor",
)

PLANCK_BASE_KEYS: frozenset[str] = frozenset({
    "omega_b", "omega_c", "100theta_MC", "tau", "ln10^10A_s", "n_s",
})
PLANCK_BUDGET_KEYS: frozenset[str] = frozenset({
    "Omega_b", "Omega_c", "Omega_Lambda", "Omega_m", "omega_m",
})

# Standard Model particle grid (col 0..4, row 0..3) and charm/bottom/other PDG sets
_PDG_SM_QUARKS: dict[str, tuple[str, int, int]] = {
    "Q002": ("u", 0, 0),
    "Q123": ("u", 0, 0),
    "Q001": ("d", 0, 1),
    "Q004": ("c", 1, 0),
    "Q003": ("s", 1, 1),
    "Q007": ("t", 2, 0),
    "Q005": ("b", 2, 1),
}
_PDG_SM_LEPTONS: dict[str, tuple[str, int, int]] = {
    "S003": ("e", 0, 3),
    "S004": ("μ", 1, 3),
    "S035": ("τ", 2, 3),
    "S007": ("ν", 0, 2),
    "S066": ("ν_e", 0, 2),
}
_PDG_SM_BOSONS: dict[str, tuple[str, int, int]] = {
    "S043": ("W", 3, 1),
    "S044": ("Z", 3, 2),
    "S126": ("H", 4, 0),
    "S055": ("H", 4, 0),
}
_PDG_OTHER_IDS: frozenset[str] = frozenset({
    "S015", "S025", "S029", "S046", "S054", "S056", "S064", "S067", "S071", "Q008", "Q009",
})
_PDG_BOTTOM_IDS: frozenset[str] = frozenset({
    "S026", "S040", "S041", "S042", "S049", "S051", "S052",
    "S062", "S063", "S069", "S070", "S085", "S086", "S087", "S091",
})
_PDG_CHARM_IDS: frozenset[str] = frozenset({
    "S031", "S032", "S033", "S034", "S045", "S047", "S048",
    "S053", "S058", "S059", "S065", "S068", "S074",
})


def _periodic_pos(z: int) -> tuple[int, int]:
    """Return 0-based (col, row) on an 18x9 periodic table for atomic number Z=1..118."""
    if z == 1:
        return 0, 0
    if z == 2:
        return 17, 0
    if 3 <= z <= 4:
        return z - 3, 1
    if 5 <= z <= 10:
        return z + 7, 1
    if 11 <= z <= 12:
        return z - 11, 2
    if 13 <= z <= 18:
        return z - 1, 2
    if 19 <= z <= 36:
        return z - 19, 3
    if 37 <= z <= 54:
        return z - 37, 4
    if 55 <= z <= 56:
        return z - 55, 5
    if 57 <= z <= 71:
        return (z - 57) + 2, 7
    if 72 <= z <= 86:
        return (z - 72) + 3, 5
    if 87 <= z <= 88:
        return z - 87, 6
    if 89 <= z <= 103:
        return (z - 89) + 2, 8
    if 104 <= z <= 118:
        return (z - 104) + 3, 6
    return 0, 0


_RESERVED_IDS = {"scoreboard", "wbtheme", "iaeaCanvas", "iaeaTip", "nistCanvas", "nistTip", "pdg-glance", "pdg-rows", "pdg-missing", "pdg-no-value"}


def entry_anchor(entry: str) -> str:
    """Stable HTML id/anchor for a scoreboard entry name matching status/<set>.html#<entry>."""
    slug = re.sub(r"[^a-zA-Z0-9._-]+", "-", str(entry).strip()).strip("-") or "entry"
    if slug in _RESERVED_IDS:
        return f"sb-{slug}"
    return slug


def _val(row: Any, *keys: str, default: Any = None) -> Any:
    if isinstance(row, dict):
        for k in keys:
            if k in row:
                return row[k]
        return default
    for k in keys:
        attr = k.replace(" ", "_")
        if hasattr(row, attr):
            return getattr(row, attr)
    return default


def _norm_dataset(name: Any) -> str:
    s = str(name or "").strip().lower()
    if s in DATASETS:
        return s
    for k in DATASETS:
        if k in s:
            return k
    return s


def _norm_class(cls_val: Any) -> str:
    s = str(cls_val or "").strip().lower().replace("_", " ")
    if s in CLASSES:
        return s
    return "not yet"


def _clean_num(val: Any) -> float | int | None:
    if val is None or isinstance(val, bool):
        return None
    if isinstance(val, (int, float)) or hasattr(val, "__float__"):
        try:
            f = float(val)
        except (TypeError, ValueError):
            return None
        if not math.isfinite(f):
            return None
        if isinstance(val, int) or (type(val).__name__.startswith(("int", "uint")) and not isinstance(val, float)):
            return int(val)
        return f
    return None


def _pdg_group(pid: str, desc: str) -> str:
    if pid.startswith("Q"):
        return "quarks"
    if pid.startswith("M"):
        return "mesons"
    if pid.startswith("B"):
        return "baryons"
    if pid.startswith("S"):
        p4 = pid[:4]
        if p4 in ("S003", "S004", "S007", "S025", "S035", "S066"):
            return "leptons"
        if p4 in ("S043", "S044", "S055", "S056", "S064", "S126"):
            return "gauge and Higgs bosons"
        if p4 in ("S008", "S009", "S010", "S011", "S012", "S013", "S014",
                  "S031", "S032", "S034", "S041", "S042", "S049", "S051",
                  "S052", "S074", "S085", "S086", "S087", "S091"):
            return "mesons"
        if p4 in ("S016", "S017", "S018", "S019", "S020", "S021", "S022",
                  "S023", "S024", "S026", "S033", "S040", "S045", "S047",
                  "S048", "S053", "S058", "S059", "S062", "S063", "S065",
                  "S068", "S069", "S070"):
            return "baryons"
    low = desc.lower()
    if "quark" in low:
        return "quarks"
    if any(w in low for w in ("lepton", "neutrino", "muon", "tau ")):
        return "leptons"
    return "other"


def _codata_group(name: str) -> str:
    if name in SI_DEFINING_NAMES:
        return "SI defining"
    low = name.lower()
    if any(k in low for k in _CODATA_PHYSCHEM_KEYS):
        return "physico-chemical"
    if any(k in low for k in _CODATA_UNIV_KEYS):
        return "universal"
    if any(k in low for k in _CODATA_EM_KEYS):
        return "electromagnetic"
    return "atomic and nuclear"


class _ScaleRef:
    """Lazy package reference constants for computing physical length scales (in meters) and PDG lookups."""

    def __init__(self) -> None:
        self.c = codata.value("speed of light in vacuum")[0]
        self.h = codata.value("Planck constant")[0]
        self.hbar = codata.value("reduced Planck constant")[0]
        self.e_chg = codata.value("elementary charge")[0]
        self.l_planck = codata.value("Planck length")[0]
        self.l_bohr = codata.value("Bohr radius")[0]
        self.l_compton_e = codata.value("Compton wavelength")[0]
        self.l_compton_p = codata.value("proton Compton wavelength")[0]
        self.hbar_c_mev_m = si.hbar_c() * 1e-15
        m_pi = PM.mass("S008").value
        self.r0_m = self.hbar_c_mev_m / m_pi
        self.m_z_mev = PM.mass("S044").value
        self.mpc_m = si.mpc_m()
        self.l_hubble = self.c / SM.hubble()
        v_m = codata.value("molar volume of ideal gas (273.15 K, 100 kPa)")[0]
        n_a = codata.value("Avogadro constant")[0]
        self.l_mol = (v_m / n_a) ** (1.0 / 3.0)

        self.pdg_view_units: dict[str, str] = {c.key: str(c.unit or "") for c in PV.COMPARISONS}
        self.pdg_by_id: dict[str, dict[str, Any]] = {}
        self.pid_mass_mev: dict[str, float] = {}
        for r in PM.summaries():
            self.pdg_by_id[r["pdgid"]] = r
            pid = r.get("particle_id") or r["pdgid"][:4]
            if r.get("type") == "mass" and r.get("value") and r.get("unit") in ("MeV", "GeV", "eV", "keV", "TeV", "GeV/c**2"):
                u = "GeV" if r["unit"] == "GeV/c**2" else r["unit"]
                try:
                    mev = si.convert(float(r["value"]), u, "MeV")
                    if mev > 0 and pid not in self.pid_mass_mev:
                        self.pid_mass_mev[pid] = mev
                except (KeyError, TypeError, ValueError):
                    pass


_REF_SINGLETON: _ScaleRef | None = None


def _get_ref() -> _ScaleRef:
    global _REF_SINGLETON
    if _REF_SINGLETON is None:
        _REF_SINGLETON = _ScaleRef()
    return _REF_SINGLETON


def _parse_h_level(key_val: Any, entry: str) -> tuple[int | str | None, int | None, str]:
    """Parse NIST H I level quantum numbers (n, l, j) without inventing states."""
    l_map = {"s": 0, "p": 1, "d": 2, "f": 3, "g": 4, "h": 5, "i": 6, "k": 7, "l": 8, "m": 9}
    lvl_s = ""
    j_s = ""
    if isinstance(key_val, (tuple, list)) and len(key_val) >= 2 and str(key_val[0]) == "H I":
        lvl_s = str(key_val[1]).strip()
        j_s = str(key_val[2]).strip() if len(key_val) >= 3 else ""
    else:
        m = re.search(r"\b(\d+[spdfg]?|Limit)\b", entry)
        if m:
            lvl_s = m.group(1)
        mj = re.search(r"(\d+/\d+|---)", entry)
        if mj:
            j_s = mj.group(1)
    if lvl_s == "Limit":
        return "Limit", None, j_s
    m = re.fullmatch(r"(\d+)([spdfghiklm])?", lvl_s)
    if m:
        n_val = int(m.group(1))
        l_val = l_map.get(m.group(2)) if m.group(2) else None
        return n_val, l_val, j_s
    return None, None, j_s


def _pdg_eightfold_coords(pname: str, p4: str, panel: str) -> tuple[float | None, int | None]:
    """Return (I3, S) coordinates on the meson or baryon eightfold-way lattice when well-defined."""
    if panel == "mesons-8":
        if p4 == "S008" or pname.startswith(("pi+", "pi(", "rho(", "a_0(", "a_1(", "a_2(", "a_4(", "b_1(", "pi_")):
            return 1.0 if "+" in pname or p4 == "S008" else 0.0, 0
        if p4 == "S009" or pname.startswith(("pi0",)):
            return 0.0, 0
        if p4 == "S010" or pname.startswith(("K+", "K*(", "K_0*(", "K_1(", "K_2(", "K_3(", "K_4")):
            return 0.5, 1
        if p4 in ("S011", "S012", "S013") or pname.startswith(("K0", "K_S", "K_L", "Kbar")):
            return -0.5, 1
        if p4 == "S014" or pname.startswith(("eta", "omega", "phi", "f_0", "f_1", "f_2", "h_1")):
            return 0.0, 0
        return 0.0, 0
    if panel == "baryons-8":
        if p4 == "S016":
            return 0.5, 0
        if p4 == "S017":
            return -0.5, 0
        if pname.startswith("N("):
            return 0.5, 0
        if pname.startswith("Delta("):
            return 1.5 if "++" in pname else (-1.5 if "-" in pname else 0.5), 0
        if p4 == "S018" or pname.startswith("Lambda("):
            return 0.0, -1
        if p4 == "S019" or ("Sigma+" in pname or pname.startswith("Sigma(")):
            return 1.0, -1
        if p4 == "S020":
            return -1.0, -1
        if p4 == "S021":
            return 0.0, -1
        if p4 == "S023" or pname.startswith("Xi0"):
            return 0.5, -2
        if p4 == "S022" or pname.startswith("Xi("):
            return -0.5, -2
        if p4 == "S024" or pname.startswith("Omega"):
            return 0.0, -3
        return 0.0, 0
    return None, None


def _classify_pdg_row(key_val: Any, entry: str, ref: _ScaleRef) -> dict[str, Any]:
    """Assign every PDG row to SM, light multiplets, charm, bottom, or other, plus particle identity."""
    if isinstance(key_val, (tuple, list)) and len(key_val) >= 2 and str(key_val[0]) == "review":
        rk = str(key_val[1])
        if any(tok in rk for tok in ("V_", "lambda", "rho_bar", "eta_bar", "first_row", "second_row", "first_col", "second_col", "J", "A", "delta")):
            return {"pdg_panel": "sm", "pdg_particle": "CKM", "sm_col": 3, "sm_row": 0, "pid": "SM_CKM"}
        return {"pdg_panel": "sm", "pdg_particle": "EW", "sm_col": 4, "sm_row": 1, "pid": "SM_EW"}

    pdgid = str(key_val[1]) if isinstance(key_val, (tuple, list)) and len(key_val) >= 2 else ""
    pm = ref.pdg_by_id.get(pdgid, {})
    pid = str(pm.get("particle_id") or pdgid[:4] or "").strip()
    pname = str(pm.get("particle") or "").strip()

    if not pid:
        # Fallback for concise synthetic/mock test entries like "Z MASS", "W MASS"
        tok0 = entry.split()[0] if entry else "PDG"
        low = entry.lower()
        if "z mass" in low or tok0 == "Z":
            return {"pdg_panel": "sm", "pdg_particle": "Z", "sm_col": 3, "sm_row": 2, "pid": "S044"}
        if "w mass" in low or tok0 == "W":
            return {"pdg_panel": "sm", "pdg_particle": "W", "sm_col": 3, "sm_row": 1, "pid": "S043"}
        return {"pdg_panel": "other", "pdg_particle": tok0, "pid": tok0}

    if pid in _PDG_SM_QUARKS:
        sym, c, r = _PDG_SM_QUARKS[pid]
        return {"pdg_panel": "sm", "pdg_particle": sym, "sm_col": c, "sm_row": r, "pid": pid}
    if pid in _PDG_SM_LEPTONS:
        sym, c, r = _PDG_SM_LEPTONS[pid]
        return {"pdg_panel": "sm", "pdg_particle": sym, "sm_col": c, "sm_row": r, "pid": pid}
    if pid in _PDG_SM_BOSONS:
        sym, c, r = _PDG_SM_BOSONS[pid]
        return {"pdg_panel": "sm", "pdg_particle": sym, "sm_col": c, "sm_row": r, "pid": pid}
    if pid in _PDG_OTHER_IDS:
        return {"pdg_panel": "other", "pdg_particle": pname or pid, "pid": pid}

    if pid in _PDG_BOTTOM_IDS or "_b" in pname or any(tok in pname for tok in ("Upsilon", "chi_b", "eta_b", "h_b", "Z_b")) or pname.startswith(("B(", "B*", "B+", "B0", "B_s", "B_c", "b-")):
        return {"pdg_panel": "bottom", "pdg_particle": pname or pid, "pid": pid}
    if pid in _PDG_CHARM_IDS or "_c" in pname or any(tok in pname for tok in ("psi", "chi_c", "eta_c", "h_c", "T_c", "Z_c", "X(3", "X(4")) or pname.startswith(("D(", "D*", "D+", "D0", "D_s")):
        return {"pdg_panel": "charm", "pdg_particle": pname or pid, "pid": pid}

    if pid.startswith("B") or pid in ("S016", "S017", "S018", "S019", "S020", "S021", "S022", "S023", "S024"):
        i3, s_q = _pdg_eightfold_coords(pname, pid, "baryons-8")
        return {"pdg_panel": "baryons-8", "pdg_particle": pname or pid, "pid": pid, "i3": i3, "strangeness": s_q}
    if pid.startswith("M") or pid in ("S008", "S009", "S010", "S011", "S012", "S013", "S014"):
        i3, s_q = _pdg_eightfold_coords(pname, pid, "mesons-8")
        return {"pdg_panel": "mesons-8", "pdg_particle": pname or pid, "pid": pid, "i3": i3, "strangeness": s_q}

    return {"pdg_panel": "other", "pdg_particle": pname or pid, "pid": pid}


def _entry_scale_m(
    ds_key: str,
    entry: str,
    unit: str,
    measured: float | int | None,
    z_val: int | None,
    n_val: int | None,
    h_n: int | str | None,
    pdg_pid: str,
    key_val: Any,
    ref: _ScaleRef,
) -> float:
    """Compute a physically grounded length scale in meters strictly from physics.* constants."""
    low = entry.lower()
    m_val = float(measured) if isinstance(measured, (int, float)) and math.isfinite(float(measured)) and measured != 0 else None

    if ds_key == "iaea":
        a_num = max(1, (z_val or 1) + (n_val or 0))
        return float(ref.r0_m * (a_num ** (1.0 / 3.0)))

    if ds_key == "nist":
        if h_n is not None:
            n_num = 45 if h_n == "Limit" else max(1, int(h_n))
            return float(ref.l_bohr * (n_num ** 2))
        if m_val is not None and m_val > 0:
            return float((ref.h * ref.c) / (m_val * ref.e_chg))
        return float(ref.l_bohr)

    if ds_key == "pdg":
        if pdg_pid and pdg_pid in ref.pid_mass_mev and ref.pid_mass_mev[pdg_pid] > 0:
            return float(ref.hbar_c_mev_m / ref.pid_mass_mev[pdg_pid])
        if m_val is not None and m_val > 0:
            if unit in ("eV", "keV", "MeV", "GeV", "TeV", "GeV/c**2"):
                u = "GeV" if unit == "GeV/c**2" else unit
                return float(ref.hbar_c_mev_m / si.convert(abs(m_val), u, "MeV"))
            if unit == "fm":
                return float(abs(m_val) * 1e-15)
            if unit in ("fm**2", "cm**2", "nb", "pb", "fb"):
                mult = {"fm**2": 1e-30, "cm**2": 1e-4, "nb": 1e-37, "pb": 1e-40, "fb": 1e-43}[unit]
                return float(math.sqrt(abs(m_val) * mult))
        if pdg_pid in ("S007", "S066"):
            return float(ref.hbar_c_mev_m / ref.m_z_mev)
        return float(ref.hbar_c_mev_m / ref.m_z_mev)

    if ds_key == "codata":
        if any(k in low for k in ("planck length", "planck mass", "planck time", "planck temperature", "planck charge", "newtonian constant")):
            return float(ref.l_planck)
        if m_val is not None and m_val > 0:
            if unit == "m":
                return float(abs(m_val))
            if unit == "m^-1":
                return float(1.0 / abs(m_val))
            if unit == "m^2":
                return float(math.sqrt(abs(m_val)))
            if unit == "m^3":
                return float(abs(m_val) ** (1.0 / 3.0))
            if unit in ("J", "eV", "MeV", "GeV"):
                e_j = abs(m_val) if unit == "J" else si.convert(abs(m_val), unit, "eV") * ref.e_chg
                return float((ref.hbar * ref.c) / e_j)
            if unit == "kg":
                return float(ref.hbar / (abs(m_val) * ref.c))
            if unit == "Hz":
                return float(ref.c / abs(m_val))
        if any(k in low for k in ("bohr", "rydberg", "hartree", "fine-structure", "atomic")):
            return float(ref.l_bohr)
        if any(k in low for k in ("electron", "muon", "tau", "compton")):
            return float(ref.l_compton_e)
        if any(k in low for k in ("proton", "neutron", "deuteron", "triton", "helion", "alpha", "nuclear", "shielded")):
            return float(ref.l_compton_p)
        return float(ref.l_mol)

    if ds_key == "planck":
        k_nm = str(key_val[1]) if isinstance(key_val, (tuple, list)) and len(key_val) >= 2 else entry
        if m_val is not None:
            if k_nm in ("r_star_Mpc", "r_drag_Mpc"):
                return float(abs(m_val) * ref.mpc_m)
            if k_nm in ("k_D_per_Mpc", "k_eq_per_Mpc"):
                return float(ref.mpc_m / abs(m_val))
            if k_nm == "age_Gyr":
                return float(abs(m_val) * 1e9 * si.JULIAN_YEAR_S * ref.c)
            if k_nm in ("z_star", "z_drag", "z_eq", "z_re"):
                return float(ref.l_hubble / (1.0 + abs(m_val)))
        return float(ref.l_hubble)

    return float(ref.l_mol)


def _find_test_url(root: str, test_spec: str | None) -> tuple[str, str]:
    if not test_spec:
        return "", ""
    spec = str(test_spec).strip()
    if "::" in spec:
        file_part, fn_name = spec.split("::", 1)
    else:
        file_part, fn_name = spec, ""
    if file_part.startswith("physics.tests."):
        sub = file_part[len("physics.tests."):].replace(".", "/") + ".py"
        rel = f"src/python/physics/tests/{sub}"
    elif file_part.startswith("src/"):
        rel = file_part
    else:
        rel = f"src/python/physics/tests/{file_part.lstrip('/')}"
    full = os.path.join(root, rel)
    if not os.path.isfile(full):
        return f"{REPO_URL}/tree/main/src/python/physics/tests", spec
    lineno = 1
    if fn_name:
        pat = re.compile(rf"^\s*def\s+{re.escape(fn_name)}\b")
        for idx, ln in enumerate(open(full, encoding="utf-8", errors="replace"), 1):
            if pat.search(ln):
                lineno = idx
                break
    return f"{REPO_URL}/blob/main/{rel}#L{lineno}", spec


def load_editions(root: str) -> dict[str, str]:
    """Read data-set editions strictly from the package and its data files."""
    codata_ed = codata.edition()

    pdg_rows = PM.summaries()
    pdg_year = str(pdg_rows[0].get("edition", "")).strip() if pdg_rows else ""
    pdg_ed = f"PDG {pdg_year}".strip()

    nist_doc = AM.__doc__ or ""
    m_nist = re.search(r"NIST Atomic Spectra Database", nist_doc)
    nist_ed = f"{m_nist.group(0)} (ASD)" if m_nist else "NIST ASD"

    iaea_date = ""
    iaea_csv = os.path.join(NM.DATA, "iaea_ground_states.csv")
    if os.path.isfile(iaea_csv):
        with open(iaea_csv, encoding="utf-8") as f:
            first_row = next(csv.DictReader(f), None)
            if first_row:
                iaea_date = str(first_row.get("Extraction_date") or "").strip()
    iaea_ed = f"IAEA LiveChart ({iaea_date})" if iaea_date else "IAEA LiveChart"

    planck_ref = SM.reference()
    m_py = re.search(r"Planck Collaboration\s+(\d{4})", planck_ref)
    m_tab = re.search(r"\((Paper\s+[IVX]+)\),\s*(Table\s+\d+)", planck_ref)
    if m_py and m_tab:
        planck_ed = f"Planck {m_py.group(1)} ({m_tab.group(1)}, {m_tab.group(2)})"
    elif m_py:
        planck_ed = f"Planck {m_py.group(1)}"
    else:
        planck_ed = planck_ref

    return {
        "pdg": pdg_ed,
        "iaea": iaea_ed,
        "nist": nist_ed,
        "codata": codata_ed,
        "planck": planck_ed,
    }


def editions_sentence(editions: dict[str, str]) -> str:
    return sw("sb.editions", **editions)


def _normalize_row(
    root: str,
    row: Any,
    ds_key: str,
    idx: int,
    ref: _ScaleRef,
    used_anchors: set[str] | None = None,
) -> dict[str, Any]:
    entry = str(_val(row, "entry", "name", "id", default=f"{ds_key}-{idx}"))
    cls_val = _norm_class(_val(row, "klass", "class", "cls", "status", default="not yet"))
    test_spec = _val(row, "test", "test_spec", default="")
    test_url, test_label = _find_test_url(root, test_spec)
    section = str(_val(row, "section", "book_section", default="") or "").strip()
    group = str(_val(row, "group", "family", "kind", "chain", default="") or "").strip()
    key_val = _val(row, "key")
    unit = str(_val(row, "unit", default="") or "")
    measured = _clean_num(_val(row, "measured"))

    z_val = _val(row, "Z", "z")
    n_val = _val(row, "N", "n")
    is_hydrogen_level = False

    if isinstance(key_val, (tuple, list)) and len(key_val) >= 2:
        k0 = str(key_val[0])
        if ds_key == "iaea" and len(key_val) >= 3 and k0 in ("binding", "J-pi"):
            z_val, n_val = int(key_val[1]), int(key_val[2])
            if not group:
                group = "Binding energy" if k0 == "binding" else "Ground-state J-pi"
        elif ds_key == "nist":
            if k0 == "ionization":
                z_val = int(key_val[1])
                is_hydrogen_level = False
                if not group:
                    group = "Elements"
            elif k0 == "H I":
                is_hydrogen_level = True
                if not group:
                    group = "Hydrogen levels"
        elif ds_key == "pdg" and not group:
            if k0 == "summary":
                group = _pdg_group(str(key_val[1]), entry)
            elif k0 == "review":
                group = "review tables"
        elif ds_key == "codata" and not group:
            group = _codata_group(entry)

    if ds_key == "iaea" and (z_val is None or n_val is None):
        m_zn = re.search(r"Z\s*=\s*(\d+)\s*[, ]+N\s*=\s*(\d+)", entry, re.I)
        if m_zn:
            z_val, n_val = int(m_zn.group(1)), int(m_zn.group(2))
    if ds_key == "nist" and z_val is None and not is_hydrogen_level:
        m_z = re.search(r"Z\s*=\s*(\d+)", entry, re.I)
        if m_z:
            z_val = int(m_z.group(1))
        else:
            is_hydrogen_level = "hydrogen" in group.lower() or entry.startswith("H I ") or entry.startswith("hydrogen ")

    h_n: int | str | None = None
    h_l: int | None = None
    h_j: str = ""
    if ds_key == "nist" and is_hydrogen_level:
        h_n, h_l, h_j = _parse_h_level(key_val, entry)

    planck_role = ""
    if ds_key == "planck":
        k_nm = str(key_val[1]) if isinstance(key_val, (tuple, list)) and len(key_val) >= 2 else entry
        if k_nm in PLANCK_BUDGET_KEYS:
            planck_role = "budget"
            group = group or "Universe budget"
        elif k_nm in PLANCK_BASE_KEYS:
            planck_role = "base"
            group = group or "Base LCDM"
        else:
            planck_role = "derived"
            group = "Derived" if not group or group == "Base LCDM" else group

    if not group:
        if ds_key == "iaea" and z_val is not None:
            group = f"Z = {int(z_val)}"
        elif ds_key == "nist":
            group = "Hydrogen levels" if is_hydrogen_level else "Elements"
        elif ds_key == "pdg":
            group = "other"
        elif ds_key == "codata":
            group = _codata_group(entry)

    pdg_info = _classify_pdg_row(key_val, entry, ref) if ds_key == "pdg" else {}
    scale_m = _entry_scale_m(
        ds_key=ds_key,
        entry=entry,
        unit=unit,
        measured=measured,
        z_val=int(z_val) if z_val is not None else None,
        n_val=int(n_val) if n_val is not None else None,
        h_n=h_n,
        pdg_pid=str(pdg_info.get("pid") or ""),
        key_val=key_val,
        ref=ref,
    )

    base_anchor = entry_anchor(entry)
    anchor = base_anchor
    if used_anchors is not None:
        if anchor in used_anchors:
            key_slug = ""
            if isinstance(key_val, (tuple, list)):
                key_slug = entry_anchor("-".join(str(x) for x in key_val))
            elif key_val is not None:
                key_slug = entry_anchor(str(key_val))
            cand = f"{base_anchor}-{key_slug}" if key_slug else f"{base_anchor}-{idx}"
            if cand in used_anchors:
                cand = f"{base_anchor}-{idx}"
            anchor = cand
        used_anchors.add(anchor)

    fn_str = str(_val(row, "function", default="") or "")
    if fn_str.startswith("physics.observer.particles.pdg_views:"):
        ours_unit = ref.pdg_view_units.get(fn_str.split(":", 1)[1], unit)
    else:
        ours_unit = unit

    out: dict[str, Any] = {
        "data_set": ds_key,
        "entry": entry,
        "anchor": anchor,
        "group": group,
        "measured": measured,
        "uncertainty": _clean_num(_val(row, "uncertainty", "error")),
        "ours": _clean_num(_val(row, "ours", "predicted")),
        "class": cls_val,
        "sigma": _clean_num(_val(row, "sigma", "pull")),
        "relative": _clean_num(_val(row, "relative", "rel_err")),
        "unit": unit,
        "ours_unit": ours_unit,
        "formula": str(_val(row, "formula", "law", default="") or ""),
        "quantity": str(_val(row, "quantity", default="") or ""),
        "compared": _clean_num(_val(row, "compared")),
        "text": str(_val(row, "text", default="") or ""),
        "is_limit": bool(_val(row, "is_limit", default=False)),
        "function": fn_str,
        "where": str(_val(row, "where", default="") or ""),
        "why": str(_val(row, "why", default="") or ""),
        "test": test_label,
        "test_url": test_url,
        "section": section,
        "section_href": book_href(section, '../') if section else '',
        "scale_m": scale_m,
    }
    if z_val is not None:
        out["Z"] = int(z_val)
    if n_val is not None:
        out["N"] = int(n_val)
    if ds_key == "nist":
        if is_hydrogen_level:
            out["strip"] = "hydrogen"
            out["h_n"] = h_n
            out["h_l"] = h_l
            if h_j:
                out["h_j"] = h_j
        elif z_val is not None:
            col, r_pos = _periodic_pos(int(z_val))
            out["col"] = col
            out["row"] = r_pos
    if ds_key == "pdg":
        out["pdg_panel"] = pdg_info["pdg_panel"]
        out["pdg_particle"] = pdg_info["pdg_particle"]
        if "sm_col" in pdg_info:
            out["sm_col"] = pdg_info["sm_col"]
            out["sm_row"] = pdg_info["sm_row"]
        if pdg_info.get("i3") is not None:
            out["i3"] = pdg_info["i3"]
        if pdg_info.get("strangeness") is not None:
            out["strangeness"] = pdg_info["strangeness"]
    if ds_key == "planck":
        out["planck_role"] = planck_role
    return out


def _empty_summary() -> dict[str, int]:
    s = {c: 0 for c in CLASSES}
    s["total"] = 0
    return s


def _compute_planck_budget(entries: list[dict[str, Any]]) -> dict[str, float]:
    by_name = {e["entry"]: e.get("measured") for e in entries}
    ol = by_name.get("Omega_Lambda")
    om = by_name.get("Omega_m")
    ob = by_name.get("omega_b")
    oc = by_name.get("omega_c")
    omm = by_name.get("omega_m")
    if all(isinstance(v, (int, float)) and v > 0 for v in (ol, om, ob, oc, omm)):
        baryons = float(om) * float(ob) / float(omm)
        dark_matter = float(om) * float(oc) / float(omm)
        dark_energy = float(ol)
        tot = baryons + dark_matter + dark_energy
        return {
            "baryons": round(baryons / tot, 6),
            "dark_matter": round(dark_matter / tot, 6),
            "dark_energy": round(dark_energy / tot, 6),
        }
    return {}


def build_scoreboard_data(root: str, scoreboard_mod: Any = None) -> dict[str, Any]:
    """Build JSON-serializable scoreboard payload from `physics.observer.scoreboard` (or mark unavailable)."""
    editions = load_editions(root)
    ed_sentence = editions_sentence(editions)
    ref = _get_ref()
    laws_obs = build_laws_and_observations_data(root)

    if scoreboard_mod is None:
        try:
            from physics.observer import scoreboard as scoreboard_mod  # type: ignore
        except ImportError:
            scoreboard_mod = None

    if scoreboard_mod is None:
        datasets = {}
        for k in DATASETS:
            meta = DATASET_META[k]
            datasets[k] = {
                "key": k,
                "label": meta["label"],
                "title": meta["title"],
                "layout": meta["layout"],
                "subtitle": meta["subtitle"],
                "edition": editions[k],
                "summary": _empty_summary(),
                "spread": _empty_spread(),
                "groups": [],
                "entries": [],
            }
        return {
            "available": False,
            "classes": list(CLASSES),
            "order": list(DATASETS),
            "editions": editions,
            "editions_sentence": ed_sentence,
            "l_planck": ref.l_planck,
            "l_hubble": ref.l_hubble,
            "datasets": datasets,
            "laws_observations": laws_obs,
        }

    raw_rows = list(scoreboard_mod.table())
    raw_summary_in = dict(scoreboard_mod.summary())
    raw_summary = {_norm_dataset(k): v for k, v in raw_summary_in.items()}

    has_lamb_api = hasattr(scoreboard_mod, "nist_hydrogen_rows") and hasattr(scoreboard_mod, "deviation_summary")
    h_qed_rows: list[Any] = []
    if has_lamb_api:
        h_qed_rows = list(scoreboard_mod.nist_hydrogen_rows(with_lamb=True))
        qed_by_key = {_val(r, "key"): r for r in h_qed_rows}
        raw_rows = [
            qed_by_key[_val(r, "key")]
            if _norm_dataset(_val(r, "data set", "dataset", "data_set", default="")) == "nist"
            and _val(r, "key") in qed_by_key
            else r
            for r in raw_rows
        ]

    used_anchors: dict[str, set[str]] = {k: set() for k in DATASETS}
    by_ds: dict[str, list[dict[str, Any]]] = {k: [] for k in DATASETS}
    for idx, row in enumerate(raw_rows):
        ds_key = _norm_dataset(_val(row, "data set", "dataset", "data_set", default=""))
        if ds_key in by_ds:
            by_ds[ds_key].append(_normalize_row(root, row, ds_key, idx, ref, used_anchors[ds_key]))

    datasets_out: dict[str, dict[str, Any]] = {}
    for k in DATASETS:
        meta = DATASET_META[k]
        entries = by_ds[k]
        if k == "nist" and has_lamb_api:
            sum_obj = {c: sum(1 for e in entries if e["class"] == c) for c in CLASSES}
            sum_obj["total"] = len(entries)
        else:
            raw_s = raw_summary.get(k) or {}
            sum_obj = {c: int(raw_s.get(c, 0)) for c in CLASSES}
            sum_obj["total"] = int(raw_s.get("total", sum(sum_obj[c] for c in CLASSES)))

        seen_groups: list[str] = []
        if k == "pdg":
            preferred = list(PDG_FAMILY_ORDER)
        elif k == "codata":
            preferred = list(CODATA_KIND_ORDER)
        else:
            preferred = []
        for g in preferred:
            if any(e["group"] == g for e in entries):
                seen_groups.append(g)
        for e in entries:
            if e["group"] not in seen_groups:
                seen_groups.append(e["group"])

        ds_obj: dict[str, Any] = {
            "key": k,
            "label": meta["label"],
            "title": meta["title"],
            "layout": meta["layout"],
            "subtitle": meta["subtitle"],
            "edition": editions[k],
            "summary": sum_obj,
            "spread": _compute_spread(entries, sum_obj),
            "groups": seen_groups,
            "entries": entries,
        }
        if k == "planck":
            budget = _compute_planck_budget(entries)
            if budget:
                ds_obj["budget"] = budget
        if k == "nist" and has_lamb_api:
            h_dev = scoreboard_mod.deviation_summary("NIST", scoreboard_mod.HYDROGEN_QED_LAWS, kinds=("H I",))
            h_within = sum(1 for r in h_qed_rows if _norm_class(_val(r, "klass", "class")) == "within error")
            hf_dev = scoreboard_mod.deviation_summary("NIST", (HF_IONIZATION_LAW,), kinds=("ionization",))
            hf_within = sum(
                1 for e in entries if e.get("function") == HF_IONIZATION_LAW and e.get("class") == "within error"
            )
            ds_obj["nist_parts"] = {
                "hydrogen": {
                    "count": int(h_dev["count"]),
                    "median": float(h_dev["median"]),
                    "within_error": int(h_within),
                    "within_1pct": int(h_dev["within"][0]),
                    "within_01pct": int(h_dev["within"][1]),
                    "rms": float(h_dev["rms"]) if h_dev.get("rms") is not None else None,
                    "unit": str(h_dev.get("unit") or ""),
                },
                "hf_ionization": {
                    "count": int(hf_dev["count"]),
                    "median": float(hf_dev["median"]),
                    "within_error": int(hf_within),
                    "within_1pct": int(hf_dev["within"][0]),
                    "within_01pct": int(hf_dev["within"][1]),
                    "unit": str(hf_dev.get("unit") or ""),
                },
            }
        datasets_out[k] = ds_obj

    return {
        "available": True,
        "classes": list(CLASSES),
        "order": list(DATASETS),
        "editions": editions,
        "editions_sentence": ed_sentence,
        "l_planck": ref.l_planck,
        "l_hubble": ref.l_hubble,
        "datasets": datasets_out,
        "laws_observations": laws_obs,
    }


_MOD_CHAPTER_FALLBACK: dict[str, str] = {
    "spacetime.lorentz": "space-time",
    "spacetime": "schwarzschild",
    "einstein": "schwarzschild",
    "gravitation": "schwarzschild",
    "quantum.qft": "frames-on-the-links",
    "quantum": "two-walks",
    "light": "light",
    "electromagnetism": "light",
    "thermo": "crowd-temperature",
    "cosmos": "stack-as-time",
    "cosmology": "stack-as-time",
    "atoms": "first-atom",
    "nuclei": "first-atom",
    "atomic_nuclear": "first-atom",
    "particles": "lepton-masses",
    "flavor": "one-generation",
    "generations": "one-generation",
    "matter": "frames-on-the-links",
    "gauge": "day-of-thirty",
    "collision": "day-of-thirty",
    "machine": "frames-on-the-links",
}

_EST_STATE_ORDER: tuple[str, ...] = (
    "filled",
    "escaped",
    "part",
    "different",
    "evaded",
    "not_evaded",
    "undecided",
    "broken",
    "hollow",
)


def _san_pub(text: str) -> str:
    text = re.sub(r"\btower\b", "series", text, flags=re.I)
    text = re.sub(r"\bspines?\b", "book", text, flags=re.I)
    text = re.sub(r"\bropes?\b", "line", text, flags=re.I)
    text = re.sub(r"\bestablished\s+results?\b", "observation", text, flags=re.I)
    text = re.sub(r"\bdiamonds?\b", "observation", text, flags=re.I)
    text = re.sub(r"\bhollow\b", "open", text, flags=re.I)
    text = re.sub(r"\bfilled\b(?!\s+(?:ball|balls|shell|shells|subshell|subshells|orbital|orbitals|band|bands|a\s+place)\b)", "reached", text, flags=re.I)
    text = re.sub(r"\bproven\s+(?:whole\s+)?in\s+Lean\b(?!\s*4\b)", "proven", text, flags=re.I)
    return text.replace("not_evaded", "no-go holds")


def _first_pub_sentence(text: str, max_len: int = 180) -> str:
    """Return a clean short first sentence with internal/banned wording removed."""
    for sent in re.split(r"(?<=[.!?])\s+", (text or "").strip()):
        if not sent:
            continue
        if re.search(r"\b(?:gates?|not\s+shown|looks\s+like|not\s+derived)\b", sent, re.I) or re.search(r"\bNOR\b", sent):
            continue
        s = _san_pub(sent).strip()
        if len(s) > max_len:
            s = s[: max_len - 4].rsplit(" ", 1)[0] + " ..."
        return s
    return ""


def _bib_author_year(root: str) -> dict[str, str]:
    bib = os.path.join(root, "paper", "refs.bib")
    if not os.path.isfile(bib):
        return {}
    acc = {'"': "\u0308", "'": "\u0301", "`": "\u0300", "^": "\u0302", "~": "\u0303", "c": "\u0327", "v": "\u030c", "H": "\u030b", ".": "\u0307", "u": "\u0306"}
    lig = {"ss": "ß", "ae": "æ", "AE": "Æ", "oe": "œ", "o": "ø", "O": "Ø", "l": "ł", "L": "Ł", "aa": "å", "AA": "Å", "i": "ı"}

    def plain(x: str) -> str:
        x = re.sub(r'\\(["\'`^~.]|[cvHu](?=\{|\s))\s*\{?([A-Za-z])\}?', lambda m: unicodedata.normalize("NFC", m.group(2) + acc[m.group(1)]), x or "")
        x = re.sub(r"\\(ss|ae|AE|oe|aa|AA|o|O|l|L|i)(?![A-Za-z])\s*", lambda m: lig[m.group(1)], x)
        return re.sub(r"\s+", " ", re.sub(r"\\[a-zA-Z]+\s*|[{}$\\]", "", x or "").replace("~", " ")).strip()

    out: dict[str, str] = {}
    raw = open(bib, encoding="utf-8").read()
    for m in re.finditer(r"^@(\w+)\{([^,\s]+),(.*?)\n\}", raw, re.M | re.S):
        fields = dict((k.lower(), v) for k, v in re.findall(r"^\s*(\w+)\s*=\s*\{(.*)\},?\s*$", m.group(3), re.M))
        au = [plain(a).split(",")[0].strip() for a in re.split(r"\s+and\s+", fields.get("author") or fields.get("editor") or "")]
        au = [a for a in au if a]
        others = "others" in au
        au = [a for a in au if a != "others"]
        who = (au[0] + " et al." if len(au) > 2 or others else " and ".join(au)) if au else plain(fields.get("title", ""))[:40] or m.group(2)
        out[m.group(2)] = f"{who}, {plain(fields.get('year', '')) or 'n.d.'}"
    return out


def _fill_level(r: dict[str, Any], parts: list[dict[str, Any]]) -> int | None:
    if r.get("status") in ("parked", "failed", "withdrawn", "settled"):
        return None
    if r.get("whole") and r.get("status") == "proven":
        return 3
    if any(q.get("status") == "proven" for q in parts):
        return 2
    if parts and r.get("status") == "proven":
        return 2
    if r.get("status") == "computed" or any(q.get("status") == "computed" for q in parts):
        return 1
    return 3 if r.get("status") == "proven" else 0


def _index_test_defs(root: str) -> tuple[dict[str, dict[str, Any]], dict[str, list[str]], dict[str, list[str]], dict[str, list[str]]]:
    tests_root = os.path.join(root, "src", "python", "physics", "tests")
    fn_map: dict[str, dict[str, Any]] = {}
    by_hid: dict[str, list[str]] = collections.defaultdict(list)
    by_cid: dict[str, list[str]] = collections.defaultdict(list)
    by_file: dict[str, list[str]] = collections.defaultdict(list)
    if not os.path.isdir(tests_root):
        return fn_map, by_hid, by_cid, by_file

    for dp, dns, fns in os.walk(tests_root):
        dns.sort()
        for fn in sorted(fns):
            if not (fn.startswith("test_") and fn.endswith(".py")):
                continue
            full = os.path.join(dp, fn)
            rel = os.path.relpath(full, tests_root).replace(os.sep, "/")
            mod_name = "physics.tests." + rel[:-3].replace("/", ".")
            try:
                tree = ast.parse(open(full, encoding="utf-8").read())
            except (OSError, SyntaxError):
                continue
            for node in tree.body:
                if not isinstance(node, ast.FunctionDef) or not node.name.startswith("test_"):
                    continue
                has_xf = any(
                    (isinstance(dec, ast.Name) and dec.id == "expected_failure")
                    or (isinstance(dec, ast.Call) and isinstance(dec.func, ast.Name) and dec.func.id == "expected_failure")
                    for dec in node.decorator_list
                )
                spec = f"{rel}::{node.name}"
                fn_map[spec] = {
                    "spec": spec,
                    "rel": rel,
                    "name": node.name,
                    "lineno": node.lineno,
                    "mod_name": mod_name,
                    "xfail": has_xf,
                    "url": f"{REPO_URL}/blob/main/src/python/physics/tests/{rel}#L{node.lineno}",
                }
                by_file[rel].append(spec)
                mh = re.match(r"test_(?:target_)?H_(\d+)", node.name)
                if mh:
                    by_hid[f"H-{int(mh.group(1)):03d}"].append(spec)
                mc = re.match(r"test_CRY_?(\d+)", node.name)
                if mc:
                    by_cid[f"CRY-{int(mc.group(1)):03d}"].append(spec)
    return fn_map, by_hid, by_cid, by_file


_SPEC_RE = re.compile(r"tests/([A-Za-z0-9_./]+\.py)::([A-Za-z0-9_]+)")
_FILE_RE = re.compile(r"tests/([A-Za-z0-9_./]+\.py)(?!::)")


def _resolve_diamond_specs(
    d: dict[str, Any],
    fn_map: dict[str, dict[str, Any]],
    by_hid: dict[str, list[str]],
    by_file: dict[str, list[str]],
) -> tuple[list[str], bool]:
    """Return (test specs, is_specific_fn_or_module_target) for a diamond in established.json."""
    t_txt = str(d.get("test") or "")
    n_txt = str(d.get("note") or "")
    explicit = [f"{a}::{b}" for a, b in _SPEC_RE.findall(t_txt)]
    if explicit:
        return [s for s in explicit if s in fn_map], True
    hid_specs = by_hid.get(str(d.get("id") or ""), [])
    if hid_specs:
        return hid_specs, True
    note_explicit = [f"{a}::{b}" for a, b in _SPEC_RE.findall(n_txt)]
    if note_explicit:
        return [s for s in note_explicit if s in fn_map], True
    t_files = [rf for rf in _FILE_RE.findall(t_txt) if rf in by_file]
    if t_files:
        specs: list[str] = []
        for rf in t_files:
            specs.extend(by_file[rf])
        return specs, True
    return [], False


def _run_spec_outcome(spec: str, fn_map: dict[str, dict[str, Any]]) -> str:
    info = fn_map.get(spec)
    if not info:
        return "missing"
    mod = importlib.import_module(info["mod_name"])
    fn = getattr(mod, info["name"])
    try:
        res = fn()
    except BaseException as exc:
        return f"fail:{type(exc).__name__}"
    if isinstance(res, str) and res.startswith("expected failure:"):
        return "xfail"
    if res == "skip":
        return "skip"
    return "pass"


def _derive_diamond_state(
    d: dict[str, Any],
    specs: list[str],
    is_target: bool,
    outcomes: list[str],
) -> tuple[str, bool]:
    """Derive display state from named test results; 'part' stays 'part' when established.json says so."""
    reg_state = str(d.get("state") or "hollow")
    if not (is_target and specs):
        return reg_state, False
    if reg_state == "part":
        return "part", True
    if any("_differs_" in s for s in specs):
        return reg_state, True
    if outcomes and all(o == "pass" for o in outcomes):
        return ("escaped" if reg_state == "escaped" else "filled"), True
    if outcomes and all(o == "xfail" for o in outcomes):
        if reg_state in ("hollow", "undecided", "different", "evaded", "not_evaded", "broken"):
            return reg_state, True
        return "hollow", True
    return reg_state, False


def check_established_test_agreement(root: str, *, run_tests: bool = False) -> list[str]:
    """Check every established.json entry naming a test agrees with its test's actual result."""
    est = json.load(open(os.path.join(root, "registry", "established.json"), encoding="utf-8"))
    fn_map, by_hid, _by_cid, by_file = _index_test_defs(root)
    errs: list[str] = []
    for d in est:
        hid = str(d["id"])
        reg_state = str(d.get("state") or "hollow")
        specs, is_target = _resolve_diamond_specs(d, fn_map, by_hid, by_file)
        if not (is_target and specs):
            continue
        if run_tests:
            outcomes = [_run_spec_outcome(s, fn_map) for s in specs]
        else:
            outcomes = ["xfail" if fn_map[s]["xfail"] else "pass" for s in specs if s in fn_map]
        if any(o.startswith("fail:") or o == "missing" for o in outcomes):
            errs.append(f"{hid} ({reg_state}): test error {list(zip(specs, outcomes))}")
            continue
        if reg_state == "part":
            if all(o == "xfail" for o in outcomes):
                errs.append(f"{hid} (part): all named tests xfail {specs}")
            continue
        if any("_differs_" in s for s in specs):
            if reg_state not in ("different", "not_evaded") or not all(o == "pass" for o in outcomes):
                errs.append(f"{hid} ({reg_state}): differs test {list(zip(specs, outcomes))}")
            continue
        if all(o == "pass" for o in outcomes):
            if reg_state not in ("filled", "escaped"):
                errs.append(f"{hid}: registry state={reg_state!r} vs test=pass {specs}")
        elif all(o == "xfail" for o in outcomes):
            if reg_state in ("filled", "escaped"):
                errs.append(f"{hid}: registry state={reg_state!r} vs test=xfail {specs}")
    return errs


def _chapter_for_est(d: dict[str, Any], specs: list[str], est_to_hl: dict[str, dict[str, Any]], rec_by_id: dict[str, dict[str, Any]], hl_by_key: dict[str, dict[str, Any]]) -> tuple[str, str, str]:
    eid = str(d["id"])
    if eid in est_to_hl:
        h = est_to_hl[eid]
        return str(h.get("group") or sw("st.no_section")), str(h["key"]), str(h.get("short") or h["key"])
    for rid in d.get("records") or []:
        sec = (rec_by_id.get(rid) or {}).get("section")
        if sec and sec in hl_by_key:
            h = hl_by_key[sec]
            return str(h.get("group") or sw("st.no_section")), str(h["key"]), str(h.get("short") or h["key"])
    mod = str(d.get("module") or "").removeprefix("physics.")
    for pref, hkey in _MOD_CHAPTER_FALLBACK.items():
        if mod == pref or mod.startswith(pref + "."):
            h = hl_by_key.get(hkey) or {}
            return str(h.get("group") or sw("st.no_section")), "", ""
    for s in specs:
        low = s.lower()
        for pref, hkey in _MOD_CHAPTER_FALLBACK.items():
            tok = pref.split(".")[-1]
            if tok in low:
                h = hl_by_key.get(hkey) or {}
                return str(h.get("group") or sw("st.no_section")), "", ""
    return sw("st.no_section"), "", ""


def build_laws_and_observations_data(root: str) -> dict[str, Any]:
    """Compute Laws (named records) and Observations (established results) from registry and tests."""
    crystal_path = os.path.join(root, "registry", "results", "crystal.jsonl")
    recs: list[dict[str, Any]] = []
    if os.path.isfile(crystal_path):
        for line in open(crystal_path, encoding="utf-8"):
            if line.strip():
                recs.append(json.loads(line))
    rec_by_id = {r["id"]: r for r in recs}

    headlines = json.load(open(os.path.join(root, "registry", "headlines.json"), encoding="utf-8"))
    hl_by_key = {h["key"]: h for h in headlines if h.get("key")}
    chapter_order = list(dict.fromkeys(str(h.get("group") or "") for h in headlines if h.get("group")))

    nam_to_hl: dict[str, dict[str, Any]] = {}
    est_to_hl: dict[str, dict[str, Any]] = {}
    for h in headlines:
        for nid in h.get("names") or []:
            nam_to_hl.setdefault(nid, h)
        for eid in h.get("established") or []:
            est_to_hl.setdefault(eid, h)

    bib = _bib_author_year(root)
    fn_map, by_hid, by_cid, by_file = _index_test_defs(root)

    def fmt_papers(cites: list[str] | None) -> str:
        return "; ".join(bib.get(k, k) for k in (cites or []))

    # --- Named laws ---
    parts_map: dict[str, list[dict[str, Any]]] = collections.defaultdict(list)
    for r in recs:
        if r.get("part_of"):
            parts_map[r["part_of"]].append(r)

    fill_labels = {
        3: sw("st.law_whole"),
        2: sw("st.law_part_proven"),
        1: sw("st.law_computed"),
        0: sw("st.law_open"),
    }
    law_entries: list[dict[str, Any]] = []
    law_counts = collections.Counter()
    for r in recs:
        if not (r.get("name") and not r.get("part_of")):
            continue
        rid = str(r["id"])
        pts = parts_map.get(rid, [])
        fl = _fill_level(r, pts)
        fl_key = fl if fl in (0, 1, 2, 3) else 0
        law_counts[fl_key] += 1

        sec = str(r.get("section") or "")
        h = hl_by_key.get(sec) or nam_to_hl.get(rid)
        if h:
            chapter = str(h.get("group") or sw("st.no_section"))
            sec_key = str(h["key"])
            sec_short = str(h.get("short") or sec_key)
        else:
            chapter = sw("st.no_section")
            sec_key = ""
            sec_short = ""

        lean_refs = list(r.get("lean") or [])
        lean_url = ""
        lean_label = ""
        if lean_refs:
            ref0 = lean_refs[0]
            mod_p, _, decl = ref0.partition(".")
            lean_url = f"{REPO_URL}/blob/main/src/lean/{mod_p}.lean"
            lean_label = decl or os.path.basename(mod_p)

        test_links = [
            {"spec": s, "label": fn_map[s]["name"], "url": fn_map[s]["url"]}
            for s in by_cid.get(rid, [])
            if s in fn_map
        ]

        fill_slug = {3: "whole", 2: "part-proven", 1: "computed", 0: "open"}[fl_key]
        law_entries.append({
            "id": rid,
            "name": _san_pub(str(r["name"])),
            "fill": fl_key,
            "fill_slug": fill_slug,
            "fill_label": fill_labels[fl_key],
            "status": str(r.get("status") or ""),
            "parts_count": len(pts),
            "parts_proven": sum(1 for q in pts if q.get("status") == "proven"),
            "chapter": _san_pub(chapter),
            "section": sec_key,
            "section_short": _san_pub(sec_short),
            "rung": _san_pub(str(r.get("rung") or "")),
            "lean_url": lean_url,
            "lean_label": lean_label,
            "tests": test_links,
            "papers": fmt_papers(r.get("cites")),
            "summary_text": _first_pub_sentence(str(r.get("title") or r.get("statement") or "")),
        })

    def group_by_chapter(entries: list[dict[str, Any]]) -> list[dict[str, Any]]:
        buckets: dict[str, list[dict[str, Any]]] = collections.defaultdict(list)
        for e in entries:
            buckets[e["chapter"]].append(e)
        ordered: list[dict[str, Any]] = []
        seen: set[str] = set()
        for ch in chapter_order + [sw("st.no_section")]:
            if ch in buckets and ch not in seen:
                ordered.append({"chapter": ch, "entries": buckets[ch]})
                seen.add(ch)
        for ch, items in buckets.items():
            if ch not in seen:
                ordered.append({"chapter": ch, "entries": items})
        return ordered

    law_chapters = group_by_chapter(law_entries)
    law_entries_ordered = [e for ch in law_chapters for e in ch["entries"]]
    laws_total = len(law_entries_ordered)
    laws_summary = {
        "whole": law_counts[3],
        "part_proven": law_counts[2],
        "computed": law_counts[1],
        "in_part": law_counts[2] + law_counts[1],
        "open": law_counts[0],
        "total": laws_total,
    }

    # --- Observations (established results) ---
    est_list = json.load(open(os.path.join(root, "registry", "established.json"), encoding="utf-8"))
    est_state_labels = {k: sw(f"st.obs_{k}") for k in _EST_STATE_ORDER}
    obs_entries: list[dict[str, Any]] = []
    obs_counts = collections.Counter()

    for d in est_list:
        eid = str(d["id"])
        specs, is_target = _resolve_diamond_specs(d, fn_map, by_hid, by_file)
        ast_outcomes = ["xfail" if fn_map[s]["xfail"] else "pass" for s in specs if s in fn_map]
        eff_state, test_derived = _derive_diamond_state(d, specs, is_target, ast_outcomes)
        obs_counts[eff_state] += 1
        chapter, sec_key, sec_short = _chapter_for_est(d, specs, est_to_hl, rec_by_id, hl_by_key)
        test_links = [
            {"spec": s, "label": fn_map[s]["name"], "url": fn_map[s]["url"]}
            for s in specs[:4]
            if s in fn_map
        ]
        obs_entries.append({
            "id": eid,
            "name": _san_pub(str(d["name"])),
            "state": eff_state,
            "state_slug": eff_state.replace("_", "-"),
            "registry_state": str(d.get("state") or "hollow"),
            "state_label": est_state_labels.get(eff_state, eff_state.replace("_", " ")),
            "test_derived": test_derived,
            "tier": d.get("tier"),
            "chapter": _san_pub(chapter),
            "section": sec_key,
            "section_short": _san_pub(sec_short),
            "records": list(d.get("records") or []),
            "tests": test_links,
            "papers": fmt_papers(d.get("cites")),
            "summary_text": _first_pub_sentence(str(d.get("note") or d.get("statement") or "")),
        })

    obs_chapters = group_by_chapter(obs_entries)
    obs_entries_ordered = [e for ch in obs_chapters for e in ch["entries"]]
    obs_total = len(obs_entries_ordered)
    obs_reached = obs_counts["filled"] + obs_counts["escaped"]
    obs_in_part = obs_counts["part"]
    obs_open = obs_total - obs_reached - obs_in_part
    obs_summary = {
        "reached": obs_reached,
        "in_part": obs_in_part,
        "open": obs_open,
        "total": obs_total,
        "by_state": {k: int(obs_counts[k]) for k in _EST_STATE_ORDER},
    }

    return {
        "laws": {"summary": laws_summary, "chapters": law_chapters, "entries": law_entries_ordered},
        "observations": {"summary": obs_summary, "chapters": obs_chapters, "entries": obs_entries_ordered},
    }


def _counts_html(ds: dict[str, Any], available: bool) -> str:
    s = ds["summary"]
    sp = ds.get("spread") or _empty_spread()
    if not available or s.get("total", 0) == 0:
        return f"<p class='sb-counts'>{sw_html('sb.awaiting')}</p>"
    sub_txt = sw(
        "sb.counts_sub",
        within=int(s.get("within error", 0)),
        input=int(s.get("input", 0)),
        not_yet=int(s.get("not yet", 0)),
    )
    parts = ds.get("nist_parts")
    if ds.get("key") == "nist" and parts:
        hp = parts["hydrogen"]
        hfp = parts["hf_ionization"]
        h_txt = sw("sb.nist_h_line", count=int(hp["count"]), med=_fmt_rel(hp["median"]), within=int(hp["within_error"]))
        hf_txt = sw("sb.nist_hf_line", count=int(hfp["count"]), med=_fmt_pct(hfp["median"]))
        return (
            "<p class='sb-counts'>"
            f"<span class='sb-counts-main'>{html.escape(h_txt)}</span>"
            f"<span class='sb-counts-main'>{html.escape(hf_txt)}</span>"
            f"<span class='sb-counts-sub'>{html.escape(sub_txt)}</span>"
            "</p>"
        )
    compared = int(sp.get("compared", 0))
    med = sp.get("median")
    if compared > 0 and med is not None:
        main_txt = sw(
            "sb.counts_main",
            compared=compared,
            med=_fmt_pct(med),
            w1=int(sp.get("within_1pct", 0)),
            p1="1%",
            w01=int(sp.get("within_01pct", 0)),
            p01="0.1%",
        )
    else:
        main_txt = sw("sb.counts_main_none", compared=compared)
    return (
        "<p class='sb-counts'>"
        f"<span class='sb-counts-main'>{html.escape(main_txt)}</span>"
        f"<span class='sb-counts-sub'>{html.escape(sub_txt)}</span>"
        "</p>"
    )


def _bar_html(summary: dict[str, int]) -> str:
    tot = summary.get("total", 0)
    if tot <= 0:
        return "<div class='sb-bar' aria-hidden='true'><span class='sb-bar-notyet' style='width:100%'></span></div>"
    within = summary.get("within error", 0)
    compared = within + summary.get("close", 0) + summary.get("missed", 0)
    inp = summary.get("input", 0)
    not_yet = summary.get("not yet", 0)
    segs = []
    for cls_name, cnt in (("compared", compared), ("input", inp), ("notyet", not_yet)):
        if cnt > 0:
            pct = (cnt / tot) * 100.0
            segs.append(f"<span class='sb-bar-{cls_name}' style='width:{pct:.3f}%'></span>")
    return f"<div class='sb-bar' aria-hidden='true'>{''.join(segs)}</div>"


def _diverging_legend_html(summary: dict[str, int] | None = None, spread: dict[str, Any] | None = None) -> str:
    if spread is not None:
        p95_s = _fmt_pct(spread.get("scale_max", 1.0))
        mid_s = _fmt_pct(spread.get("scale_mid", 0.23166))
        decades = (f"−{p95_s}", f"−{mid_s}", f"0 ({sw_html('sb.leg_zero')})", f"+{mid_s}", f"+{p95_s}")
        note_html = ""
    else:
        decades = ("−p95", "−mid", f"0 ({sw_html('sb.leg_zero')})", "+mid", "+p95")
        note_html = f'<span class="sb-leg-note">{sw_html("sb.leg_p95_note")}</span>'
    dec_spans = "".join(f"<span>{html.escape(d)}</span>" for d in decades)
    w_sfx = f" ({summary.get('within error', 0)})" if summary is not None else ""
    i_sfx = f" ({summary.get('input', 0)})" if summary is not None else ""
    n_sfx = f" ({summary.get('not yet', 0)})" if summary is not None else ""
    return (
        f'<div class="sb-legend" role="list" aria-label="{sw_html("sb.leg_aria")}">'
        f'<span class="sb-leg-row">'
        f'<span class="sb-ramp-wrap">'
        f'<span class="sb-ramp-top">'
        f'<span>{sw_html("sb.leg_neg")}</span>'
        f'<span class="sb-ramp" aria-hidden="true"></span>'
        f'<span>{sw_html("sb.leg_pos")}</span>'
        f'</span>'
        f'<span class="sb-decades">{dec_spans}</span>'
        f'</span>'
        f'<span class="sb-leg-item" role="listitem"><span class="sb-swatch sb-sw-ring" aria-hidden="true"></span><span>{sw_html("sb.leg_within")}{w_sfx}</span></span>'
        f'<span class="sb-leg-item" role="listitem"><span class="sb-swatch sb-sw-hatch" aria-hidden="true"></span><span>{sw_html("sb.leg_input")}{i_sfx}</span></span>'
        f'<span class="sb-leg-item" role="listitem"><span class="sb-swatch sb-sw-notyet" aria-hidden="true"></span><span>{sw_html("sb.leg_notyet")}{n_sfx}</span></span>'
        f'{note_html}'
        f'</span>'
        f'</div>'
    )


def _sb_words_dict() -> dict[str, str]:
    return {
        "waiting": sw("sb.waiting_canvas"),
        "compared": sw("sb.panel_compared"),
        "entry_lbl": sw("sb.panel_entry"),
        "formula": sw("sb.panel_formula"),
        "fn": sw("sb.panel_function"),
        "inpsrc": sw("sb.panel_input_src"),
        "test": sw("sb.panel_test"),
        "tm_module": sw("tm.module", mod="{mod}"),
        "tm_aria": sw("tm.aria", title="{title}"),
        "booksec": sw("sb.panel_book_sec"),
        "lbl_meas": sw("sb.lbl_meas"),
        "lbl_ours": sw("sb.lbl_ours"),
        "lbl_dev": sw("sb.lbl_dev"),
        "lbl_cls": sw("sb.lbl_class"),
        "pdg_sm": sw("sb.pdg_sm_title"),
        "pdg_m8": sw("sb.pdg_m8_title"),
        "pdg_b8": sw("sb.pdg_b8_title"),
        "pdg_charm": sw("sb.pdg_charm_title"),
        "pdg_bottom": sw("sb.pdg_bottom_title"),
        "pdg_other": sw("sb.pdg_other_title"),
        "pdg_hint": sw("sb.pdg_drawer_hint"),
        "pdg_close": sw("sb.pdg_drawer_close"),
        "nist_h_title": sw("sb.nist_h_title"),
        "nist_h_hint": sw("sb.nist_h_hint"),
        "nist_h_tip": sw("sb.nist_h_tip"),
        "nist_h_close": sw("sb.nist_h_close"),
        "pl_budget": sw("sb.planck_budget_title"),
        "pl_base": sw("sb.planck_base_title"),
        "pl_derived": sw("sb.planck_derived_title"),
        "pl_bar": sw("sb.planck_baryons"),
        "pl_dm": sw("sb.planck_dm"),
        "pl_de": sw("sb.planck_de"),
    }


_SHARED_CELL_JS = """\
  function hexRgb(h) {
    var s = String(h || "").trim().replace(/^#/, "");
    if (s.length === 3) s = s[0]+s[0]+s[1]+s[1]+s[2]+s[2];
    if (s.length !== 6) return [128, 128, 128];
    return [parseInt(s.slice(0,2), 16), parseInt(s.slice(2,4), 16), parseInt(s.slice(4,6), 16)];
  }
  function lerpRgb(a, b, f) {
    var t = Math.max(0, Math.min(1, f));
    return "rgb(" + Math.round(a[0] + (b[0] - a[0]) * t) + "," + Math.round(a[1] + (b[1] - a[1]) * t) + "," + Math.round(a[2] + (b[2] - a[2]) * t) + ")";
  }
  function palette() {
    var cs = getComputedStyle(document.documentElement);
    function v(name, fb) { var x = cs.getPropertyValue(name); return x ? x.trim() : fb; }
    return {
      negFull: hexRgb(v("--sb-neg-full", "#0a4b84")),
      negMid: hexRgb(v("--sb-neg-mid", "#4a90c2")),
      neutralRgb: hexRgb(v("--sb-neutral", "#ebe8df")),
      neutral: v("--sb-neutral", "#ebe8df"),
      posMid: hexRgb(v("--sb-pos-mid", "#dd772c")),
      posFull: hexRgb(v("--sb-pos-full", "#9c2f06")),
      ring: v("--sb-ring", "#18181b"),
      hatch: v("--sb-hatch", "#52525b"),
      notyet: v("--sb-notyet", "#fdfcfa"),
      stroke: v("--sb-notyet-stroke", "#a19e96"),
      line: v("--line", "#e4e2dc"),
      bg: v("--bg", "#fdfcfa"),
      fg: v("--fg", "#18181b"),
      muted: v("--muted", "#5c5e66"),
      acc: v("--acc", "#1e4b82")
    };
  }
  function divergingT(rel, scaleMax) {
    if (rel === null || rel === undefined || !isFinite(rel)) return null;
    if (rel === 0) return 0;
    var smax = Math.max(Number(scaleMax) || 1, 1e-6);
    var knee = smax / 10;
    var sgn = rel > 0 ? 1 : -1;
    var mag = Math.min(1, Math.log(1 + Math.abs(rel) / knee) / Math.log(11));
    return sgn * mag;
  }
  function divergingColor(t, pal) {
    if (t === null) return pal.neutral;
    if (t >= 0) return t <= 0.5 ? lerpRgb(pal.neutralRgb, pal.posMid, t * 2) : lerpRgb(pal.posMid, pal.posFull, (t - 0.5) * 2);
    var a = -t;
    return a <= 0.5 ? lerpRgb(pal.neutralRgb, pal.negMid, a * 2) : lerpRgb(pal.negMid, pal.negFull, (a - 0.5) * 2);
  }
  function drawCell(ctx, x, y, w, h, e, pal, scaleMax) {
    if (e.class === "not yet") {
      ctx.fillStyle = pal.notyet;
      ctx.fillRect(x, y, w, h);
      if (w >= 2.5 && h >= 2.5) {
        ctx.strokeStyle = pal.stroke;
        ctx.lineWidth = 0.85;
        ctx.strokeRect(x + 0.4, y + 0.4, w - 0.8, h - 0.8);
      }
      return;
    }
    if (e.class === "input") {
      ctx.fillStyle = pal.neutral;
      ctx.fillRect(x, y, w, h);
      ctx.save();
      ctx.beginPath(); ctx.rect(x, y, w, h); ctx.clip();
      ctx.strokeStyle = pal.hatch;
      ctx.lineWidth = Math.max(0.9, Math.min(1.8, w * 0.16));
      var step = Math.max(3, Math.min(6.5, w * 0.4));
      for (var d = -h; d < w + h; d += step) {
        ctx.beginPath(); ctx.moveTo(x + d, y + h); ctx.lineTo(x + d + h, y); ctx.stroke();
      }
      ctx.restore();
      return;
    }
    var cellT = (e.is_limit && e.class === "within error") ? 0 : divergingT(e.relative, scaleMax);
    ctx.fillStyle = divergingColor(cellT, pal);
    ctx.fillRect(x, y, w, h);
    if (e.class === "within error") {
      var lw = Math.max(1.2, Math.min(2.4, Math.min(w, h) * 0.24));
      if (w >= 6 && h >= 6) {
        ctx.strokeStyle = pal.bg;
        ctx.lineWidth = lw + 1.2;
        ctx.strokeRect(x + lw * 0.5, y + lw * 0.5, w - lw, h - lw);
      }
      ctx.strokeStyle = pal.ring;
      ctx.lineWidth = lw;
      ctx.strokeRect(x + lw * 0.5, y + lw * 0.5, Math.max(1, w - lw), Math.max(1, h - lw));
    }
  }"""


def _reg_bar_html(filled: int, in_part: int, open_cnt: int, total: int) -> str:
    if total <= 0:
        return "<div class='sb-bar sb-bar-reg' aria-hidden='true'><span class='sb-bar-open' style='width:100%'></span></div>"
    segs = []
    for cls_name, cnt in (("filled", filled), ("part", in_part), ("open", open_cnt)):
        if cnt > 0:
            pct = (cnt / total) * 100.0
            segs.append(f"<span class='sb-bar-{cls_name}' style='width:{pct:.3f}%'></span>")
    return f"<div class='sb-bar sb-bar-reg' aria-hidden='true'>{''.join(segs)}</div>"


def render_laws_observations_block(laws_obs: dict[str, Any] | None, href_prefix: str = "status/",
                                   extras: dict[str, str] | None = None) -> str:
    if not laws_obs:
        return ""
    laws = laws_obs["laws"]
    obs = laws_obs["observations"]
    ls = laws["summary"]
    os_ = obs["summary"]
    bst = os_["by_state"]
    laws_href = f"{html.escape(href_prefix)}laws.html"
    obs_href = f"{html.escape(href_prefix)}observations.html"

    def _clink(page_href: str, slug: str, cnt: int, label: str) -> str:
        return f'<a class="sb-count-link" href="{page_href}#state={html.escape(slug)}">{cnt} {html.escape(label)}</a>'

    laws_main_links = " · ".join([
        _clink(laws_href, "whole", ls["whole"], sw("st.law_whole")),
        _clink(laws_href, "in-part", ls["in_part"], sw("sb.reg_in_part")),
        _clink(laws_href, "open", ls["open"], sw("st.law_open")),
    ])
    laws_sub_links = " · ".join([
        _clink(laws_href, "part-proven", ls["part_proven"], sw("st.law_part_proven")),
        _clink(laws_href, "computed", ls["computed"], sw("st.law_computed")),
    ])
    laws_card = (
        f'<article class="sb-glance sb-glance-reg" data-sb-overview="laws">'
        f'<a class="sb-glance-link sb-glance-top" href="{laws_href}">'
        f"<div class='sb-glance-head'>"
        f"<span class='sb-glance-name'>{sw_html('sb.laws_label')}</span>"
        f"<span class='sb-glance-total'>{ls['total']}</span>"
        f"</div>"
        f"{_reg_bar_html(ls['whole'], ls['in_part'], ls['open'], ls['total'])}"
        f"</a>"
        f"<p class='sb-counts'>"
        f"<span class='sb-counts-main'>{laws_main_links}</span>"
        f"<span class='sb-counts-sub'>{laws_sub_links}</span>"
        f"</p>{_more_html((extras or {}).get('laws'))}</article>"
    )

    obs_main_links = " · ".join([
        _clink(obs_href, "reached", os_["reached"], sw("st.obs_filled")),
        _clink(obs_href, "part", os_["in_part"], sw("st.obs_part")),
        _clink(obs_href, "not-reached", os_["open"], sw("st.obs_hollow")),
    ])
    obs_sub_items = []
    for k in ("filled", "escaped", "part", "different", "not_evaded", "evaded", "broken", "undecided", "hollow"):
        cnt = int(bst.get(k, 0))
        if cnt > 0:
            obs_sub_items.append(_clink(obs_href, k.replace("_", "-"), cnt, sw(f"st.obs_{k}")))
    obs_card = (
        f'<article class="sb-glance sb-glance-reg" data-sb-overview="observations">'
        f'<a class="sb-glance-link sb-glance-top" href="{obs_href}">'
        f"<div class='sb-glance-head'>"
        f"<span class='sb-glance-name'>{sw_html('sb.obs_label')}</span>"
        f"<span class='sb-glance-total'>{os_['total']}</span>"
        f"</div>"
        f"{_reg_bar_html(os_['reached'], os_['in_part'], os_['open'], os_['total'])}"
        f"</a>"
        f"<p class='sb-counts'>"
        f"<span class='sb-counts-main'>{obs_main_links}</span>"
        f"<span class='sb-counts-sub'>{' · '.join(obs_sub_items)}</span>"
        f"</p>{_more_html((extras or {}).get('observations'))}</article>"
    )
    return (
        f'<div class="sb-reg-block" id="laws-and-observations">'
        f'<h3>{sw_html("sb.reg_title")}</h3>'
        f'<div class="sb-glances sb-glances-reg">{laws_card}{obs_card}</div>'
        f"</div>"
    )


def _more_html(more: str | None) -> str:
    """A tile's own line under its link (HTML, already escaped): what the status overview adds to a glance."""
    return f"<p class='sb-glance-more'>{more}</p>" if more else ""


def render_glances_section(sb_data: dict[str, Any], href_prefix: str = "status/",
                           extras: dict[str, str] | None = None, between: str = "") -> str:
    """Render 'Where it stands': five dataset glances in scale order, per-dataset diverging legend, and editions.
    extras: {tile key: HTML line} put inside that tile under its link (the status overview's data files and the facts
    only it shows; the owner, 18 Dec: each thing once). between: HTML put between the two boxes (laws, observations)
    and the data sets: the status page's bars by field (the owner, 20 Dec)."""
    avail = bool(sb_data.get("available"))
    cards = []
    for ds_key in DATASETS:
        ds = sb_data["datasets"][ds_key]
        s = ds["summary"]
        sp = ds.get("spread") or _empty_spread()
        total_lbl = f"{s['total']}" if avail else ""
        scale_line = (
            f"<div class='sb-glance-scale'>{sw_html('sb.glance_scale', p95=_fmt_pct(sp.get('scale_max')))}</div>"
            if avail
            else ""
        )
        cards.append(
            f'<article class="sb-glance">'
            f'<a class="sb-glance-link" href="{html.escape(href_prefix)}{ds_key}.html" data-sb-dataset="{ds_key}">'
            f"<div class='sb-glance-head'>"
            f"<span class='sb-glance-name'>{html.escape(ds['label'])}</span>"
            f"<span class='sb-glance-total'>{html.escape(total_lbl)}</span>"
            f"</div>"
            f"{scale_line}"
            f"<canvas class='sb-glance-cv' id='sb-cv-{ds_key}' width='320' height='160' "
            f"style='view-transition-name: sb-glance-{ds_key}' "
            f"aria-label='{html.escape(ds['title'])} glance'></canvas>"
            f"{_bar_html(s)}"
            f"{_counts_html(ds, avail)}"
            f"</a>{_more_html((extras or {}).get(ds_key))}</article>"
        )

    compact_fields = (
        "entry", "anchor", "class", "relative", "is_limit", "group", "scale_m",
        "Z", "N", "col", "row", "strip", "pdg_panel", "sm_col", "sm_row",
        "i3", "strangeness", "planck_role",
    )
    compact = {
        "available": avail,
        "datasets": {
            k: {
                "label": sb_data["datasets"][k]["label"],
                "layout": sb_data["datasets"][k]["layout"],
                "groups": sb_data["datasets"][k]["groups"],
                "spread": sb_data["datasets"][k].get("spread") or _empty_spread(),
                "budget": sb_data["datasets"][k].get("budget", {}),
                "entries": [
                    {k2: e[k2] for k2 in compact_fields if k2 in e}
                    for e in sb_data["datasets"][k]["entries"]
                ],
            }
            for k in DATASETS
        },
    }
    compact_json = json.dumps(compact, separators=(",", ":"))
    order_json = json.dumps(list(DATASETS), separators=(",", ":"))

    return f"""
<section id="where-it-stands" class="stands-section">
  <h2>{sw_html('sb.title')}</h2>
  {render_laws_observations_block(sb_data.get('laws_observations'), href_prefix=href_prefix, extras=extras)}
  {between}
  <div class="sb-ds-block" id="data-sets">
    <h3>{sw_html('sb.datasets_title')}</h3>
    {_diverging_legend_html()}
    <div class="sb-glances">{''.join(cards)}</div>
    <p class="sec-note sb-editions">{html.escape(sb_data['editions_sentence'])}</p>
  </div>
</section>
<script>
(function () {{
  var DATA = {compact_json};
  var ORDER = {order_json};
  var CLASS_ORDER = {{ "not yet": 0, "input": 1, "missed": 2, "close": 3, "within error": 4 }};
{_SHARED_CELL_JS}

  function drawAll() {{
    var pal = palette();
    ORDER.forEach(function (key) {{
      var cv = document.getElementById("sb-cv-" + key);
      if (!cv) return;
      var ctx = cv.getContext("2d");
      var w = cv.width, h = cv.height;
      ctx.clearRect(0, 0, w, h);
      ctx.fillStyle = pal.bg;
      ctx.fillRect(0, 0, w, h);
      var ds = DATA.datasets[key];
      var ents = (ds && ds.entries) || [];
      var scaleMax = (ds && ds.spread && ds.spread.scale_max) || 1.0;
      if (!DATA.available || ents.length === 0) return;
      if (key === "pdg") drawPdgGlance(ctx, w, h, ents, pal, scaleMax);
      else if (key === "iaea") drawIaeaGlance(ctx, w, h, ents, pal, scaleMax);
      else if (key === "nist") drawNistGlance(ctx, w, h, ents, pal, scaleMax);
      else if (key === "codata") drawCodataGlance(ctx, w, h, ds.groups, ents, pal, scaleMax);
      else drawPlanckGlance(ctx, w, h, ds.budget || {{}}, ents, pal, scaleMax);
    }});
  }}

  function drawPdgGlance(ctx, w, h, ents, pal, scaleMax) {{
    // SM miniature (left half) + Meson/Baryon multiplet hexagons (right half)
    var pad = 6;
    var smEnts = ents.filter(function (e) {{ return e.pdg_panel === "sm" && e.sm_col != null; }});
    var cw = 18, ch = 16, gap = 2;
    for (var c = 0; c < 5; c++) {{
      for (var r = 0; r < 4; r++) {{
        var sub = smEnts.filter(function (e) {{ return e.sm_col === c && e.sm_row === r; }});
        sub.sort(function (a, b) {{ return (CLASS_ORDER[b.class] || 0) - (CLASS_ORDER[a.class] || 0); }});
        if (sub.length) drawCell(ctx, pad + c * (cw + gap), pad + 4 + r * (ch + gap), cw, ch, sub[0], pal, scaleMax);
      }}
    }}
    var hadrons = ents.filter(function (e) {{ return e.pdg_panel !== "sm"; }});
    hadrons.sort(function (a, b) {{ return (CLASS_ORDER[b.class] || 0) - (CLASS_ORDER[a.class] || 0); }});
    var hx0 = w * 0.38, hw = w - hx0 - pad;
    var cols = 40, rw = Math.max(1.5, hw / cols);
    hadrons.forEach(function (e, i) {{
      var x = hx0 + (i % cols) * rw, y = pad + Math.floor(i / cols) * rw;
      if (y + rw > h - pad) return;
      drawCell(ctx, x, y, Math.max(1.5, rw - 0.5), Math.max(1.5, rw - 0.5), e, pal, scaleMax);
    }});
  }}

  function drawIaeaGlance(ctx, w, h, ents, pal, scaleMax) {{
    var pad = 8, pw = w - 2 * pad, ph = h - 2 * pad;
    var cw = Math.max(1.5, pw / 176), ch = Math.max(1.5, ph / 120);
    var sorted = ents.slice().sort(function (a, b) {{
      return (CLASS_ORDER[a.class] || 0) - (CLASS_ORDER[b.class] || 0);
    }});
    sorted.forEach(function (e) {{
      if (e.Z == null || e.N == null) return;
      drawCell(ctx, pad + (e.N / 176) * pw, h - pad - ((e.Z + 1) / 120) * ph, cw, ch, e, pal, scaleMax);
    }});
  }}

  function drawNistGlance(ctx, w, h, ents, pal, scaleMax) {{
    var pad = 8, stripW = 34;
    var gw = w - 2 * pad - stripW - 8, gh = h - 2 * pad;
    var cw = gw / 18, ch = gh / 9;
    var hStrip = [];
    ents.forEach(function (e) {{
      if (e.strip === "hydrogen") {{ hStrip.push(e); return; }}
      if (e.col == null || e.row == null) return;
      drawCell(ctx, pad + e.col * cw, pad + e.row * ch, Math.max(2, cw - 1.5), Math.max(2, ch - 1.5), e, pal, scaleMax);
    }});
    var nH = Math.max(1, hStrip.length), hCols = nH > 12 ? 4 : 1, hRows = Math.ceil(nH / hCols);
    var sw = stripW / hCols, sh = Math.min(18, gh / hRows);
    hStrip.sort(function (a, b) {{ return (CLASS_ORDER[b.class] || 0) - (CLASS_ORDER[a.class] || 0); }});
    hStrip.forEach(function (e, i) {{
      drawCell(ctx, w - pad - stripW + (i % hCols) * sw, pad + Math.floor(i / hCols) * sh, Math.max(2, sw - 1.5), Math.max(2, sh - 1.5), e, pal, scaleMax);
    }});
  }}

  function drawCodataGlance(ctx, w, h, groups, ents, pal, scaleMax) {{
    var gs = groups && groups.length ? groups : ["All"];
    var pad = 8, gap = 3;
    var rowH = (h - 2 * pad - (gs.length - 1) * gap) / gs.length;
    gs.forEach(function (g, gi) {{
      var sub = ents.filter(function (e) {{ return e.group === g || gs.length === 1; }});
      sub.sort(function (a, b) {{ return (CLASS_ORDER[b.class] || 0) - (CLASS_ORDER[a.class] || 0); }});
      var y0 = pad + gi * (rowH + gap);
      var cols = Math.max(sub.length <= 10 ? sub.length : 1, Math.ceil((w - 2 * pad) / Math.max(5, Math.sqrt(((w - 2 * pad) * rowH) / Math.max(1, sub.length)))));
      var rows = Math.max(1, Math.ceil(sub.length / cols));
      var cw = Math.max(2, (w - 2 * pad) / cols), ch = Math.max(2, rowH / rows);
      sub.forEach(function (e, idx) {{
        var x = pad + (idx % cols) * cw, y = y0 + Math.floor(idx / cols) * ch;
        if (y + ch > y0 + rowH + 1) return;
        drawCell(ctx, x, y, Math.max(2, cw - 1), Math.max(2, ch - 1), e, pal, scaleMax);
      }});
    }});
  }}

  function drawPlanckGlance(ctx, w, h, budget, ents, pal, scaleMax) {{
    var pad = 10, bw = w - 2 * pad;
    if (budget && budget.dark_energy) {{
      var bx = pad, by = 10, bh = 16;
      var wB = bw * budget.baryons, wDm = bw * budget.dark_matter, wDe = bw * budget.dark_energy;
      ctx.fillStyle = divergingColor(-0.4, pal); ctx.fillRect(bx, by, Math.max(3, wB), bh);
      ctx.fillStyle = divergingColor(0.35, pal); ctx.fillRect(bx + wB, by, Math.max(3, wDm), bh);
      ctx.fillStyle = pal.neutral; ctx.fillRect(bx + wB + wDm, by, Math.max(3, wDe), bh);
      ctx.strokeStyle = pal.stroke; ctx.strokeRect(bx, by, bw, bh);
    }}
    var y0 = 36, availH = h - y0 - 8;
    var n = Math.max(1, ents.length), cols = Math.min(n, 9), rows = Math.ceil(n / cols);
    var gap = 5, cw = (bw - (cols - 1) * gap) / cols, ch = Math.min(24, (availH - (rows - 1) * gap) / rows);
    ents.forEach(function (e, i) {{
      drawCell(ctx, pad + (i % cols) * (cw + gap), y0 + Math.floor(i / cols) * (ch + gap), Math.max(4, cw), Math.max(4, ch), e, pal, scaleMax);
    }});
  }}

  document.querySelectorAll(".sb-glance-link").forEach(function (a) {{
    a.addEventListener("click", function () {{
      try {{ sessionStorage.setItem("sb-expand-ds", a.dataset.sbDataset || ""); }} catch (e) {{}}
    }});
  }});
  drawAll();
  document.addEventListener("eu-theme", drawAll);
}})();
</script>
"""


def _fmt_opt(val: Any) -> str:
    if val is None or val == "":
        return "—"
    if isinstance(val, float):
        return "0" if val == 0 else f"{val:.6g}"
    return str(val)


def _is_derived_cmp(e: dict[str, Any]) -> bool:
    if e.get("ours") is None or e.get("compared") is None:
        return False
    ou = e.get("ours_unit", e.get("unit", ""))
    if ou != e.get("unit", ""):
        return True
    meas = e.get("measured")
    if isinstance(meas, (int, float)) and math.isfinite(float(meas)):
        return abs(float(e["compared"]) - float(meas)) > 1e-9 * max(1.0, abs(float(meas)))
    return False


def render_dataset_scoreboard_panel(sb_data: dict[str, Any], ds_key: str, section_num: str = "1") -> str:
    """Render the interactive full-page scoreboard visual, drawers, group filters, and table."""
    ds = sb_data["datasets"][ds_key]
    avail = bool(sb_data.get("available"))
    s = ds["summary"]
    groups = ds["groups"]
    entries = ds["entries"]

    active_cnt = sum(1 for e in entries if e["class"] != "not yet")
    group_btns = [f"<button type='button' class='sb-group-btn' data-group='__all__' aria-pressed='true'>{sw_html('sb.btn_all')}</button>"]
    if active_cnt > 0 and active_cnt < len(entries):
        group_btns.append(
            f"<button type='button' class='sb-group-btn' data-group='__active__' aria-pressed='false'>{sw_html('sb.btn_active', count=active_cnt)}</button>"
        )
    for g in groups[:24]:
        group_btns.append(
            f"<button type='button' class='sb-group-btn' data-group='{html.escape(g)}' aria-pressed='false'>{html.escape(g)}</button>"
        )

    extra_controls = ""
    extra_drawers = ""
    if ds_key == "pdg":
        extra_drawers = (
            f"<div class='sb-drawer' id='sb-pdg-drawer'>"
            f"<div class='sb-drawer-head'>"
            f"<h3 id='sb-pdg-drawer-title'>{sw_html('sb.pdg_drawer_hint')}</h3>"
            f"<button type='button' class='sb-group-btn' id='sb-pdg-drawer-clear' hidden>{sw_html('sb.pdg_drawer_close')}</button>"
            f"</div>"
            f"<div class='sb-drawer-list' id='sb-pdg-drawer-list'></div>"
            f"</div>"
        )
    elif ds_key == "nist":
        h_cnt = sum(1 for e in entries if e.get("strip") == "hydrogen")
        extra_controls = (
            f"<div class='sb-nist-h-actions'>"
            f"<button type='button' class='sb-group-btn' id='sb-nist-h-btn' aria-expanded='false'>{sw_html('sb.nist_h_btn', count=h_cnt)}</button>"
            f"<span class='meta-line'>{sw_html('sb.nist_h_hint')}</span>"
            f"</div>"
        )
        extra_drawers = (
            f"<div class='sb-drawer' id='sb-nist-h-drawer' hidden>"
            f"<div class='sb-drawer-head'>"
            f"<h3>{sw_html('sb.nist_h_title')}</h3>"
            f"<button type='button' class='sb-group-btn' id='sb-nist-h-close'>{sw_html('sb.nist_h_close')}</button>"
            f"</div>"
            f"<canvas class='sb-nist-h-cv' id='sb-nist-h-cv' width='920' height='320' aria-label='{sw_html('sb.nist_h_title')}'></canvas>"
            f"<div class='sb-tip' id='sb-nist-h-tip'>{sw_html('sb.nist_h_tip')}</div>"
            f"</div>"
        )

    table_rows = []
    for e in entries:
        unit = f" {e['unit']}" if e.get("unit") else ""
        ours_u = f" {e['ours_unit']}" if e.get("ours_unit") else ""
        if e.get("measured") is not None:
            lim_prefix = "> " if e.get("is_limit") else ""
            meas_entry_s = lim_prefix + _fmt_opt(e.get("measured")) + (f" ± {_fmt_opt(e.get('uncertainty'))}" if e.get("uncertainty") is not None else "") + unit
        elif e.get("text"):
            meas_entry_s = str(e["text"])
        else:
            meas_entry_s = "—"
        if _is_derived_cmp(e):
            meas_s = _fmt_opt(e.get("compared")) + ours_u + (f" ({meas_entry_s})" if meas_entry_s != "—" else "")
        else:
            meas_s = meas_entry_s
        ours_s = (_fmt_opt(e.get("ours")) + ours_u) if e.get("ours") is not None else "—"
        sig_s = f"{e['sigma']:.2f}σ" if isinstance(e.get("sigma"), (int, float)) else "—"
        rel_s = f"{e['relative'] * 100:.3g}%" if isinstance(e.get("relative"), (int, float)) else "—"
        test_html = (   # a [T] mark, the test's name in words on hover (18 Dec)
            site_common.mark_tests([{"url": e["test_url"], "title": site_common.cite_test(e["test"])["title"]}])
            if e.get("test") and e.get("test_url")
            else "—"
        )
        sec_html = (
            f"<a href='{html.escape(book_href(e['section'], '../'))}'>{html.escape(e['section'])}</a>"
            if e.get("section")
            else "—"
        )
        table_rows.append(
            f'<tr id="{html.escape(e["anchor"])}" data-entry="{html.escape(e["entry"])}">'
            f'<td><a href="#{html.escape(e["anchor"])}">{html.escape(e["entry"])}</a></td>'
            f"<td>{html.escape(e['group'])}</td>"
            f"<td>{html.escape(e['class'])}</td>"
            f"<td class='num'>{html.escape(meas_s)}</td>"
            f"<td class='num'>{html.escape(ours_s)}</td>"
            f"<td class='num'>{html.escape(sig_s)}</td>"
            f"<td class='num'>{html.escape(rel_s)}</td>"
            f"<td>{test_html}</td>"
            f"<td>{sec_html}</td>"
            f"</tr>"
        )

    sr_table = (
        f"<details class='sb-table-wrap'>"
        f"<summary>{sw_html('sb.table_summary', count=len(entries))}</summary>"
        f"<div class='table-scroll'><table class='data sb-sr-table'>"
        f"<thead><tr><th>{sw_html('sb.th_entry')}</th><th>{sw_html('sb.th_group')}</th><th>{sw_html('sb.th_class')}</th><th class='num'>{sw_html('sb.th_meas')}</th>"
        f"<th class='num'>{sw_html('sb.th_ours')}</th><th class='num'>{sw_html('sb.th_sigma')}</th><th class='num'>{sw_html('sb.th_rel')}</th>"
        f"<th>{sw_html('sb.th_test')}</th><th>{sw_html('sb.th_section')}</th></tr></thead>"
        f"<tbody>{''.join(table_rows)}</tbody></table></div></details>"
    )

    payload_json = json.dumps({"available": avail, "dataset": ds}, separators=(",", ":"))
    sb_words_json = json.dumps(_sb_words_dict(), separators=(",", ":"))
    status_note = "" if avail else f"<p class='sec-note'>{sw_html('sb.populate_note')}</p>"
    num_span = f"<span class='num'>{html.escape(section_num)}</span> " if section_num else ""
    cv_h = 480 if ds_key in ("pdg", "nist", "planck") else 420

    return f"""
<section class="sb-dataset-panel" id="scoreboard" data-sb-dataset="{ds_key}">
  <div class="sb-panel-head">
    <h2>{num_span}{html.escape(ds['subtitle'])}</h2>
    <span class="meta-line">{sw_html('sb.panel_meta', edition=ds['edition'], total=s['total'])}</span>
  </div>
  {_diverging_legend_html(s, spread=ds.get("spread"))}
  {_bar_html(s)}
  {_counts_html(ds, avail)}
  {status_note}
  <div class="sb-groups" id="sb-groups-{ds_key}">{''.join(group_btns)}</div>
  {extra_controls}
  <div class="sb-stage" style="view-transition-name: sb-glance-{ds_key}">
    <canvas class="sb-full-cv" id="sb-full-{ds_key}" width="920" height="{cv_h}" aria-label="{html.escape(ds['title'])} scoreboard"></canvas>
    <div class="sb-tip" id="sb-tip-{ds_key}">{sw_html('sb.tip_default')}</div>
  </div>
  {extra_drawers}
  <div class="sb-entry-panel" id="sb-panel-{ds_key}" hidden></div>
  {sr_table}
</section>
<script>
(function () {{
  var PAYLOAD = {payload_json};
  var SBW = {sb_words_json};
  var dsKey = PAYLOAD.dataset.key;
  var scaleMax = (PAYLOAD.dataset.spread && PAYLOAD.dataset.spread.scale_max) || 1.0;
  var cv = document.getElementById("sb-full-" + dsKey);
  var tip = document.getElementById("sb-tip-" + dsKey);
  var panel = document.getElementById("sb-panel-" + dsKey);
  var groupsEl = document.getElementById("sb-groups-" + dsKey);
  var activeGroup = "__all__";
  var hitBoxes = [];
  var hHitBoxes = [];
  var CLASS_ORDER = {{ "not yet": 0, "input": 1, "missed": 2, "close": 3, "within error": 4 }};

  try {{
    if (sessionStorage.getItem("sb-expand-ds") === dsKey) {{
      sessionStorage.removeItem("sb-expand-ds");
      cv.classList.add("sb-grow-enter");
    }}
  }} catch (e) {{}}

{_SHARED_CELL_JS}

  function fmt(v) {{
    if (v === null || v === undefined || v === "") return "—";
    if (typeof v === "number") return v === 0 ? "0" : Number(v.toPrecision(6)).toString();
    return String(v);
  }}

  function esc(s) {{
    return String(s).replace(/&/g, "&amp;").replace(/</g, "&lt;").replace(/>/g, "&gt;").replace(/"/g, "&quot;");
  }}

  // a test as a [T] mark (site_common.mark_tests): the link on the T, its name in readable words on hover
  function testMark(spec, url) {{
    var parts = String(spec).split("::");
    var fn = parts.length > 1 ? parts[parts.length - 1] : "";
    var mod = parts[0].replace(/^physics\\.tests\\./, "").replace(/\\.py$/, "").replace(/\\./g, "/");
    var t = fn ? (fn.replace(/^test_/, "").replace(/_/g, " ") + " (" + mod + ")") : SBW.tm_module.replace("{{mod}}", mod);
    return "<span class=\\"wbmk wbmk-T\\">[<a href=\\"" + esc(url) + "\\" title=\\"" + esc(t) + "\\" aria-label=\\"" + esc(SBW.tm_aria.replace("{{title}}", t)) + "\\">T</a>]</span>";
  }}

  function fmtMeas(ent) {{
    var unit = ent.unit ? (" " + ent.unit) : "";
    if (ent.measured != null) {{
      var p = ent.is_limit ? "> " : "";
      return p + fmt(ent.measured) + (ent.uncertainty != null ? (" ± " + fmt(ent.uncertainty)) : "") + unit;
    }}
    return ent.text ? String(ent.text) : "—";
  }}

  function isDerivedCmp(ent) {{
    if (ent.ours == null || ent.compared == null) return false;
    var ou = ent.ours_unit !== undefined ? ent.ours_unit : (ent.unit || "");
    if (ou !== (ent.unit || "")) return true;
    if (typeof ent.measured === "number") {{
      return Math.abs(ent.compared - ent.measured) > 1e-9 * Math.max(1, Math.abs(ent.measured));
    }}
    return false;
  }}

  function fmtOurs(ent) {{
    if (ent.ours == null) return "—";
    var ou = ent.ours_unit !== undefined ? ent.ours_unit : (ent.unit || "");
    return fmt(ent.ours) + (ou ? (" " + ou) : "");
  }}

  function fmtComparedMeas(ent) {{
    if (!isDerivedCmp(ent)) return fmtMeas(ent);
    var ou = ent.ours_unit !== undefined ? ent.ours_unit : (ent.unit || "");
    return fmt(ent.compared) + (ou ? (" " + ou) : "");
  }}

  function selectEntry(ent, updateHash) {{
    if (!ent) return;
    panel.hidden = false;
    var derived = isDerivedCmp(ent);
    var meas = fmtComparedMeas(ent);
    var ours = fmtOurs(ent);
    var sig = typeof ent.sigma === "number" ? (ent.sigma.toFixed(2) + "σ") : "—";
    var rel = typeof ent.relative === "number" ? ((ent.relative * 100).toPrecision(4) + "%") : "—";
    var cmpExtra = derived
      ? (" · " + esc(SBW.entry_lbl) + " " + esc(fmtMeas(ent)))
      : (ent.compared != null ? (" (" + esc(SBW.lbl_meas.toLowerCase()) + " " + esc(fmt(ent.compared)) + ")") : "");
    var cmpHtml = ent.quantity ? ("<p class='meta-line'>" + esc(SBW.compared) + " <code>" + esc(ent.quantity) + "</code>" + cmpExtra + "</p>") : "";
    var formulaHtml = ent.formula ? ("<p class='meta-line'>" + esc(SBW.formula) + " <code>" + esc(ent.formula) + "</code></p>") : "";
    var fnHtml = ent.function ? (" · " + esc(SBW.fn) + " <code>" + esc(ent.function) + "</code>") : "";
    var whereHtml = ent.where ? ("<p class='meta-line'>" + esc(SBW.inpsrc) + " <code>" + esc(ent.where) + "</code></p>") : "";
    var whyHtml = ent.why ? ("<p class='meta-line'>" + esc(ent.why) + "</p>") : "";
    var testHtml = ent.test && ent.test_url ? testMark(ent.test, ent.test_url) : "—";
    var secHtml = ent.section ? (" · " + esc(SBW.booksec) + " <a href='" + esc(ent.section_href || ('../book.html#' + ent.section)) + "'>" + esc(ent.section) + "</a>") : "";
    panel.innerHTML =
      "<h3>" + esc(ent.entry) + " <span class='meta-line'>(" + esc(ent.group) + " · " + esc(ent.class) + ")</span></h3>" +
      "<div class='sb-entry-meta'>" +
      "<div><span class='lbl'>" + esc(SBW.lbl_meas) + "</span>" + esc(meas) + "</div>" +
      "<div><span class='lbl'>" + esc(SBW.lbl_ours) + "</span>" + esc(ours) + "</div>" +
      "<div><span class='lbl'>" + esc(SBW.lbl_dev) + "</span>" + esc(sig) + " · " + esc(rel) + "</div>" +
      "<div><span class='lbl'>" + esc(SBW.lbl_cls) + "</span>" + esc(ent.class) + "</div>" +
      "</div>" +
      cmpHtml +
      formulaHtml +
      whereHtml +
      whyHtml +
      "<p class='meta-line'>" + esc(SBW.test) + " " + testHtml + fnHtml + secHtml + "</p>";
    if (updateHash) {{
      try {{ history.replaceState(null, "", "#" + ent.anchor); }} catch (e) {{}}
    }}
  }}

  function openPdgParticleDrawer(pname) {{
    var titleEl = document.getElementById("sb-pdg-drawer-title");
    var listEl = document.getElementById("sb-pdg-drawer-list");
    var clrBtn = document.getElementById("sb-pdg-drawer-clear");
    if (!titleEl || !listEl) return;
    if (!pname) {{
      titleEl.textContent = SBW.pdg_hint;
      listEl.innerHTML = "";
      if (clrBtn) clrBtn.hidden = true;
      return;
    }}
    var rows = (PAYLOAD.dataset.entries || []).filter(function (e) {{ return e.pdg_particle === pname; }});
    rows.sort(function (a, b) {{ return (CLASS_ORDER[b.class] || 0) - (CLASS_ORDER[a.class] || 0); }});
    titleEl.textContent = pname + " (" + rows.length + ")";
    if (clrBtn) clrBtn.hidden = false;
    listEl.innerHTML = "";
    rows.forEach(function (r) {{
      var b = document.createElement("button");
      b.type = "button";
      b.className = "sb-drawer-btn";
      b.innerHTML = "<span>" + esc(r.entry) + "</span><span class='meta-line'>" + esc(r.class) + "</span>";
      b.addEventListener("click", function () {{ selectEntry(r, true); }});
      listEl.appendChild(b);
    }});
  }}

  function drawHydrogenDrawer(highlightEnt) {{
    var cvH = document.getElementById("sb-nist-h-cv");
    if (!cvH) return;
    var pal = palette();
    var ctx = cvH.getContext("2d");
    var w = cvH.width, h = cvH.height;
    ctx.clearRect(0, 0, w, h);
    ctx.fillStyle = pal.bg;
    ctx.fillRect(0, 0, w, h);
    hHitBoxes = [];

    var hEnts = (PAYLOAD.dataset.entries || []).filter(function (e) {{ return e.strip === "hydrogen"; }});
    var padL = 56, padR = 20, padT = 28, padB = 30;
    var pw = w - padL - padR, ph = h - padT - padB;
    var colLabels = ["s", "p", "d", "f", "g+", "n / Limit"];
    var colW = pw / colLabels.length;

    ctx.font = "600 12px sans-serif";
    ctx.fillStyle = pal.fg;
    colLabels.forEach(function (lbl, ci) {{
      ctx.fillText(lbl, padL + ci * colW + colW * 0.4, 18);
      if (ci > 0) {{
        ctx.strokeStyle = pal.line;
        ctx.beginPath(); ctx.moveTo(padL + ci * colW, padT); ctx.lineTo(padL + ci * colW, h - padB); ctx.stroke();
      }}
    }});

    var maxE = 110000;
    hEnts.forEach(function (e) {{
      if (typeof e.measured === "number" && e.measured > maxE) maxE = e.measured;
    }});
    var lastLblY = 9999;
    [1, 2, 3, 4, 10, 40].forEach(function (nRef) {{
      var yRef = h - padB - (1 - 1 / (nRef * nRef)) * (ph - 12) - 4;
      if (Math.abs(lastLblY - yRef) < 14) return;
      lastLblY = yRef;
      ctx.fillStyle = pal.muted;
      ctx.font = "10.5px sans-serif";
      ctx.fillText("n=" + nRef, 8, yRef + 3);
    }});

    hEnts.forEach(function (e) {{
      var ci = typeof e.h_l === "number" ? Math.min(4, e.h_l) : 5;
      var nVal = e.h_n === "Limit" ? 50 : Math.max(1, Number(e.h_n || 1));
      var frac = e.h_n === "Limit" ? 1.0 : (typeof e.measured === "number" && maxE > 0 ? Math.min(1.0, e.measured / maxE) : (1 - 1 / (nVal * nVal)));
      var x = padL + ci * colW + 10;
      var bw = Math.max(20, colW - 20);
      var y = h - padB - frac * (ph - 14) - 6;
      var bh = e.h_j && e.h_j.indexOf("/") > -1 ? 4 : 5;
      drawCell(ctx, x, y - bh * 0.5, bw, bh, e, pal, scaleMax);
      if (highlightEnt && highlightEnt.anchor === e.anchor) {{
        ctx.strokeStyle = pal.acc;
        ctx.lineWidth = 2;
        ctx.strokeRect(x - 2, y - bh * 0.5 - 2, bw + 4, bh + 4);
      }}
      hHitBoxes.push({{ x: x, y: y - bh * 0.5 - 2, w: bw, h: bh + 4, entry: e }});
    }});
  }}

  function setHydrogenDrawerOpen(open, highlightEnt) {{
    var dr = document.getElementById("sb-nist-h-drawer");
    var btn = document.getElementById("sb-nist-h-btn");
    if (!dr) return;
    dr.hidden = !open;
    if (btn) btn.setAttribute("aria-expanded", open ? "true" : "false");
    if (open) drawHydrogenDrawer(highlightEnt);
  }}

  function draw() {{
    var pal = palette();
    var ctx = cv.getContext("2d");
    var w = cv.width, h = cv.height;
    ctx.clearRect(0, 0, w, h);
    ctx.fillStyle = pal.bg;
    ctx.fillRect(0, 0, w, h);
    hitBoxes = [];

    var allEnts = PAYLOAD.dataset.entries || [];
    var ents = activeGroup === "__all__" ? allEnts : (
      activeGroup === "__active__"
        ? allEnts.filter(function (e) {{ return e.class !== "not yet"; }})
        : allEnts.filter(function (e) {{ return e.group === activeGroup; }})
    );
    if (!PAYLOAD.available || allEnts.length === 0) {{
      ctx.fillStyle = pal.muted;
      ctx.font = "14px sans-serif";
      ctx.fillText(PAYLOAD.dataset.title + " " + SBW.waiting, 24, h / 2);
      return;
    }}

    if (dsKey === "pdg") {{
      var pad = 12;
      // Top-left: Standard Model table; Top-right: Meson & Baryon (I3, S); Bottom: Charm, Bottom, Other
      var smW = 360, topH = 228;
      ctx.strokeStyle = pal.line;
      ctx.strokeRect(pad, pad, smW, topH);
      ctx.fillStyle = pal.fg; ctx.font = "600 12px sans-serif";
      ctx.fillText(SBW.pdg_sm, pad + 8, pad + 18);

      var smMap = {{}};
      ents.filter(function (e) {{ return e.pdg_panel === "sm" && e.sm_col != null; }}).forEach(function (e) {{
        var key = e.sm_col + "," + e.sm_row;
        if (!smMap[key]) smMap[key] = {{ particle: e.pdg_particle, rows: [] }};
        smMap[key].rows.push(e);
      }});
      var cellW = (smW - 24) / 5, cellH = (topH - 36) / 4;
      Object.keys(smMap).forEach(function (k) {{
        var parts = k.split(",").map(Number);
        var info = smMap[k];
        var best = info.rows.slice().sort(function (a, b) {{ return (CLASS_ORDER[b.class] || 0) - (CLASS_ORDER[a.class] || 0); }})[0];
        var x = pad + 12 + parts[0] * cellW, y = pad + 26 + parts[1] * cellH;
        drawCell(ctx, x, y, cellW - 5, cellH - 5, best, pal, scaleMax);
        ctx.fillStyle = (best.class === "within error" || best.class === "not yet") ? pal.fg : pal.bg;
        ctx.font = "600 11px sans-serif";
        ctx.fillText(info.particle.slice(0, 6), x + 5, y + cellH * 0.55);
        hitBoxes.push({{ x: x, y: y, w: cellW - 5, h: cellH - 5, entry: best, pdgParticle: info.particle }});
      }});

      // Meson & Baryon eightfold-way panels on top-right
      var rX = pad + smW + 12, rW = (w - rX - pad - 10) * 0.5;
      [["mesons-8", SBW.pdg_m8, rX], ["baryons-8", SBW.pdg_b8, rX + rW + 10]].forEach(function (cfg) {{
        var pName = cfg[0], title = cfg[1], px = cfg[2];
        ctx.strokeStyle = pal.line; ctx.strokeRect(px, pad, rW, topH);
        ctx.fillStyle = pal.fg; ctx.font = "600 11.5px sans-serif";
        ctx.fillText(title, px + 8, pad + 18);
        var sub = ents.filter(function (e) {{ return e.pdg_panel === pName; }});
        var bySite = {{}};
        sub.forEach(function (e) {{
          var key = (e.i3 != null ? e.i3 : 0) + "," + (e.strangeness != null ? e.strangeness : 0);
          if (!bySite[key]) bySite[key] = [];
          bySite[key].push(e);
        }});
        var plotX = px + 24, plotY = pad + 32, plotW2 = rW - 34, plotH2 = topH - 46;
        Object.keys(bySite).forEach(function (sk) {{
          var sp = sk.split(",").map(Number);
          var list = bySite[sk];
          var cols = Math.min(8, Math.max(1, Math.ceil(Math.sqrt(list.length))));
          var sx = plotX + ((sp[0] + 1.5) / 3.0) * (plotW2 - 36);
          var sy = plotY + ((-sp[1]) / 3.0) * (plotH2 - 32);
          list.sort(function (a, b) {{ return (CLASS_ORDER[b.class] || 0) - (CLASS_ORDER[a.class] || 0); }});
          list.forEach(function (e, idx) {{
            var bx = sx + (idx % cols) * 4.5, by = sy + Math.floor(idx / cols) * 4.5;
            if (by > pad + topH - 6 || bx > px + rW - 6) return;
            drawCell(ctx, bx, by, 3.8, 3.8, e, pal, scaleMax);
            hitBoxes.push({{ x: bx, y: by, w: 4.5, h: 4.5, entry: e, pdgParticle: e.pdg_particle }});
          }});
        }});
      }});

      // Bottom three bands: charm, bottom, other
      var bY = pad + topH + 12, bH = h - bY - pad;
      var bandW = (w - 2 * pad - 20) / 3;
      [["charm", SBW.pdg_charm], ["bottom", SBW.pdg_bottom], ["other", SBW.pdg_other]].forEach(function (cfg, bi) {{
        var pName = cfg[0], title = cfg[1], bx = pad + bi * (bandW + 10);
        ctx.strokeStyle = pal.line; ctx.strokeRect(bx, bY, bandW, bH);
        var sub = ents.filter(function (e) {{ return e.pdg_panel === pName; }});
        ctx.fillStyle = pal.fg; ctx.font = "600 11.5px sans-serif";
        ctx.fillText(title + " (" + sub.length + ")", bx + 8, bY + 18);
        sub.sort(function (a, b) {{ return (CLASS_ORDER[b.class] || 0) - (CLASS_ORDER[a.class] || 0); }});
        var inW = bandW - 16, inH = bH - 28;
        var cols = Math.max(1, Math.ceil(Math.sqrt(Math.max(1, sub.length) * (inW / Math.max(1, inH)))));
        var cw = Math.max(2.5, Math.min(20, inW / cols)), ch = Math.max(2.5, Math.min(14, inH / Math.max(1, Math.ceil(sub.length / cols))));
        sub.forEach(function (e, idx) {{
          var x = bx + 8 + (idx % cols) * cw, y = bY + 24 + Math.floor(idx / cols) * ch;
          if (y + ch > bY + bH - 4) return;
          drawCell(ctx, x, y, Math.max(2, cw - 1), Math.max(2, ch - 1), e, pal, scaleMax);
          hitBoxes.push({{ x: x, y: y, w: cw, h: ch, entry: e, pdgParticle: e.pdg_particle }});
        }});
      }});
    }} else if (dsKey === "iaea") {{
      var padL = 42, padB = 28, padT = 16, padR = 16;
      var pw = w - padL - padR, ph = h - padT - padB;
      var cw = pw / 176, ch = ph / 120;
      ctx.strokeStyle = pal.line;
      ctx.strokeRect(padL, padT, pw, ph);
      [2, 8, 20, 28, 50, 82, 126].forEach(function (m) {{
        ctx.save(); ctx.strokeStyle = pal.line; ctx.setLineDash([2, 3]);
        ctx.beginPath(); ctx.moveTo(padL + m * cw, padT); ctx.lineTo(padL + m * cw, h - padB); ctx.stroke();
        if (m <= 118) {{ ctx.beginPath(); ctx.moveTo(padL, h - padB - m * ch); ctx.lineTo(padL + pw, h - padB - m * ch); ctx.stroke(); }}
        ctx.restore();
      }});
      var sortedIaea = ents.slice().sort(function (a, b) {{
        return (CLASS_ORDER[a.class] || 0) - (CLASS_ORDER[b.class] || 0);
      }});
      sortedIaea.forEach(function (e) {{
        if (e.Z == null || e.N == null) return;
        var x = padL + e.N * cw, y = h - padB - (e.Z + 1) * ch;
        var bw = Math.max(3, cw), bh = Math.max(3, ch);
        drawCell(ctx, x, y, bw, bh, e, pal, scaleMax);
        hitBoxes.push({{ x: x, y: y, w: bw, h: bh, entry: e }});
      }});
      ctx.fillStyle = pal.muted; ctx.font = "11px sans-serif";
      [0, 50, 100, 150].forEach(function (n) {{ ctx.fillText("N=" + n, padL + n * cw, h - 8); }});
      [20, 50, 82].forEach(function (z) {{ ctx.fillText("Z=" + z, 6, h - padB - z * ch); }});
    }} else if (dsKey === "nist") {{
      var pad = 18, stripW = 200;
      var gw = w - 2 * pad - stripW - 18, gh = h - 2 * pad;
      var cw = gw / 18, ch = gh / 9;
      var hStrip = [];
      ents.forEach(function (e) {{
        if (e.strip === "hydrogen") {{ hStrip.push(e); return; }}
        if (e.col == null || e.row == null) return;
        var x = pad + e.col * cw, y = pad + e.row * ch;
        drawCell(ctx, x, y, cw - 3, ch - 3, e, pal, scaleMax);
        hitBoxes.push({{ x: x, y: y, w: cw - 3, h: ch - 3, entry: e }});
      }});
      var sx = w - pad - stripW;
      ctx.fillStyle = pal.muted; ctx.font = "11px sans-serif";
      ctx.fillText(SBW.nist_h_title + " (" + hStrip.length + ")", sx, pad + 10);
      var hCols = hStrip.length > 24 ? 4 : 1, hRows = Math.max(1, Math.ceil(hStrip.length / hCols));
      var sw = stripW / hCols, sh = Math.min(26, (gh - 20) / hRows);
      hStrip.sort(function (a, b) {{ return (CLASS_ORDER[b.class] || 0) - (CLASS_ORDER[a.class] || 0); }});
      hStrip.forEach(function (e, i) {{
        var x = sx + (i % hCols) * sw, y = pad + 18 + Math.floor(i / hCols) * sh;
        var rw = Math.max(4, sw - 3), rh = Math.max(4, sh - 2);
        drawCell(ctx, x, y, rw, rh, e, pal, scaleMax);
        hitBoxes.push({{ x: x, y: y, w: rw, h: rh, entry: e }});
      }});
    }} else if (dsKey === "codata") {{
      var gs = (activeGroup === "__all__" || activeGroup === "__active__") ? (PAYLOAD.dataset.groups || ["All"]) : [activeGroup];
      gs = gs.filter(function (g) {{ return activeGroup !== "__active__" || ents.some(function (e) {{ return e.group === g; }}); }});
      if (!gs.length) gs = ["All"];
      var pad = 16, gap = 8;
      var bandH = (h - 2 * pad - (gs.length - 1) * gap) / gs.length;
      gs.forEach(function (g, gi) {{
        var gy = pad + gi * (bandH + gap);
        var sub = ents.filter(function (e) {{ return e.group === g || gs.length === 1; }});
        sub.sort(function (a, b) {{ return (CLASS_ORDER[b.class] || 0) - (CLASS_ORDER[a.class] || 0); }});
        ctx.strokeStyle = pal.line; ctx.strokeRect(pad, gy, w - 2 * pad, bandH);
        ctx.fillStyle = pal.fg; ctx.font = "600 11.5px sans-serif";
        ctx.fillText(g + " (" + sub.length + ")", pad + 8, gy + 15);
        var innerY = gy + 20, innerH = Math.max(10, bandH - 24), innerW = w - 2 * pad - 16;
        var cols = Math.max(sub.length <= 12 ? sub.length : 1, Math.ceil(Math.sqrt(Math.max(1, sub.length) * (innerW / innerH))));
        var rows = Math.max(1, Math.ceil(sub.length / cols));
        var cw = Math.max(4, Math.min(34, innerW / cols)), ch = Math.max(4, Math.min(26, innerH / rows));
        sub.forEach(function (e, idx) {{
          var x = pad + 8 + (idx % cols) * cw, y = innerY + Math.floor(idx / cols) * ch;
          if (y + ch > gy + bandH - 3) return;
          var rw = Math.max(3, cw - 3), rh = Math.max(3, ch - 3);
          drawCell(ctx, x, y, rw, rh, e, pal, scaleMax);
          hitBoxes.push({{ x: x, y: y, w: rw, h: rh, entry: e }});
        }});
      }});
    }} else if (dsKey === "planck") {{
      var pad = 16, bw = w - 2 * pad, budget = PAYLOAD.dataset.budget || {{}};
      var yCur = pad;
      ctx.fillStyle = pal.fg; ctx.font = "600 12px sans-serif";
      ctx.fillText(SBW.pl_budget, pad, yCur + 12);
      yCur += 18;
      if (budget.dark_energy) {{
        var wB = bw * budget.baryons, wDm = bw * budget.dark_matter, wDe = bw * budget.dark_energy;
        ctx.fillStyle = divergingColor(-0.4, pal); ctx.fillRect(pad, yCur, wB, 28);
        ctx.fillStyle = divergingColor(0.35, pal); ctx.fillRect(pad + wB, yCur, wDm, 28);
        ctx.fillStyle = pal.neutral; ctx.fillRect(pad + wB + wDm, yCur, wDe, 28);
        ctx.strokeStyle = pal.stroke; ctx.strokeRect(pad, yCur, bw, 28);
        ctx.fillStyle = pal.fg; ctx.font = "11px sans-serif";
        ctx.fillText(SBW.pl_bar + " " + (budget.baryons * 100).toFixed(1) + "%", pad + 2, yCur + 42);
        ctx.fillText(SBW.pl_dm + " " + (budget.dark_matter * 100).toFixed(1) + "%", pad + Math.max(96, wB + 8), yCur + 42);
        ctx.fillText(SBW.pl_de + " " + (budget.dark_energy * 100).toFixed(1) + "%", pad + wB + wDm + 8, yCur + 42);
        yCur += 56;
      }}
      var baseEnts = ents.filter(function (e) {{ return e.planck_role === "base"; }});
      var restEnts = ents.filter(function (e) {{ return e.planck_role !== "base"; }});
      ctx.fillStyle = pal.fg; ctx.font = "600 12px sans-serif";
      ctx.fillText(SBW.pl_base + " · " + SBW.pl_derived, pad, yCur + 12);
      yCur += 20;
      var combined = baseEnts.concat(restEnts);
      var rowsN = Math.ceil(combined.length / 2), colW = (bw - 20) / 2, rowH = Math.min(26, (h - yCur - 12) / Math.max(1, rowsN));
      combined.forEach(function (e, i) {{
        var ci = i % 2, ri = Math.floor(i / 2);
        var rx = pad + ci * (colW + 20), ry = yCur + ri * rowH;
        drawCell(ctx, rx, ry + 3, 18, Math.max(10, rowH - 8), e, pal, scaleMax);
        ctx.fillStyle = pal.fg; ctx.font = "11px monospace";
        ctx.fillText(e.entry, rx + 24, ry + rowH * 0.62);
        // Error bar centered in right portion of cell row with ours mark when present
        var ex = rx + colW * 0.56, ew = colW * 0.38, em = ex + ew * 0.5, ey = ry + rowH * 0.5;
        ctx.strokeStyle = pal.line; ctx.lineWidth = 2;
        ctx.beginPath(); ctx.moveTo(em - ew * 0.14, ey); ctx.lineTo(em + ew * 0.14, ey); ctx.stroke();
        ctx.fillStyle = pal.fg; ctx.beginPath(); ctx.arc(em, ey, 2.5, 0, Math.PI * 2); ctx.fill();
        if (e.ours != null && e.measured != null && e.uncertainty) {{
          var sigOff = Math.max(-1.8, Math.min(1.8, (e.ours - e.measured) / e.uncertainty));
          var ox = em + sigOff * (ew * 0.14);
          ctx.fillStyle = divergingColor(divergingT(e.relative, scaleMax), pal);
          ctx.strokeStyle = pal.ring; ctx.lineWidth = 1.5;
          ctx.beginPath(); ctx.arc(ox, ey, 4.5, 0, Math.PI * 2); ctx.fill(); ctx.stroke();
        }}
        hitBoxes.push({{ x: rx, y: ry, w: colW, h: rowH - 2, entry: e }});
      }});
    }}
  }}

  function findHit(ev, boxes, canvasEl) {{
    var rect = canvasEl.getBoundingClientRect();
    var sx = (ev.clientX - rect.left) * (canvasEl.width / rect.width);
    var sy = (ev.clientY - rect.top) * (canvasEl.height / rect.height);
    for (var i = boxes.length - 1; i >= 0; i--) {{
      var b = boxes[i];
      if (sx >= b.x && sx <= b.x + b.w && sy >= b.y && sy <= b.y + b.h) return b;
    }}
    return null;
  }}

  cv.addEventListener("mousemove", function (ev) {{
    var b = findHit(ev, hitBoxes, cv);
    if (!b) return;
    var e = b.entry;
    var sig = typeof e.sigma === "number" ? (e.sigma.toFixed(2) + "σ") : "—";
    var rel = typeof e.relative === "number" ? ((e.relative * 100).toPrecision(4) + "%") : "—";
    tip.textContent = e.entry + " [" + e.class + "]: " + SBW.lbl_meas + " " + fmtComparedMeas(e) +
      ", " + SBW.lbl_ours + " " + fmtOurs(e) + ", " + SBW.lbl_dev + " " + sig + " (" + rel + ")";
  }});
  cv.addEventListener("click", function (ev) {{
    var b = findHit(ev, hitBoxes, cv);
    if (!b) return;
    var e = b.entry;
    selectEntry(e, true);
    if (dsKey === "pdg" && b.pdgParticle) openPdgParticleDrawer(b.pdgParticle);
    if (dsKey === "nist" && (e.Z === 1 || e.strip === "hydrogen")) setHydrogenDrawerOpen(true, e);
  }});
  groupsEl.addEventListener("click", function (ev) {{
    var btn = ev.target.closest(".sb-group-btn");
    if (!btn) return;
    activeGroup = btn.dataset.group || "__all__";
    groupsEl.querySelectorAll(".sb-group-btn").forEach(function (b) {{
      b.setAttribute("aria-pressed", b === btn ? "true" : "false");
    }});
    draw();
  }});

  if (dsKey === "pdg") {{
    var clrBtn = document.getElementById("sb-pdg-drawer-clear");
    if (clrBtn) clrBtn.addEventListener("click", function () {{ openPdgParticleDrawer(null); }});
  }}
  if (dsKey === "nist") {{
    var hBtn = document.getElementById("sb-nist-h-btn");
    var hCls = document.getElementById("sb-nist-h-close");
    var hCv = document.getElementById("sb-nist-h-cv");
    var hTip = document.getElementById("sb-nist-h-tip");
    if (hBtn) hBtn.addEventListener("click", function () {{
      var dr = document.getElementById("sb-nist-h-drawer");
      setHydrogenDrawerOpen(dr ? dr.hidden : true, null);
    }});
    if (hCls) hCls.addEventListener("click", function () {{ setHydrogenDrawerOpen(false, null); }});
    if (hCv) {{
      hCv.addEventListener("mousemove", function (ev) {{
        var b = findHit(ev, hHitBoxes, hCv);
        if (!b || !hTip) return;
        var e = b.entry;
        var rel = typeof e.relative === "number" ? ((e.relative * 100).toPrecision(4) + "%") : "—";
        hTip.textContent = e.entry + " [" + e.class + "]: " + SBW.lbl_meas + " " + fmtMeas(e) + ", " + SBW.lbl_ours + " " + fmt(e.ours) + " (" + rel + ")";
      }});
      hCv.addEventListener("click", function (ev) {{
        var b = findHit(ev, hHitBoxes, hCv);
        if (b) {{ selectEntry(b.entry, true); drawHydrogenDrawer(b.entry); }}
      }});
    }}
  }}

  function checkHash() {{
    var raw = location.hash ? location.hash.slice(1) : "";
    if (!raw) return;
    var dec = raw;
    try {{ dec = decodeURIComponent(raw); }} catch (e) {{}}
    var match = (PAYLOAD.dataset.entries || []).find(function (e) {{
      return e.anchor === raw || e.anchor === dec || e.entry === raw || e.entry === dec;
    }});
    if (match) {{
      selectEntry(match, false);
      if (dsKey === "pdg" && match.pdg_particle) openPdgParticleDrawer(match.pdg_particle);
      if (dsKey === "nist" && (match.strip === "hydrogen" || match.Z === 1)) setHydrogenDrawerOpen(true, match);
      setTimeout(function () {{ if (!panel.hidden) panel.scrollIntoView({{block: "center"}}); }}, 0);
    }}
  }}

  draw();
  checkHash();
  window.addEventListener("hashchange", checkHash);
  document.addEventListener("eu-theme", function () {{
    draw();
    var dr = document.getElementById("sb-nist-h-drawer");
    if (dr && !dr.hidden) drawHydrogenDrawer(null);
  }});
}})();
</script>
"""

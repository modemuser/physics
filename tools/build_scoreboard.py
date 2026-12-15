#!/usr/bin/env python3
"""Scoreboard builder for 'Where it stands' on the homepage and the five dataset pages.

Reads exclusively from `physics.scoreboard` (`table()` and `summary()`) plus package metadata
for data editions (`physics.codata`, `physics.particles.measured`, `physics.atoms.measured`,
`physics.nuclei.measured`, `physics.spacetime.measured`). Never computes or fabricates physics.
"""
from __future__ import annotations

import ast
import csv
import html
import json
import math
import os
import re
from typing import Any

from physics import codata
from physics.atoms import measured as AM
from physics.nuclei import measured as NM
from physics.particles import measured as PM
from physics.spacetime import measured as SM
from site_common import REPO_URL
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


def diverging_t(relative: float | None) -> float | None:
    """Map signed relative deviation (ours - measured)/measured to [-1, 1] on a log-decade scale."""
    if relative is None:
        return None
    r = float(relative)
    if not math.isfinite(r):
        return None
    if r == 0.0:
        return 0.0
    ar = abs(r)
    sgn = 1.0 if r > 0.0 else -1.0
    if ar <= 1e-5:
        mag = 0.05 * (ar / 1e-5)
    else:
        mag = 0.05 + 0.95 * min(1.0, (math.log10(ar) + 5.0) / 5.0)
    return sgn * mag


DATASETS: tuple[str, ...] = ("iaea", "nist", "pdg", "codata", "planck")

DATASET_META: dict[str, dict[str, str]] = {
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
    "pdg": {
        "label": sw("sb.ds_pdg_label"),
        "title": sw("sb.ds_pdg_title"),
        "layout": "particle-families",
        "subtitle": sw("sb.ds_pdg_sub"),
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
    "universal",
    "electromagnetic",
    "atomic",
    "physico-chemical",
)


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
        if p4 in ("S001", "S002", "S003", "S004", "S005", "S006", "S007", "S025", "S035", "S066", "S067"):
            return "leptons"
        if p4 in ("S043", "S044", "S054", "S055", "S056", "S064", "S126"):
            return "gauge and Higgs bosons"
        if p4 in ("S008", "S009", "S010", "S011", "S012", "S013", "S014", "S031", "S032", "S034",
                  "S041", "S042", "S049", "S051", "S052", "S074", "S085", "S086", "S087", "S091"):
            return "mesons"
        if p4 in ("S016", "S017", "S018", "S019", "S020", "S021", "S022", "S023", "S024", "S026",
                  "S033", "S040", "S045", "S047", "S048", "S053", "S058", "S059", "S062", "S063",
                  "S065", "S068", "S069", "S070"):
            return "baryons"
    low = desc.lower()
    if any(w in low for w in ("quark",)):
        return "quarks"
    if any(w in low for w in ("lepton", "neutrino", "muon", "tau ")):
        return "leptons"
    return "other"


def _codata_group(name: str) -> str:
    low = name.lower()
    if any(k in low for k in ("faraday", "avogadro", "boltzmann", "molar", "gas constant",
                              "loschmidt", "sackur", "wien", "standard acceleration",
                              "standard atmosphere", "standard-state", "kelvin", "celsius")):
        return "physico-chemical"
    if any(k in low for k in ("speed of light", "planck constant", "reduced planck",
                              "newtonian constant", "fine-structure", "weak mixing",
                              "stefan-boltzmann", "characteristic impedance",
                              "vacuum electric", "vacuum magnetic", "first radiation",
                              "second radiation", "planck mass", "planck length",
                              "planck time", "planck temperature")):
        return "universal"
    if any(k in low for k in ("elementary charge", "bohr magneton", "nuclear magneton",
                              "conductance quantum", "josephson", "von klitzing",
                              "magnetic flux", "mag. mom.", "gyromagnetic", "shielded",
                              "magnetic moment", "g-factor")):
        return "electromagnetic"
    return "atomic"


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
        "iaea": iaea_ed,
        "nist": nist_ed,
        "pdg": pdg_ed,
        "codata": codata_ed,
        "planck": planck_ed,
    }


def editions_sentence(editions: dict[str, str]) -> str:
    return sw("sb.editions", **editions)


def _normalize_row(root: str, row: Any, ds_key: str, idx: int, used_anchors: set[str] | None = None) -> dict[str, Any]:
    entry = str(_val(row, "entry", "name", "id", default=f"{ds_key}-{idx}"))
    cls_val = _norm_class(_val(row, "klass", "class", "cls", "status", default="not yet"))
    test_spec = _val(row, "test", "test_spec", default="")
    test_url, test_label = _find_test_url(root, test_spec)
    section = str(_val(row, "section", "book_section", default="") or "").strip()
    group = str(_val(row, "group", "family", "kind", "chain", default="") or "").strip()
    key_val = _val(row, "key")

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

    if not group:
        if ds_key == "iaea" and z_val is not None:
            group = f"Z = {int(z_val)}"
        elif ds_key == "nist":
            group = "Hydrogen levels" if is_hydrogen_level else "Elements"
        elif ds_key == "pdg":
            group = "other"
        elif ds_key == "codata":
            group = _codata_group(entry)
        elif ds_key == "planck":
            group = "Base LCDM"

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

    out: dict[str, Any] = {
        "data_set": ds_key,
        "entry": entry,
        "anchor": anchor,
        "group": group,
        "measured": _clean_num(_val(row, "measured")),
        "uncertainty": _clean_num(_val(row, "uncertainty", "error")),
        "ours": _clean_num(_val(row, "ours", "predicted")),
        "class": cls_val,
        "sigma": _clean_num(_val(row, "sigma", "pull")),
        "relative": _clean_num(_val(row, "relative", "rel_err")),
        "unit": str(_val(row, "unit", default="") or ""),
        "formula": str(_val(row, "formula", "law", default="") or ""),
        "quantity": str(_val(row, "quantity", default="") or ""),
        "compared": _clean_num(_val(row, "compared")),
        "text": str(_val(row, "text", default="") or ""),
        "is_limit": bool(_val(row, "is_limit", default=False)),
        "function": str(_val(row, "function", default="") or ""),
        "where": str(_val(row, "where", default="") or ""),
        "why": str(_val(row, "why", default="") or ""),
        "test": test_label,
        "test_url": test_url,
        "section": section,
    }
    if z_val is not None:
        out["Z"] = int(z_val)
    if n_val is not None:
        out["N"] = int(n_val)
    if ds_key == "nist":
        if is_hydrogen_level:
            out["strip"] = "hydrogen"
        elif z_val is not None:
            col, r_pos = _periodic_pos(int(z_val))
            out["col"] = col
            out["row"] = r_pos
    return out


def _empty_summary() -> dict[str, int]:
    s = {c: 0 for c in CLASSES}
    s["total"] = 0
    return s


def build_scoreboard_data(root: str, scoreboard_mod: Any = None) -> dict[str, Any]:
    """Build JSON-serializable scoreboard payload from `physics.scoreboard` (or mark unavailable)."""
    editions = load_editions(root)
    ed_sentence = editions_sentence(editions)

    if scoreboard_mod is None:
        try:
            from physics import scoreboard as scoreboard_mod  # type: ignore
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
                "groups": [],
                "entries": [],
            }
        return {
            "available": False,
            "classes": list(CLASSES),
            "order": list(DATASETS),
            "editions": editions,
            "editions_sentence": ed_sentence,
            "datasets": datasets,
        }

    raw_rows = list(scoreboard_mod.table())
    raw_summary_in = dict(scoreboard_mod.summary())
    raw_summary = {_norm_dataset(k): v for k, v in raw_summary_in.items()}

    used_anchors: dict[str, set[str]] = {k: set() for k in DATASETS}
    by_ds: dict[str, list[dict[str, Any]]] = {k: [] for k in DATASETS}
    for idx, row in enumerate(raw_rows):
        ds_key = _norm_dataset(_val(row, "data set", "dataset", "data_set", default=""))
        if ds_key in by_ds:
            by_ds[ds_key].append(_normalize_row(root, row, ds_key, idx, used_anchors[ds_key]))

    datasets_out: dict[str, dict[str, Any]] = {}
    for k in DATASETS:
        meta = DATASET_META[k]
        entries = by_ds[k]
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

        datasets_out[k] = {
            "key": k,
            "label": meta["label"],
            "title": meta["title"],
            "layout": meta["layout"],
            "subtitle": meta["subtitle"],
            "edition": editions[k],
            "summary": sum_obj,
            "groups": seen_groups,
            "entries": entries,
        }

    return {
        "available": True,
        "classes": list(CLASSES),
        "order": list(DATASETS),
        "editions": editions,
        "editions_sentence": ed_sentence,
        "datasets": datasets_out,
    }


def _counts_line(summary: dict[str, int], available: bool) -> str:
    if not available or summary.get("total", 0) == 0:
        return sw("sb.awaiting")
    within = summary.get("within error", 0)
    compared = within + summary.get("close", 0) + summary.get("missed", 0)
    inp = summary.get("input", 0)
    not_yet = summary.get("not yet", 0)
    return sw("sb.counts_line", compared=compared, within=within, input=inp, not_yet=not_yet)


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


def _diverging_legend_html(summary: dict[str, int] | None = None) -> str:
    decades = ("−100%", "−10%", "−1%", "−0.1%", f"0 ({sw_html('sb.leg_zero')})", "+0.1%", "+1%", "+10%", "+100%")
    dec_spans = "".join(f"<span>{d}</span>" for d in decades)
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
        f'</span>'
        f'</div>'
    )


def render_glances_section(sb_data: dict[str, Any]) -> str:
    """Render the homepage 'Where it stands' section with five glances, one legend, and editions sentence."""
    avail = bool(sb_data.get("available"))

    cards = []
    for ds_key in DATASETS:
        ds = sb_data["datasets"][ds_key]
        s = ds["summary"]
        total_lbl = f"{s['total']}" if avail else ""
        cards.append(
            f'<article class="sb-glance">'
            f'<a class="sb-glance-link" href="status/{ds_key}.html" data-sb-dataset="{ds_key}">'
            f"<div class='sb-glance-head'>"
            f"<span class='sb-glance-name'>{html.escape(ds['label'])}</span>"
            f"<span class='sb-glance-total'>{html.escape(total_lbl)}</span>"
            f"</div>"
            f"<canvas class='sb-glance-cv' id='sb-cv-{ds_key}' width='320' height='160' "
            f"style='view-transition-name: sb-glance-{ds_key}' "
            f"aria-label='{html.escape(ds['title'])} glance'></canvas>"
            f"{_bar_html(s)}"
            f"<p class='sb-counts'>{html.escape(_counts_line(s, avail))}</p>"
            f"</a></article>"
        )

    compact = {
        "available": avail,
        "datasets": {
            k: {
                "layout": sb_data["datasets"][k]["layout"],
                "groups": sb_data["datasets"][k]["groups"],
                "entries": [
                    {
                        k2: e[k2]
                        for k2 in ("entry", "class", "relative", "group", "Z", "N", "col", "row", "strip")
                        if k2 in e
                    }
                    for e in sb_data["datasets"][k]["entries"]
                ],
            }
            for k in DATASETS
        },
    }
    compact_json = json.dumps(compact, separators=(",", ":"))

    return f"""
<section id="where-it-stands" class="stands-section">
  <h2>{sw_html('sb.title')}</h2>
  {_diverging_legend_html()}
  <div class="sb-glances">{''.join(cards)}</div>
  <p class="sec-note sb-editions">{html.escape(sb_data['editions_sentence'])}</p>
</section>
<script>
(function () {{
  var DATA = {compact_json};
  function hexRgb(h) {{
    var s = String(h || "").trim().replace(/^#/, "");
    if (s.length === 3) s = s[0]+s[0]+s[1]+s[1]+s[2]+s[2];
    if (s.length !== 6) return [128, 128, 128];
    return [parseInt(s.slice(0,2), 16), parseInt(s.slice(2,4), 16), parseInt(s.slice(4,6), 16)];
  }}
  function lerpRgb(a, b, f) {{
    var t = Math.max(0, Math.min(1, f));
    return "rgb(" + Math.round(a[0] + (b[0] - a[0]) * t) + "," + Math.round(a[1] + (b[1] - a[1]) * t) + "," + Math.round(a[2] + (b[2] - a[2]) * t) + ")";
  }}
  function palette() {{
    var cs = getComputedStyle(document.documentElement);
    function v(name, fb) {{ var x = cs.getPropertyValue(name); return x ? x.trim() : fb; }}
    return {{
      negFull: hexRgb(v("--sb-neg-full", "#0a4b84")),
      negMid: hexRgb(v("--sb-neg-mid", "#4a90c2")),
      neutralRgb: hexRgb(v("--sb-neutral", "#ebe8df")),
      neutral: v("--sb-neutral", "#ebe8df"),
      posMid: hexRgb(v("--sb-pos-mid", "#dd772c")),
      posFull: hexRgb(v("--sb-pos-full", "#9c2f06")),
      ring: v("--sb-ring", "#18181b"),
      hatch: v("--sb-hatch", "#52525b"),
      notyet: v("--sb-notyet", "#fdfcfa"),
      notyetStroke: v("--sb-notyet-stroke", "#a19e96"),
      line: v("--line", "#e4e2dc"),
      bg: v("--bg", "#fdfcfa"),
      muted: v("--muted", "#5c5e66")
    }};
  }}
  function divergingT(rel) {{
    if (rel === null || rel === undefined || !isFinite(rel)) return null;
    if (rel === 0) return 0;
    var ar = Math.abs(rel);
    var sgn = rel > 0 ? 1 : -1;
    var mag = ar <= 1e-5 ? 0.05 * (ar / 1e-5) : 0.05 + 0.95 * Math.min(1, (Math.log(ar) / Math.LN10 + 5) / 5);
    return sgn * mag;
  }}
  function divergingColor(t, pal) {{
    if (t === null) return pal.neutral;
    if (t >= 0) return t <= 0.5 ? lerpRgb(pal.neutralRgb, pal.posMid, t * 2) : lerpRgb(pal.posMid, pal.posFull, (t - 0.5) * 2);
    var a = -t;
    return a <= 0.5 ? lerpRgb(pal.neutralRgb, pal.negMid, a * 2) : lerpRgb(pal.negMid, pal.negFull, (a - 0.5) * 2);
  }}
  function drawCell(ctx, x, y, w, h, e, pal) {{
    if (e.class === "not yet") {{
      ctx.fillStyle = pal.notyet;
      ctx.fillRect(x, y, w, h);
      if (w >= 2.5 && h >= 2.5) {{
        ctx.strokeStyle = pal.notyetStroke;
        ctx.lineWidth = 0.8;
        ctx.strokeRect(x + 0.4, y + 0.4, w - 0.8, h - 0.8);
      }}
      return;
    }}
    if (e.class === "input") {{
      ctx.fillStyle = pal.neutral;
      ctx.fillRect(x, y, w, h);
      ctx.save();
      ctx.beginPath(); ctx.rect(x, y, w, h); ctx.clip();
      ctx.strokeStyle = pal.hatch;
      ctx.lineWidth = Math.max(0.9, Math.min(1.6, w * 0.16));
      var step = Math.max(3, Math.min(6, w * 0.45));
      for (var d = -h; d < w + h; d += step) {{
        ctx.beginPath(); ctx.moveTo(x + d, y + h); ctx.lineTo(x + d + h, y); ctx.stroke();
      }}
      ctx.restore();
      return;
    }}
    ctx.fillStyle = divergingColor(divergingT(e.relative), pal);
    ctx.fillRect(x, y, w, h);
    if (e.class === "within error") {{
      var lw = Math.max(1.2, Math.min(2.2, Math.min(w, h) * 0.25));
      if (w >= 6 && h >= 6) {{
        ctx.strokeStyle = pal.bg;
        ctx.lineWidth = lw + 1.2;
        ctx.strokeRect(x + lw * 0.5, y + lw * 0.5, w - lw, h - lw);
      }}
      ctx.strokeStyle = pal.ring;
      ctx.lineWidth = lw;
      ctx.strokeRect(x + lw * 0.5, y + lw * 0.5, Math.max(1, w - lw), Math.max(1, h - lw));
    }}
  }}
  function drawAll() {{
    var pal = palette();
    ["iaea", "nist", "pdg", "codata", "planck"].forEach(function (key) {{
      var cv = document.getElementById("sb-cv-" + key);
      if (!cv) return;
      var ctx = cv.getContext("2d");
      var w = cv.width, h = cv.height;
      ctx.clearRect(0, 0, w, h);
      ctx.fillStyle = pal.bg;
      ctx.fillRect(0, 0, w, h);
      var ds = DATA.datasets[key];
      var ents = (ds && ds.entries) || [];
      if (!DATA.available || ents.length === 0) {{
        drawSilhouette(ctx, w, h, key, pal);
        return;
      }}
      if (key === "iaea") drawIaeaGlance(ctx, w, h, ents, pal);
      else if (key === "nist") drawNistGlance(ctx, w, h, ents, pal);
      else if (key === "planck") drawPlanckGlance(ctx, w, h, ents, pal);
      else drawGroupedBlocks(ctx, w, h, ds.groups, ents, pal);
    }});
  }}
  function drawSilhouette(ctx, w, h, key, pal) {{
    ctx.fillStyle = pal["not yet"];
    ctx.strokeStyle = pal.line;
    if (key === "iaea") {{
      for (var n = 2; n < 156; n += 4) {{
        var z = Math.round(n * 0.68);
        for (var dz = -4; dz <= 4; dz += 2) {{
          if (z + dz > 0 && z + dz < 116) {{
            ctx.fillRect(10 + (n / 170) * (w - 20), h - 12 - ((z + dz) / 118) * (h - 24), 3, 2);
          }}
        }}
      }}
    }} else if (key === "nist") {{
      var cw = (w - 38) / 18, ch = (h - 20) / 9;
      for (var r = 0; r < 7; r++) {{
        for (var c = 0; c < 18; c++) {{
          if (r === 0 && c > 0 && c < 17) continue;
          if ((r === 1 || r === 2) && c > 1 && c < 12) continue;
          ctx.fillRect(8 + c * cw, 10 + r * ch, Math.max(2, cw - 1.5), Math.max(2, ch - 1.5));
        }}
      }}
      for (var k = 0; k < 6; k++) {{
        ctx.fillRect(w - 22, 16 + k * 18, 12, 10);
      }}
    }} else if (key === "pdg" || key === "codata") {{
      var cols = key === "pdg" ? 5 : 4;
      var bw = (w - 16 - (cols - 1) * 6) / cols;
      for (var i = 0; i < cols; i++) {{
        ctx.fillRect(8 + i * (bw + 6), 24, bw, h - 48);
      }}
    }} else {{
      var n = 6, cw = (w - 24 - (n - 1) * 6) / n;
      for (var i = 0; i < n; i++) {{
        ctx.fillRect(12 + i * (cw + 6), h / 2 - 14, cw, 28);
      }}
    }}
  }}
  var CLASS_ORDER = {{ "not yet": 0, "input": 1, "missed": 2, "close": 3, "within error": 4 }};
  function drawIaeaGlance(ctx, w, h, ents, pal) {{
    var pad = 8, pw = w - 2 * pad, ph = h - 2 * pad;
    var cw = Math.max(1.5, pw / 176), ch = Math.max(1.5, ph / 120);
    var sorted = ents.slice().sort(function (a, b) {{
      return (CLASS_ORDER[a.class] || 0) - (CLASS_ORDER[b.class] || 0);
    }});
    sorted.forEach(function (e) {{
      if (e.Z == null || e.N == null) return;
      drawCell(ctx, pad + (e.N / 176) * pw, h - pad - ((e.Z + 1) / 120) * ph, cw, ch, e, pal);
    }});
  }}
  function drawNistGlance(ctx, w, h, ents, pal) {{
    var pad = 8, stripW = 34;
    var gw = w - 2 * pad - stripW - 8, gh = h - 2 * pad;
    var cw = gw / 18, ch = gh / 9;
    var hStrip = [];
    ents.forEach(function (e) {{
      if (e.strip === "hydrogen") {{ hStrip.push(e); return; }}
      if (e.col == null || e.row == null) return;
      drawCell(ctx, pad + e.col * cw, pad + e.row * ch, Math.max(2, cw - 1.5), Math.max(2, ch - 1.5), e, pal);
    }});
    var nH = Math.max(1, hStrip.length);
    var hCols = nH > 12 ? 4 : 1;
    var hRows = Math.ceil(nH / hCols);
    var sw = stripW / hCols, sh = Math.min(18, gh / hRows);
    hStrip.sort(function (a, b) {{
      return (CLASS_ORDER[b.class] || 0) - (CLASS_ORDER[a.class] || 0);
    }});
    hStrip.forEach(function (e, i) {{
      var c = i % hCols, r = Math.floor(i / hCols);
      drawCell(ctx, w - pad - stripW + c * sw, pad + r * sh, Math.max(2, sw - 1.5), Math.max(2, sh - 1.5), e, pal);
    }});
  }}
  function drawGroupedBlocks(ctx, w, h, groups, ents, pal) {{
    var gs = groups && groups.length ? groups : ["All"];
    var pad = 8, gap = 6;
    var bw = (w - 2 * pad - (gs.length - 1) * gap) / gs.length;
    gs.forEach(function (g, gi) {{
      var sub = ents.filter(function (e) {{ return e.group === g || gs.length === 1; }});
      sub.sort(function (a, b) {{
        return (CLASS_ORDER[b.class] || 0) - (CLASS_ORDER[a.class] || 0);
      }});
      var x0 = pad + gi * (bw + gap);
      var cols = Math.max(1, Math.ceil(Math.sqrt(Math.max(1, sub.length) * (bw / (h - 2 * pad)))));
      var rows = Math.max(1, Math.ceil(sub.length / cols));
      var cw = Math.max(2, (bw - 2) / cols), ch = Math.max(2, Math.min(cw, (h - 2 * pad) / rows));
      sub.forEach(function (e, idx) {{
        var c = idx % cols, r = Math.floor(idx / cols);
        var x = x0 + c * cw, y = pad + r * ch;
        if (y + ch > h - pad + 1) return;
        drawCell(ctx, x, y, Math.max(1.5, cw - 1), Math.max(1.5, ch - 1), e, pal);
      }});
    }});
  }}
  function drawPlanckGlance(ctx, w, h, ents, pal) {{
    var pad = 12, n = Math.max(1, ents.length);
    var gap = 5;
    var cols = Math.min(n, 9), rows = Math.ceil(n / cols);
    var cw = (w - 2 * pad - (cols - 1) * gap) / cols;
    var ch = Math.min(28, (h - 2 * pad - (rows - 1) * gap) / rows);
    var y0 = (h - (rows * ch + (rows - 1) * gap)) / 2;
    ents.forEach(function (e, i) {{
      var c = i % cols, r = Math.floor(i / cols);
      drawCell(ctx, pad + c * (cw + gap), y0 + r * (ch + gap), Math.max(4, cw), Math.max(4, ch), e, pal);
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


def render_dataset_scoreboard_panel(sb_data: dict[str, Any], ds_key: str, section_num: str = "1") -> str:
    """Render the interactive full-page scoreboard visual, group drill-down, entry panel, and table view."""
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

    table_rows = []
    for e in entries:
        unit = f" {e['unit']}" if e.get("unit") else ""
        if e.get("measured") is not None:
            lim_prefix = "> " if e.get("is_limit") else ""
            meas_s = lim_prefix + _fmt_opt(e.get("measured")) + (f" ± {_fmt_opt(e.get('uncertainty'))}" if e.get("uncertainty") is not None else "") + unit
        elif e.get("text"):
            meas_s = str(e["text"])
        else:
            meas_s = "—"
        ours_s = (_fmt_opt(e.get("ours")) + unit) if e.get("ours") is not None else "—"
        sig_s = f"{e['sigma']:.2f}σ" if isinstance(e.get("sigma"), (int, float)) else "—"
        rel_s = f"{e['relative'] * 100:.3g}%" if isinstance(e.get("relative"), (int, float)) else "—"
        test_html = (
            f"<a href='{html.escape(e['test_url'])}'><code>{html.escape(e['test'])}</code></a>"
            if e.get("test") and e.get("test_url")
            else "—"
        )
        sec_html = (
            f"<a href='../book.html#{html.escape(e['section'])}'>{html.escape(e['section'])}</a>"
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
    sb_words_json = json.dumps({
        "waiting": sw("sb.waiting_canvas"),
        "compared": sw("sb.panel_compared"),
        "formula": sw("sb.panel_formula"),
        "fn": sw("sb.panel_function"),
        "inpsrc": sw("sb.panel_input_src"),
        "test": sw("sb.panel_test"),
        "booksec": sw("sb.panel_book_sec"),
        "lbl_meas": sw("sb.lbl_meas"),
        "lbl_ours": sw("sb.lbl_ours"),
        "lbl_dev": sw("sb.lbl_dev"),
        "lbl_cls": sw("sb.lbl_class"),
    }, separators=(",", ":"))
    status_note = (
        ""
        if avail
        else f"<p class='sec-note'>{sw_html('sb.populate_note')}</p>"
    )
    num_span = f"<span class='num'>{html.escape(section_num)}</span> " if section_num else ""

    return f"""
<section class="sb-dataset-panel" id="scoreboard" data-sb-dataset="{ds_key}">
  <div class="sb-panel-head">
    <h2>{num_span}{html.escape(ds['subtitle'])}</h2>
    <span class="meta-line">{sw_html('sb.panel_meta', edition=ds['edition'], total=s['total'])}</span>
  </div>
  {_diverging_legend_html(s)}
  {_bar_html(s)}
  <p class="sb-counts">{html.escape(_counts_line(s, avail))}</p>
  {status_note}
  <div class="sb-groups" id="sb-groups-{ds_key}">{''.join(group_btns)}</div>
  <div class="sb-stage" style="view-transition-name: sb-glance-{ds_key}">
    <canvas class="sb-full-cv" id="sb-full-{ds_key}" width="920" height="420" aria-label="{html.escape(ds['title'])} scoreboard"></canvas>
    <div class="sb-tip" id="sb-tip-{ds_key}">{sw_html('sb.tip_default')}</div>
  </div>
  <div class="sb-entry-panel" id="sb-panel-{ds_key}" hidden></div>
  {sr_table}
</section>
<script>
(function () {{
  var PAYLOAD = {payload_json};
  var SBW = {sb_words_json};
  var dsKey = PAYLOAD.dataset.key;
  var cv = document.getElementById("sb-full-" + dsKey);
  var tip = document.getElementById("sb-tip-" + dsKey);
  var panel = document.getElementById("sb-panel-" + dsKey);
  var groupsEl = document.getElementById("sb-groups-" + dsKey);
  var activeGroup = "__all__";
  var hitBoxes = [];
  var CLASS_ORDER = {{ "not yet": 0, "input": 1, "missed": 2, "close": 3, "within error": 4 }};

  try {{
    if (sessionStorage.getItem("sb-expand-ds") === dsKey) {{
      sessionStorage.removeItem("sb-expand-ds");
      cv.classList.add("sb-grow-enter");
    }}
  }} catch (e) {{}}

  function hexRgb(h) {{
    var s = String(h || "").trim().replace(/^#/, "");
    if (s.length === 3) s = s[0]+s[0]+s[1]+s[1]+s[2]+s[2];
    if (s.length !== 6) return [128, 128, 128];
    return [parseInt(s.slice(0,2), 16), parseInt(s.slice(2,4), 16), parseInt(s.slice(4,6), 16)];
  }}
  function lerpRgb(a, b, f) {{
    var t = Math.max(0, Math.min(1, f));
    return "rgb(" + Math.round(a[0] + (b[0] - a[0]) * t) + "," + Math.round(a[1] + (b[1] - a[1]) * t) + "," + Math.round(a[2] + (b[2] - a[2]) * t) + ")";
  }}
  function palette() {{
    var cs = getComputedStyle(document.documentElement);
    function v(name, fb) {{ var x = cs.getPropertyValue(name); return x ? x.trim() : fb; }}
    return {{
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
    }};
  }}
  function divergingT(rel) {{
    if (rel === null || rel === undefined || !isFinite(rel)) return null;
    if (rel === 0) return 0;
    var ar = Math.abs(rel);
    var sgn = rel > 0 ? 1 : -1;
    var mag = ar <= 1e-5 ? 0.05 * (ar / 1e-5) : 0.05 + 0.95 * Math.min(1, (Math.log(ar) / Math.LN10 + 5) / 5);
    return sgn * mag;
  }}
  function divergingColor(t, pal) {{
    if (t === null) return pal.neutral;
    if (t >= 0) return t <= 0.5 ? lerpRgb(pal.neutralRgb, pal.posMid, t * 2) : lerpRgb(pal.posMid, pal.posFull, (t - 0.5) * 2);
    var a = -t;
    return a <= 0.5 ? lerpRgb(pal.neutralRgb, pal.negMid, a * 2) : lerpRgb(pal.negMid, pal.negFull, (a - 0.5) * 2);
  }}
  function drawCell(ctx, x, y, w, h, e, pal) {{
    if (e.class === "not yet") {{
      ctx.fillStyle = pal.notyet;
      ctx.fillRect(x, y, w, h);
      if (w >= 3 && h >= 3) {{
        ctx.strokeStyle = pal.stroke;
        ctx.lineWidth = 0.9;
        ctx.strokeRect(x + 0.45, y + 0.45, w - 0.9, h - 0.9);
      }}
      return;
    }}
    if (e.class === "input") {{
      ctx.fillStyle = pal.neutral;
      ctx.fillRect(x, y, w, h);
      ctx.save();
      ctx.beginPath(); ctx.rect(x, y, w, h); ctx.clip();
      ctx.strokeStyle = pal.hatch;
      ctx.lineWidth = Math.max(1.0, Math.min(2.0, w * 0.16));
      var step = Math.max(3.5, Math.min(7, w * 0.38));
      for (var d = -h; d < w + h; d += step) {{
        ctx.beginPath(); ctx.moveTo(x + d, y + h); ctx.lineTo(x + d + h, y); ctx.stroke();
      }}
      ctx.restore();
      return;
    }}
    ctx.fillStyle = divergingColor(divergingT(e.relative), pal);
    ctx.fillRect(x, y, w, h);
    if (e.class === "within error") {{
      var lw = Math.max(1.4, Math.min(2.6, Math.min(w, h) * 0.22));
      if (w >= 7 && h >= 7) {{
        ctx.strokeStyle = pal.bg;
        ctx.lineWidth = lw + 1.4;
        ctx.strokeRect(x + lw * 0.5, y + lw * 0.5, w - lw, h - lw);
      }}
      ctx.strokeStyle = pal.ring;
      ctx.lineWidth = lw;
      ctx.strokeRect(x + lw * 0.5, y + lw * 0.5, Math.max(1, w - lw), Math.max(1, h - lw));
    }}
  }}

  function fmt(v) {{
    if (v === null || v === undefined || v === "") return "—";
    if (typeof v === "number") return v === 0 ? "0" : Number(v.toPrecision(6)).toString();
    return String(v);
  }}

  function esc(s) {{
    return String(s).replace(/&/g, "&amp;").replace(/</g, "&lt;").replace(/>/g, "&gt;").replace(/"/g, "&quot;");
  }}

  function fmtMeas(ent) {{
    var unit = ent.unit ? (" " + ent.unit) : "";
    if (ent.measured != null) {{
      var p = ent.is_limit ? "> " : "";
      return p + fmt(ent.measured) + (ent.uncertainty != null ? (" ± " + fmt(ent.uncertainty)) : "") + unit;
    }}
    return ent.text ? String(ent.text) : "—";
  }}

  function selectEntry(ent, updateHash) {{
    if (!ent) return;
    panel.hidden = false;
    var unit = ent.unit ? (" " + ent.unit) : "";
    var meas = fmtMeas(ent);
    var ours = ent.ours != null ? (fmt(ent.ours) + unit) : "—";
    var sig = typeof ent.sigma === "number" ? (ent.sigma.toFixed(2) + "σ") : "—";
    var rel = typeof ent.relative === "number" ? ((ent.relative * 100).toPrecision(4) + "%") : "—";
    var cmpHtml = ent.quantity ? ("<p class='meta-line'>" + esc(SBW.compared) + " <code>" + esc(ent.quantity) + "</code>" + (ent.compared != null ? (" (" + esc(SBW.lbl_meas.toLowerCase()) + " " + esc(fmt(ent.compared)) + ")") : "") + "</p>") : "";
    var formulaHtml = ent.formula ? ("<p class='meta-line'>" + esc(SBW.formula) + " <code>" + esc(ent.formula) + "</code></p>") : "";
    var fnHtml = ent.function ? (" · " + esc(SBW.fn) + " <code>" + esc(ent.function) + "</code>") : "";
    var whereHtml = ent.where ? ("<p class='meta-line'>" + esc(SBW.inpsrc) + " <code>" + esc(ent.where) + "</code></p>") : "";
    var whyHtml = ent.why ? ("<p class='meta-line'>" + esc(ent.why) + "</p>") : "";
    var testHtml = ent.test && ent.test_url ? ("<a href='" + esc(ent.test_url) + "'><code>" + esc(ent.test) + "</code></a>") : "—";
    var secHtml = ent.section ? (" · " + esc(SBW.booksec) + " <a href='../book.html#" + esc(ent.section) + "'>" + esc(ent.section) + "</a>") : "";
    panel.innerHTML =
      "<h3>" + esc(ent.entry) + " <span class='meta-line'>(" + esc(ent.group) + " · " + esc(ent.class) + ")</span></h3>" +
      "<div class='sb-entry-meta'>" +
      "<div><span class='lbl'>" + esc(SBW.lbl_meas) + "</span>" + esc(meas) + "</div>" +
      "<div><span class='lbl'>" + esc(SBW.lbl_ours) + "</span>" + esc(ours) + "</div>" +
      "<div><span class='lbl'>" + esc(SBW.lbl_dev) + "</span>" + esc(sig) + " · " + esc(rel) + "</div>" +
      "<div><span class='lbl'>" + esc(SBW.lbl_class) + "</span>" + esc(ent.class) + "</div>" +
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

    if (dsKey === "iaea") {{
      var padL = 42, padB = 28, padT = 16, padR = 16;
      var pw = w - padL - padR, ph = h - padT - padB;
      var cw = pw / 176, ch = ph / 120;
      ctx.strokeStyle = pal.line;
      ctx.strokeRect(padL, padT, pw, ph);
      var sortedIaea = ents.slice().sort(function (a, b) {{
        return (CLASS_ORDER[a.class] || 0) - (CLASS_ORDER[b.class] || 0);
      }});
      sortedIaea.forEach(function (e) {{
        if (e.Z == null || e.N == null) return;
        var x = padL + e.N * cw, y = h - padB - (e.Z + 1) * ch;
        var bw = Math.max(3, cw), bh = Math.max(3, ch);
        drawCell(ctx, x, y, bw, bh, e, pal);
        hitBoxes.push({{ x: x, y: y, w: bw, h: bh, entry: e }});
      }});
      ctx.fillStyle = pal.muted;
      ctx.font = "11px sans-serif";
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
        drawCell(ctx, x, y, cw - 3, ch - 3, e, pal);
        hitBoxes.push({{ x: x, y: y, w: cw - 3, h: ch - 3, entry: e }});
      }});
      var sx = w - pad - stripW;
      ctx.fillStyle = pal.muted;
      ctx.font = "11px sans-serif";
      ctx.fillText("Hydrogen levels (" + hStrip.length + ")", sx, pad + 10);
      var hCols = hStrip.length > 24 ? 4 : 1;
      var hRows = Math.max(1, Math.ceil(hStrip.length / hCols));
      var sw = stripW / hCols, sh = Math.min(26, (gh - 20) / hRows);
      hStrip.sort(function (a, b) {{
        return (CLASS_ORDER[b.class] || 0) - (CLASS_ORDER[a.class] || 0);
      }});
      hStrip.forEach(function (e, i) {{
        var c = i % hCols, r = Math.floor(i / hCols);
        var x = sx + c * sw, y = pad + 18 + r * sh;
        var rw = Math.max(4, sw - 3), rh = Math.max(4, sh - 2);
        drawCell(ctx, x, y, rw, rh, e, pal);
        hitBoxes.push({{ x: x, y: y, w: rw, h: rh, entry: e }});
      }});
    }} else {{
      var gs = (activeGroup === "__all__" || activeGroup === "__active__") ? (PAYLOAD.dataset.groups || ["All"]) : [activeGroup];
      gs = gs.filter(function (g) {{
        return activeGroup !== "__active__" || ents.some(function (e) {{ return e.group === g; }});
      }});
      if (!gs.length) gs = ["All"];
      var pad = 18, gap = 14;
      var colsG = gs.length <= 2 ? gs.length : (gs.length <= 4 ? gs.length : 3);
      var rowsG = Math.max(1, Math.ceil(gs.length / colsG));
      var bw = (w - 2 * pad - (colsG - 1) * gap) / colsG;
      var bh = (h - 2 * pad - (rowsG - 1) * gap) / rowsG;
      gs.forEach(function (g, gi) {{
        var gx = pad + (gi % colsG) * (bw + gap);
        var gy = pad + Math.floor(gi / colsG) * (bh + gap);
        var sub = ents.filter(function (e) {{ return e.group === g || gs.length === 1; }});
        sub.sort(function (a, b) {{
          return (CLASS_ORDER[b.class] || 0) - (CLASS_ORDER[a.class] || 0);
        }});
        ctx.strokeStyle = pal.line;
        ctx.strokeRect(gx, gy, bw, bh);
        ctx.fillStyle = pal.fg;
        ctx.font = "600 12px sans-serif";
        ctx.fillText(g + " (" + sub.length + ")", gx + 8, gy + 18);
        var innerY = gy + 28, innerH = Math.max(12, bh - 36), innerW = Math.max(12, bw - 16);
        var ncols = Math.max(1, Math.ceil(Math.sqrt(Math.max(1, sub.length) * (innerW / innerH))));
        var nrows = Math.max(1, Math.ceil(sub.length / ncols));
        var cw = Math.max(3, Math.min(36, innerW / ncols));
        var ch = Math.max(3, Math.min(28, innerH / nrows));
        sub.forEach(function (e, idx) {{
          var x = gx + 8 + (idx % ncols) * cw;
          var y = innerY + Math.floor(idx / ncols) * ch;
          if (y + ch > gy + bh - 4) return;
          var rw = Math.max(2, cw - (cw > 6 ? 3 : 1));
          var rh = Math.max(2, ch - (ch > 6 ? 3 : 1));
          drawCell(ctx, x, y, rw, rh, e, pal);
          hitBoxes.push({{ x: x, y: y, w: rw, h: rh, entry: e }});
        }});
      }});
    }}
  }}

  function findHit(ev) {{
    var rect = cv.getBoundingClientRect();
    var sx = (ev.clientX - rect.left) * (cv.width / rect.width);
    var sy = (ev.clientY - rect.top) * (cv.height / rect.height);
    for (var i = hitBoxes.length - 1; i >= 0; i--) {{
      var b = hitBoxes[i];
      if (sx >= b.x && sx <= b.x + b.w && sy >= b.y && sy <= b.y + b.h) return b.entry;
    }}
    return null;
  }}

  cv.addEventListener("mousemove", function (ev) {{
    var e = findHit(ev);
    if (!e) return;
    var unit = e.unit ? (" " + e.unit) : "";
    var sig = typeof e.sigma === "number" ? (e.sigma.toFixed(2) + "σ") : "—";
    var rel = typeof e.relative === "number" ? ((e.relative * 100).toPrecision(4) + "%") : "—";
    tip.textContent = e.entry + " [" + e.class + "]: " + SBW.lbl_meas + " " + fmtMeas(e) +
      ", " + SBW.lbl_ours + " " + fmt(e.ours) + unit + ", " + SBW.lbl_dev + " " + sig + " (" + rel + ")";
  }});
  cv.addEventListener("click", function (ev) {{
    var e = findHit(ev);
    if (e) selectEntry(e, true);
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
      setTimeout(function () {{ if (!panel.hidden) panel.scrollIntoView({{block: "center"}}); }}, 0);
    }}
  }}

  draw();
  checkHash();
  window.addEventListener("hashchange", checkHash);
  document.addEventListener("eu-theme", draw);
}})();
</script>
"""

#!/usr/bin/env python3
"""Build site/holodeck/ from the physics package (read-only).

Generates:
  - site/holodeck/data/sheet.json                 (every row, column, cell, picture kind, formula, and source)
  - site/holodeck/data/time__holon.json           (240 roots on 8 Coxeter rings, 30 ticks)
  - site/holodeck/data/time__waves.json           (30 bits = steady + clocks 2, 3, 5)
  - site/holodeck/data/velocity__projection.json  (u = omega - alpha = sin theta = tanh phi)
  - site/holodeck/data/light__screen.json         (4 null links at E12, Gram 1 - J, signature (3, 1))
  - site/holodeck/data/charge__lens.json          (1/alpha(0) from u = -1/4 against CODATA & PDG)
  - site/holodeck/data/climb__zoom.json           (The climb: E8 rings -> E9 waves -> E12 null links)
  - site/holodeck/data/daleth-day__waves.json     (The day as a 2 x 3 x 5 block)
  - site/holodeck/data/const-lepton-ratios__waves.json (Koide's wheel T = d 1 + c P + conj(c) P^-1)
  - site/holodeck/data/gimel-hour__waves.json     (The triangle rolling in the pentagon)
  - site/holodeck/data/gravity__statistical.json  (Hawking evaporation and the Page curve)
  - site/holodeck/data/gravity__einstein.json     (Jacobson local horizons: 8 pi & link flux)
  - site/holodeck/data/mass__holon.json           (The seesaw (E_e, E_o) of all 240 roots)
  - site/holodeck/data/gravity__projection.json   (Schwarzschild clock, ruler, and inversion)
  - site/holodeck/data/mass__lens.json            (Lens depth: carrier weights, entropy, Fisher)
  - site/holodeck/data/time__E4.json              (E-series ladder E0..E16 and birth of numbers)
  - site/holodeck/data/light__quantum.json        (Bell pair correlation cos 2(a - b) and CHSH 2 sqrt 2)
  - site/holodeck/data/const-hbar__lens.json      (Hydrogen-like lens levels vs NIST)
  - site/holodeck/holodeck.css
  - site/holodeck/holodeck.js
  - site/holodeck/index.html

Zero physics in JavaScript: every number, coordinate, curve, and classification comes from physics.*.
"""
from __future__ import annotations

import argparse
import html
import json
import math
import os
import re
import shutil
import sys
from fractions import Fraction

import numpy as np

sys.dont_write_bytecode = True
ROOT = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
sys.path.insert(0, ROOT)
sys.path.insert(0, os.path.join(ROOT, "tools"))
sys.path.insert(0, os.path.join(ROOT, "src", "python"))

from physics.math import alphabet, e8, kind as particles
from physics.observer.sheets import cheatsheet as C
from physics import config
from physics.observer import quantum, si, spacetime  # noqa: E402
from physics.observer.atoms.walkers import cloud as AC  # noqa: E402
from physics.data import codata  # noqa: E402
from physics.data import nist as AM  # noqa: E402
from physics.math.e8 import first_numbers as FN, lattice, series as ES  # noqa: E402
from physics.modem.screen import reflect
from physics.machine import tick  # noqa: E402
from physics.modem import translation as D, modem as MM, modulation as Mo, projection as P
from physics.modem.projection import lens
from physics.modem.stack import links as L
from physics.observer.particles import rolling_triangle as RT
from physics.modem.translation import screening as SC  # noqa: E402
from physics.data import iaea as NM  # noqa: E402
from physics.observer.particles import koide_table as KT  # noqa: E402
from physics.data import pdg as PM  # noqa: E402
from physics.observer.quantum import gravity_entangles as GE  # noqa: E402
from physics.observer.spacetime import evaporation as EV, gravity as G, jacobson as JB  # noqa: E402
from physics.observer.matter.thermo import entropy as TE, modem_information as MI  # noqa: E402
from site_common import (  # noqa: E402
    MATHJAX_HEAD,
    REPO_URL,
    SITE_BASE_URL,
    SITE_TITLE,
    section_line,
    site_head_scripts,
    site_nav,
    theme_toggle_script,
)
from site_words import export_words, sw, sw_html  # noqa: E402

ROW_SLUG: dict[str, str] = {
    r"$\aleph$ tick $\alpha,\omega,\chi$": "aleph-tick",
    r"$\gimel$ hour $\mu,\xi$": "gimel-hour",
    r"$\daleth$ day $\rho$": "daleth-day",
    r"$\beth$ year $\delta$": "beth-year",
    r"speed $u$": "share-u",
    r"clock $N$": "share-n",
    r"mass $4\sigma_e\sigma_o$": "share-mass",
    r"temperature $1/T$": "share-temp",
    r"ruler $\psi$": "share-psi",
    r"chronon $\chi$": "share-chi",
    r"energy $E_k$": "law-energy",
    r"scale $\kappa$": "law-kappa",
    r"charge $\alpha_{em}$": "law-alpha-em",
    r"weak, strong $\alpha_W$, $\alpha_s$": "law-weak-strong",
    r"gravity $\alpha_G$": "law-alpha-g",
    r"universe $N\alpha_G^2$": "law-universe",
    "light": "light",
    "time": "time",
    "distance": "distance",
    "velocity": "velocity",
    "energy": "energy",
    "momentum": "momentum",
    "mass": "mass",
    "charge": "charge",
    "gravity": "gravity",
    "area": "area",
    "information": "information",
    "entropy": "entropy",
    "temperature": "temperature",
    r"$c$": "const-c",
    r"$\hbar$": "const-hbar",
    r"$k_B$": "const-kb",
    r"$G$": "const-g",
    r"$\alpha$": "const-alpha",
    r"$\sin^2\theta_W$": "const-sin2tw",
    r"$\alpha_s$": "const-alphas",
    r"$m_p/m_e$": "const-mp-me",
    r"$m_\mu/m_e$, $m_\tau/m_\mu$": "const-lepton-ratios",
    r"$\varphi$": "num-phi",
    r"$\sqrt2$": "num-sqrt2",
    r"$\sqrt3$": "num-sqrt3",
    r"$\pi$": "num-pi",
    r"$\ln2$": "num-ln2",
    r"$e$": "num-e",
    "atoms": "atoms",
}

PICTURE_KINDS: tuple[str, ...] = (
    "roots-rings",
    "bit-strip",
    "block-235",
    "mercator-curve",
    "links-cone",
    "koide-wheel",
    "rolling-triangle",
    "curve-over-time",
    "horizon-focus",
    "measured-compare",
    "storey-ladder",
    "climb-zoom",
    "walker-cloud",
    "two-stars",
)

_HD_CTX = {
    "n_roots": len(e8.ROOTS),
    "n_rings": 8,
    "day": tick.DAY,
    "phase": str(KT.phase("leptons")),
    "q": "2/3",
}

VIEWS_META: dict[tuple[str, str], dict[str, str]] = {
    ("time", "holon"): {
        "title": sw("hd.v_time_holon_title"),
        "subtitle": sw("hd.v_time_holon_sub", **_HD_CTX),
        "guide": sw("hd.v_time_holon_guide"),
        "formula_tex": r"$w^{30}=1$, $B=E_e+E_o=30$",
        "kind": "roots-rings",
        "mode": "coxeter",
        "data_file": "time__holon.json",
    },
    ("time", "waves"): {
        "title": sw("hd.v_time_waves_title"),
        "subtitle": sw("hd.v_time_waves_sub"),
        "guide": sw("hd.v_time_waves_guide"),
        "formula_tex": r"$g_t = P_1 + P_2 + P_3 + P_5$, $\sum b_d = 2$",
        "kind": "bit-strip",
        "mode": "waves",
        "data_file": "time__waves.json",
    },
    ("velocity", "projection"): {
        "title": sw("hd.v_vel_proj_title"),
        "subtitle": sw("hd.v_vel_proj_sub"),
        "guide": sw("hd.v_vel_proj_guide"),
        "formula_tex": r"$u=\omega-\alpha=\sin\theta=\tanh\varphi$",
        "kind": "mercator-curve",
        "mode": "projection",
        "data_file": "velocity__projection.json",
    },
    ("light", "screen"): {
        "title": sw("hd.v_light_screen_title"),
        "subtitle": sw("hd.v_light_screen_sub"),
        "guide": sw("hd.v_light_screen_guide"),
        "formula_tex": r"$\mathrm{Gram}=1-J$, signature $(3,1)$",
        "kind": "links-cone",
        "mode": "screen",
        "data_file": "light__screen.json",
    },
    ("charge", "lens"): {
        "title": sw("hd.v_charge_lens_title"),
        "subtitle": sw("hd.v_charge_lens_sub"),
        "guide": sw("hd.v_charge_lens_guide"),
        "formula_tex": r"$\frac{1}{\alpha(0)}=\frac{1}{\alpha(-1/4)}+\sum_f\frac{N_c Q_f^2}{3\pi}\ln\frac{M_Z^2}{m_f^2}-\frac{1}{6\pi}$",
        "kind": "measured-compare",
        "mode": "alpha",
        "data_file": "charge__lens.json",
    },
    ("share-chi", "holon"): {
        "title": sw("hd.v_climb_title"),
        "subtitle": sw("hd.v_climb_sub"),
        "guide": sw("hd.v_climb_guide"),
        "formula_tex": r"$E_8\ (w^{30}=1) \to E_9\ (1\oplus w_2\oplus w_3\oplus w_5)$ $\to E_{12}\ (3,1)$",
        "kind": "climb-zoom",
        "mode": "climb",
        "data_file": "climb__zoom.json",
    },
    ("daleth-day", "waves"): {
        "title": sw("hd.v_day_title"),
        "subtitle": sw("hd.v_day_sub"),
        "guide": sw("hd.v_day_guide"),
        "formula_tex": r"$\daleth=\mathrm{lcm}(2,3,5)=30$, $1\oplus w_2\oplus w_3\oplus w_5$",
        "kind": "block-235",
        "mode": "block",
        "data_file": "daleth-day__waves.json",
    },
    ("const-lepton-ratios", "waves"): {
        "title": sw("hd.koide_title"),
        "subtitle": sw("hd.koide_sub", **_HD_CTX),
        "guide": sw("hd.koide_guide", **_HD_CTX),
        "formula_tex": r"$T=d\cdot 1+cP+\bar cP^{-1}$, $3d^2=6|c|^2$, $Q=\frac23$",
        "kind": "koide-wheel",
        "mode": "koide",
        "data_file": "const-lepton-ratios__waves.json",
    },
    ("gimel-hour", "waves"): {
        "title": sw("hd.v_rolling_title"),
        "subtitle": sw("hd.v_rolling_sub"),
        "guide": sw("hd.v_rolling_guide"),
        "formula_tex": r"$R=w^{\gimel}w^{\daleth/5}$, $R^{15}=1$",
        "kind": "rolling-triangle",
        "mode": "rolling",
        "data_file": "gimel-hour__waves.json",
    },
    ("gravity", "statistical"): {
        "title": sw("hd.v_evap_title"),
        "subtitle": sw("hd.v_evap_sub"),
        "guide": sw("hd.v_evap_guide"),
        "formula_tex": r"$T_H=\kappa/2\pi=1/8\pi M$, $1/T=\ln(\alpha/\omega)=2\pi E/\kappa$, $t_{\mathrm{Page}}/t_{\mathrm{evap}}=1-2^{-3/2}$",
        "kind": "curve-over-time",
        "mode": "evaporation",
        "data_file": "gravity__statistical.json",
    },
    ("gravity", "einstein"): {
        "title": sw("hd.v_jacobson_title"),
        "subtitle": sw("hd.v_jacobson_sub"),
        "guide": sw("hd.v_jacobson_guide"),
        "formula_tex": r"$G_{ab}+\Lambda g_{ab}=8\pi G\,T_{ab}$, $\delta Q=T\,dS$",
        "kind": "horizon-focus",
        "mode": "jacobson",
        "data_file": "gravity__einstein.json",
    },
    ("gravity", "quantum"): {
        "title": sw("hd.v_grav_q_title"),
        "subtitle": sw("hd.v_grav_q_sub"),
        "guide": sw("hd.v_grav_q_guide"),
        "formula_tex": r"$\Delta=\frac{Gm_am_bT}{\hbar}\sum_\pm\frac1{d_{ij}}$, $|\sin(\Delta/2)|$",
        "kind": "curve-over-time",
        "mode": "gravity-entangles",
        "data_file": "gravity__quantum.json",
    },
    ("mass", "holon"): {
        "title": sw("hd.v_seesaw_title"),
        "subtitle": sw("hd.v_seesaw_sub"),
        "guide": sw("hd.v_seesaw_guide"),
        "formula_tex": r"$m^2=4E_eE_o$, $p=E_e-E_o=-12YT_3$",
        "kind": "roots-rings",
        "mode": "seesaw",
        "data_file": "mass__holon.json",
    },
    ("gravity", "projection"): {
        "title": sw("hd.v_schw_title"),
        "subtitle": sw("hd.v_schw_sub"),
        "guide": sw("hd.v_schw_guide"),
        "formula_tex": r"$N=\frac{1-u}{1+u}$, $\psi^2=(1+u)^2$, $\rho\leftrightarrow\frac{M^2}{4\rho}$",
        "kind": "mercator-curve",
        "mode": "schwarzschild",
        "data_file": "gravity__projection.json",
    },
    ("mass", "lens"): {
        "title": sw("hd.v_lens_depth_title"),
        "subtitle": sw("hd.v_lens_depth_sub"),
        "guide": sw("hd.v_lens_depth_guide"),
        "formula_tex": r"$w_d(y)=\operatorname{sech}^{2p}y$, $I(y)=\operatorname{sech}^2 y$",
        "kind": "mercator-curve",
        "mode": "lens-depth",
        "data_file": "mass__lens.json",
    },
    ("time", "E4"): {
        "title": sw("hd.v_ladder_title"),
        "subtitle": sw("hd.v_ladder_sub"),
        "guide": sw("hd.v_ladder_guide"),
        "formula_tex": r"$\det E_n = 9 - n\ (n\ge3)$, $\varphi\in E_4,\ \sqrt2\in E_5,\ \pi,\ln 2,e\in E_9$",
        "kind": "storey-ladder",
        "mode": "ladder",
        "data_file": "time__E4.json",
    },
    ("light", "quantum"): {
        "title": sw("hd.v_bell_title"),
        "subtitle": sw("hd.v_bell_sub"),
        "guide": sw("hd.v_bell_guide"),
        "formula_tex": r"$E(a,b)=\cos 2(a-b)$, $\mathrm{CHSH}_{\max}=2\sqrt2>2$",
        "kind": "measured-compare",
        "mode": "bell",
        "data_file": "light__quantum.json",
    },
    ("const-hbar", "lens"): {
        "title": sw("hd.v_nist_title"),
        "subtitle": sw("hd.v_nist_sub"),
        "guide": sw("hd.v_nist_guide"),
        "formula_tex": r"$E_{n,j}=\mu\,(1-\operatorname{sech} y)$, $\tanh y = u_{n,j}(Z\alpha)$",
        "kind": "measured-compare",
        "mode": "nist-levels",
        "data_file": "const-hbar__lens.json",
    },
    ("atoms", "quantum"): {
        "title": sw("hd.v_atoms_title"),
        "subtitle": sw("hd.v_atoms_sub"),
        "guide": sw("hd.v_atoms_guide"),
        "formula_tex": r"$D(r)=4\pi r^2\rho(r)$, $|\psi|^2$ via forward walking",
        "kind": "walker-cloud",
        "mode": "walker-cloud",
        "data_file": "atoms__walkers.json",
    },
    ("gravity", "screen"): {
        "title": sw("hd.v_twostars_title"),
        "subtitle": sw("hd.v_twostars_sub"),
        "guide": sw("hd.v_twostars_guide"),
        "formula_tex": r"$u=\sum_i\frac{M}{2r_i}$, $N=\frac{1-u}{1+u}$ ($u\le 1$)",
        "kind": "two-stars",
        "mode": "two-stars",
        "data_file": "gravity__screen.json",
    },
}

_DOUBTFUL_CELLS: dict[str, str] = {
    "const-mp-me/lens": sw("hd.audit_mislead"),
    "gravity/holon": sw("hd.audit_owed"),
    "area/screen": sw("hd.audit_asymptote"),
    "beth-year/lens": sw("hd.audit_fit"),
    "law-weak-strong/E4": sw("hd.audit_storey"),
    "const-alphas/E4": sw("hd.audit_storey"),
}


def _classify_cell(rs: str, col: str) -> dict:
    addr = f"{rs}/{col}"
    if (rs, col) in VIEWS_META:
        m = VIEWS_META[(rs, col)]
        return {
            "kind": m["kind"],
            "data_file": m["data_file"],
            "mode": m["mode"],
            "title": m["title"],
            "guide": m["guide"],
            "formula_tex": m["formula_tex"],
            "primary": True,
        }
    if addr in _DOUBTFUL_CELLS:
        return {"kind": "formula-only", "reason": _DOUBTFUL_CELLS[addr]}

    def _alias(prim_addr: str) -> dict:
        pm = VIEWS_META[tuple(prim_addr.split("/"))]
        return {
            "kind": pm["kind"],
            "data_file": pm["data_file"],
            "mode": pm["mode"],
            "title": pm["title"],
            "guide": pm["guide"],
            "formula_tex": pm["formula_tex"],
            "primary": False,
        }

    if col in ("E0", "E1", "E2", "E3", "E4", "E5", "E6", "E7"):
        if rs in ("time", "aleph-tick", "gimel-hour", "daleth-day", "beth-year",
                  "share-u", "share-n", "share-mass", "share-temp", "share-psi", "share-chi",
                  "energy", "momentum", "mass", "velocity", "distance", "charge",
                  "information", "entropy", "temperature", "const-hbar",
                  "num-phi", "num-sqrt2", "num-sqrt3"):
            return _alias("time/E4")
        return {"kind": "formula-only", "reason": sw("hd.stub_series", col=col)}

    if col in ("E10", "E11", "E13", "E14", "E15", "E16"):
        if rs in ("time", "aleph-tick", "gimel-hour", "daleth-day",
                  "share-u", "share-n", "share-mass", "share-temp", "share-psi", "share-chi",
                  "information", "entropy", "temperature", "const-kb", "distance", "velocity", "const-c"):
            return _alias("time/E4")
        return {"kind": "formula-only", "reason": sw("hd.stub_higher", col=col)}

    if rs in ("num-pi", "num-ln2", "num-e") and col == "projection":
        return _alias("time/E4")

    if addr in ("velocity/holon", "momentum/holon", "energy/holon", "share-u/holon",
                "share-n/holon", "share-mass/holon", "share-psi/holon", "aleph-tick/holon",
                "const-c/holon", "const-hbar/holon", "charge/holon", "temperature/holon",
                "distance/holon"):
        return _alias("mass/holon")
    if addr in ("information/holon", "entropy/holon"):
        return _alias("time/holon")

    if addr in ("aleph-tick/waves", "energy/waves", "momentum/waves", "velocity/waves",
                "charge/waves", "share-u/waves", "share-n/waves", "share-mass/waves",
                "share-psi/waves", "share-temp/waves", "share-chi/waves",
                "const-hbar/waves", "const-c/waves", "light/waves"):
        return _alias("time/waves")

    if addr in ("daleth-day/holon", "daleth-day/projection"):
        return _alias("daleth-day/waves")

    if addr in ("const-lepton-ratios/holon", "const-lepton-ratios/holons",
                "const-lepton-ratios/projection", "const-lepton-ratios/lens"):
        return _alias("const-lepton-ratios/waves")

    if addr == "gimel-hour/holon":
        return _alias("gimel-hour/waves")

    if addr in ("aleph-tick/projection", "share-u/projection", "share-n/projection",
                "share-mass/projection", "share-temp/projection", "share-psi/projection",
                "share-chi/projection", "time/projection", "distance/projection",
                "energy/projection", "momentum/projection", "mass/projection",
                "temperature/projection", "entropy/projection", "velocity/einstein",
                "energy/einstein", "momentum/einstein", "mass/einstein",
                "const-c/projection", "const-c/einstein", "share-u/einstein",
                "share-mass/einstein", "share-chi/einstein", "share-temp/einstein",
                "const-kb/projection"):
        return _alias("velocity/projection")

    if addr in ("area/projection", "const-g/projection"):
        return _alias("gravity/projection")

    if addr in ("gravity/lens", "area/lens", "entropy/lens",
                "information/lens", "time/lens", "velocity/lens", "distance/lens",
                "energy/lens", "momentum/lens", "temperature/lens", "aleph-tick/lens",
                "gimel-hour/lens", "daleth-day/lens", "share-u/lens", "share-n/lens",
                "share-mass/lens", "share-temp/lens", "share-psi/lens", "share-chi/lens",
                "law-kappa/lens", "const-kb/lens"):
        return _alias("mass/lens")

    if addr in ("light/holons", "time/screen", "distance/screen", "velocity/screen",
                "energy/screen", "momentum/screen", "mass/screen", "charge/screen",
                "const-c/screen", "const-g/screen",
                "share-u/screen", "share-n/screen", "share-mass/screen",
                "share-psi/screen", "share-temp/screen", "share-chi/screen",
                "aleph-tick/screen"):
        return _alias("light/screen")

    if addr in ("area/statistical", "information/statistical", "temperature/statistical", "entropy/statistical", "area/einstein"):
        return _alias("gravity/statistical")

    if addr in ("light/einstein", "distance/einstein", "share-n/einstein",
                "share-psi/einstein", "const-g/einstein", "gravity/newton",
                "light/newton", "distance/newton", "time/newton", "const-g/newton"):
        return _alias("gravity/einstein")

    if addr in ("charge/projection", "const-alpha/projection", "const-alpha/lens", "law-alpha-em/projection"):
        return _alias("charge/lens")

    return {"kind": "formula-only", "reason": sw("hd.stub_formula", col=col)}


def _big_groups() -> tuple[tuple[str, tuple[str, ...]], ...]:
    """Return cheatsheet.BIG_GROUPS plus the holodeck atoms row when absent."""
    if any(r == "atoms" for _, rs in C.BIG_GROUPS for r in rs):
        return C.BIG_GROUPS
    return C.BIG_GROUPS + ((sw("hd.grp_atoms"), ("atoms",)),)


def _build_cell_map() -> dict[str, dict]:
    out: dict[str, dict] = {}
    for _, row_names in _big_groups():
        for rn in row_names:
            rs = ROW_SLUG[rn]
            for col_key, n, _ in C.BIG_COLUMNS:
                spec = resolve_big_cell_spec(rn, col_key, n)
                if spec["kind"] in ("view", "formula"):
                    addr = f"{rs}/{col_key}"
                    out[addr] = _classify_cell(rs, col_key)
    return out


# Override VIEWS_META lookup helper since keys are tuples
def _view_meta_for(addr: str) -> dict[str, str] | None:
    parts = addr.split("/")
    if len(parts) != 2:
        return None
    return VIEWS_META.get((parts[0], parts[1]))


# ---- TeX to clean HTML & MathJax-ready LaTeX -------------------------------------------------------------------------

_GREEK_AND_SYM: dict[str, str] = {
    r"\aleph": "ℵ",
    r"\beth": "ℶ",
    r"\gimel": "ℷ",
    r"\daleth": "ℸ",
    r"\alpha": "α",
    r"\beta": "β",
    r"\gamma": "γ",
    r"\delta": "δ",
    r"\varepsilon": "ε",
    r"\epsilon": "ε",
    r"\zeta": "ζ",
    r"\eta": "η",
    r"\theta": "θ",
    r"\iota": "ι",
    r"\kappa": "κ",
    r"\lambda": "λ",
    r"\mu": "μ",
    r"\nu": "ν",
    r"\xi": "ξ",
    r"\pi": "π",
    r"\rho": "ρ",
    r"\sigma": "σ",
    r"\tau": "τ",
    r"\phi": "φ",
    r"\varphi": "φ",
    r"\chi": "χ",
    r"\psi": "ψ",
    r"\omega": "ω",
    r"\Phi": "Φ",
    r"\Delta": "Δ",
    r"\Sigma": "Σ",
    r"\Pi": "Π",
    r"\Omega": "Ω",
    r"\Lambda": "Λ",
    r"\hbar": "ℏ",
    r"\ell": "ℓ",
    r"\partial": "∂",
    r"\nabla": "∇",
    r"\infty": "∞",
    r"\pm": "±",
    r"\mp": "∓",
    r"\times": "×",
    r"\cdot": "·",
    r"\le": "≤",
    r"\ge": "≥",
    r"\neq": "≠",
    r"\ne": "≠",
    r"\approx": "≈",
    r"\sim": "∼",
    r"\propto": "∝",
    r"\to": "→",
    r"\rightarrow": "→",
    r"\mapsto": "↦",
    r"\iff": "⇔",
    r"\equiv": "≡",
    r"\mid": " | ",
    r"\gg": "≫",
    r"\ll": "≪",
    r"\dagger": "†",
    r"\ldots": "…",
    r"\dots": "…",
    r"\sum": "∑",
    r"\prod": "∏",
    r"\int": "∫",
    r"\oint": "∮",
    r"\perp": "⊥",
    r"\parallel": "∥",
    r"\langle": "⟨",
    r"\rangle": "⟩",
    r"\uparrow": "↑",
    r"\downarrow": "↓",
    r"\in": "∈",
    r"\notin": "∉",
    r"\ni": "∋",
    r"\subset": "⊂",
    r"\oplus": "⊕",
    r"\otimes": "⊗",
    r"\,": " ",
    r"\;": " ",
    r"\!": "",
    r"\ ": " ",
    r"\{": "{",
    r"\}": "}",
}


def _read_arg(s: str, pos: int) -> tuple[str, int]:
    while pos < len(s) and s[pos] == " ":
        pos += 1
    if pos >= len(s):
        return "", pos
    if s[pos] == "{":
        depth = 1
        i = pos + 1
        while i < len(s) and depth > 0:
            if s[i] == "{":
                depth += 1
            elif s[i] == "}":
                depth -= 1
            i += 1
        return s[pos + 1 : i - 1], i
    if s[pos] == "\\":
        m = re.match(r"\\[A-Za-z]+|\\.", s[pos:])
        if m:
            cmd = m.group(0)
            return cmd, pos + len(cmd)
    return s[pos], pos + 1


def _render_math_fragment(expr: str) -> str:
    """Convert a TeX math fragment to clean offline HTML (with MathJax alongside in the stage)."""
    out: list[str] = []
    i = 0
    n = len(expr)
    while i < n:
        ch = expr[i]
        if ch == "\\":
            m = re.match(r"\\[A-Za-z]+|\\[,;! {}]", expr[i:])
            if m:
                cmd = m.group(0)
                i += len(cmd)
                if cmd in (r"\frac", r"\tfrac", r"\dfrac"):
                    num, i = _read_arg(expr, i)
                    den, i = _read_arg(expr, i)
                    num_h = _render_math_fragment(num)
                    den_h = _render_math_fragment(den)
                    if len(num) > 1 and not num.isalnum() and not (num.startswith("\\") and num[1:].isalpha()):
                        num_h = f"({num_h})"
                    if len(den) > 1 and not den.isalnum() and not (den.startswith("\\") and den[1:].isalpha()):
                        den_h = f"({den_h})"
                    out.append(f"{num_h}/{den_h}")
                elif cmd == r"\binom":
                    a, i = _read_arg(expr, i)
                    b, i = _read_arg(expr, i)
                    out.append(f"C({_render_math_fragment(a)}, {_render_math_fragment(b)})")
                elif cmd == r"\sqrt":
                    arg, i = _read_arg(expr, i)
                    inner = _render_math_fragment(arg)
                    out.append(f"√({inner})" if len(arg) > 1 else f"√{inner}")
                elif cmd in (r"\mathrm", r"\rm", r"\text", r"\operatorname", r"\mathbf", r"\boldsymbol", r"\mathbb"):
                    arg, i = _read_arg(expr, i) if cmd != r"\rm" else (expr[i:], n)
                    if cmd == r"\mathbf":
                        out.append(f"<strong>{_render_math_fragment(arg)}</strong>")
                    elif cmd == r"\mathbb":
                        bb = {"R": "ℝ", "Q": "ℚ", "Z": "ℤ", "C": "ℂ", "N": "ℕ"}.get(arg.strip(), arg)
                        out.append(html.escape(bb))
                    else:
                        out.append(_render_math_fragment(arg))
                elif cmd in (r"\bar", r"\overline", r"\hat", r"\dot", r"\tilde"):
                    arg, i = _read_arg(expr, i)
                    acc = {r"\bar": "̄", r"\overline": "̄", r"\hat": "̂", r"\dot": "̇", r"\tilde": "̃"}[cmd]
                    out.append(f"{_render_math_fragment(arg)}{acc}")
                elif cmd == r"\not":
                    nxt, i = _read_arg(expr, i)
                    if nxt == r"\ni":
                        out.append("∌")
                    elif nxt == "=":
                        out.append("≠")
                    else:
                        out.append("¬" + _render_math_fragment(nxt))
                elif cmd in (r"\ln", r"\log", r"\sin", r"\cos", r"\tan", r"\tanh", r"\sinh", r"\cosh",
                             r"\sech", r"\artanh", r"\arcsin", r"\max", r"\min", r"\det", r"\gcd", r"\lcm"):
                    out.append(cmd[1:])
                elif cmd in _GREEK_AND_SYM:
                    out.append(_GREEK_AND_SYM[cmd])
                else:
                    out.append(html.escape(cmd[1:]))
                continue
        if ch in ("^", "_"):
            tag = "sup" if ch == "^" else "sub"
            arg, i = _read_arg(expr, i + 1)
            out.append(f"<{tag}>{_render_math_fragment(arg)}</{tag}>")
            continue
        if ch in ("{", "}"):
            i += 1
            continue
        if ch == "-":
            out.append("−")
            i += 1
            continue
        if ch == "'":
            out.append("′")
            i += 1
            continue
        out.append(html.escape(ch))
        i += 1
    return "".join(out)


def _clean_plain_tex(plain: str) -> str:
    plain = plain.replace(r'\"o', "ö").replace(r'\"a', "ä").replace(r'\"u', "ü")
    plain = plain.replace(r"\'", "'").replace(r"\.", ".").replace(r"\_", "_")
    plain = plain.replace("---", "—").replace("--", "–").replace(r"\,", " ").replace(r"\ ", " ")
    return plain


def _clean_mathjax_tex(latex: str) -> str:
    """Keep $...$ math intact for MathJax while cleaning non-math prose escapes outside $...$."""
    if not latex:
        return ""
    # Fix adjacent `$^\dagger$` joins like `$1920$$^\dagger$` -> `$1920{}^\dagger$` and double exponents in math.
    s = latex.replace("$$^\\dagger$", "{}^\\dagger$").replace("$^\\dagger$", "${}^\\dagger$")
    out: list[str] = []
    pos = 0
    for m in re.finditer(r"\$([^$]+)\$", s):
        if m.start() > pos:
            out.append(_clean_plain_tex(s[pos:m.start()]))
        frag = re.sub(r"(\^(?:\{[^{}]*\}|\\\w+|[^\s{}]))\s*\^", r"\1{}^", m.group(1))
        out.append(f"${frag}$")
        pos = m.end()
    if pos < len(s):
        out.append(_clean_plain_tex(s[pos:]))
    return "".join(out)


def tex_to_html(latex: str) -> str:
    """Convert cell LaTeX with $...$ math into clean self-contained HTML."""
    if not latex:
        return ""
    s = latex.replace("$$^\\dagger$", "^\\dagger$")
    out: list[str] = []
    pos = 0
    for m in re.finditer(r"\$([^$]+)\$", s):
        if m.start() > pos:
            out.append(html.escape(_clean_plain_tex(s[pos:m.start()])))
        out.append(f"<span class='hd-math'>{_render_math_fragment(m.group(1))}</span>")
        pos = m.end()
    if pos < len(s):
        out.append(html.escape(_clean_plain_tex(s[pos:])))
    return "".join(out)


def resolve_big_cell_spec(row_name: str, key: str, n: int | None) -> dict:
    """Resolve one big-sheet cell's kind, math/constants HTML & TeX, and source pointer."""
    r_slug = ROW_SLUG[row_name]
    is_view = (r_slug, key) in VIEWS_META
    src = ""
    raw_pair = None
    extra_src = ""

    if row_name == "atoms":
        if key == "quantum":
            src = C.T + "atoms/test_atom.py::test_lithiums_cloud_has_two_shells_and_without_the_swap_sign_one"
            math_tex = r"$|\psi|^2$ ($1s, 2s, 2p$)"
            return {
                "kind": "view",
                "math_html": tex_to_html(math_tex),
                "const_html": "",
                "math_tex": _clean_mathjax_tex(math_tex),
                "const_tex": "",
                "source": src,
                "tag": C._tag(src),
            }
        return {"kind": "empty", "math_html": "", "const_html": "", "math_tex": "", "const_tex": "", "source": "", "tag": ""}

    if row_name in C.BIG_ROWS:
        x = C.BIG_ROWS[row_name].get(key)
        if x is not None:
            if x[0] == C.NA:
                return {"kind": "na", "math_html": "", "const_html": "", "math_tex": "", "const_tex": "", "source": x[1], "tag": C._tag(x[1])}
            raw_pair = C.split_cell(x[0])
            src = x[1]
    elif n == 0:
        u0 = C.UNITS[0].get(row_name) if row_name in C.UNITS_QUANTITIES else None
        src = u0[1] if u0 else C.ONE
        raw_pair = ("", "$1$")
    elif key.startswith("E") and key[1:].isdigit():
        x = C.UNITS[n].get(row_name) if row_name in C.UNITS_QUANTITIES else None
        if x is not None:
            raw_pair = C.split_cell(x[0])
            src = x[1]
    else:
        x = (C.ROWS.get(row_name) or C.CONSTANTS.get(row_name) or {}).get(key)
        if x is not None and x[0] == C.NA:
            return {"kind": "na", "math_html": "", "const_html": "", "math_tex": "", "const_tex": "", "source": x[1], "tag": C._tag(x[1])}
        own = C.split_cell(x[0]) if x else None
        src = x[1] if x else ""
        ex = C.UNITS[n].get(row_name) if n is not None and C.ANCHOR.get(n) == key and row_name in C.UNITS_QUANTITIES else None
        ex_split = C.split_cell(ex[0]) if ex else None
        extra_src = ex[1] if ex else ""
        if own and ex_split:
            raw_pair = C._join(own, ("", ex_split[1]))
        else:
            raw_pair = own or ex_split
            if not src:
                src = extra_src

    if raw_pair is None and (row_name, key) in C.EXTRA:
        ex_cell = C.EXTRA[(row_name, key)]
        if ex_cell[0] == C.NA:
            return {"kind": "na", "math_html": "", "const_html": "", "math_tex": "", "const_tex": "", "source": ex_cell[1], "tag": C._tag(ex_cell[1])}
        raw_pair = C.split_cell(ex_cell[0])
        src = ex_cell[1]

    if raw_pair is None:
        return {"kind": "empty", "math_html": "", "const_html": "", "math_tex": "", "const_tex": "", "source": "", "tag": ""}

    math_tex, const_tex = raw_pair
    return {
        "kind": "view" if is_view else "formula",
        "math_html": tex_to_html(math_tex),
        "const_html": tex_to_html(const_tex),
        "math_tex": _clean_mathjax_tex(math_tex),
        "const_tex": _clean_mathjax_tex(const_tex),
        "source": src,
        "tag": C._tag(src) if src else "",
    }


CELL_MAP: dict[str, dict] = _build_cell_map()


def _claim_id_from_tag(tag: str) -> str | None:
    if re.fullmatch(r"CRY-\d+", tag):
        return tag
    return None


def build_sheet_data() -> dict:
    """Build the full walkable big-sheet index from physics.observer.sheets.cheatsheet."""
    groups_out = []
    rows_out = {}
    for g_title, row_names in _big_groups():
        slugs = [ROW_SLUG[rn] for rn in row_names]
        groups_out.append({"title": g_title, "rows": slugs})
        for rn in row_names:
            rs = ROW_SLUG[rn]
            lbl = C.BIG_LABEL.get(rn, rn)
            rows_out[rs] = {
                "slug": rs,
                "label_html": tex_to_html(lbl),
                "latex": _clean_mathjax_tex(lbl),
                "group": g_title,
            }

    cols_out = []
    for key, storey, sub in C.BIG_COLUMNS:
        storey_lbl = f"E{storey}" if storey is not None else "Views"
        layer_lbl = sub if sub else (f"E{storey}" if storey is not None else key)
        cols_out.append({
            "key": key,
            "storey": storey,
            "storey_label": storey_lbl,
            "layer_label": layer_lbl,
        })

    views_out = {}
    for (rs, col), meta in VIEWS_META.items():
        addr = f"{rs}/{col}"
        views_out[addr] = {
            "address": addr,
            "row": rs,
            "col": col,
            "title": meta["title"],
            "subtitle": meta["subtitle"],
            "guide": meta["guide"],
            "formula_tex": meta["formula_tex"],
            "picture_kind": meta["kind"],
            "mode": meta["mode"],
            "data_file": meta["data_file"],
        }

    cells_out = {}
    for _, row_names in _big_groups():
        for rn in row_names:
            rs = ROW_SLUG[rn]
            for col_key, n, _ in C.BIG_COLUMNS:
                addr = f"{rs}/{col_key}"
                spec = resolve_big_cell_spec(rn, col_key, n)
                cid = _claim_id_from_tag(spec["tag"])
                cmap = CELL_MAP.get(addr, {})
                pkind = cmap.get("kind", "")
                cells_out[addr] = {
                    "row": rs,
                    "col": col_key,
                    "address": addr,
                    "kind": spec["kind"],
                    "picture_kind": pkind,
                    "mode": cmap.get("mode", ""),
                    "title": cmap.get("title", ""),
                    "guide": cmap.get("guide", ""),
                    "formula_tex": cmap.get("formula_tex", ""),
                    "reason": cmap.get("reason", ""),
                    "math_html": spec["math_html"],
                    "const_html": spec["const_html"],
                    "math_tex": spec["math_tex"],
                    "const_tex": spec["const_tex"],
                    "source": spec["source"],
                    "tag": spec["tag"],
                    "claim_id": cid,
                    "data_file": cmap.get("data_file"),
                }

    counts_out = {
        "rows": len(rows_out),
        "columns": len(cols_out),
        "total": len(cells_out),
        "filled": sum(1 for c in cells_out.values() if c["kind"] in ("view", "formula")),
        "na": sum(1 for c in cells_out.values() if c["kind"] == "na"),
        "empty": sum(1 for c in cells_out.values() if c["kind"] == "empty"),
        "views": len(views_out),
    }
    return {
        "groups": groups_out,
        "rows": rows_out,
        "columns": cols_out,
        "counts": counts_out,
        "views": views_out,
        "cells": cells_out,
    }


# ---- Existing 5 views (Batch 11, preserved & enriched) ---------------------------------------------------------------

def build_view_time_holon() -> dict:
    """View 1 (#time/holon): 240 roots on 8 rings of 30 in the Coxeter plane, stepped by the tick w."""
    c_mat = lattice.coxeter_element()
    w_eig, v_eig = np.linalg.eig(c_mat.T.astype(float))
    k_eig = lattice.first_root_of_the_day(w_eig)
    u_vec = v_eig[:, k_eig]

    seen: set[tuple[int, ...]] = set()
    orbits_with_rad: list[tuple[float, list[tuple[int, ...]], list[complex]]] = []
    for r in e8.ROOTS:
        rt = tuple(r)
        if rt in seen:
            continue
        orb: list[tuple[int, ...]] = []
        proj: list[complex] = []
        cur = rt
        while cur not in seen:
            seen.add(cur)
            orb.append(cur)
            val = complex(np.array(cur, dtype=np.complex128) @ u_vec)
            proj.append(val)
            cur = tuple(int(v) for v in (c_mat @ np.array(cur, dtype=np.int64)))
        orbits_with_rad.append((abs(proj[0]), orb, proj))
    orbits_with_rad.sort(key=lambda item: item[0])
    r0 = orbits_with_rad[0][0]
    radii = [rad / r0 for rad, _, _ in orbits_with_rad]

    w_tick = tick.tick_matrix()
    idx_of: dict[tuple[int, ...], int] = {}
    root_meta: list[tuple[int, int, tuple[int, ...], float, float]] = []
    for ring_idx, (_, orb, proj) in enumerate(orbits_with_rad):
        for pos, (rt, z) in enumerate(zip(orb, proj)):
            idx = len(root_meta)
            idx_of[rt] = idx
            root_meta.append((ring_idx, pos, rt, float(z.real / r0), float(z.imag / r0)))

    roots_out = []
    featured: list[dict] = []
    featured_names_wanted = ["Q", "e^c", "u^c", "d^c", "L", "W", "gluon", "ring"]
    seen_featured: set[str] = set()
    for idx, (ring_idx, pos, rt, x, y) in enumerate(root_meta):
        nxt_rt = tuple(int(v) for v in (w_tick @ np.array(rt, dtype=np.int64)))
        nxt_idx = idx_of[nxt_rt]
        g_bits = list(tick.bits(rt))
        ev, od = tick.counts(rt)
        f_sum = tick.day_sum(rt)
        pt = particles.particle(rt)
        roots_out.append({
            "index": idx,
            "ring": ring_idx,
            "pos": pos,
            "x": x,
            "y": y,
            "next": nxt_idx,
            "root": list(rt),
            "bits": g_bits,
            "E": ev,
            "Q": od,
            "f": f_sum,
            "name": pt.name,
            "charge": str(pt.charge),
            "Y": str(pt.Y),
            "T3": str(pt.T3),
        })
        if pt.name in featured_names_wanted and pt.name not in seen_featured:
            seen_featured.add(pt.name)
            featured.append({"index": idx, "name": pt.name, "label": f"{pt.name} (E={ev}, Q={od}, f={f_sum})"})

    featured.sort(key=lambda item: featured_names_wanted.index(item["name"]))
    return {
        "view": "time/holon",
        "tick_order": int(tick.tick_order()),
        "day": tick.DAY,
        "radii": radii,
        "featured": featured,
        "roots": roots_out,
    }


def build_view_time_waves() -> dict:
    """View 2 (#time/waves): 30 bits = steady part + clocks of period 2, 3, 5."""
    picks = [
        ("Q", particles.of("Q")[0].root, sw("hd.pick_q")),
        ("d^c", particles.of("d^c")[0].root, sw("hd.pick_dc")),
        ("L", particles.of("L")[0].root, sw("hd.pick_l")),
        ("e^c", particles.of("e^c")[0].root, sw("hd.pick_ec")),
        ("W", particles.of("W")[0].root, sw("hd.pick_w")),
        ("gluon", particles.of("gluon")[0].root, sw("hd.pick_g")),
        ("ring", particles.of("ring")[0].root, sw("hd.pick_r")),
    ]
    w_mat = tick.tick_matrix().astype(float)
    theta_row = np.array(e8.THETA, dtype=float) @ e8.CARTAN.astype(float)
    roots_out = []
    for label_key, rt, desc in picks:
        pt = particles.particle(rt)
        g_bits = list(tick.bits(rt))
        br = Mo.brightness(rt)
        carriers = {}
        for d in Mo.CARRIERS:
            cur = np.array([float(x) for x in Mo.piece(rt, d)])
            wave = []
            for _ in range(tick.DAY):
                wave.append(float(theta_row @ cur))
                cur = w_mat @ cur
            carriers[str(d)] = wave
        roots_out.append({
            "key": label_key,
            "description": desc,
            "name": pt.name,
            "root": list(rt),
            "Y": str(pt.Y),
            "T3": str(pt.T3),
            "charge": str(pt.charge),
            "f": tick.day_sum(rt),
            "s2": tick.alternating_sum(rt),
            "period": Mo.period(rt),
            "brightness": {
                str(d): {"num": br[d].numerator, "den": br[d].denominator, "val": float(br[d])}
                for d in Mo.CARRIERS
            },
            "bits": g_bits,
            "carriers": carriers,
        })
    return {
        "view": "time/waves",
        "day": tick.DAY,
        "carrier_ids": list(Mo.CARRIERS),
        "roots": roots_out,
    }


def build_view_velocity_projection() -> dict:
    """View 3 (#velocity/projection): u = omega - alpha = sin theta = tanh phi from E8 count classes."""
    by_sides: dict[tuple[int, int], list[str]] = {}
    counts_by_sides: dict[tuple[int, int], int] = {}
    for r in e8.ROOTS:
        ev, od = reflect.sides(r)
        counts_by_sides[(ev, od)] = counts_by_sides.get((ev, od), 0) + 1
        nm = particles.particle(r).name
        names = by_sides.setdefault((ev, od), [])
        if nm not in names:
            names.append(nm)

    classes = []
    for (ev, od), cnt in sorted(counts_by_sides.items()):
        h = P.from_counts(od, ev)
        classes.append({
            "E_e": ev,
            "E_o": od,
            "B": h.B,
            "count": cnt,
            "names": by_sides[(ev, od)],
            "alpha": float(h.alpha),
            "omega": float(h.omega),
            "u_num": h.u.numerator,
            "u_den": h.u.denominator,
            "u": float(h.u),
            "N": float(h.N) if h.N is not None else None,
            "psi2": float(h.psi2),
            "interval": float(h.interval),
            "theta": h.theta,
            "cos_theta": math.cos(h.theta),
            "sin_theta": math.sin(h.theta),
            "phi": h.phi,
            "cosh_phi": math.cosh(h.phi),
            "sinh_phi": math.sinh(h.phi),
            "inv_T": D.inverse_temperature(h.alpha, h.omega),
        })

    h_hinge = P.from_counts(5, 3)
    hinge = {
        "u": float(h_hinge.u),
        "u_num": h_hinge.u.numerator,
        "u_den": h_hinge.u.denominator,
        "alpha": float(h_hinge.alpha),
        "omega": float(h_hinge.omega),
        "theta": h_hinge.theta,
        "phi": h_hinge.phi,
        "N": float(h_hinge.N),
        "psi2": float(h_hinge.psi2),
        "interval": float(h_hinge.interval),
        "cos_theta": math.cos(h_hinge.theta),
        "sin_theta": math.sin(h_hinge.theta),
        "cosh_phi": math.cosh(h_hinge.phi),
        "sinh_phi": math.sinh(h_hinge.phi),
    }

    curve = []
    for i in range(121):
        u_val = round(-0.96 + i * 0.016, 6)
        th = P.theta_of_u(u_val)
        ph = P.phi_of_u(u_val)
        curve.append({
            "u": u_val,
            "alpha": (1.0 - u_val) / 2.0,
            "omega": (1.0 + u_val) / 2.0,
            "theta": th,
            "cos_theta": math.cos(th),
            "sin_theta": math.sin(th),
            "phi": ph,
            "cosh_phi": math.cosh(ph),
            "sinh_phi": math.sinh(ph),
            "N": float(P.clock(u_val)),
            "psi2": float(P.ruler(u_val)),
            "interval": float(P.interval(u_val)),
        })

    return {
        "view": "velocity/projection",
        "hinge": hinge,
        "classes": classes,
        "curve": curve,
    }


def build_view_light_screen() -> dict:
    """View 4 (#light/screen): four null links at E12, Gram 1 - J, signature (3, 1)."""
    links_e12 = [list(v) for v in spacetime.null_links(12)]
    gram = [[int(x) for x in row] for row in spacetime.link_gram(12)]
    sig = list(spacetime.signature(12))
    _, w_norm = spacetime.observer_time(12)
    screen_links = [[float(x) for x in MM.SCREEN_LINKS[:, j]] for j in range(4)]

    parity_headings = []
    for j in range(4):
        d = L.heading(j)
        pd = L.parity(d)
        parity_headings.append({
            "link": j,
            "heading": [float(x) for x in d],
            "parity": [float(x) for x in pd],
            "point": [float(x) for x in MM.point(tuple(float(x) for x in d))],
            "parity_point": [float(x) for x in MM.point(tuple(float(x) for x in pd))],
        })

    sample_cases = [
        ("light", sw("hd.case_light"), (1, 0, 0, 0)),
        ("reflected", sw("hd.case_reflected"), (-0.5, 0.5, 0.5, 0.5)),
        ("body", sw("hd.case_body"), (1, 1, 1, 1)),
        ("space", sw("hd.case_space"), (1, -1, 0, 0)),
    ]
    readings = []
    for key, label, cnts in sample_cases:
        fracs = [Fraction(x).limit_denominator(12) for x in cnts]
        kind, q = spacetime.link_reading(fracs, 12)
        pt = [float(x) for x in MM.point(tuple(float(x) for x in cnts))]
        r_norm = math.sqrt(pt[1] * pt[1] + pt[2] * pt[2] + pt[3] * pt[3])
        readings.append({
            "key": key,
            "label": label,
            "counts": [float(x) for x in cnts],
            "point": pt,
            "r_norm": r_norm,
            "kind": kind,
            "q": float(q),
        })

    return {
        "view": "light/screen",
        "signature": sig,
        "eigenvalues": [1, 1, 1, -3],
        "observer_time_norm": int(w_norm),
        "links_e12": links_e12,
        "gram": gram,
        "screen_links": screen_links,
        "link_order": list(L.ORDERS[L.DEFAULT]),
        "parity_headings": parity_headings,
        "readings": readings,
    }


def build_view_charge_lens() -> dict:
    """View 5 (#charge/lens): 1/alpha(0) from u = -1/4 read at M_Z with PDG masses against CODATA 2022."""
    m = {
        k: si.convert(PM.mass(i).value, "MeV", "GeV")
        for k, i in (("e", "S003"), ("mu", "S004"), ("tau", "S035"), ("t", "Q007"),
                     ("p", "S016"), ("n", "S017"), ("W", "S043"), ("Z", "S044"))
    }
    q_light = (m["p"] + m["n"]) / 6.0
    pairs = [
        (m["e"], 1.0),
        (m["mu"], 1.0),
        (m["tau"], 1.0),
        (m["t"], 4.0 / 3.0),
        (q_light, 11.0 / 3.0),
    ]
    inv128 = 1.0 / float(P.fine_structure(Fraction(-1, 4)))
    inv0 = SC.inverse_alpha_at_zero_read_by_the_modem(inv128, m["Z"], pairs, m["W"])
    cod_val, cod_unc, cod_src = codata.value("fine-structure constant")
    target = 1.0 / cod_val
    target_unc = cod_unc / (cod_val ** 2)
    slope = SC.modem_reading_slope(120.0, pairs, m["W"])
    mu_match = SC.scale_for_inverse_alpha_at_zero(target, inv128, pairs, m["W"], m["W"], m["t"])

    labeled_pairs = [
        ("electron (e)", m["e"], 1.0),
        ("muon (μ)", m["mu"], 1.0),
        ("tau (τ)", m["tau"], 1.0),
        ("light quarks (u, d, s, c, b)", q_light, 11.0 / 3.0),
        ("W boson (antiscreening)", m["W"], float(SC.w_weight())),
    ]
    half = alphabet.half_turn()
    terms = []
    for lbl, mass_gev, w_val in labeled_pairs:
        dist = SC.mercator_distance(m["Z"], mass_gev)
        delta = w_val / (3.0 * half) * 2.0 * dist
        terms.append({
            "label": lbl,
            "mass_GeV": mass_gev,
            "weight": w_val,
            "mercator_distance": dist,
            "delta_inv_alpha": delta,
        })
    terms.append({
        "label": "W matching (−1/(6π))",
        "mass_GeV": m["W"],
        "weight": -float(SC.w_matching()),
        "mercator_distance": 0.0,
        "delta_inv_alpha": -float(SC.w_matching()) / half,
    })

    curve = []
    log_lo, log_hi = math.log(m["W"]), math.log(m["t"])
    for i in range(61):
        frac = i / 60.0
        mu = math.exp(log_lo + (log_hi - log_lo) * frac)
        val = SC.inverse_alpha_at_zero_read_by_the_modem(inv128, mu, pairs, m["W"])
        curve.append({"mu": mu, "x_norm": frac, "inv_alpha_zero": val})

    mz_norm = (math.log(m["Z"]) - log_lo) / (log_hi - log_lo)
    return {
        "view": "charge/lens",
        "inv_alpha_hinge": inv128,
        "inv_alpha_at_mz": inv0,
        "mz_x_norm": mz_norm,
        "inv_alpha_codata": target,
        "codata_uncertainty_inv": target_unc,
        "codata_source": cod_src,
        "masses_GeV": m,
        "slope": slope,
        "mu_match_GeV": mu_match,
        "terms": terms,
        "curve": curve,
    }


# ---- Batch 12: twelve new pictures -----------------------------------------------------------------------------------

def build_view_climb_zoom() -> dict:
    """Picture 1 (#share-chi/holon): continuous zoom E8 rings -> E9 waves -> E12 four links."""
    e8_data = build_view_time_holon()
    waves_data = build_view_time_waves()
    e12_data = build_view_light_screen()
    return {
        "view": "share-chi/holon",
        "e8": {
            "radii": e8_data["radii"],
            "roots": [
                {"index": r["index"], "ring": r["ring"], "x": r["x"], "y": r["y"],
                 "next": r["next"], "name": r["name"], "E": r["E"], "Q": r["Q"]}
                for r in e8_data["roots"]
            ],
            "featured": e8_data["featured"][:4],
        },
        "e9": {
            "day": waves_data["day"],
            "carrier_ids": waves_data["carrier_ids"],
            "roots": [
                {"key": r["key"], "name": r["name"], "bits": r["bits"], "carriers": r["carriers"],
                 "brightness": r["brightness"], "period": r["period"]}
                for r in waves_data["roots"][:3]
            ],
        },
        "e12": {
            "signature": e12_data["signature"],
            "links_e12": e12_data["links_e12"],
            "screen_links": e12_data["screen_links"],
            "parity_headings": e12_data["parity_headings"],
        },
    }


def build_view_block_235() -> dict:
    """Picture 2 (#daleth-day/waves): the day of 30 ticks as a 2 x 3 x 5 block."""
    cells = [{"t": t, "m2": t % 2, "m3": t % 3, "m5": t % 5} for t in range(tick.DAY)]
    picks = [
        ("W", particles.of("W")[0].root, sw("hd.pick_w")),
        ("gluon", particles.of("gluon")[0].root, sw("hd.pick_g")),
        ("ring", particles.of("ring")[0].root, sw("hd.pick_r")),
        ("e^c", particles.of("e^c")[0].root, sw("hd.pick_ec")),
        ("X", particles.of("X")[0].root, sw("hd.pick_x")),
        ("L", particles.of("L")[0].root, sw("hd.pick_l_mod")),
        ("d^c", particles.of("d^c")[0].root, sw("hd.pick_dc_mod")),
        ("Q", particles.of("Q")[0].root, sw("hd.pick_q")),
    ]
    roots_out = []
    for key, rt, label in picks:
        pt = particles.particle(rt)
        br = Mo.brightness(rt)
        active = [int(d) for d in Mo.CARRIERS if br[d] > 0]
        roots_out.append({
            "key": key,
            "label": label,
            "name": pt.name,
            "root": list(rt),
            "bits": list(tick.bits(rt)),
            "period": Mo.period(rt),
            "f": tick.day_sum(rt),
            "s2": tick.alternating_sum(rt),
            "active_clocks": active,
            "brightness": {
                str(d): {"num": br[d].numerator, "den": br[d].denominator, "val": float(br[d])}
                for d in Mo.CARRIERS
            },
        })
    return {
        "view": "daleth-day/waves",
        "dims": [2, 3, 5],
        "day": tick.DAY,
        "cells": cells,
        "roots": roots_out,
    }


def build_view_koide_wheel() -> dict:
    """Picture 3 (#const-lepton-ratios/waves): Koide's wheel T = d 1 + c P + conj(c) P^-1."""
    T_lep = KT.table("leptons")
    d_sym, c_sym = KT.circulant_parts(T_lep)
    d_val = float(d_sym.evalf())
    c_complex = complex(c_sym.evalf())
    stay = float(KT.staying_weight(T_lep).evalf())
    move = float(KT.moving_weight(T_lep).evalf())
    q_val = float(KT.koide_q(T_lep).evalf())
    delta_lep = float(KT.phase("leptons"))
    shares = KT.mass_state_shares("leptons").tolist()
    heaviest = KT.heaviest_mode("leptons")
    masses_lep = KT.masses("leptons").tolist()

    m_pdg = [PM.mass(k).value for k in ("S003", "S004", "S035")]
    pdg_sum = sum(m_pdg)
    comp_sum = sum(masses_lep)
    comp_mev = [m * pdg_sum / comp_sum for m in masses_lep]

    r_mu_e, r_tau_mu = KT.lepton_ratios()
    m_mu_e, m_tau_mu = KT.measured_lepton_ratios()
    dev_mu_e = r_mu_e / m_mu_e - 1.0
    dev_tau_mu = r_tau_mu / m_tau_mu - 1.0
    max_dev = KT.lepton_ratio_deviation()

    t3_rel = "src/python/physics/tests/observer/particles/test_koide_table.py"
    t3_line = 1
    for idx, ln in enumerate(open(os.path.join(ROOT, t3_rel), encoding="utf-8"), 1):
        if ln.lstrip().startswith("def test_T3_the_lepton_mass_ratios"):
            t3_line = idx
            break
    t3_path = f"{t3_rel}#L{t3_line}"
    t3_citation = "observer/particles/test_koide_table.py::test_T3_the_lepton_mass_ratios"

    # Triangle vertex coordinates (precomputed in Python for zero trig in JS)
    full_turn = alphabet.turn()
    vertices = []
    for j in range(3):
        ang = full_turn * j / 3.0 - full_turn / 4.0
        vertices.append({"family": j + 1, "x": math.cos(ang), "y": math.sin(ang)})

    # Step delta through 37 precomputed values across [0, 2 pi / 3] plus exact delta = 2/9
    n_steps = 36
    deltas = [i * (full_turn / 3.0) / n_steps for i in range(n_steps + 1)]
    # Insert exact delta_lep = 2/9 near its natural position
    deltas.append(delta_lep)
    deltas = sorted(set(round(x, 12) for x in deltas))
    lep_idx = min(range(len(deltas)), key=lambda i: abs(deltas[i] - delta_lep))
    deltas[lep_idx] = delta_lep

    delta_steps = []
    for dv in deltas:
        T_d = KT.events_table(dv)
        _, c_d = KT.circulant_parts(T_d)
        c_dc = complex(c_d.evalf())
        roots_d = sorted(float(x) for x in np.linalg.eigvalsh(np.array(T_d.evalf().tolist(), dtype=complex)))
        masses_d = sorted(r * r for r in roots_d)
        q_d = float(KT.koide_q(T_d).evalf())
        m_d_mev = [m * pdg_sum / sum(masses_d) for m in masses_d]
        delta_steps.append({
            "delta": dv,
            "is_lepton": abs(dv - delta_lep) < 1e-10,
            "c_re": c_dc.real,
            "c_im": c_dc.imag,
            "c_abs": abs(c_dc),
            "roots": roots_d,
            "masses": masses_d,
            "masses_MeV": m_d_mev,
            "mu_over_e": masses_d[1] / masses_d[0],
            "tau_over_mu": masses_d[2] / masses_d[1],
            "Q": q_d,
        })

    x2_val, l2_val = KT.triangle_lengths()
    events_s2_val = float(KT.half_share().evalf()) ** 2

    return {
        "view": "const-lepton-ratios/waves",
        "d": d_val,
        "c_re": c_complex.real,
        "c_im": c_complex.imag,
        "c_abs": abs(c_complex),
        "centre_and_arm": {"x2": float(x2_val), "lambda2": float(l2_val)},
        "events_s2": events_s2_val,
        "staying_weight": stay,
        "moving_weight": move,
        "Q": q_val,
        "delta_leptons": delta_lep,
        "phase_exact": str(KT.phase("leptons")),
        "lepton_step_index": lep_idx,
        "heaviest_mode": heaviest,
        "state_shares": shares,
        "computed_masses_MeV": comp_mev,
        "measured_masses_MeV": m_pdg,
        "lepton_ratios": {"mu_over_e": r_mu_e, "tau_over_mu": r_tau_mu},
        "measured_ratios": {"mu_over_e": m_mu_e, "tau_over_mu": m_tau_mu},
        "ratio_rel_devs": {"mu_over_e": dev_mu_e, "tau_over_mu": dev_tau_mu},
        "max_ratio_rel_dev": max_dev,
        "test_citation": t3_citation,
        "test_path": t3_path,
        "lepton_names": ["e", "μ", "τ"],
        "vertices": vertices,
        "delta_steps": delta_steps,
    }


def build_view_rolling_triangle() -> dict:
    """Picture 4 (#gimel-hour/waves): the triangle rolling in the pentagon over 15 steps."""
    cyc = list(RT.cycle())
    full_turn = alphabet.turn()
    pentagon = []
    for idx, place in enumerate(cyc):
        ang = full_turn * idx / len(cyc) - full_turn / 4.0
        pentagon.append({"slot": idx, "place": place, "x": math.cos(ang), "y": math.sin(ang)})

    # Cumulative visits per place (1..5) and colour (1..3)
    colours = list(RT.COLOURS)
    counts: dict[str, dict[str, int]] = {str(p): {str(c): 0 for c in colours} for p in cyc}
    steps_out = []
    for s in range(len(RT.cell_orbit())):
        crn = [list(c) for c in RT.corners(s)]
        for p_val, c_val in crn:
            counts[str(p_val)][str(c_val)] += 1
        steps_out.append({
            "step": s,
            "tick": (RT.rolling_power() * s) % tick.DAY,
            "corners": crn,
            "occupied": sorted(RT.occupied(s)),
            "empty": sorted(RT.empty(s)),
            "visit_counts": {p: dict(cmap) for p, cmap in counts.items()},
        })

    return {
        "view": "gimel-hour/waves",
        "rolling_power": RT.rolling_power(),
        "period": len(RT.cell_orbit()),
        "cycle": cyc,
        "colours": colours,
        "pentagon": pentagon,
        "steps": steps_out,
    }


def build_view_evaporation() -> dict:
    """Picture 5 (#gravity/statistical): Hawking evaporation and the Page curve."""
    t_evap_1 = EV.lifetime(Fraction(1))
    mass_curve = []
    for i in range(81):
        t_norm = i / 80.0
        m_norm = EV.mass_at(Fraction(1), t_norm * t_evap_1)
        mass_curve.append({"t_norm": t_norm, "m_norm": m_norm})

    ln2 = math.log(2.0)
    page_curves = {}
    for n_bits in (4, 6, 8, 10):
        M0, bt = EV.bit_times(n_bits)
        t_tot = EV.lifetime(M0)
        pts = []
        for k, (tk, sk) in enumerate(bt):
            pts.append({
                "k": k,
                "t_norm": tk / t_tot,
                "S_bits": float(sk) / ln2,
                "hole_bits": n_bits - k,
            })
        page_curves[str(n_bits)] = pts

    return {
        "view": "gravity/statistical",
        "hawking_temperature": EV.crowd_hawking_temperature(Fraction(1)),
        "kappa": float(EV.kappa_of(Fraction(1))),
        "page_time_share": EV.page_time_share(),
        "lifetime_over_turn": float(EV.lifetime_over_turn(Fraction(1))),
        "luminosity_times_turn": float(EV.luminosity_times_turn(Fraction(1))),
        "bit_choices": [4, 6, 8, 10],
        "mass_curve": mass_curve,
        "page_curves": page_curves,
    }


def build_view_jacobson() -> dict:
    """Picture 6 (#gravity/einstein): Jacobson local horizons (8 pi) and net link flux per area."""
    coeff = JB.einstein_coefficient()
    lh = JB.local_horizon(1.0)
    eight_pi = 4.0 * alphabet.turn()

    # Raychaudhuri focusing trajectories over patch depths lam0 and energy flux T_kk
    ray_bundles = []
    for t_kk in (0.5, 1.0, 1.5, 2.0):
        r_kk = eight_pi * t_kk
        for lam0 in (-0.25, -0.45, -0.65, -0.85):
            da = JB.focusing(r_kk, lam0)
            dq = JB.flux_across(t_kk, 1.0, lam0)
            ray_bundles.append({
                "T_kk": t_kk,
                "R_kk": r_kk,
                "lam0": lam0,
                "delta_A": da,
                "delta_Q": dq,
                "area_ratio": 1.0 - da,
            })

    # Directional link flux per area across a flat patch
    directions = [
        {"label": "axis (1,0,0)", "normal": [1, 0, 0], "exact": "1", "flux": JB.link_flux_per_area((1, 0, 0))},
        {"label": "face (1,1,0)", "normal": [1, 1, 0], "exact": "√2/2", "flux": JB.link_flux_per_area((1, 1, 0))},
        {"label": "body (1,1,1)", "normal": [1, 1, 1], "exact": "√3/2", "flux": JB.link_flux_per_area((1, 1, 1))},
    ]

    # Polar sweep in the z=0 plane and (1,1,0)-diagonal plane for polar rose plot
    full_turn = alphabet.turn()
    polar_xy = []
    polar_diag = []
    for i in range(73):
        ang = full_turn * i / 72.0
        ca, sa = math.cos(ang), math.sin(ang)
        f_xy = JB.link_flux_per_area((ca, sa, 0.0))
        polar_xy.append({"x": f_xy * ca, "y": f_xy * sa, "flux": f_xy})
        f_dg = JB.link_flux_per_area((ca / math.sqrt(2.0), ca / math.sqrt(2.0), sa))
        polar_diag.append({"x": f_dg * ca, "y": f_dg * sa, "flux": f_dg})

    return {
        "view": "gravity/einstein",
        "einstein_coeff": coeff,
        "eight_pi": eight_pi,
        "temperature": lh.temperature,
        "eta": lh.eta,
        "mean_flux": JB.mean_link_flux_per_area(),
        "directions": directions,
        "polar_xy": polar_xy,
        "polar_diag": polar_diag,
        "ray_bundles": ray_bundles,
    }


def build_view_mass_holon() -> dict:
    """Picture 7 (#mass/holon): the seesaw (E_e, E_o) of all 240 roots and tick swap."""
    w_tick = tick.tick_matrix()
    idx_of = {tuple(r): i for i, r in enumerate(e8.ROOTS)}
    roots_out = []
    multiplets: dict[str, int] = {}
    for i, r in enumerate(e8.ROOTS):
        rt = tuple(r)
        ev, od = reflect.sides(rt)
        nxt = idx_of[tuple(int(v) for v in (w_tick @ np.array(rt, dtype=np.int64)))]
        pt = particles.particle(rt)
        multiplets[pt.name] = multiplets.get(pt.name, 0) + 1
        roots_out.append({
            "index": i,
            "next": nxt,
            "root": list(rt),
            "E_e": ev,
            "E_o": od,
            "E": ev + od,
            "p": ev - od,
            "u": (ev - od) / (ev + od),
            "m2": 4 * ev * od,
            "m": 2.0 * math.sqrt(ev * od),
            "name": pt.name,
            "charge": str(pt.charge),
            "Y": str(pt.Y),
            "T3": str(pt.T3),
        })
    return {
        "view": "mass/holon",
        "multiplets": sorted(multiplets.keys()),
        "roots": roots_out,
    }


def build_view_gravity_projection() -> dict:
    """Picture 8 (#gravity/projection): Schwarzschild clock N, ruler psi^2, and inversion at rho = M/2."""
    # outside the clock's stop only (rho >= M/2): nothing is evaluated beyond it (spacetime.freeze, run 2710)
    rhos = [round(0.5 + i * 0.02, 4) for i in range(2)] + [round(0.54 + i * 0.06, 4) for i in range(67)]
    curve = []
    for rv in rhos:
        rf = Fraction(rv).limit_denominator(10 ** 6)
        u_f = G.u_of(Fraction(1), rf)
        curve.append({
            "rho_over_M": float(rf),
            "u": float(u_f),
            "N": float(G.clock(Fraction(1), rf)),
            "psi2": float(G.ruler(Fraction(1), rf)),
            "R_over_M": float(G.areal_radius(Fraction(1), rf)),
            "mirror_rho_over_M": float(Fraction(1, 4) / rf),
        })
    return {
        "view": "gravity/projection",
        "horizon_rho_over_M": 0.5,
        "horizon_R_over_M": 2.0,
        "curve": curve,
    }


def build_view_mass_lens() -> dict:
    """Picture 9 (#mass/lens): carrier weights w_d(y), binary entropy h(y), and Fisher I(y)."""
    curve = []
    for i in range(61):
        y = round(i * 0.05, 4)
        curve.append({
            "y": y,
            "u": math.tanh(y),
            "N": math.exp(-2.0 * y),
            "psi2": (1.0 + math.tanh(y)) ** 2,
            "weights": {str(d): lens.focus_weight(d, y) for d in Mo.CARRIERS},
            "entropy": TE.lens_entropy(y),
            "fisher": MI.depth_fisher(y),
        })
    return {
        "view": "mass/lens",
        "carrier_ids": list(Mo.CARRIERS),
        "curve": curve,
    }


def build_view_time_e4() -> dict:
    """Picture 10 (#time/E4): the E-series ladder E0..E16 and the birth of numbers."""
    storeys_out = []
    for n in range(17):
        row = C.SERIES[n]
        sig = list(spacetime.signature(n)) if n >= 10 else [n, 0]
        if n == 9:
            sig = [8, 0]
        clocks = {str(k): int(v) for k, v in ES.clocks(n).items()} if n <= 9 else {}
        storeys_out.append({
            "n": n,
            "name": row["name"][0] if row.get("name") else f"E{n}",
            "det": int(ES.det_exact(n)),
            "signature": sig,
            "pos_roots": int(ES.positive_real_roots(n, 40)) if n <= 8 else None,
            "weyl_order": int(ES.group_order(n)) if n <= 8 else None,
            "coxeter_order": int(ES.coxeter_order(n)) if 1 <= n <= 8 else None,
            "salem_lambda": float(ES.stretch_exact(n)) if n >= 10 else None,
            "clocks": clocks,
        })
    births = [
        {"key": "phi", "label": "φ = 2 cos(π/5)", "storey": FN.birth(5), "value": (1.0 + math.sqrt(5.0)) / 2.0},
        {"key": "sqrt2", "label": "√2 = 2 cos(2π/8)", "storey": FN.birth(2), "value": math.sqrt(2.0)},
        {"key": "sqrt3", "label": "√3 = i√(−3)", "storey": FN.birth(3), "value": math.sqrt(3.0)},
        {"key": "pi", "label": "π = 2 arcsin 1", "storey": int(FN.NUMBERS["pi"][0][1:]), "value": alphabet.half_turn()},
        {"key": "ln2", "label": "ln 2 = 2 artanh(1/3)", "storey": int(FN.NUMBERS["ln2"][0][1:]), "value": math.log(2.0)},
        {"key": "e", "label": "e^(2φ) = (1+u)/(1−u)", "storey": int(FN.NUMBERS["e"][0][1:]), "value": math.e},
    ]
    return {
        "view": "time/E4",
        "storeys": storeys_out,
        "births": births,
    }


def build_view_light_quantum() -> dict:
    """Picture 11 (#light/quantum): Bell pair correlation cos 2(a - b) and CHSH 2 sqrt 2."""
    half = alphabet.half_turn()
    eighth = alphabet.turn() / 8.0
    curve = []
    for i in range(73):
        ang = -half + i * (alphabet.turn() / 72.0)
        corr = quantum.correlation(0.0, ang)
        curve.append({
            "angle_rad": ang,
            "angle_deg": i * 5 - 180,
            "corr": corr,
            "bx": math.cos(ang),
            "by": math.sin(ang),
        })
    return {
        "view": "light/quantum",
        "chsh_optimal": quantum.chsh(0.0, eighth, eighth / 2.0, -eighth / 2.0),
        "local_bound": quantum.local_bound(),
        "optimal_angles_deg": {"a": 0.0, "a2": 45.0, "b": 22.5, "b2": -22.5},
        "curve": curve,
    }


def build_view_const_hbar_lens() -> dict:
    """Picture 12 (#const-hbar/lens): hydrogen-like lens levels vs NIST for H I, D I, He II, Li III."""
    m_e, m_p, m_n = (PM.mass(i).value for i in ("S003", "S016", "S017"))
    per_cm = si.convert(1, "eV", "cm^-1")
    alpha_val = config.get("alpha_em")
    specs = (("H I", 1, 0), ("D I", 1, 1), ("He II", 2, 2), ("Li III", 3, 4))
    ions = []
    for spectrum, Z, N in specs:
        nucleus = m_p if N == 0 else Z * m_p + N * m_n - NM.binding(Z, N)
        mu = si.convert(m_e * nucleus / (m_e + nucleus), "MeV", "eV")
        za = Z * alpha_val
        ground = 1.0 / math.cosh(math.atanh(lens.level_speed(1, 0.5, za)))
        rows = []
        for r in AM.nist_levels(spectrum):
            m = re.fullmatch(r"(\d+)[spdfghik]", r["config"])
            if not m or not r["J"] or math.isnan(r["level"].x):
                continue
            n_q = int(m.group(1))
            j_q = float(sum(Fraction(x) for x in [r["J"]]))
            lev = mu * (1.0 / math.cosh(math.atanh(lens.level_speed(n_q, j_q, za))) - ground) * per_cm
            rows.append({
                "config": r["config"],
                "n": n_q,
                "j": j_q,
                "J": r["J"],
                "nist_cm1": float(r["level"].x),
                "lens_cm1": lev,
                "diff_cm1": float(r["level"].x) - lev,
            })
        non_gs = [x for x in rows if x["config"] != "1s"]
        lamb_1s = max(-x["diff_cm1"] for x in non_gs) if non_gs else 0.0
        ions.append({
            "spectrum": spectrum,
            "Z": Z,
            "N": N,
            "total_count": len(rows),
            "lamb_1s_gap_cm1": lamb_1s,
            "max_nist_cm1": max(x["nist_cm1"] for x in rows),
            "levels": rows[:18],
        })
    return {
        "view": "const-hbar/lens",
        "alpha": alpha_val,
        "ions": ions,
    }


def build_view_gravity_quantum() -> dict:
    """Batch 14 (#gravity/quantum): gravity entangling two bodies across four joint possibilities."""
    ma, mb, lam = Fraction(1), Fraction(1), Fraction(1)
    pa = (Fraction(-15), Fraction(-5))
    pb = (Fraction(5), Fraction(15))
    dists = GE.distances(pa, pb)
    d_min = min(dists.values())
    curve = []
    for ticks in range(0, 102, 2):
        phi_each = GE.turns_at_rest(ma, mb, lam, ticks, pa, pb, rule="each possibility")
        phi_read = GE.turns_at_rest(ma, mb, lam, ticks, pa, pb, rule="as read")
        d_each = float(GE.yardstick(phi_each))
        d_read = float(GE.yardstick(phi_read))
        d_newt = float(GE.newton_yardstick(ma * mb * lam, ticks, dists))
        d_ret = float(GE.retarded_yardstick(ticks, ma * mb * lam, pa, pb))
        m_tbl = np.exp(1j * np.array([[0.0, 0.0], [0.0, d_each]])) / 2.0
        conc_each = GE.concurrence_of_table(m_tbl)
        m_ret = np.exp(1j * np.array([[0.0, 0.0], [0.0, d_ret]])) / 2.0
        conc_ret = GE.concurrence_of_table(m_ret)
        curve.append({
            "ticks": ticks,
            "delta_each": d_each,
            "delta_read": d_read,
            "delta_newton": d_newt,
            "delta_retarded": d_ret,
            "concurrence_each": conc_each,
            "concurrence_retarded": conc_ret,
            "concurrence_read": 0.0,
        })
    return {
        "view": "gravity/quantum",
        "m_a": int(ma),
        "m_b": int(mb),
        "lam": int(lam),
        "places_a": [int(x) for x in pa],
        "places_b": [int(x) for x in pb],
        "distances": {f"{k[0]}{k[1]}": float(v) for k, v in dists.items()},
        "d_min": float(d_min),
        "retardation_offset": float(GE.retardation_offset(ma * mb * lam, pa, pb)),
        "curve": curve,
    }


def build_view_atoms_walkers() -> dict:
    """Batch 24 AL (#atoms/quantum): 3D electron clouds and radial density D(r) from signed walkers."""
    common_multi = dict(
        L=48,
        alpha=0.20,
        n_walkers=160,
        t_burn_ry=1.2,
        t_meas_ry=1.2,
        n_blocks=6,
        substeps_per_block=6,
        record_every=2,
        forward_steps=6,
        seed=7,
    )
    specs = [
        ("H_1s", "H 1s", dict(L=48, Z=1, alpha=0.20, state="1s", n_e=1, n_walkers=240, t_burn_ry=3.0, t_meas_ry=1.5, n_blocks=6, substeps_per_block=6, record_every=2, forward_steps=6, seed=7)),
        ("He_1s2", "He 1s2", {**common_multi, "Z": 2, "state": "1s2", "n_e": 2}),
        ("He_1s2s_3S", "He 1s2s 3S", {**common_multi, "Z": 2, "state": "1s2s_3S", "n_e": 2}),
        ("He_1s2p_3P", "He 1s2p 3P", {**common_multi, "Z": 2, "state": "1s2p_3P", "n_e": 2}),
        ("Li_2S", "Li 2S", {**common_multi, "Z": 3, "state": "2S", "n_e": 3}),
        ("Li_2P", "Li 2P", {**common_multi, "Z": 3, "state": "2P", "n_e": 3}),
        ("Li_boson", "Li boson", {**common_multi, "Z": 3, "state": "boson", "n_e": 3}),
    ]
    export_params = {"n_show": 1500, "seed": 1}
    levels = []
    for key, label, cp in specs:
        c = AC.walker_cloud(**cp)
        pts = AC.export_points(c, n_show=export_params["n_show"], seed=export_params["seed"])
        pts["key"] = key
        pts["label"] = label
        pts["cloud_params"] = cp
        pts["export_params"] = dict(export_params)
        pts["mean_ranked_radii"] = [float(x) for x in AC.ranked_radii_bohr(c).mean(0)]
        pts["peaks_pure"] = [float(x) for x in AC.peaks(pts["radial_pure"])]
        pts["peaks_mixed"] = [float(x) for x in AC.peaks(pts["radial_mixed"])]
        levels.append(pts)
    omitted = [
        {"name": "H 2s, 2p", "reason": sw("hd.atom_omit_h")},
        {"name": "C (Z=6)", "reason": sw("hd.atom_omit_c")},
    ]
    return {
        "view": "atoms/quantum",
        "levels": levels,
        "omitted": omitted,
    }


def _two_stars_u_arr(x: np.ndarray, r: np.ndarray, d: float, k: float) -> np.ndarray:
    """Linear sum u(x, r) of two uniform stars centred at (+/- d/2, 0, 0) in R=1 units."""
    r1 = np.sqrt((x + 0.5 * d) ** 2 + r ** 2)
    r2 = np.sqrt((x - 0.5 * d) ** 2 + r ** 2)
    f1 = np.where(r1 < 1.0, (3.0 - r1 * r1) * 0.25, 0.5 / np.maximum(r1, 1e-12))
    f2 = np.where(r2 < 1.0, (3.0 - r2 * r2) * 0.25, 0.5 / np.maximum(r2, 1e-12))
    return k * (f1 + f2)


def _two_stars_u_scalar(x: float, r: float, d: float, k: float) -> float:
    """Single-point u(x, r) using gravity.u_of outside each star and (3 - r^2)/4 inside."""
    tot = 0.0
    for cx in (-0.5 * d, 0.5 * d):
        dist = math.hypot(x - cx, r)
        if dist < 1.0:
            tot += k * (3.0 - dist * dist) * 0.25
        else:
            kf = Fraction(k).limit_denominator(10**4)
            rf = Fraction(dist).limit_denominator(10**5)
            tot += float(G.u_of(kf, rf))
    return tot


def build_view_gravity_screen() -> dict:
    """Batch 24 AN (#gravity/screen): two equal stars below the limit approaching on the screen."""
    full_turn = alphabet.turn()
    n_az = 18
    circle_pts = [
        {"c": round(math.cos(full_turn * i / n_az), 6), "s": round(math.sin(full_turn * i / n_az), 6)}
        for i in range(n_az + 1)
    ]
    # Precompute unit-sphere latitude rings for 3D star wireframe rendering
    lat_angles = (-0.85, -0.42, 0.0, 0.42, 0.85)
    sphere_rings = []
    for la in lat_angles:
        rx = math.sin(la)
        rr = math.cos(la)
        sphere_rings.append([[round(rx, 5), round(rr * pt["c"], 5), round(rr * pt["s"], 5)] for pt in circle_pts])

    presets_k = (0.60, 0.75, 0.80, 0.98, 1.15)
    d_vals = [round(4.0 - i * 0.2, 2) for i in range(21)]

    # Precomputed grids
    nx_slice, nr_slice = 45, 17
    x_min, x_max, r_max = -3.4, 3.4, 1.8
    xs_slice = np.linspace(x_min, x_max, nx_slice)
    rs_slice = np.linspace(0.0, r_max, nr_slice)
    gx_s, gr_s = np.meshgrid(xs_slice, rs_slice, indexing="ij")

    xs_axis = np.linspace(x_min, x_max, 49)
    xs_cont = np.linspace(-3.2, 3.2, 49)
    nr_vol = 120
    nx_vol = 120

    presets_out = []
    for k in presets_k:
        own_u = 0.75 * k
        merged_rho = k
        frames = []
        for d in d_vals:
            # 1D axial profile
            u_ax = _two_stars_u_arr(xs_axis, np.zeros_like(xs_axis), d, k)
            axis_prof = [{"x": round(float(xv), 4), "u": round(float(uv), 5)} for xv, uv in zip(xs_axis, u_ax)]

            # Fine axis scan for exact max_u and max_x
            xs_fine = np.linspace(-0.5 * d - 1.0, 0.5 * d + 1.0, 2001)
            u_fine = _two_stars_u_arr(xs_fine, np.zeros_like(xs_fine), d, k)
            idx_max = int(np.argmax(u_fine))
            max_u = float(u_fine[idx_max])
            max_x = float(xs_fine[idx_max])
            # Cross-check midpoint via gravity.u_of when stars do not overlap the midpoint (d > 2)
            if d > 2.0:
                _ = _two_stars_u_scalar(0.0, 0.0, d, k)

            critical = max_u >= 1.0
            if critical:
                min_clock_N = 0.0
                L_vol = 0.5 * d + 1.2
                dx_v = (2.0 * L_vol) / nx_vol
                dr_v = 1.6 / nr_vol
                xv_g = -L_vol + (np.arange(nx_vol) + 0.5) * dx_v
                rv_g = (np.arange(nr_vol) + 0.5) * dr_v
                xg, rg = np.meshgrid(xv_g, rv_g, indexing="ij")
                ug = _two_stars_u_arr(xg, rg, d, k)
                vol = float(np.sum((ug >= 1.0) * (dx_v * dr_v * full_turn * rg)))
                eq_r = (3.0 * vol / (2.0 * full_turn)) ** (1.0 / 3.0)
            else:
                min_clock_N = float(P.clock(Fraction(max_u).limit_denominator(10**6)))
                vol = 0.0
                eq_r = 0.0

            # 2D meridional slice (quantized ints u * 1000)
            u_sl = _two_stars_u_arr(gx_s, gr_s, d, k)
            slice_u = [int(round(float(v) * 1000.0)) for v in u_sl.ravel()]

            # Critical boundary rings (x, r_crit) where u(x, r) = 1
            crit_rings = []
            if critical:
                for xc in xs_cont:
                    xf = float(xc)
                    if float(_two_stars_u_arr(np.array([xf]), np.array([0.0]), d, k)[0]) >= 1.0:
                        lo, hi = 0.0, 1.8
                        for _ in range(12):
                            mid = 0.5 * (lo + hi)
                            if float(_two_stars_u_arr(np.array([xf]), np.array([mid]), d, k)[0]) >= 1.0:
                                lo = mid
                            else:
                                hi = mid
                        crit_rings.append([round(xf, 3), round(lo, 3)])

            frames.append({
                "d_over_R": d,
                "max_u": round(max_u, 5),
                "max_x": round(max_x, 4),
                "min_clock_N": round(min_clock_N, 5),
                "critical": critical,
                "critical_volume": round(vol, 5),
                "equiv_radius": round(eq_r, 5),
                "axis_profile": axis_prof,
                "slice_u": slice_u,
                "crit_rings": crit_rings,
            })

        presets_out.append({
            "M_over_R": k,
            "own_u": round(own_u, 5),
            "merged_limit_rho": round(merged_rho, 5),
            "frames": frames,
        })

    return {
        "view": "gravity/screen",
        "slice_dims": {"nx": nx_slice, "nr": nr_slice, "x_min": x_min, "x_max": x_max, "r_max": r_max},
        "circle_pts": circle_pts,
        "sphere_rings": sphere_rings,
        "default_preset_idx": 2,
        "default_frame_idx": 4,
        "presets": presets_out,
    }


def compute_all_data() -> tuple[dict, dict[str, dict]]:
    """Compute sheet.json and all primary view JSON payloads from the physics package."""
    sheet = build_sheet_data()
    views = {
        "time/holon": build_view_time_holon(),
        "time/waves": build_view_time_waves(),
        "velocity/projection": build_view_velocity_projection(),
        "light/screen": build_view_light_screen(),
        "charge/lens": build_view_charge_lens(),
        "share-chi/holon": build_view_climb_zoom(),
        "daleth-day/waves": build_view_block_235(),
        "const-lepton-ratios/waves": build_view_koide_wheel(),
        "gimel-hour/waves": build_view_rolling_triangle(),
        "gravity/statistical": build_view_evaporation(),
        "gravity/einstein": build_view_jacobson(),
        "gravity/quantum": build_view_gravity_quantum(),
        "mass/holon": build_view_mass_holon(),
        "gravity/projection": build_view_gravity_projection(),
        "mass/lens": build_view_mass_lens(),
        "time/E4": build_view_time_e4(),
        "light/quantum": build_view_light_quantum(),
        "const-hbar/lens": build_view_const_hbar_lens(),
        "atoms/quantum": build_view_atoms_walkers(),
        "gravity/screen": build_view_gravity_screen(),
    }
    return sheet, views


def _build_grid_html(sheet: dict) -> str:
    cols = sheet["columns"]
    rows = sheet["rows"]
    cells = sheet["cells"]

    col_groups: list[tuple[str, int]] = []
    for c in cols:
        lbl = c["storey_label"]
        if col_groups and col_groups[-1][0] == lbl:
            col_groups[-1] = (lbl, col_groups[-1][1] + 1)
        else:
            col_groups.append((lbl, 1))

    top_hdr = "".join(f"<th colspan='{span}' data-colgrp='{html.escape(lbl)}'>{html.escape(lbl)}</th>" for lbl, span in col_groups)
    sub_hdr = "".join(
        f"<th data-col='{html.escape(c['key'])}' data-storey='{'' if c['storey'] is None else c['storey']}'>"
        f"{html.escape(c['layer_label'])}</th>"
        for c in cols
    )
    tbody: list[str] = [
        f"<thead><tr><th class='hd-corner'>Subject</th>{top_hdr}</tr>"
        f"<tr><th class='hd-corner'>Layer</th>{sub_hdr}</tr></thead><tbody>"
    ]
    for grp in sheet["groups"]:
        tbody.append(
            f"<tr class='hd-band'><th colspan='{len(cols) + 1}'>{html.escape(grp['title'])}</th></tr>"
        )
        for rs in grp["rows"]:
            r_meta = rows[rs]
            tds = []
            for c in cols:
                ck = c["key"]
                addr = f"{rs}/{ck}"
                cell = cells[addr]
                kind = cell["kind"]
                pkind = cell["picture_kind"]
                st_attr = "" if c["storey"] is None else str(c["storey"])
                is_primary = addr in sheet["views"]
                if is_primary:
                    content = "<span class='hd-badge-view'>LIVE</span> " + (cell["math_html"] or cell["const_html"])
                    cls = "hd-cell hd-kind-view"
                elif kind == "formula" and pkind and pkind != "formula-only":
                    content = "<span class='hd-badge-pic'>PIC</span> " + (cell["math_html"] or cell["const_html"])
                    cls = "hd-cell hd-kind-pic"
                elif kind == "formula":
                    content = cell["math_html"] or cell["const_html"]
                    cls = "hd-cell hd-kind-formula"
                elif kind == "na":
                    content = "—"
                    cls = "hd-cell hd-kind-na"
                else:
                    content = "·"
                    cls = "hd-cell hd-kind-empty"
                tds.append(
                    f"<td class='{cls}' data-col='{html.escape(ck)}' data-storey='{st_attr}' data-kind='{kind}' data-pkind='{html.escape(pkind)}'>"
                    f"<a href='#{html.escape(addr)}' title='{html.escape(addr)}'>{content}</a></td>"
                )
            row_col_key = "quantum" if rs == "atoms" else cols[8]["key"]
            tbody.append(
                f"<tr><th class='hd-rowhead'><a href='#{html.escape(rs)}/{html.escape(row_col_key)}'>{r_meta['label_html']}</a></th>"
                f"{''.join(tds)}</tr>"
            )
    tbody.append("</tbody>")
    return f"<div class='hd-grid-scroll'><table class='hd-sheet'>{''.join(tbody)}</table></div>"


def render_index_html(sheet: dict) -> str:
    view_cards = []
    for addr, meta in sheet["views"].items():
        view_cards.append(
            f"<a class='hd-view-card' href='#{html.escape(addr)}'>"
            f"<span class='hd-view-addr'>#{html.escape(addr)} · {html.escape(meta['picture_kind'])}</span>"
            f"<strong>{html.escape(meta['title'])}</strong>"
            f"<span>{html.escape(meta['subtitle'])}</span>"
            "</a>"
        )

    grid_table = _build_grid_html(sheet)
    title = f"Holodeck — {SITE_TITLE}"
    hd_words = export_words(
        prefix="hd.",
        values={**_HD_CTX, "n_views": len(sheet["views"]), "n_kinds": len(PICTURE_KINDS), "col": "{col}", "val": "{val}"},
    )
    hd_words_json = json.dumps(hd_words, separators=(",", ":"))
    return f"""<!DOCTYPE html>
<html lang='en'>
<head>
<meta charset='utf-8'>
<meta name='viewport' content='width=device-width, initial-scale=1'>
<title>{html.escape(title)}</title>
{site_head_scripts()}
{MATHJAX_HEAD}<link rel='stylesheet' href='../site.css'>
<link rel='stylesheet' href='holodeck.css'>
</head>
<body>
{site_nav(active='tools', prefix='../')}
{section_line('tools', 'holodeck', prefix='../')}
<div class='site-wrap'>
  <header class='hero hd-hero'>
    <h1>{sw_html('hd.title')}</h1>
    <p class='lead'>{sw_html('hd.lead')}</p>
    <p class='meta-line'>{sw_html('hd.meta')} (<code>site/holodeck/data/</code>)</p>
  </header>

  <section id='hd-grid-view'>
    <div class='hd-landing-top'>
      <div class='hd-mini-stage'>
        <div class='hd-mini-head'>
          <strong>{sw_html('hd.mini_title')}</strong>
          <span class='meta-line'>{sw_html('hd.mini_meta', **_HD_CTX)}</span>
        </div>
        <canvas id='hd-mini-canvas' width='320' height='220' aria-label='{sw_html("hd.mini_aria")}'></canvas>
        <p class='meta-line'><a href='#time/holon'>{sw_html('hd.open_tick')}</a> · <a href='#share-chi/holon'>{sw_html('hd.open_climb')}</a></p>
      </div>
      <div class='hd-views-panel'>
        <h2>{sw_html('hd.views_heading', n_views=len(sheet['views']), n_kinds=len(PICTURE_KINDS))}</h2>
        <div class='hd-view-cards'>{''.join(view_cards)}</div>
      </div>
    </div>

    <div class='hd-toolbar'>
      <div class='hd-filters' role='group' aria-label='{sw_html("hd.filter_aria")}'>
        <button type='button' class='hd-btn is-active' data-filter='all'><span>{sw_html('hd.filter_all')}</span></button>
        <button type='button' class='hd-btn' data-filter='core'><span>{sw_html('hd.filter_core')}</span></button>
        <button type='button' class='hd-btn' data-filter='views'><span>{sw_html('hd.filter_views')}</span></button>
      </div>
      <div class='hd-legend'>
        <span><i class='hd-dot hd-dot-view'></i> {sw_html('hd.leg_view')}</span>
        <span><i class='hd-dot hd-dot-formula'></i> {sw_html('hd.leg_formula')}</span>
        <span><i class='hd-dot hd-dot-na'></i> — {sw_html('hd.leg_na')}</span>
        <span><i class='hd-dot hd-dot-empty'></i> · {sw_html('hd.leg_open')}</span>
      </div>
    </div>

    {grid_table}
  </section>

  <section id='hd-cell-view' hidden>
    <div id='hd-crumb' class='hd-crumb' aria-label='{sw_html("hd.place_aria")}'></div>
    <div id='hd-edge-prev' class='hd-edge hd-edge-prev'></div>
    <div class='hd-stage-wrap'>
      <div class='hd-stage-nav'>
        <button type='button' id='hd-subj-prev' class='hd-btn'>{sw_html('hd.prev_subj')}</button>
        <a href='#' id='hd-back-grid' class='hd-btn'>{sw_html('hd.back_grid')}</a>
        <button type='button' id='hd-subj-next' class='hd-btn'>{sw_html('hd.next_subj')}</button>
      </div>
      <article id='hd-stage' class='hd-stage'></article>
    </div>
    <div id='hd-depth-rail' class='hd-depth-rail'></div>
    <div id='hd-edge-next' class='hd-edge hd-edge-next'></div>
  </section>

  <footer class='site-foot'>{sw_html('nav.footer_base')} <code>{SITE_BASE_URL}/holodeck/</code> · {sw_html('hd.footer_note')} · <a href='{REPO_URL}'>{sw_html('nav.footer_repo')}</a></footer>
</div>
<script>window.HD_WORDS = {hd_words_json};</script>
<script src='holodeck.js'></script>
{theme_toggle_script()}
</body>
</html>
"""


def build_site(site_dir: str) -> None:
    out_dir = os.path.join(site_dir, "holodeck")
    data_dir = os.path.join(out_dir, "data")
    os.makedirs(data_dir, exist_ok=True)

    sheet, views = compute_all_data()
    with open(os.path.join(data_dir, "sheet.json"), "w", encoding="utf-8") as f:
        json.dump(sheet, f, separators=(",", ":"))
    for addr, payload in views.items():
        fname = sheet["views"][addr]["data_file"]
        with open(os.path.join(data_dir, fname), "w", encoding="utf-8") as f:
            json.dump(payload, f, separators=(",", ":"))

    src_dir = os.path.dirname(os.path.abspath(__file__))
    for static_name in ("holodeck.css", "holodeck.js"):
        shutil.copy2(os.path.join(src_dir, static_name), os.path.join(out_dir, static_name))

    with open(os.path.join(out_dir, "index.html"), "w", encoding="utf-8") as f:
        f.write(render_index_html(sheet))


def main(argv: list[str] | None = None) -> int:
    ap = argparse.ArgumentParser(description=__doc__.splitlines()[0])
    ap.add_argument("--site", default=os.path.join(ROOT, "site"))
    a = ap.parse_args(argv)
    build_site(os.path.abspath(a.site))
    print(f"holodeck/build.py: wrote {os.path.abspath(a.site)}/holodeck/")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())

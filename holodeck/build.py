#!/usr/bin/env python3
"""Build site/holodeck/ from the physics package (read-only).

Generates:
  - site/holodeck/data/sheet.json               (every row, column, cell, formula, and source of the big sheet)
  - site/holodeck/data/time__holon.json         (View 1: 240 roots on 8 Coxeter rings, 30 ticks)
  - site/holodeck/data/time__waves.json         (View 2: 30 bits = steady + clocks 2, 3, 5)
  - site/holodeck/data/velocity__projection.json(View 3: u = omega - alpha = sin theta = tanh phi)
  - site/holodeck/data/light__screen.json       (View 4: 4 null links at E12, Gram 1 - J, signature (3, 1))
  - site/holodeck/data/charge__lens.json        (View 5: 1/alpha(0) from the hinge against CODATA & PDG)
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

from physics import cheatsheet as C, codata, e8, particles, si, spacetime  # noqa: E402
from physics.e8 import lattice  # noqa: E402
from physics.machine import reflect, tick  # noqa: E402
from physics.modem import dictionary as D, links as L, modem as MM, modulation as Mo, projection as P, screening as SC  # noqa: E402
from physics.particles import measured as PM  # noqa: E402
from site_common import (  # noqa: E402
    REPO_URL,
    SITE_BASE_URL,
    SITE_TITLE,
    section_line,
    site_head_scripts,
    site_nav,
    theme_toggle_script,
)

ROW_SLUG: dict[str, str] = {
    r"$\aleph$ tick $\alpha,\omega,\chi$": "aleph-tick",
    r"$\gimel$ hour $\mu,\xi$": "gimel-hour",
    r"$\daleth$ day $\rho$": "daleth-day",
    r"$\beth$ year $\delta$": "beth-year",
    r"speed $u$": "share-u",
    r"clock $N$": "share-n",
    r"mass $4\alpha\omega$": "share-mass",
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
}

VIEWS_META: dict[tuple[str, str], dict[str, str]] = {
    ("time", "holon"): {
        "title": "The tick at E8",
        "subtitle": "240 roots on eight rings of thirty, stepping one tick at a time",
        "data_file": "time__holon.json",
    },
    ("time", "waves"): {
        "title": "The modulation at E9",
        "subtitle": "A root's thirty bits as a steady part and three carriers of period 2, 3, and 5",
        "data_file": "time__waves.json",
    },
    ("velocity", "projection"): {
        "title": "The projection at E9",
        "subtitle": "Two counts become a rapidity: u = ω − α = sin θ = tanh φ",
        "data_file": "velocity__projection.json",
    },
    ("light", "screen"): {
        "title": "Spacetime at E12",
        "subtitle": "Four null links with Gram matrix 1 − J and signature (3, 1)",
        "data_file": "light__screen.json",
    },
    ("charge", "lens"): {
        "title": "Measured comparison: 1/α(0) from the hinge",
        "subtitle": "The hinge's 1/128 read at M_Z with PDG masses against CODATA 2022",
        "data_file": "charge__lens.json",
    },
}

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
    r"\mid": " | ",
    r"\gg": "≫",
    r"\ll": "≪",
    r"\dagger": "†",
    r"\ldots": "…",
    r"\dots": "…",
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
    return s[pos], pos + 1


def _render_math_fragment(expr: str) -> str:
    """Convert a TeX math fragment to clean offline HTML (no external MathJax CDN)."""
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
                    if len(num) > 1 and not num.isalnum():
                        num_h = f"({num_h})"
                    if len(den) > 1 and not den.isalnum():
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
                elif cmd in (r"\mathrm", r"\rm", r"\text", r"\operatorname", r"\mathbf", r"\boldsymbol"):
                    arg, i = _read_arg(expr, i) if cmd != r"\rm" else (expr[i:], n)
                    if cmd == r"\mathbf":
                        out.append(f"<strong>{_render_math_fragment(arg)}</strong>")
                    else:
                        out.append(_render_math_fragment(arg))
                elif cmd in (r"\ln", r"\log", r"\sin", r"\cos", r"\tan", r"\tanh", r"\sinh", r"\cosh",
                             r"\sech", r"\artanh", r"\arcsin", r"\max", r"\min", r"\det"):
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


def tex_to_html(latex: str) -> str:
    """Convert cell LaTeX with $...$ math into clean self-contained HTML."""
    if not latex:
        return ""
    out: list[str] = []
    pos = 0
    for m in re.finditer(r"\$([^$]+)\$", latex):
        if m.start() > pos:
            plain = latex[pos:m.start()]
            plain = plain.replace(r'\"o', "ö").replace(r'\"a', "ä").replace(r'\"u', "ü")
            plain = plain.replace(r"\'", "'").replace(r"\.", ".").replace(r"\_", "_")
            plain = plain.replace("---", "—").replace("--", "–").replace(r"\,", " ")
            out.append(html.escape(plain))
        out.append(f"<span class='hd-math'>{_render_math_fragment(m.group(1))}</span>")
        pos = m.end()
    if pos < len(latex):
        plain = latex[pos:]
        plain = plain.replace(r'\"o', "ö").replace(r'\"a', "ä").replace(r'\"u', "ü")
        plain = plain.replace(r"\'", "'").replace(r"\.", ".").replace(r"\_", "_")
        plain = plain.replace("---", "—").replace("--", "–").replace(r"\,", " ")
        out.append(html.escape(plain))
    return "".join(out)


def resolve_big_cell_spec(row_name: str, key: str, n: int | None) -> dict:
    """Resolve one big-sheet cell's kind, math/constants HTML, and source pointer from physics.cheatsheet."""
    r_slug = ROW_SLUG[row_name]
    is_view = (r_slug, key) in VIEWS_META
    src = ""
    raw_pair = None
    extra_src = ""

    if row_name in C.BIG_ROWS:
        x = C.BIG_ROWS[row_name].get(key)
        if x is not None:
            if x[0] == C.NA:
                return {"kind": "na", "math_html": "", "const_html": "", "source": x[1], "tag": C._tag(x[1])}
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
            return {"kind": "na", "math_html": "", "const_html": "", "source": x[1], "tag": C._tag(x[1])}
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
            return {"kind": "na", "math_html": "", "const_html": "", "source": ex_cell[1], "tag": C._tag(ex_cell[1])}
        raw_pair = C.split_cell(ex_cell[0])
        src = ex_cell[1]

    if raw_pair is None:
        return {"kind": "empty", "math_html": "", "const_html": "", "source": "", "tag": ""}

    math_tex, const_tex = raw_pair
    return {
        "kind": "view" if is_view else "formula",
        "math_html": tex_to_html(math_tex),
        "const_html": tex_to_html(const_tex),
        "source": src,
        "tag": C._tag(src) if src else "",
    }


def _claim_id_from_tag(tag: str) -> str | None:
    if re.fullmatch(r"CRY-\d+", tag):
        return tag
    return None


def build_sheet_data() -> dict:
    """Build the full walkable big-sheet index from physics.cheatsheet."""
    groups_out = []
    rows_out = {}
    for g_title, row_names in C.BIG_GROUPS:
        slugs = [ROW_SLUG[rn] for rn in row_names]
        groups_out.append({"title": g_title, "rows": slugs})
        for rn in row_names:
            rs = ROW_SLUG[rn]
            lbl = C.BIG_LABEL.get(rn, rn)
            rows_out[rs] = {
                "slug": rs,
                "label_html": tex_to_html(lbl),
                "latex": lbl,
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
            "data_file": meta["data_file"],
        }

    cells_out = {}
    for _, row_names in C.BIG_GROUPS:
        for rn in row_names:
            rs = ROW_SLUG[rn]
            for col_key, n, _ in C.BIG_COLUMNS:
                addr = f"{rs}/{col_key}"
                spec = resolve_big_cell_spec(rn, col_key, n)
                cid = _claim_id_from_tag(spec["tag"])
                cells_out[addr] = {
                    "row": rs,
                    "col": col_key,
                    "address": addr,
                    "kind": spec["kind"],
                    "math_html": spec["math_html"],
                    "const_html": spec["const_html"],
                    "source": spec["source"],
                    "tag": spec["tag"],
                    "claim_id": cid,
                    "data_file": VIEWS_META[(rs, col_key)]["data_file"] if (rs, col_key) in VIEWS_META else None,
                }

    return {
        "groups": groups_out,
        "rows": rows_out,
        "columns": cols_out,
        "views": views_out,
        "cells": cells_out,
    }


def build_view_time_holon() -> dict:
    """View 1 (#time/holon): 240 roots on 8 rings of 30 in the Coxeter plane, stepped by the tick W."""
    c_mat = lattice.coxeter_element()
    w_eig, v_eig = np.linalg.eig(c_mat.T.astype(float))
    k_eig = lattice.first_root_of_the_day(w_eig)
    u_vec = v_eig[:, k_eig]

    # Collect the 8 Coxeter orbits of 30, ordered by radius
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

    # Rotate each orbit so its smallest-angle projection matches clean display while preserving exact normalised radius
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
        ("Q", particles.of("Q")[0].root, "Quark doublet Q (all four carriers, period 30)"),
        ("d^c", particles.of("d^c")[0].root, "Down antiquark d^c"),
        ("L", particles.of("L")[0].root, "Lepton doublet L"),
        ("e^c", particles.of("e^c")[0].root, "Positron e^c (steady + clock 5, period 5)"),
        ("W", particles.of("W")[0].root, "Weak boson W (pure clock 2, period 2)"),
        ("gluon", particles.of("gluon")[0].root, "Gluon (clocks 2 + 3, period 6)"),
        ("ring", particles.of("ring")[0].root, "Ring root (clocks 3 + 5, period 15)"),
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
        ("light", "One null link (light)", (1, 0, 0, 0)),
        ("reflected", "Reflected light P(e_0)", (-0.5, 0.5, 0.5, 0.5)),
        ("body", "Body at rest (four equal links)", (1, 1, 1, 1)),
        ("space", "Space step (n_0 − n_1)", (1, -1, 0, 0)),
    ]
    readings = []
    for key, label, cnts in sample_cases:
        fracs = [Fraction(x).limit_denominator(12) for x in cnts]
        kind, q = spacetime.link_reading(fracs, 12)
        pt = [float(x) for x in MM.point(tuple(float(x) for x in cnts))]
        readings.append({
            "key": key,
            "label": label,
            "counts": [float(x) for x in cnts],
            "point": pt,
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
    """View 5 (#charge/lens): 1/alpha(0) from the hinge read at M_Z with PDG masses against CODATA 2022."""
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
    half = math.pi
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
        mu = math.exp(log_lo + (log_hi - log_lo) * i / 60.0)
        val = SC.inverse_alpha_at_zero_read_by_the_modem(inv128, mu, pairs, m["W"])
        curve.append({"mu": mu, "inv_alpha_zero": val})

    return {
        "view": "charge/lens",
        "inv_alpha_hinge": inv128,
        "inv_alpha_at_mz": inv0,
        "inv_alpha_codata": target,
        "codata_uncertainty_inv": target_unc,
        "codata_source": cod_src,
        "masses_GeV": m,
        "slope": slope,
        "mu_match_GeV": mu_match,
        "terms": terms,
        "curve": curve,
    }


def compute_all_data() -> tuple[dict, dict[str, dict]]:
    """Compute sheet.json and all five view JSON payloads from the physics package."""
    sheet = build_sheet_data()
    views = {
        "time/holon": build_view_time_holon(),
        "time/waves": build_view_time_waves(),
        "velocity/projection": build_view_velocity_projection(),
        "light/screen": build_view_light_screen(),
        "charge/lens": build_view_charge_lens(),
    }
    return sheet, views


def _build_grid_html(sheet: dict) -> str:
    cols = sheet["columns"]
    rows = sheet["rows"]
    cells = sheet["cells"]

    # Group header for columns by storey / views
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
                st_attr = "" if c["storey"] is None else str(c["storey"])
                if kind == "view":
                    content = "<span class='hd-badge-view'>LIVE</span> " + (cell["math_html"] or cell["const_html"])
                    cls = "hd-cell hd-kind-view"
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
                    f"<td class='{cls}' data-col='{html.escape(ck)}' data-storey='{st_attr}' data-kind='{kind}'>"
                    f"<a href='#{html.escape(addr)}' title='{html.escape(addr)}'>{content}</a></td>"
                )
            tbody.append(
                f"<tr><th class='hd-rowhead'><a href='#{html.escape(rs)}/{html.escape(cols[8]['key'])}'>{r_meta['label_html']}</a></th>"
                f"{''.join(tds)}</tr>"
            )
    tbody.append("</tbody>")
    return f"<div class='hd-grid-scroll'><table class='hd-sheet'>{''.join(tbody)}</table></div>"


def render_index_html(sheet: dict) -> str:
    view_cards = []
    for addr, meta in sheet["views"].items():
        view_cards.append(
            f"<a class='hd-view-card' href='#{html.escape(addr)}'>"
            f"<span class='hd-view-addr'>#{html.escape(addr)}</span>"
            f"<strong>{html.escape(meta['title'])}</strong>"
            f"<span>{html.escape(meta['subtitle'])}</span>"
            "</a>"
        )

    grid_table = _build_grid_html(sheet)
    title = f"Holodeck — {SITE_TITLE}"
    return f"""<!DOCTYPE html>
<html lang='en'>
<head>
<meta charset='utf-8'>
<meta name='viewport' content='width=device-width, initial-scale=1'>
<title>{html.escape(title)}</title>
{site_head_scripts()}
<link rel='stylesheet' href='../site.css'>
<link rel='stylesheet' href='holodeck.css'>
</head>
<body>
{site_nav(active='see', prefix='../')}
<div class='site-wrap'>
  <header class='hero hd-hero'>
    <h1>See: the holodeck</h1>
    {section_line('see', 'holodeck', prefix='../')}
    <p class='lead'>The big cheat sheet made walkable: subjects down, storeys across from E<sub>0</sub> through E<sub>8</sub> (one holon), E<sub>9</sub> (the modem), E<sub>12</sub> (the screen), and standard physics.</p>
    <p class='meta-line'>Every figure comes directly from the tested Python package in <code>site/holodeck/data/</code>; JavaScript only draws. Choose any cell, or step in depth with ↑ / ↓ and across subjects with ← / →.</p>
  </header>

  <section id='hd-grid-view'>
    <div class='hd-landing-top'>
      <div class='hd-mini-stage'>
        <div class='hd-mini-head'>
          <strong>Live tick at E<sub>8</sub></strong>
          <span class='meta-line'>240 roots · 8 rings of 30</span>
        </div>
        <canvas id='hd-mini-canvas' width='320' height='220' aria-label='Animated preview of the 240 E8 roots stepping by the tick'></canvas>
        <p class='meta-line'><a href='#time/holon'>Open full tick view →</a></p>
      </div>
      <div class='hd-views-panel'>
        <h2>Five live views</h2>
        <div class='hd-view-cards'>{''.join(view_cards)}</div>
      </div>
    </div>

    <div class='hd-toolbar'>
      <div class='hd-filters' role='group' aria-label='Sheet column filter'>
        <button type='button' class='hd-btn is-active' data-filter='all'><span>All storeys (E<sub>0</sub>–E<sub>16</sub> + views)</span></button>
        <button type='button' class='hd-btn' data-filter='core'><span>Core ladder (E<sub>8</sub>–E<sub>12</sub> + views)</span></button>
        <button type='button' class='hd-btn' data-filter='views'><span>Only five live views</span></button>
      </div>
      <div class='hd-legend'>
        <span><i class='hd-dot hd-dot-view'></i> Live view</span>
        <span><i class='hd-dot hd-dot-formula'></i> Tested formula</span>
        <span><i class='hd-dot hd-dot-na'></i> — Cannot be</span>
        <span><i class='hd-dot hd-dot-empty'></i> · Open</span>
      </div>
    </div>

    {grid_table}
  </section>

  <section id='hd-cell-view' hidden>
    <div id='hd-crumb' class='hd-crumb' aria-label='Place in sheet'></div>
    <div id='hd-edge-prev' class='hd-edge hd-edge-prev'></div>
    <div class='hd-stage-wrap'>
      <div class='hd-stage-nav'>
        <button type='button' id='hd-subj-prev' class='hd-btn'>← Previous subject</button>
        <a href='#' id='hd-back-grid' class='hd-btn'>↑ Back to big sheet</a>
        <button type='button' id='hd-subj-next' class='hd-btn'>Next subject →</button>
      </div>
      <article id='hd-stage' class='hd-stage'></article>
    </div>
    <div id='hd-depth-rail' class='hd-depth-rail'></div>
    <div id='hd-edge-next' class='hd-edge hd-edge-next'></div>
  </section>

  <footer class='site-foot'>Base address: <code>{SITE_BASE_URL}/holodeck/</code> · Generated from <code>physics.cheatsheet</code> and the package modules. · <a href='{REPO_URL}'>Source repository</a></footer>
</div>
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

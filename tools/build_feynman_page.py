#!/usr/bin/env python3
"""Write site/feynman.html: Feynman diagrams drawn from the package's own histories (physics.modem.screen.feynman).

The page opens with its result: the electron's anomalous moment order by order in the coupling (two corners a loop),
QED's published diagram counts per loop beside the package's histories, those that return, their signed sum and the
matrix power's work, on one log axis and as a table, then the three facts (the sum over histories is a matrix power;
the cost collapses; the signs cancel), each with its formula and its test, and what is reached and what is not.

A line is an E8 root that ticks (E_a -> eta(a) E_(wa)); after a tick it may meet a standing root h with <a, h> = -1
and become a + h, with weight c_h eps(a, h). The page explains this with its formulas, draws real histories of one
charged lepton's root (orders 0 to 3 over an hour of ten ticks) as SVG made here from the histories the generator
walks one by one, and tabulates per order the number of histories against the cost of the matrix power that sums
them, with the signed sums as exact integers. The one-by-one walk is checked against the package's matrix power at
build time (every order, every end root); a mismatch stops the build.

    python3 tools/build_feynman_page.py [--site site]
"""
from __future__ import annotations

import argparse
import html
import os
import sys
import time
from collections import Counter
from fractions import Fraction

sys.dont_write_bytecode = True
ROOT = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
sys.path.insert(0, os.path.join(ROOT, "src", "python"))

import numpy as np  # noqa: E402

from build_site_pages import render_shell  # noqa: E402
from site_common import REPO_URL, nav_section_for, section_line, mark_sources, mark_tests  # noqa: E402
from book_pages import book_href  # noqa: E402  (the book is a page per chapter: links go to the page holding the anchor)
from site_words import sw, sw_html  # noqa: E402

from physics.math import kind as P  # noqa: E402
from physics.observer import dictionary  # noqa: E402
from physics.math.e8 import INDEX, ROOTS, Root, inner  # noqa: E402
from physics.machine.tick import DAY  # noqa: E402
from physics.math.counts import HOUR
from physics.modem.screen import feynman as F
from physics.observer.particles import masses as MS  # noqa: E402
from physics.observer.particles import anomalous_moment as AM  # noqa: E402
from physics.data import published  # noqa: E402
from physics.math import alphabet  # noqa: E402

FEYNMAN_REL = "src/python/physics/modem/screen/feynman.py"
MASSES_REL = "src/python/physics/observer/particles/masses.py"
TESTS = (
    ("src/python/physics/tests/modem/screen/test_feynman.py", None),
    ("src/python/physics/tests/observer/particles/test_anomalous_moment.py", None),
    ("src/python/physics/tests/observer/particles/test_masses.py", "test_the_tick_lifted_to_the_signs"),
    ("src/python/physics/tests/observer/particles/test_masses.py", "test_electron_masses_are_the_ring_modes"),
    ("src/python/physics/tests/math/kind/test_particles.py", "test_every_corner_keeps_charge_and_colour"),
    ("src/python/physics/tests/modem/test_modem.py", None),
)
K_DRAW = 3          # orders drawn and walked one by one (over an hour)
K_TABLE = 6         # orders in the count table of the drawn line (from the matrix power)
K_LEAD = 10         # orders in the lead's figure and table: tree and one to five loops, as far as QED's counts go
QED_LOOPS = 5       # QED's published diagram counts of the electron's moment, physics.data.published
TEST_FEYNMAN_REL = "src/python/physics/tests/modem/screen/test_feynman.py"
TEST_ANOMALY_REL = "src/python/physics/tests/observer/particles/test_anomalous_moment.py"
WINDOWS = (HOUR, 2 * HOUR, DAY, 2 * DAY)   # the one-loop term over these windows (test_anomalous_moment)


# ---- the histories -------------------------------------------------------------------------------------------------

def _start() -> Root:
    """The left-handed charged lepton: the first root named L with charge -1."""
    return next(p.root for p in P.all_particles() if dictionary.name(p) == "L" and p.charge == -1)


def walk(start: Root, standing: list[Root], n_ticks: int, k_max: int) -> list[tuple[int, int, tuple]]:
    """Every history one by one (physics.modem.screen.feynman.histories_one_by_one) with the standing amplitudes."""
    return F.histories_one_by_one(start, F.standing_amplitudes(standing, DAY, 6), n_ticks, k_max)


def check_against_matrix_power(hist: list, start: Root, M: np.ndarray, n_ticks: int, k_max: int) -> None:
    """The one-by-one walk and the package's matrix power agree: every order, every end root, signed and counted."""
    A = F.histories(start, M, n_ticks, k_max)[n_ticks]
    C = F.histories(start, F.corner_matrix(MS.standing_higgs(), signed=False), n_ticks, k_max, lifted=False)[n_ticks]
    a = np.zeros_like(A)
    cnt = np.zeros_like(C)
    for k, s, steps in hist:
        a[k, steps[-1][0]] += s
        cnt[k, steps[-1][0]] += 1
    if not (np.array_equal(a, A) and np.array_equal(cnt, C)):
        raise SystemExit("build_feynman_page: the histories walked one by one disagree with the matrix power")


# ---- drawing -------------------------------------------------------------------------------------------------------

def _name_svg(name: str) -> str:
    """A root's kind as the package names it, as SVG text."""
    if name == "e^c":
        return "e<tspan baseline-shift='super' font-size='70%'>c</tspan>"
    if name == "Lbar":
        return "<tspan text-decoration='overline'>L</tspan>"
    return html.escape(name)


def _standing_label(h: Root) -> str:
    return ("<tspan text-decoration='overline'>L</tspan>" if dictionary.name(h) == "Lbar" else "L") + "⁰"


def _frac(y: Fraction) -> str:
    s = str(abs(y)) if y.denominator != 1 else str(abs(y.numerator))
    return ("−" if y < 0 else "") + s


LEVELS = [Fraction(-1), Fraction(-1, 2), Fraction(0), Fraction(1, 2), Fraction(1)]


def draw(start: Root, steps: tuple, total: int, n_ticks: int) -> str:
    """One history as an SVG Feynman diagram: ticks left to right, the line at the height of its hypercharge Y, a dot
    at each corner with its sign, the standing root met as a dashed stub ending in a cross."""
    left, right, top, bottom = 54, 62, 26, 62
    dx, dy = 44, 20
    width = left + n_ticks * dx + right
    height = top + 18 + (len(LEVELS) - 1) * dy + bottom
    def X(n: float) -> float:
        return left + n * dx
    def Yp(y: Fraction) -> float:
        return top + 18 + (LEVELS[-1] - y) / Fraction(1, 2) * dy

    out = [f"<svg class='fd' viewBox='0 0 {width} {height}' role='img' xmlns='http://www.w3.org/2000/svg'>"]
    for y in LEVELS:
        out.append(f"<line class='lv' x1='{X(0)}' x2='{X(n_ticks)}' y1='{Yp(y)}' y2='{Yp(y)}'/>")
        out.append(f"<text class='ax' x='{left - 8}' y='{Yp(y) + 4}' text-anchor='end'>{_frac(y)}</text>")
    out.append(f"<text class='ax' x='{left - 8}' y='{top + 2}' text-anchor='end'>Y</text>")
    base = Yp(LEVELS[0]) + 36
    out.append(f"<text class='ax' x='{left - 8}' y='{base}' text-anchor='end'>tick</text>")
    for n in range(n_ticks + 1):
        out.append(f"<text class='ax' x='{X(n)}' y='{base}' text-anchor='middle'>{n}</text>")
    out.append(f"<text class='ax' x='{left - 8}' y='{base + 16}' text-anchor='end'>\u03b7</text>")
    for n, (_j, e, _h, _w) in enumerate(steps, start=1):   # the tick's own sign, under the tick that carried it
        mark, cls = ("\u2212", "mi") if e < 0 else ("+", "pz")
        out.append(f"<text class='tk {cls}' x='{X(n)}' y='{base + 16}' text-anchor='middle'>{mark}</text>")

    roots = [start] + [ROOTS[s[0]] for s in steps]
    ys = [P.particle(r).Y for r in roots]
    # the line: horizontal runs, a slanted step just after each corner
    pts = [(X(0), Yp(ys[0]))]
    runs: list[tuple[float, float, float, str]] = []      # (x0, x1, y, name) for the kind labels
    run_x0, run_name = X(0), dictionary.name(roots[0])
    for n, (j, _e, h, w) in enumerate(steps, start=1):
        if h is None:
            continue
        x, y_old, y_new = X(n), Yp(ys[n - 1]), Yp(ys[n])
        pts.append((x, y_old))
        pts.append((x + dx / 2, y_new))
        runs.append((run_x0, x, y_old, run_name))
        run_x0, run_name = x + dx / 2, dictionary.name(ROOTS[j])
    pts.append((max(X(n_ticks), pts[-1][0]), Yp(ys[-1])))
    runs.append((run_x0, pts[-1][0], Yp(ys[-1]), run_name))
    d = "M " + " L ".join(f"{x:.1f} {y:.1f}" for x, y in pts)
    out.append(f"<path class='ln' d='{d}'/>")
    for x0, x1, y, name in runs:
        if x1 - x0 >= dx * 0.7:
            out.append(f"<text class='kd' x='{(x0 + x1) / 2:.1f}' y='{y - 6:.1f}' text-anchor='middle'>{_name_svg(name)}</text>")
    for n, (_j, _e, h, w) in enumerate(steps, start=1):
        if h is None:
            continue
        x, y_old = X(n), Yp(ys[n - 1])
        up = ys[n] > ys[n - 1]
        y_end = Yp(LEVELS[0]) + 14 if up else Yp(LEVELS[-1]) - 12
        out.append(f"<line class='st' x1='{x}' y1='{y_old}' x2='{x}' y2='{y_end}'/>")
        r = 4.5
        out.append(f"<circle class='sx' cx='{x}' cy='{y_end}' r='{r}'/>"
                   f"<path class='sx' d='M {x - r * .7:.1f} {y_end - r * .7:.1f} L {x + r * .7:.1f} {y_end + r * .7:.1f} "
                   f"M {x - r * .7:.1f} {y_end + r * .7:.1f} L {x + r * .7:.1f} {y_end - r * .7:.1f}'/>")
        out.append(f"<text class='sl' x='{x - 8}' y='{y_end + 4}' text-anchor='end'>{_standing_label(h)}</text>")
        cls = "pl" if w > 0 else "mi"
        out.append(f"<circle class='vx' cx='{x}' cy='{y_old}' r='3.6'/>")
        sy = y_old - 6 if up else y_old + 15
        out.append(f"<text class='sg {cls}' x='{x - 7}' y='{sy}' text-anchor='end'>{'+' if w > 0 else chr(0x2212)}</text>")
    tot = "+1" if total > 0 else "−1"
    out.append(f"<text class='tot {'pl' if total > 0 else 'mi'}' x='{width - 6}' y='{Yp(ys[-1]) + 4}' "
               f"text-anchor='end'>{tot}</text>")
    out.append("</svg>")
    return "".join(out)


def caption(start: Root, k: int, sign: int, steps: tuple) -> str:
    at = [str(n) for n, s in enumerate(steps, start=1) if s[2] is not None]
    end = P.particle(ROOTS[steps[-1][0]])
    ticks = sum(1 for s in steps if s[1] < 0)
    corners = sum(1 for s in steps if s[2] is not None and s[3] < 0)
    back = sw("fd.cap_back") if ROOTS[steps[-1][0]] == start else ""
    where = (sw("fd.cap_corner", plural="s" if len(at) > 1 else "", at=", ".join(at))
             if at else sw("fd.cap_free"))
    sign_s = "+1" if sign > 0 else "&minus;1"
    return where + sw("fd.cap_ends", end=_plain(dictionary.name(end)), back=back, sign=sign_s, ticks=ticks, corners=corners)


def _int(v: int) -> str:
    """An integer with thousands separators and a true minus sign."""
    return f"{int(v):,}".replace("-", "\u2212")


def _plain(name: str) -> str:
    return {"Lbar": "<span style='text-decoration: overline'>L</span>", "e^c": "e<sup>c</sup>"}.get(name, name)


def pick(hist: list, k: int, start: Root, n: int) -> list:
    """A handful of examples of order k, spread through the walk; at even k two that come back to the start with
    opposite signs first (they show the cancellation), then others."""
    of_k = [h for h in hist if h[0] == k]
    chosen = []
    if k > 0 and k % 2 == 0:
        back = [h for h in of_k if ROOTS[h[2][-1][0]] == start]
        for s in (1, -1):
            with_s = [h for h in back if h[1] == s]
            if with_s:
                chosen.append(with_s[len(with_s) // 3])
    rest = [h for h in of_k if h not in chosen]
    need = max(0, n - len(chosen))
    if need and rest:
        step = max(1, len(rest) // need)
        for i in range(need):
            cand = rest[(i * step + step // 2) % len(rest)]
            if cand not in chosen:
                chosen.append(cand)
    return chosen[:n]


# ---- the lead: the electron's moment, order by order ----------------------------------------------------------------

def qed_diagrams() -> dict[int, int]:
    """QED's vertex diagrams of the electron's moment per loop, as published (physics.data.published): {loops: count}."""
    return {n: int(published.value(f"qed_ae_diagrams_loops_{n}")) for n in range(1, QED_LOOPS + 1)}


def lead_numbers() -> dict:
    """Every number the lead shows, read from the package: the electron's line with the photon's corners over a window
    of DAY steps, orders 0..K_LEAD; QED's counts; the anomaly's coefficients."""
    e = AM.lines()["e"][0]
    amp = {h: 1 for h in AM.photon_roots()}
    c = F.collapse(e, amp, DAY, K_LEAD)
    M, perm = F.corner_matrix_with(amp), F.tick_perm()
    first = int(np.count_nonzero(M[:, perm[INDEX[e]]]))
    turned = sorted({int(np.count_nonzero(M[:, perm[j]])) for j in np.flatnonzero(M[:, perm[INDEX[e]]])})
    series = AM.anomaly_by_line(AM.photon_corners(), DAY, 4, AM.theta_turn)["e"]
    windows = [AM.anomaly_series(e, AM.photon_corners(), n, 3, AM.theta_turn)[2] for n in WINDOWS]
    return {
        "e": e, "collapse": c, "nnz": int(np.count_nonzero(M)), "first": first, "turned": turned,
        "step": c.multiply_adds[0], "qed": qed_diagrams(),
        "a2": sorted({s[2] for s in series}), "a4": [s[4] for s in series], "n_e": len(series),
        "windows": windows,
        "coef": AM.one_loop_modem_value(e, DAY, AM.theta_turn).real * alphabet.turn(),
    }


def _sup(n: int) -> str:
    return f"<tspan baseline-shift='super' font-size='75%'>{n}</tspan>" if n != 1 else ""


def _pow10(e: int) -> str:
    return "1" if e == 0 else ("10" if e == 1 else f"10{_sup(e)}")


def chart(d: dict, narrow: bool, keys: tuple[str, ...] | None = None) -> str:
    """The lead's figure: per order k, on one log axis, QED's diagrams (at k = 2 n), the line's histories, those back
    at the start and their signed sum (even k: odd orders never return), and the matrix power's multiply-adds; keys
    picks some of the series (the home page's compact figure)."""
    c, qed = d["collapse"], d["qed"]
    ks = list(range(K_LEAD + 1))
    series = [  # (key, css class, marker, label, points)
        ("qed", "s-qed", "diamond", sw("fd.s_qed"), [(2 * n, v) for n, v in qed.items()]),
        ("hist", "s-hist", "circle", sw("fd.s_hist"), [(k, c.histories[k]) for k in ks]),
        ("back", "s-back", "square", sw("fd.s_back"), [(k, c.returning[k]) for k in ks if k % 2 == 0]),
        ("sum", "s-sum", "triangle", sw("fd.s_sum"), [(k, abs(c.signed[k])) for k in ks if k % 2 == 0]),
        ("work", "s-work", "ring", sw("fd.s_work"), [(k, c.multiply_adds[k]) for k in ks]),
    ]
    if keys is not None:
        series = [x for x in series if x[0] in keys]
    top = max(v for _, _, _, _, pts in series for _, v in pts)
    decades = int(np.ceil(np.log10(top)))
    W, left, plot_w = (380, 44, 316) if narrow else (760, 60, 520)
    font = 11 if narrow else 12
    dec_h = 19 if narrow else 21
    y0 = 14
    H_plot = decades * dec_h
    pad = 10                                         # below the lowest decade, so its label clears the k row
    height = y0 + H_plot + pad + (44 if narrow else 48)
    def X(k: float) -> float:
        return left + k * plot_w / K_LEAD
    def Y(v: float) -> float:
        return y0 + H_plot - np.log10(v) * dec_h
    o = [f"<svg class='fdc{' fdc-narrow' if narrow else ' fdc-wide'}' viewBox='0 0 {W} {height}' role='img' "
         f"aria-label='{html.escape(sw('fd.fig_aria'))}' xmlns='http://www.w3.org/2000/svg' font-size='{font}'>"]
    for e in range(0, decades + 1, 2 if narrow else 1):       # recessive grid, every decade (every second narrow)
        o.append(f"<line class='gr' x1='{left}' x2='{X(K_LEAD)}' y1='{Y(10 ** e):.1f}' y2='{Y(10 ** e):.1f}'/>")
        if e % 2 == 0:
            o.append(f"<text class='ax' x='{left - 6}' y='{Y(10 ** e) + 4:.1f}' text-anchor='end'>{_pow10(e)}</text>")
    base = y0 + H_plot + pad + 16
    for k in ks:
        o.append(f"<text class='ax' x='{X(k):.1f}' y='{base}' text-anchor='middle'>{k}</text>")
        if k % 2 == 0:
            lab = str(k // 2) if narrow else (sw("fd.ax_tree") if k == 0 else sw("fd.ax_loop", n=k // 2, plural="s" if k > 2 else ""))
            o.append(f"<text class='ax lp' x='{X(k):.1f}' y='{base + 15}' text-anchor='middle'>{html.escape(lab)}</text>")
    o.append(f"<text class='ax' x='{left - 6}' y='{base}' text-anchor='end'>k</text>")
    if narrow:
        o.append(f"<text class='ax lp' x='{left - 6}' y='{base + 15}' text-anchor='end'>{html.escape(sw('fd.ax_loops_short'))}</text>")
    ends = []
    for key, cls, mark, label, pts in series:
        path = " ".join(("M" if i == 0 else "L") + f" {X(k):.1f} {Y(v):.1f}" for i, (k, v) in enumerate(pts))
        o.append(f"<g class='sr {cls}' data-series='{key}'><path class='ln' d='{path}'/>")
        for k, v in pts:
            x, y = X(k), Y(v)
            r = 3.6 if narrow else 4.2
            if mark == "circle":
                m = f"<circle class='mk' cx='{x:.1f}' cy='{y:.1f}' r='{r}'/>"
            elif mark == "ring":
                m = f"<circle class='mk hollow' cx='{x:.1f}' cy='{y:.1f}' r='{r}'/>"
            elif mark == "square":
                m = f"<rect class='mk' x='{x - r:.1f}' y='{y - r:.1f}' width='{2 * r}' height='{2 * r}' rx='1'/>"
            elif mark == "triangle":
                m = f"<path class='mk' d='M {x:.1f} {y - r * 1.2:.1f} L {x + r * 1.1:.1f} {y + r * .9:.1f} L {x - r * 1.1:.1f} {y + r * .9:.1f} Z'/>"
            else:
                m = f"<path class='mk' d='M {x:.1f} {y - r * 1.3:.1f} L {x + r * 1.1:.1f} {y:.1f} L {x:.1f} {y + r * 1.3:.1f} L {x - r * 1.1:.1f} {y:.1f} Z'/>"
            o.append(f"<g class='pt' data-k='{k}' data-v='{v}'><title>{html.escape(label)}, k = {k}: {_int(v)}</title>{m}"
                     f"<circle class='hit' cx='{x:.1f}' cy='{y:.1f}' r='9'/></g>")
        o.append("</g>")
        ends.append([Y(pts[-1][1]), label, X(pts[-1][0])])
    if not narrow:                                   # direct labels at the right end, pushed apart to 15 units
        ends.sort()
        for i in range(1, len(ends)):
            ends[i][0] = max(ends[i][0], ends[i - 1][0] + 15)
        for y, label, x in ends:
            o.append(f"<text class='dl' x='{X(K_LEAD) + 14:.1f}' y='{y + 4:.1f}'>{html.escape(label)}</text>")
    o.append("</svg>")
    return "".join(o)


def legend(keys: tuple[str, ...] | None = None) -> str:
    items = [("s-qed", "diamond", "fd.s_qed"), ("s-hist", "circle", "fd.s_hist"), ("s-back", "square", "fd.s_back"),
             ("s-sum", "triangle", "fd.s_sum"), ("s-work", "ring", "fd.s_work")]
    if keys is not None:
        items = [x for x in items if x[0][2:] in keys]
    shapes = {"circle": "<circle class='mk' cx='11' cy='7' r='4'/>", "ring": "<circle class='mk hollow' cx='11' cy='7' r='4'/>",
              "square": "<rect class='mk' x='7' y='3' width='8' height='8' rx='1'/>",
              "triangle": "<path class='mk' d='M 11 2 L 15.5 10.5 L 6.5 10.5 Z'/>",
              "diamond": "<path class='mk' d='M 11 1.5 L 15.5 7 L 11 12.5 L 6.5 7 Z'/>"}
    return "<ul class='fdc-legend'>" + "".join(
        f"<li><svg class='fdc-key' viewBox='0 0 22 14' aria-hidden='true'><g class='sr {cls}'><path class='ln' d='M 1 7 L 21 7'/>{shapes[m]}</g></svg>{sw_html(key)}</li>"
        for cls, m, key in items) + "</ul>"


def lead_table(d: dict) -> str:
    """The figure's numbers, one row an order; the last row says how each column grows."""
    c, qed = d["collapse"], d["qed"]
    rows = []
    for k in range(K_LEAD + 1):
        n = k // 2
        loops = (sw_html("fd.ax_tree") if k == 0 else
                 f"{sw_html('fd.ax_loop', n=n, plural='s' if n > 1 else '')}, \\(\\alpha{'^' + str(n) if n > 1 else ''}\\)") if k % 2 == 0 else ""
        q = f"{qed[n]:,}" if k % 2 == 0 and n in qed else ""
        rows.append(f"<tr data-k='{k}'><td class='num'>{k}</td><td class='nowrap'>{loops}</td><td class='num'>{q}</td>"
                    f"<td class='num'>{c.histories[k]:,}</td><td class='num'>{c.returning[k]:,}</td>"
                    f"<td class='num'>{_int(c.signed[k])}</td><td class='num'>{c.multiply_adds[k]:,}</td></tr>")
    grows = (f"<tr class='grows'><th scope='row' colspan='2'>{sw_html('fd.th_grows')}</th>"
             f"<td class='num'>\\(O(n!)\\)</td>"
             f"<td class='num'>\\(O(c^n)\\)</td>"
             f"<td></td><td></td><td class='num'>\\(O(n)\\)</td></tr>")
    return (
        "<div class='table-scroll'><table class='data fd-table' id='fd-lead-table'><thead><tr>"
        f"<th class='num'>{sw_html('fd.th_order')}</th><th>{sw_html('fd.th_loops')}</th>"
        f"<th class='num'>{sw_html('fd.th_qed')}</th><th class='num'>{sw_html('fd.th_hist')}</th>"
        f"<th class='num'>{sw_html('fd.th_back')}</th><th class='num'>{sw_html('fd.th_sum')}</th>"
        f"<th class='num'>{sw_html('fd.th_work')}</th>"
        "</tr></thead><tbody>" + "".join(rows) + "</tbody><tfoot>" + grows + "</tfoot></table></div>"
    )


def _src(*places: tuple[str, str | None]) -> str:
    """Places of the source as one [S] mark (site_common.mark_sources): [S], or [S 1 2 3] for several."""
    return mark_sources([f"{rel}::{fn}" if fn else rel for rel, fn in places])


def _tests(rel: str, *fns: str) -> str:
    """The tests of one claim as one [T] mark (site_common.mark_tests): [T], or [T 1 2] for several."""
    tests_rel = rel.split("physics/tests/", 1)[1]
    return mark_tests([f"{tests_rel}::{fn}" for fn in fns])


MOMENT_TEX = r"\[ a = \tfrac{g}{2} - 1 = a_2\,\alpha + a_4\,\alpha^2 + \cdots, \qquad a_2 = %s, \qquad a_4 = %s, \ldots \;<\; 0 \]"


def lead_section(d: dict) -> str:
    c = d["collapse"]
    r = {k: c.returning[k] / c.signed[k] for k in (2, 4, 6)}
    a4 = d["a4"]
    a2 = d["a2"][0]
    win = ", ".join(str(n) for n in WINDOWS)
    frac = lambda v: ("-" if v < 0 else "") + r"\tfrac{%d}{%d}" % (abs(v.numerator), v.denominator)
    moment_tex = MOMENT_TEX % (frac(a2), frac(a4[0]))
    return f"""
<section id="result">
<h2>{sw_html('fd.sec_count')}</h2>
<p>{sw_html('fd.r_intro')}</p>
<figure class="fdc-fig">
{legend()}
{chart(d, narrow=False)}
{chart(d, narrow=True)}
<figcaption>{sw_html('fd.fig_cap')} {sw_html('fd.fig_odd')}</figcaption>
</figure>
{lead_table(d)}
<p class="fd-key">{sw_html('fd.diff_note')} {sw_html('fd.diff_note2')}</p>

<ol class="fd-facts">
<li><p><strong>{sw_html('fd.f1_head')}</strong> {sw_html('fd.f1')} {_tests(TEST_FEYNMAN_REL, 'test_feynmans_sum_over_histories_is_the_matrix_power')}</p>
\\[ \\sum_{{\\gamma:\\, a \\to b}} w(\\gamma) \\;=\\; \\langle b \\,|\\, \\big((1 + gC)\\,S\\big)^{{N}} \\,|\\, a\\rangle \\;=\\; \\sum_{{k \\ge 0}} g^k A_k(a \\to b;\\, N) \\]
</li>
<li><p><strong>{sw_html('fd.f2_head')}</strong> {sw_html('fd.f2')} {_tests(TEST_FEYNMAN_REL, 'test_the_electrons_histories_are_a_binomial_times_its_corners', 'test_qeds_diagrams_grow_factorially_and_the_histories_by_a_falling_factor')}</p>
\\[ H_k(N) = \\binom{{N}}{{k}}\\, {d['first']}^{{\\lceil k/2 \\rceil}}\\, {d['turned'][0]}^{{\\lfloor k/2 \\rfloor}}, \\qquad W_k = N\\,(k+1)\\,\\big({len(ROOTS)} + \\operatorname{{nnz}} C\\big) = {d['step']:,}\\,(k+1) \\]
</li>
<li><p><strong>{sw_html('fd.f3_head')}</strong> {sw_html('fd.f3', r2=f'{r[2]:,.0f}', r4=f'{r[4]:,.0f}', r6=f'{r[6]:,.0f}')} {sw_html('fd.f3_odd')} {_tests(TEST_FEYNMAN_REL, 'test_the_signs_cancel')}</p>
\\[ \\frac{{A_2}}{{H^{{\\circ}}_2}} = \\frac{{{c.signed[2]:,}}}{{{c.returning[2]:,}}}, \\qquad \\frac{{A_4}}{{H^{{\\circ}}_4}} = \\frac{{{c.signed[4]:,}}}{{{c.returning[4]:,}}}, \\qquad \\frac{{A_6}}{{H^{{\\circ}}_6}} = \\frac{{{c.signed[6]:,}}}{{{c.returning[6]:,}}} \\]
</li>
</ol>

<h3 id="reached">{sw_html('fd.sec_reach')}</h3>
<p>{sw_html('fd.reach', a2=f'{a2.numerator}/{a2.denominator}', n_e=d['n_e'])} {_tests(TEST_ANOMALY_REL, 'test_one_loop_with_thetas_turn_is_the_same_for_every_family', 'test_against_petermann_the_sign_holds')}</p>
{moment_tex}
<p>{sw_html('fd.notreach', coef=f"{d['coef']:.4f}")} {_tests(TEST_ANOMALY_REL, 'test_target_the_one_loop_coefficient_is_schwingers', 'test_target_the_two_loop_coefficient_is_petermanns')}</p>
\\[ a_2^{{\\text{{read-out}}}} = \\frac{{{d['coef']:.4f}}}{{2\\pi}}, \\qquad a_2^{{\\text{{Schwinger}}}} = \\frac{{1}}{{2\\pi}} \\]
<p class="fd-key">{sw_html('fd.book_ref')} <a href="{book_href('magnetic-moment')}">{sw_html('fd.book_link_moment')}</a>.</p>
<p class="fd-key">{sw_html('fd.window', n=DAY, windows=win)} {_tests(TEST_ANOMALY_REL, 'test_odd_orders_vanish_and_one_loop_does_not_depend_on_the_window', 'test_two_loops')}</p>
</section>
"""


# ---- the home page's short section -------------------------------------------------------------------------------

HOME_KEYS = ("qed", "hist", "work")     # the compact figure: QED's diagrams, the histories, the matrix power's work


def home_numbers() -> dict:
    """The numbers the home section shows, read from the package: the electron's line with the photon's corners over a
    day, orders 0..K_LEAD; QED's published counts; the one-loop coefficient through the modem's read-out."""
    e = AM.lines()["e"][0]
    c = F.collapse(e, {h: 1 for h in AM.photon_roots()}, DAY, K_LEAD)
    return {"collapse": c, "qed": qed_diagrams(), "step": c.multiply_adds[0],
            "coef": AM.one_loop_modem_value(e, DAY, AM.theta_turn).real * alphabet.turn()}


def home_section(prefix: str = "") -> str:
    """The home page's short section (the owner, 18 Dec: "isn't this also front page material? Like a short section
    showing how useful this framework could already be"): a heading, three lines and the Feynman page's figure in
    compact form, linking the page. Its words are site words; its numbers the package's."""
    d = home_numbers()
    loops = max(d["qed"])
    return f"""<section id="sum-over-histories">
  <h2>{sw_html('home.soh_title')}</h2>
  <p class="lead">{sw_html('home.soh_lead', qed=f"{d['qed'][loops]:,}", loops=loops)} {sw_html('home.soh_power', step=f"{d['step']:,}")}</p>
  <figure class="fdc-fig">
  {legend(HOME_KEYS)}
  {chart(d, narrow=False, keys=HOME_KEYS)}
  {chart(d, narrow=True, keys=HOME_KEYS)}
  <figcaption>{sw_html('home.soh_cap')}</figcaption>
  </figure>
  <p class="meta-line">{sw_html('home.soh_limit', coef=f"{d['coef']:.2f}")} <a href="{prefix}feynman.html">{sw_html('home.soh_link')}</a>.</p>
</section>
"""


# ---- the page ------------------------------------------------------------------------------------------------------

def _line_of(rel: str, needle: str) -> int:
    with open(os.path.join(ROOT, rel), encoding="utf-8") as f:
        for i, line in enumerate(f, 1):
            if needle in line:
                return i
    return 1


def _code(rel: str, symbol: str | None = None, short: bool = False) -> str:
    """A link to a file of the repository (or to the line defining symbol in it); short shows the symbol only."""
    url = f"{REPO_URL}/blob/main/{rel}"
    if symbol:
        url += f"#L{_line_of(rel, 'def ' + symbol + '(')}"
    label = symbol if (short and symbol) else (
        f"{rel.split('src/python/', 1)[-1]}" + (f" · {symbol}" if symbol else ""))
    return f"<a href='{html.escape(url)}'><code>{html.escape(label)}</code></a>"


def build(site_dir: str) -> str:
    t0 = time.time()
    lead = lead_numbers()
    start = _start()
    H = MS.standing_higgs()
    c = F.standing_amplitudes(H, DAY, 6)
    M = F.standing_corners(H)
    Mu = F.corner_matrix(H, signed=False)
    nnz = int(np.count_nonzero(M))
    hist = walk(start, H, HOUR, K_DRAW)
    check_against_matrix_power(hist, start, M, HOUR, K_DRAW)

    A_day = F.histories(start, M, DAY, K_TABLE)[DAY]
    C_day = F.histories(start, Mu, DAY, K_TABLE, lifted=False)[DAY]
    C_hour = F.histories(start, Mu, HOUR, K_TABLE, lifted=False)[HOUR]
    A_hour = F.histories(start, M, HOUR, K_TABLE)[HOUR]
    s0 = INDEX[start]
    walked = Counter(h[0] for h in hist)
    p0 = P.particle(start)
    n_minus = sum(1 for v in c.values() if v < 0)
    meets = sum(1 for h in H if inner(ROOTS[int(F.tick_perm()[s0])], h) == -1)

    back2 = [h for h in hist if h[0] == 2 and ROOTS[h[2][-1][0]] == start]
    back2_plus = sum(1 for h in back2 if h[1] > 0)

    figs = []
    for k in range(K_DRAW + 1):
        ex = pick(hist, k, start, 1 if k == 0 else 4)
        cells = "".join(
            f"<figure>{draw(start, steps, sign, HOUR)}<figcaption>{caption(start, k, sign, steps)}</figcaption></figure>"
            for (_k, sign, steps) in ex
        )
        total = int(C_hour[k].sum())
        hdr = sw_html("fd.order_zero", k=k) if k == 0 else sw_html("fd.order_k", k=k, plural="s" if k > 1 else "")
        figs.append(
            f"<h3 id='order-{k}'>{hdr}</h3>\n"
            f"<div class='fd-grid'>{cells}</div>\n"
            f"<p class='fd-key'>{sw_html('fd.order_sum', k=k, total=f'{total:,}', walked=f'{walked[k]:,}', amp=_int(A_hour[k].sum()))}</p>"
        )

    rows = []
    for k in range(K_TABLE + 1):
        cost = DAY * (k + 1) * (len(ROOTS) + nnz)
        rows.append(
            "<tr>"
            f"<td class='num'>{k}</td>"
            f"<td class='num'>{int(C_hour[k].sum()):,}</td>"
            f"<td class='num'>{int(C_day[k].sum()):,}</td>"
            f"<td class='num'>{int(C_day[k, s0]):,}</td>"
            f"<td class='num'>{_int(A_day[k, s0])}</td>"
            f"<td class='num'>{cost:,}</td>"
            "</tr>"
        )
    table = (
        "<div class='table-scroll'><table class='data fd-table'><thead><tr>"
        f"<th class='num'>{sw_html('fd.th_order')}</th>"
        f"<th class='num'>{sw_html('fd.th_hour', hour=HOUR)}</th>"
        f"<th class='num'>{sw_html('fd.th_day', day=DAY)}</th>"
        f"<th class='num'>{sw_html('fd.th_back')}</th>"
        f"<th class='num'>{sw_html('fd.th_sum')} \\(A_k\\)</th>"
        f"<th class='num'>{sw_html('fd.th_cost')}</th>"
        "</tr></thead><tbody>" + "".join(rows) + "</tbody></table></div>"
    )
    elapsed = time.time() - t0

    tests = "".join(f"<li>{_code(rel, fn)}</li>" for rel, fn in TESTS)
    body = f"""
<header class="hero">
  <h1>{sw_html('fd.title')}</h1>
  <p class="lead">{sw_html('fd.lead')}</p>
  <p class="meta-line">{sw_html('fd.meta')} {_src((FEYNMAN_REL, None))}</p>
</header>
{lead_section(lead)}

<section id="rules">
<h2>{sw_html('fd.sec_rules')}</h2>
<p>{sw_html('fd.rule_line')} {_src((FEYNMAN_REL, 'tick_signs'))}</p>
\\[ E_a \\;\\mapsto\\; \\eta(a)\\, E_{{wa}}, \\qquad w = s_0 s_1 \\cdots s_8,\\quad w^{{{DAY}}} = 1 . \\]
<p>{sw_html('fd.rule_corner')} {_src((FEYNMAN_REL, 'eps'), (FEYNMAN_REL, 'standing_amplitudes'), (FEYNMAN_REL, 'corner_matrix'))}</p>
\\[ [E_a, E_h] = \\varepsilon(a, h)\\, E_{{a+h}}, \\qquad w(\\gamma) = g^k \\prod_{{n=1}}^{{N}} \\eta(a_{{n-1}}) \\prod_{{\\text{{corners}}}} c_h\\, \\varepsilon(w a_{{n-1}}, h) . \\]
<p>{sw_html('fd.rule_standing', len_H=len(H), n_plus=len(H) - n_minus, n_minus=n_minus)} {_src((MASSES_REL, 'standing_higgs'))}</p>
<p>{sw_html('fd.rule_sum')} {_src((FEYNMAN_REL, 'histories'))}</p>
<p>{sw_html('fd.rule_finite')} {sw_html('fd.book_ref')} <a href="{book_href('the-road-to-the-phase')}">{sw_html('fd.book_link')}</a>.</p>
</section>

<section id="diagrams">
<h2>{sw_html('fd.sec_drawn')}</h2>
<p>{sw_html('fd.drawn_intro', name=dictionary.name(p0), charge=_frac(p0.charge), places=', '.join(str(i) for i in p0.places), hour=HOUR)} <code>{tuple(p0.root)}</code> {_src(('src/python/physics/math/kind/__init__.py', 'particle'))} ({meets} / {len(H)})</p>
<ul class="fd-key">
  <li>{sw_html('fd.key_line')}</li>
  <li>{sw_html('fd.key_corner')}</li>
  <li>{sw_html('fd.key_sign')}</li>
</ul>
<p>{sw_html('fd.cancel_note', n_back=len(back2), n_plus=back2_plus, n_minus=len(back2) - back2_plus)}</p>
{''.join(figs)}
<h3 id="count">{sw_html('fd.sec_drawn_count')}</h3>
<p>{sw_html('fd.count_intro', nnz=nnz)}</p>
{table}
<p class="fd-key">{sw_html('fd.walk_check', k_draw=K_DRAW, n_walked=f'{len(hist):,}', elapsed=f'{elapsed:.1f}')}</p>
</section>

<section id="code" class="page-foot">
<h2>{sw_html('fd.sec_code')}</h2>
<ul>
  <li>{sw_html('fd.code_pkg')} {_code(FEYNMAN_REL)}: {_code(FEYNMAN_REL, 'eps', True)}, {_code(FEYNMAN_REL, 'tick_signs', True)}, {_code(FEYNMAN_REL, 'corner_matrix', True)}, {_code(FEYNMAN_REL, 'standing_corners', True)}, {_code(FEYNMAN_REL, 'histories', True)}, {_code(MASSES_REL, 'standing_higgs')}.</li>
  <li>{sw_html('fd.code_tests')} <ul>{tests}</ul></li>
  <li>{sw_html('fd.code_gen')} {_code('tools/build_feynman_page.py')}.</li>
</ul>
</section>
"""
    page = render_shell(
        sw("fd.title"),
        active=nav_section_for("feynman.html"),
        body=body,
        narrow=False,
        mathjax=True,
        subbar=section_line("tools", "feynman", prefix=""),
    )
    os.makedirs(site_dir, exist_ok=True)
    path = os.path.join(site_dir, "feynman.html")
    with open(path, "w", encoding="utf-8") as f:
        f.write(page)
    return path


def main(argv: list[str] | None = None) -> int:
    ap = argparse.ArgumentParser(description=__doc__.splitlines()[0])
    ap.add_argument("--site", default=os.path.join(ROOT, "site"))
    a = ap.parse_args(argv)
    t0 = time.time()
    path = build(os.path.abspath(a.site))
    print(f"build_feynman_page: {os.path.relpath(path, ROOT)} in {time.time() - t0:.1f} s")
    return 0


if __name__ == "__main__":
    sys.exit(main())

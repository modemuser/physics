#!/usr/bin/env python3
"""Write site/feynman.html: Feynman diagrams drawn from the package's own histories (physics.particles.feynman).

A line is an E8 root that ticks (E_a -> eta(a) E_(Wa)); after a tick it may meet a standing root h with <a, h> = -1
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
from site_common import REPO_URL, nav_section_for, section_line  # noqa: E402

from physics import particles as P  # noqa: E402
from physics.e8 import INDEX, ROOTS, Root, inner  # noqa: E402
from physics.machine.tick import DAY, HOUR  # noqa: E402
from physics.particles import feynman as F, masses as MS  # noqa: E402

FEYNMAN_REL = "src/python/physics/particles/feynman.py"
MASSES_REL = "src/python/physics/particles/masses.py"
TESTS = (
    ("src/python/physics/tests/particles/test_masses.py", "test_the_tick_lifted_to_the_signs"),
    ("src/python/physics/tests/particles/test_masses.py", "test_electron_masses_are_the_ring_modes"),
    ("src/python/physics/tests/particles/test_particles.py", "test_every_corner_keeps_charge_and_colour"),
    ("src/python/physics/tests/modem/test_modem.py", None),
)
K_DRAW = 3          # orders drawn and walked one by one (over an hour)
K_TABLE = 6         # orders in the count table (from the matrix power)


# ---- the histories -------------------------------------------------------------------------------------------------

def _start() -> Root:
    """The left-handed charged lepton: the first root named L with charge -1."""
    return next(p.root for p in P.all_particles() if p.name == "L" and p.charge == -1)


def walk(start: Root, standing: list[Root], n_ticks: int, k_max: int) -> list[tuple[int, int, tuple]]:
    """Every history of n_ticks ticks with at most k_max corners, one by one: (k, sign, steps), a step being
    (root index after the tick and the corner, tick sign, standing root met or None, corner sign)."""
    perm, eta = F.tick_perm(), F.tick_signs(DAY)
    c = F.standing_amplitudes(standing, DAY, 6)
    corners: list[list[tuple[Root, int, int]]] = []
    for b in ROOTS:
        corners.append([(h, INDEX[Root(b) + h], c[h] * F.eps(b, h)) for h in standing if inner(b, h) == -1])
    out: list[tuple[int, int, tuple]] = []

    def go(n: int, i: int, k: int, sign: int, steps: tuple) -> None:
        if n == n_ticks:
            out.append((k, sign, steps))
            return
        j, s = int(perm[i]), sign * int(eta[i])
        go(n + 1, j, k, s, steps + ((j, int(eta[i]), None, 0),))
        if k < k_max:
            for h, jj, w in corners[j]:
                go(n + 1, jj, k + 1, s * w, steps + ((jj, int(eta[i]), h, w),))

    go(0, INDEX[start], 0, 1, ())
    return out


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
    return ("<tspan text-decoration='overline'>L</tspan>" if P.particle(h).name == "Lbar" else "L") + "⁰"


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
    run_x0, run_name = X(0), P.particle(roots[0]).name
    for n, (j, _e, h, w) in enumerate(steps, start=1):
        if h is None:
            continue
        x, y_old, y_new = X(n), Yp(ys[n - 1]), Yp(ys[n])
        pts.append((x, y_old))
        pts.append((x + dx / 2, y_new))
        runs.append((run_x0, x, y_old, run_name))
        run_x0, run_name = x + dx / 2, P.particle(ROOTS[j]).name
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
    back = " (back at the start root)" if ROOTS[steps[-1][0]] == start else ""
    where = (f"corner{'s' if len(at) > 1 else ''} after tick{'s' if len(at) > 1 else ''} {', '.join(at)}; "
             if at else "no corner, the free line; ")
    return (f"{where}ends on {_plain(end.name)}{back}. "
            f"Sign {('+1' if sign > 0 else '&minus;1')} = (&minus;1)<sup>{ticks}</sup> from the ticks "
            f"&times; (&minus;1)<sup>{corners}</sup> from the corners.")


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


CSS = """
<style>
.fd-grid { display: grid; grid-template-columns: repeat(auto-fill, minmax(340px, 1fr)); gap: 1rem 1.4rem; margin: 0.8rem 0 1.6rem; }
.fd-grid figure { margin: 0; }
.fd-grid figcaption { font-size: 13px; color: var(--muted); line-height: 1.4; margin-top: 0.2rem; }
svg.fd { width: 100%; height: auto; display: block; font-family: var(--font-ui); }
svg.fd .lv { stroke: var(--line); stroke-width: 1; stroke-dasharray: 2 3; }
svg.fd .ax { fill: var(--muted); font-size: 11px; }
svg.fd .tk { font-size: 12px; }
svg.fd .tk.pz { fill: var(--muted); }
svg.fd .ln { fill: none; stroke: var(--fg); stroke-width: 2; stroke-linejoin: round; }
svg.fd .kd { fill: var(--fg); font-size: 13px; font-family: var(--font-body); font-style: italic; }
svg.fd .st { stroke: var(--muted); stroke-width: 1.3; stroke-dasharray: 4 3; }
svg.fd .sx { fill: var(--bg); stroke: var(--muted); stroke-width: 1.2; }
svg.fd .sl { fill: var(--muted); font-size: 11px; font-family: var(--font-body); font-style: italic; }
svg.fd .vx { fill: var(--fg); }
svg.fd .sg { font-size: 13px; font-weight: 700; }
svg.fd .tot { font-size: 13px; font-weight: 700; }
svg.fd .pl { fill: var(--acc); }
svg.fd .mi { fill: var(--warn); }
.fd-key { font-size: 13.5px; color: var(--muted); }
table.fd-table thead th { text-transform: none; }
</style>
"""


def build(site_dir: str) -> str:
    t0 = time.time()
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
        figs.append(
            f"<h3 id='order-{k}'>Order {k}: {'no corner' if k == 0 else f'{k} corner' + ('s' if k > 1 else '')}</h3>\n"
            f"<div class='fd-grid'>{cells}</div>\n"
            f"<p class='fd-key'>All histories of order {k} in an hour: <strong>{total:,}</strong> "
            f"(walked one by one: {walked[k]:,}); their signed sum over every end root: "
            f"<strong>{_int(A_hour[k].sum())}</strong>.</p>"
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
        "<table class='data fd-table'><thead><tr>"
        "<th class='num'>order \\(k\\)</th>"
        f"<th class='num'>histories, one hour ({HOUR} ticks)</th>"
        f"<th class='num'>histories, one day ({DAY} ticks)</th>"
        "<th class='num'>of those, back at the start</th>"
        "<th class='num'>signed sum of those, \\(A_k\\)</th>"
        f"<th class='num'>matrix power: multiply-adds for orders 0 to \\(k\\) over a day</th>"
        "</tr></thead><tbody>" + "".join(rows) + "</tbody></table>"
    )
    elapsed = time.time() - t0

    tests = "".join(f"<li>{_code(rel, fn)}</li>" for rel, fn in TESTS)
    body = f"""
{CSS}
<header class="hero">
  <h1>Feynman diagrams from the code</h1>
  {section_line('method', 'feynman', prefix='')}
  <p class="lead">A line is a root of E8 that ticks. A corner is where it meets a standing root. A diagram is a path
  through the 240 roots, and the sum over all of them is one power of a 240 &times; 240 integer matrix.</p>
  <p class="meta-line">Every picture below is drawn from a history the generator walks through the package
  {_code(FEYNMAN_REL)}; the walk is checked against the package's matrix power on every order and every end root
  each time the page is built.</p>
</header>

<section id="rules">
<h2>The rules</h2>
<p><strong>A line.</strong> A line is one of the 240 roots \\(a\\) of E8, and the tick moves it:
\\[ E_a \\;\\mapsto\\; \\eta(a)\\, E_{{Wa}}, \\qquad W = s_0 s_1 \\cdots s_8,\\quad W^{{{DAY}}} = 1 . \\]
\\(W\\), one turn of the nine reflections of affine E8, is the tick; thirty ticks are a day, ten an hour.
\\(\\eta(a) = \\pm 1\\) is the tick's lift to the signs of the algebra (it makes the tick keep every bracket; of the
two classes of lifts, the one of order {DAY} is the one that carries amplitudes on the standing roots,
{_code(FEYNMAN_REL, 'tick_signs')}). The tick keeps a root's name and turns the ring
of five by one place.</p>

<p><strong>A corner.</strong> After a tick the line may meet a standing root \\(h\\) with \\(\\langle a, h\\rangle = -1\\).
Then \\(a + h\\) is a root, the line becomes it, and the corner carries the sign of E8's bracket:
\\[ [E_a, E_h] = \\varepsilon(a, h)\\, E_{{a+h}}, \\qquad
   \\varepsilon(a, b) = \\prod_{{i,j}} e_{{ij}}^{{\\,a_i b_j}}, \\quad
   e_{{ii}} = -1,\\; e_{{ij}} = -1 \\text{{ for }} i \\lt j \\text{{ joined in the diagram}},\\; e_{{ij}} = +1 \\text{{ otherwise}} \\]
(the standard sign of Frenkel and Kac, on simple-root coordinates; {_code(FEYNMAN_REL, 'eps')}). Each standing root
carries an amplitude \\(c_h = \\pm 1\\), the one the tick carries along its orbit ({_code(FEYNMAN_REL, 'standing_amplitudes')}),
so a corner weighs \\(g\\, c_h\\, \\varepsilon(a, h)\\). One tick allows at most one corner. Every corner keeps electric
charge and colour; the package checks each one when it builds the corners ({_code(FEYNMAN_REL, 'corner_matrix')}).</p>

<p><strong>The standing roots.</strong> The set used here is the one the package's mass tests use,
{_code(MASSES_REL, 'standing_higgs')}: the {len(H)} roots named L and \\(\\bar{{\\mathrm L}}\\) with charge 0 (the neutral members of the
lepton doublet and its conjugate), with amplitudes {len(H) - n_minus} times \\(+1\\) and {n_minus} times \\(-1\\). In a
textbook diagram this is the part the Higgs field's constant value plays: a two-point insertion that turns one kind
of line into another. Put in: which roots stand, one corner per tick at most, and the coupling \\(g\\).</p>

<p><strong>A history and its sign.</strong> A history of \\(N\\) ticks is a path \\(\\gamma = (a_0, a_1, \\dots, a_N)\\)
through the roots; it has \\(k\\) corners and weighs
\\[ w(\\gamma) = g^k \\prod_{{n=1}}^{{N}} \\eta(a_{{n-1}}) \\prod_{{\\text{{corners}}}} c_h\\, \\varepsilon(W a_{{n-1}}, h) . \\]
Every weight is \\(\\pm g^k\\): the amplitudes are whole numbers.</p>

<p><strong>The sum over histories is one matrix power.</strong> Let \\(S\\) be the signed tick on the 240 root vectors and
\\(C = \\sum_h c_h M_h\\) the corners, \\((M_h)_{{b a}} = \\varepsilon(a, h)\\) when \\(b = a + h\\). Then
\\[ \\sum_{{\\gamma:\\, a \\to b}} w(\\gamma) \\;=\\; \\langle b \\,|\\, \\big((1 + gC)\\,S\\big)^{{N}} \\,|\\, a\\rangle
   \\;=\\; \\sum_{{k \\ge 0}} g^k A_k(a \\to b;\\, N), \\]
and the order-\\(k\\) part is a recursion over ticks, one vector of 240 integers per order:
\\[ v^{{(k)}}_n = S\\, v^{{(k)}}_{{n-1}} + C\\, S\\, v^{{(k-1)}}_{{n-1}}, \\qquad v^{{(0)}}_0 = |a\\rangle,
   \\qquad A_k(a \\to b; N) = \\langle b | v^{{(k)}}_N \\rangle \\]
({_code(FEYNMAN_REL, 'histories')}). Every history is counted once, with its sign, and the matrix never lists them.</p>

<p><strong>Why no loop integrals, and nothing that diverges.</strong> In a textbook diagram each internal line carries
a momentum, and a closed loop integrates it over all values; the integrals over very large momenta diverge and must
be regularised. Here a line is one of 240 roots and time comes in whole ticks, with nothing below one tick. A sum over
histories is a finite sum of \\(\\pm 1\\)'s: at most \\(240\\) states, \\(N\\) ticks, \\(k \\le N\\) corners. There is no
integral, so there is none to diverge; the amplitudes below are exact integers.</p>
</section>

<section id="diagrams">
<h2>Drawn histories of one charged lepton</h2>
<p>The line starts on the left-handed charged lepton: the root named {p0.name} with charge
{_frac(p0.charge)} on ring places {{{', '.join(str(i) for i in p0.places)}}}, simple-root coordinates
<code>{tuple(p0.root)}</code> ({_code('src/python/physics/particles/__init__.py', 'particle')} names every root). After
each tick it can meet {meets} of the {len(H)} standing roots. Its free line comes back to itself after an hour.
Each picture is one history over an hour ({HOUR} ticks):</p>
<ul class="fd-key">
  <li>time runs left to right in ticks; the line sits at the height of its hypercharge \\(Y\\) and is labelled with the
  kind of root it is on (L, e, e<sup>c</sup>, W, ring, as the package names them);</li>
  <li>a dot is a corner, with its sign \\(c_h\\,\\varepsilon(a, h)\\); the dashed stub ending in &otimes; is the standing
  root met there (L<sup>0</sup> or \\(\\bar{{\\mathrm L}}\\)<sup>0</sup>); each corner moves \\(Y\\) by \\(\\pm\\tfrac12\\);</li>
  <li>the row \\(\\eta\\) under the tick numbers gives each tick's own sign; the number at the right
  end is the sign of the whole history.</li>
</ul>
<p>At order 2, of the {len(back2)} histories that come back to the start root after an hour, {back2_plus} count \\(+1\\)
and {len(back2) - back2_plus} count \\(-1\\): they cancel exactly. The first two pictures of order 2 are one of each.</p>
{''.join(figs)}
</section>

<section id="count">
<h2>What the matrix power collapses</h2>
<p>For each order \\(k\\): the number of individual histories (computed exactly, by the same recursion with every sign
set to \\(+1\\)), the number that come back to the start root after a day, their signed sum \\(A_k\\) (the order-\\(k\\)
amplitude for the line to be itself after a day), and what the matrix power costs. One tick of the recursion is one
signed permutation of 240 entries and one product with \\(C\\), which has {nnz:,} nonzero entries; orders
0 to \\(k\\) over \\(N\\) ticks take \\(N (k+1) (240 + {nnz})\\) multiply-adds. Odd orders never come back (each corner
moves \\(Y\\) by \\(\\pm\\tfrac12\\)).</p>
{table}
<p class="fd-key">For orders 0 to {K_DRAW} over an hour the generator also walked all {len(hist):,} histories one by one;
the counts and every signed amplitude, end root by end root, agree with the matrix power. The page took
{elapsed:.1f} s to compute.</p>
</section>

<section id="code">
<h2>The code and its tests</h2>
<ul>
  <li>The package: {_code(FEYNMAN_REL)}: {_code(FEYNMAN_REL, 'eps', True)} (the bracket's sign),
  {_code(FEYNMAN_REL, 'tick_signs', True)} (the tick's lift), {_code(FEYNMAN_REL, 'corner_matrix', True)} and
  {_code(FEYNMAN_REL, 'standing_corners', True)} (the corners), {_code(FEYNMAN_REL, 'histories', True)} (the sum over
  histories); the standing set {_code(MASSES_REL, 'standing_higgs')}.</li>
  <li>Its tests: <ul>{tests}</ul></li>
  <li>This page's generator: {_code('tools/build_feynman_page.py')}.</li>
</ul>
</section>
"""
    page = render_shell("Feynman diagrams from the code", active=nav_section_for("feynman.html"), body=body, narrow=False, mathjax=True)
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

#!/usr/bin/env python3
"""Write site/feynman.html: Feynman diagrams drawn from the package's own histories (physics.modem.screen.feynman).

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
from site_common import REPO_URL, nav_section_for, section_line  # noqa: E402
from book_pages import book_href  # noqa: E402  (the book is a page per chapter: links go to the page holding the anchor)
from site_words import sw, sw_html  # noqa: E402

from physics.math import kind as P  # noqa: E402
from physics.observer import dictionary  # noqa: E402
from physics.math.e8 import INDEX, ROOTS, Root, inner  # noqa: E402
from physics.machine.tick import DAY  # noqa: E402
from physics.math.counts import HOUR
from physics.modem.screen import feynman as F
from physics.observer.particles import masses as MS  # noqa: E402

FEYNMAN_REL = "src/python/physics/modem/screen/feynman.py"
MASSES_REL = "src/python/physics/observer/particles/masses.py"
TESTS = (
    ("src/python/physics/tests/observer/particles/test_masses.py", "test_the_tick_lifted_to_the_signs"),
    ("src/python/physics/tests/observer/particles/test_masses.py", "test_electron_masses_are_the_ring_modes"),
    ("src/python/physics/tests/math/kind/test_particles.py", "test_every_corner_keeps_charge_and_colour"),
    ("src/python/physics/tests/modem/test_modem.py", None),
)
K_DRAW = 3          # orders drawn and walked one by one (over an hour)
K_TABLE = 6         # orders in the count table (from the matrix power)


# ---- the histories -------------------------------------------------------------------------------------------------

def _start() -> Root:
    """The left-handed charged lepton: the first root named L with charge -1."""
    return next(p.root for p in P.all_particles() if dictionary.name(p) == "L" and p.charge == -1)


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
  <p class="meta-line">{sw_html('fd.meta')} ({_code(FEYNMAN_REL)})</p>
</header>

<section id="rules">
<h2>{sw_html('fd.sec_rules')}</h2>
<p>{sw_html('fd.rule_line')} {_code(FEYNMAN_REL, 'tick_signs')}</p>
\\[ E_a \\;\\mapsto\\; \\eta(a)\\, E_{{wa}}, \\qquad w = s_0 s_1 \\cdots s_8,\\quad w^{{{DAY}}} = 1 . \\]
<p>{sw_html('fd.rule_corner')} {_code(FEYNMAN_REL, 'eps')}, {_code(FEYNMAN_REL, 'standing_amplitudes')}, {_code(FEYNMAN_REL, 'corner_matrix')}</p>
\\[ [E_a, E_h] = \\varepsilon(a, h)\\, E_{{a+h}}, \\qquad w(\\gamma) = g^k \\prod_{{n=1}}^{{N}} \\eta(a_{{n-1}}) \\prod_{{\\text{{corners}}}} c_h\\, \\varepsilon(w a_{{n-1}}, h) . \\]
<p>{sw_html('fd.rule_standing', len_H=len(H), n_plus=len(H) - n_minus, n_minus=n_minus)} {_code(MASSES_REL, 'standing_higgs')}</p>
<p>{sw_html('fd.rule_sum')} {_code(FEYNMAN_REL, 'histories')}</p>
\\[ \\sum_{{\\gamma:\\, a \\to b}} w(\\gamma) \\;=\\; \\langle b \\,|\\, \\big((1 + gC)\\,S\\big)^{{N}} \\,|\\, a\\rangle \\;=\\; \\sum_{{k \\ge 0}} g^k A_k(a \\to b;\\, N) \\]
<p>{sw_html('fd.rule_finite')} {sw_html('fd.book_ref')} <a href="{book_href('the-road-to-the-phase')}">{sw_html('fd.book_link')}</a>.</p>
</section>

<section id="diagrams">
<h2>{sw_html('fd.sec_drawn')}</h2>
<p>{sw_html('fd.drawn_intro', name=dictionary.name(p0), charge=_frac(p0.charge), places=', '.join(str(i) for i in p0.places), hour=HOUR)} <code>{tuple(p0.root)}</code> ({_code('src/python/physics/math/kind/__init__.py', 'particle')}; {meets} / {len(H)})</p>
<ul class="fd-key">
  <li>{sw_html('fd.key_line')}</li>
  <li>{sw_html('fd.key_corner')}</li>
  <li>{sw_html('fd.key_sign')}</li>
</ul>
<p>{sw_html('fd.cancel_note', n_back=len(back2), n_plus=back2_plus, n_minus=len(back2) - back2_plus)}</p>
{''.join(figs)}
</section>

<section id="count">
<h2>{sw_html('fd.sec_count')}</h2>
<p>{sw_html('fd.count_intro', nnz=nnz)}</p>
{table}
<p class="fd-key">{sw_html('fd.walk_check', k_draw=K_DRAW, n_walked=f'{len(hist):,}', elapsed=f'{elapsed:.1f}')}</p>
</section>

<section id="code">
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

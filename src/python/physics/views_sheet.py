"""The views sheet (run 2560): the cube of physics unwrapped onto one page, every axis drawn in the modem's u.

Each of c, hbar, G, k_B runs over x in [0, oo] with the three points 0, 1, oo (P1 over F2). Every axis is drawn in the
modem's projection (physics.modem.projection; kinematics.u_of_x)

    u = tanh(phi) = (x - 1)/(x + 1),   x = e^(2 phi),

so 0, 1, oo stand at -1, 0, +1, equally spaced, and x -> 1/x is u -> -u. On the c axis x = c^2 (run 2546); the three
points are the same. The centre, u = 0 on every axis, is the machine: c = hbar = G = k_B = 1, every quantity a pure
number. Four axes of three points give 81 corners, drawn as a nested grid: an outer 3x3 for c and hbar, an inner 3x3
in each outer cell for G and k_B.

Where a law stands (one rule for every law of cube.LAWS):
- hbar, G, k_B: as cube.corner, the constants the law carries. A constant carried stands at x = 1 (u = 0); one not
  carried at x = 0 (u = -1), the limit where it drops out (kinematics.LIMITS: classical, flat and decoupled, without
  fluctuations). No law of cube.LAWS stands at x = oo of these three.
- c: c enters physics as 1/c (Galilei's [K, P] vanishes as c -> oo), so a law whose form carries no c holds in the slow
  limit, c -> oo, Galilei, u = +1; a law whose form carries c stands at c = 1, Poincare, u = 0. This is Okun's cube,
  whose axis is 1/c. The forms are cube.LAWS's (the comment beside each law); NO_C lists the twelve that carry no c.
  No law stands at c -> 0 (Carroll); that point is named by its algebra alone.
- in-between laws: u_i = |p_i| / max_j |p_j| - 1, with p the group's primitive exponent vector over (hbar, G, k_B)
  (over several groups the largest u_i). On a corner law (entries in -1, 0, 1) this is cube.corner exactly; on the four
  in-between laws it puts the law on the edge between the two corners its support and its largest entry name, at the
  fraction its exponents give (Stefan-Boltzmann k_B^4 / hbar^3: u_hbar = 3/4 - 1 = -1/4). The sign of an exponent
  is dropped, as cube.corner drops it: hbar and 1/hbar both carry hbar.

Named theories stand where laws of cube.LAWS put them (THEORIES; every law of a name at one corner), or where a
kinematical algebra puts them on the c axis (Carroll, Poincare, Galilei, kinematics.c_axis, with hbar = G = k_B = 0).
Names wanted and not placed are in NOT_PLACED with what is missing.

    u_of_x, x_of_u                  the projection on three points (and any x)
    law_u(name)                     a law's place
    corners(), corner_at(u)         the 81 corners: u, x, laws, names, the machine
    in_between()                    the four in-between laws on their edges
    theory_places(), THEORIES       the named theories
    outer_pair_scores(), OUTER      why c and hbar go outside
    render()                        the A3 page (LaTeX, TikZ)
"""
from __future__ import annotations

import math
import re
from fractions import Fraction
from functools import lru_cache
from itertools import combinations, product
from typing import NamedTuple

from physics import cube
from physics.spacetime import kinematics as K

BORROWED_LAWS: tuple[str, ...] = ("textbook_law_groups",)     # NO_C reads the textbook forms of cube.LAWS

AXES = ("c", "hbar", "G", "k_B")
OUTER = ("c", "hbar")                     # the outer 3x3; outer_pair_scores() says why
INNER = ("G", "k_B")
INF = math.inf

# The laws of cube.LAWS whose textbook form (the comment beside each law in cube.py) carries no c: they hold in the slow
# limit, c -> oo. Every other law's form carries c (Coulomb and Ampere as cube.py writes them, with alpha hbar c).
NO_C: frozenset[str] = frozenset({
    "Newton",            # F = G m1 m2 / r^2
    "de Broglie",        # p = hbar k
    "Heisenberg",        # dx dp >= hbar / 2
    "Schroedinger",      # i hbar d psi = -(hbar^2 / 2m) lap psi + V psi
    "von Klitzing",      # R_K e^2 = 2 pi hbar
    "ideal gas",         # p V = N k_B T
    "Fermi energy",      # E_F = hbar^2 (3 pi^2 n)^(2/3) / 2m
    "Boltzmann factor",  # exp(-E / k_B T)
    "equipartition",     # <E> = k_B T / 2
    "COW",               # phase = m g h t / hbar
    "Jeans",             # lambda_J^2 = pi k_B T / (G rho m)
    "thermal wavelength",  # lambda_th^2 = 2 pi hbar^2 / (m k_B T)
})

# name -> ("laws", the laws of cube.LAWS that put it) or ("algebra", the kinematical algebra on the c axis)
THEORIES: dict[str, tuple[str, object]] = {
    "Carroll": ("algebra", "Carroll"),
    "special relativity": ("algebra", "Poincare"),
    "Galilei mechanics": ("algebra", "Galilei"),
    "Newton's gravity": ("laws", ("Newton",)),
    "general relativity": ("laws", ("Einstein", "Schwarzschild", "Tolman")),
    "quantum mechanics": ("laws", ("Schroedinger", "Heisenberg", "de Broglie")),
    "Dirac": ("laws", ("Dirac", "Compton")),
    "quantum electrodynamics": ("laws", ("Coulomb", "Ampere")),
    "statistical mechanics": ("laws", ("ideal gas", "Boltzmann factor", "equipartition")),
    "black-body radiation": ("laws", ("Planck's law", "Wien")),
    "gravity in quantum mechanics": ("laws", ("COW",)),
    "the Planck units": ("laws", ("Planck length", "Planck mass")),
    "self-gravitating gas": ("laws", ("Jeans",)),
    "black-hole thermodynamics": ("laws", ("Hawking temperature", "Bekenstein-Hawking")),
}

NOT_PLACED: tuple[tuple[str, str], ...] = (
    ("quantum field theory in general", "no law of cube.LAWS beyond Dirac and alpha hbar c; QED stands at Dirac's corner"),
    ("Maxwell's classical electromagnetism", "cube.LAWS writes Coulomb and Ampere with alpha hbar c, which puts them at "
                                             "hbar; an SI form would put them beside special relativity"),
    ("quantum statistical mechanics", "its corner (c -> oo, hbar, k_B) holds no law; its law, the thermal wavelength, "
                                      "is in-between, on the edge up from quantum mechanics"),
    ("relativistic statistical mechanics", "the corner (c = 1, k_B) holds no law of cube.LAWS"),
    ("ultra-local (Carroll) gravity", "G -> oo is Carroll from the literature (kinematics.LIMITS); no law of cube.LAWS "
                                      "stands at G -> oo"),
    ("hbar -> oo, k_B -> oo", "open in kinematics.LIMITS: nothing found"),
    ("de Sitter, anti de Sitter, Newton-Hooke", "they need the curvature axis R, not one of these four"),
)


# ---- the projection on the axes -------------------------------------------------------------------------------------

def u_of_x(x) -> Fraction | int:
    """u = (x - 1)/(x + 1): 0, 1, oo -> -1, 0, +1 (ints there), any other x >= 0 as a Fraction."""
    if x == INF or (hasattr(x, "is_infinite") and x.is_infinite):
        return 1
    x = Fraction(x)
    u = (x - 1) / (x + 1)
    return int(u) if u.denominator == 1 else u


def x_of_u(u) -> float | Fraction | int:
    """the inverse on [-1, 1]: x = (1 + u)/(1 - u); u = 1 is oo."""
    if u == 1:
        return INF
    x = (1 + Fraction(u)) / (1 - Fraction(u))
    return int(x) if x.denominator == 1 else x


@lru_cache(maxsize=1)
def c_axis_names() -> dict[int, str]:
    """the kinematical algebra at each point of the c axis (flat), keyed by u: Carroll, Poincare, Galilei"""
    flat = K.c_axis()["flat"]
    return {u_of_x(INF if x == K.sp.oo else x): n for x, n in flat.items()}


# ---- laws -----------------------------------------------------------------------------------------------------------

def law_u(name: str) -> tuple:
    """a law's place (u_c, u_hbar, u_G, u_kB): u_i = |p_i| / max |p| - 1 over its groups (the largest), c by NO_C"""
    best = [Fraction(-1)] * 3
    for e, _ in cube.LAWS[name]:
        p = cube.primitive(e)
        m = max(abs(a) for a in p)
        best = [max(b, Fraction(abs(a), m) - 1) for b, a in zip(best, p)]
    out = [1 if name in NO_C else 0] + best
    return tuple(int(a) if Fraction(a).denominator == 1 else Fraction(a) for a in out)


def monomial_tex(name: str) -> str:
    """the constants of a law's groups as written: hbar^a G^b k_B^d"""
    sym = (r"\hbar", "G", "k_B")
    parts = []
    for e, _ in cube.LAWS[name]:
        s = r"\,".join(f"{x}" if a == 1 else f"{x}^{{{a}}}" for x, a in zip(sym, e) if a)
        parts.append(s or "1")
    return "$" + ",\\ ".join(parts) + "$"


@lru_cache(maxsize=1)
def theory_places() -> dict[str, tuple]:
    """each named theory's place: the common place of its laws, or its algebra's point on c with the rest at 0"""
    names = c_axis_names()
    out = {}
    for n, (kind, what) in THEORIES.items():
        if kind == "laws":
            us = {law_u(law) for law in what}
            assert len(us) == 1, (n, us)
            out[n] = us.pop()
        else:
            (u,) = [u for u, a in names.items() if a == what]
            out[n] = (u, -1, -1, -1)
    return out


# ---- the 81 corners -------------------------------------------------------------------------------------------------

class Corner(NamedTuple):
    u: tuple[int, int, int, int]         # over AXES
    laws: tuple[str, ...]
    names: tuple[str, ...]

    @property
    def x(self) -> tuple:
        return tuple(x_of_u(a) for a in self.u)

    @property
    def machine(self) -> bool:
        return self.u == (0, 0, 0, 0)


@lru_cache(maxsize=1)
def corners() -> tuple[Corner, ...]:
    laws: dict[tuple, list[str]] = {}
    for n in cube.LAWS:
        if cube.is_corner_law(n):
            laws.setdefault(law_u(n), []).append(n)
    places = theory_places()
    return tuple(Corner(u, tuple(laws.get(u, ())), tuple(n for n, p in places.items() if p == u))
                 for u in product((-1, 0, 1), repeat=4))


def corner_at(u) -> Corner:
    (c,) = [c for c in corners() if c.u == tuple(u)]
    return c


class InBetween(NamedTuple):
    law: str
    u: tuple
    axis: str                            # the axis along which it lies between two corners
    ends: tuple[tuple, tuple]            # the corners at u = -1 and u = 0 on that axis


def in_between() -> list[InBetween]:
    out = []
    for n in cube.LAWS:
        if cube.is_corner_law(n):
            continue
        u = law_u(n)
        off = [i for i, a in enumerate(u) if a not in (-1, 0, 1)]
        assert len(off) == 1, (n, u)
        i = off[0]
        ends = tuple(tuple(v if j == i else a for j, a in enumerate(u)) for v in (-1, 0))
        out.append(InBetween(n, u, AXES[i], ends))
    return out


def outer_pair_scores() -> dict[tuple[str, str], int]:
    """for each pair of axes put outside: how many named theories stand at the inner origin of their outer cell (the
    other two constants at x = 0), so that the outer grid reads as those theories with the inner two switched off"""
    places = theory_places()
    out = {}
    for pair in combinations(AXES, 2):
        inner = [i for i, a in enumerate(AXES) if a not in pair]
        out[pair] = sum(all(p[i] == -1 for i in inner) for p in places.values())
    return out


# ---- the page -------------------------------------------------------------------------------------------------------

LAW_TEX = {"Schroedinger": r"Schr\"odinger", "Ampere": r"Amp\`ere", "alpha_G": r"$\alpha_G$",
           "Bekenstein-Hawking": "Bekenstein--Hawking", "Stefan-Boltzmann": "Stefan--Boltzmann"}
W, H = 42.0, 25.5                        # an inner cell, mm
LANE = 0.9                               # the in-between lines run at this fraction of a cell's width


def _frac_tex(a) -> str:
    a = Fraction(a)
    s = "-" if a < 0 else ("+" if a > 0 else "")
    a = abs(a)
    return s + (str(a.numerator) if a.denominator == 1 else rf"\tfrac{{{a.numerator}}}{{{a.denominator}}}")


def _pos(u) -> tuple[float, float]:
    """the grid position (mm) of a place: outer c and hbar in steps of three cells, inner G and k_B in steps of one"""
    uc, uh, ug, uk = (float(a) for a in u)
    return (3 * (uc + 1) + (ug + 1)) * W, (3 * (uh + 1) + (uk + 1)) * H


def _tex_text(s: str) -> str:
    for word, tex in (("hbar", r"$\hbar$"), ("k_B", "$k_B$"), ("oo", r"$\infty$"), ("alpha", r"$\alpha$")):
        s = re.sub(rf"\b{word}\b", lambda _: tex, s)
    return s.replace("->", r"$\to$")


def render() -> str:
    lim = {a: {0: K.LIMITS[a][0][0].split(":")[0], 1: K.LIMITS[a][K.sp.oo][0].split(":")[0]} for a in AXES}
    cnames = {-1: "Carroll", 0: r"Poincar\'e", 1: "Galilei"}
    assert {u: n.replace(r"\'e", "e") for u, n in cnames.items()} == c_axis_names()
    sym = {"c": "c", "hbar": r"\hbar", "G": "G", "k_B": "k_B"}
    xs = {-1: "0", 0: "1", 1: r"\infty"}
    L = []
    a = L.append
    a(r"""\documentclass{article}
\usepackage[a3paper,landscape,margin=8mm]{geometry}
\usepackage[T1]{fontenc}
\usepackage{lmodern,amsmath,amssymb,tikz}
\pagestyle{empty}
\hyphenpenalty=10000 \exhyphenpenalty=10000
\begin{document}
\noindent\begin{tikzpicture}[x=1mm,y=1mm]""")
    gw, gh = 9 * W, 9 * H
    a(rf"\node[anchor=south west,font=\Large\bfseries] at (-12,{gh + 13:.1f}) {{The views: the cube of physics in the "
      rf"modem's $u$}};")
    a(rf"\node[anchor=south east,font=\small] at ({gw + 6:.1f},{gh + 14:.1f}) {{$u=\tanh\varphi=\dfrac{{x-1}}{{x+1}}$, "
      rf"$x=e^{{2\varphi}}$: \ $x=0,1,\infty \mapsto u=-1,0,+1$; \ $x\mapsto 1/x$ is $u\mapsto -u$}};")
    # the machine
    cx, cy = _pos((0, 0, 0, 0))
    a(rf"\fill[yellow!25] ({cx:.1f},{cy:.1f}) rectangle ({cx + W:.1f},{cy + H:.1f});")
    # the grid
    for i in range(10):
        style = "very thick" if i % 3 == 0 else "gray!50"
        a(rf"\draw[{style}] ({i * W:.1f},0) -- ({i * W:.1f},{gh:.1f});")
        a(rf"\draw[{style}] (0,{i * H:.1f}) -- ({gw:.1f},{i * H:.1f});")
    a(rf"\draw[red!70!black,line width=1.2pt] ({cx:.1f},{cy:.1f}) rectangle ({cx + W:.1f},{cy + H:.1f});")
    # outer axis labels: c on top, hbar on the left
    for uc in (-1, 0, 1):
        x0 = (3 * (uc + 1) + 1.5) * W
        a(rf"\node[font=\small,anchor=south] at ({x0:.1f},{gh + 1:.1f}) {{$c{r'\to ' if uc else '='}{xs[uc]}$ "
          rf"\ ($x=c^2={xs[uc]}$, $u={_frac_tex(uc) or '0'}$): \textbf{{{cnames[uc]}}}}};")
    for uh in (-1, 0, 1):
        y0 = (3 * (uh + 1) + 1.5) * H
        word = {-1: lim["hbar"][0], 0: "the unit", 1: lim["hbar"][1]}[uh]
        a(rf"\node[font=\small,rotate=90,anchor=south] at (-1,{y0:.1f}) {{$\hbar{r'\to ' if uh else '='}{xs[uh]}$ "
          rf"\ ($x={xs[uh]}$, $u={_frac_tex(uh) or '0'}$): \textbf{{{word}}}}};")
    # inner axis labels: G under every column, k_B right of every row
    for i in range(9):
        ug = i % 3 - 1
        a(rf"\node[font=\scriptsize,anchor=north] at ({(i + 0.5) * W:.1f},-0.5) {{$G{r'\to ' if ug else '='}{xs[ug]}$, "
          rf"$u_G={_frac_tex(ug) or '0'}$}};")
    for j in range(9):
        uk = j % 3 - 1
        a(rf"\node[font=\scriptsize,rotate=-90,anchor=north] at ({gw + 0.5:.1f},{(j + 0.5) * H:.1f}) "
          rf"{{$k_B{r'\to ' if uk else '='}{xs[uk]}$, $u_k={_frac_tex(uk) or '0'}$}};")
    # the corners
    for c in corners():
        x0, y0 = _pos(c.u)
        lines = []
        if c.machine:
            lines.append(r"\textbf{\color{red!70!black}the machine: $c = \hbar = G = k_B = 1$}")
        lines += [rf"\textbf{{{n}}}" for n in c.names]
        lines += [rf"{{\tiny {LAW_TEX.get(n, n)} {monomial_tex(n)}}}" for n in c.laws]
        if lines:
            body = r"\\".join(lines)
            a(rf"\node[anchor=north west,align=left,font=\scriptsize,text width={LANE * W - 2.5:.1f}mm,inner sep=0pt] at "
              rf"({x0 + 1:.1f},{y0 + H - 1.2:.1f}) {{{body}}};")
        ustr = ",".join(_frac_tex(v) or "0" for v in c.u)
        a(rf"\node[anchor=south west,font=\tiny,gray,inner sep=0.6pt] at ({x0:.1f},{y0:.1f}) {{$({ustr})$}};")
    # in-between laws on their edges
    groups: dict[tuple, list[InBetween]] = {}
    for b in in_between():
        groups.setdefault((b.ends, b.u), []).append(b)
    for (ends, u), bs in groups.items():
        (xa, ya), (xb, yb), (xp, yp) = _pos(ends[0]), _pos(ends[1]), _pos(u)
        vertical = bs[0].axis in ("hbar", "k_B")
        if vertical:
            lx = xa + LANE * W
            pa, pb, pp = (lx, ya + 0.5 * H), (lx, yb + 0.5 * H), (lx, yp + 0.5 * H)
        else:
            ly = ya + 0.16 * H
            pa, pb, pp = (xa + 0.5 * W, ly), (xb + 0.5 * W, ly), (xp + 0.5 * W, ly)
        a(rf"\draw[blue!70!black,densely dashed] ({pa[0]:.1f},{pa[1]:.1f}) -- ({pb[0]:.1f},{pb[1]:.1f});")
        for p in (pa, pb):
            a(rf"\fill[blue!70!black] ({p[0]:.1f},{p[1]:.1f}) circle (0.5);")
        a(rf"\fill[blue!70!black] ({pp[0]:.1f},{pp[1]:.1f}) circle (1.1);")
        i = AXES.index(bs[0].axis)
        label = "; ".join(rf"{LAW_TEX.get(b.law, b.law)} {monomial_tex(b.law)}" for b in bs)
        label += rf" \ ($u_{{{sym[bs[0].axis]}}}={_frac_tex(u[i])}$)"
        mid = ((pa[0] + pb[0]) / 2, (pa[1] + pb[1]) / 2)
        if vertical:
            a(rf"\node[font=\tiny,text=blue!70!black,rotate=90,anchor=north,fill=white,inner sep=0.6pt] at "
              rf"({mid[0] + 1.0:.1f},{mid[1]:.1f}) {{{label}}};")
        else:
            a(rf"\node[font=\tiny,text=blue!70!black,anchor=south,fill=white,inner sep=0.6pt] at "
              rf"({mid[0]:.1f},{mid[1] + 0.8:.1f}) {{{label}}};")
    # the key
    keys = [
        r"\textbf{Where a law stands.} On $\hbar$, $G$, $k_B$: at $u=0$ on each constant its form carries, at $u=-1$ on "
        r"each it does not (the limit where it drops out). On $c$: at $u=0$ (Poincar\'e) if its form carries $c$, at "
        r"$u=+1$ (Galilei, the slow limit, $1/c=0$) if not. Nothing stands at $c\to0$ but Carroll's algebra.",
        r"\textbf{In-between} (blue, on the edge between two corners): $u_i=|p_i|/\max_j|p_j|-1$, $p$ the primitive "
        r"exponents over $(\hbar,G,k_B)$; on every corner law this is its corner.",
        r"\textbf{Limits at the ends:} " + "; ".join(
            rf"${sym[x]}\to0$: {lim[x][0]}, ${sym[x]}\to\infty$: {lim[x][1]}" for x in ("hbar", "G", "k_B")) + ".",
        r"\textbf{Named and not placed:} " + "; ".join(rf"{_tex_text(n)} ({_tex_text(w)})" for n, w in NOT_PLACED) + ".",
    ]
    a(rf"\node[anchor=north west,text width={gw + 10:.1f}mm,font=\scriptsize,align=left,inner sep=0pt] at "
      rf"(-12,-6.5) {{{' '.join(k + r'\\' for k in keys)}}};")
    a(r"""\end{tikzpicture}
\end{document}
""")
    return "\n".join(L)

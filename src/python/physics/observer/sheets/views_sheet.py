"""The views sheet (runs 2560, 2564): Okun's cube of theories with heat added, a tesseract of 2^4 = 16 cells, every axis
in the modem's u.

The four axes are the four constants written so that each drops out at x = 0: 1/c, hbar, G, k_B. On each axis

    u = tanh(phi) = (x - 1)/(x + 1),   x = e^(2 phi)        (physics.modem.projection; kinematics.u_of_x)

puts x = 0, 1, oo at u = -1, 0, +1, equal steps, and x -> 1/x is u -> -u. On the 1/c axis x = 1/c^2 (run 2546 takes
x = c^2; the mirror turns one into the other). Physics lives on [0, 1] of every axis: x = 0 is the limit where the
constant drops out (Galilean for 1/c -> 0, classical for hbar -> 0, non-gravitational for G -> 0, thermodynamics
without fluctuations for k_B -> 0), x = 1 is the machine's unit. Run 2560 drew all three points of each axis, 3^4 = 81
corners, and the drawing showed the half x -> oo empty of laws: no law of cube.LAWS has an entry u > 0. So the sheet
keeps {-1, 0}^4, 16 cells, a 4x4 grid (outer 1/c and hbar: the four mechanics Galilei, special relativity,
Schroedinger, Dirac; inner G and k_B), and states the cut-away half in one note (mirror_note): Carroll at c -> 0,
ultra-local gravity at G -> oo, hbar -> oo and k_B -> oo open. Shifted by 1/2 the 16 cells are (+-1/2)^4, the shape of
the rotation sheet's corners (the tesseract's). The cells with k_B -> 0 are Okun's cube (Okun 1991); k_B switches heat on.

Where a law stands (one rule for every law of cube.LAWS):
- hbar, G, k_B: as cube.corner, the constants the law carries. A constant carried stands at x = 1 (u = 0); one not
  carried at x = 0 (u = -1).
- 1/c: a law whose textbook form carries no c holds at 1/c = 0 (Galilei, u = -1); one whose form carries c stands at
  1/c = 1 (Poincare, u = 0). NO_C lists the twelve that carry no c; FORM_TEX writes every form, and a test checks
  that the constants in each form are exactly those of its place.
- in-between laws: u_i = |p_i| / max_j |p_j| - 1, with p the group's primitive exponent vector over (hbar, G, k_B)
  (over several groups the largest u_i). On a corner law this is cube.corner exactly; on the four in-between laws it
  puts the law on the edge between two cells at the fraction its exponents give (Stefan-Boltzmann k_B^4 / hbar^3:
  u_hbar = 3/4 - 1 = -1/4).

Every cell carries a name: put by laws of cube.LAWS (THEORIES), by a kinematical algebra on the 1/c axis (Galilei,
Poincare, kinematics.c_axis), or, where no law of cube.LAWS stands, by the literature (LITERATURE, with the literature's
law and why cube.LAWS has none there). Okun's eight names (OKUN) stand on the cells with k_B -> 0.

    u_of_x, x_of_u, mirror            the projection on the axes, and x -> 1/x
    law_u(name), constants_in(tex)    a law's place; the constants a written form carries
    corners(), corner_at(u)           the 16 cells: u, x, laws, names, the machine
    in_between()                      the four in-between laws on their edges
    theory_places(), THEORIES         the named theories
    column_cells(), columns_note()    where the big sheet's view columns stand
    cut_away(), mirror_note()         the half x -> oo, stated, not drawn
    outer_pair_scores(), OUTER        why 1/c and hbar go outside
    render()                          the A3 page (LaTeX, TikZ)
"""
from __future__ import annotations

import math
import re
from collections.abc import Mapping
from fractions import Fraction
from functools import lru_cache
from itertools import combinations, product
from typing import NamedTuple

from physics.math import cube
from physics.observer.sheets import unskew
from physics.cache import freeze
from physics.observer.sheets.cheatsheet import fill
from physics.observer.spacetime import kinematics as K

BORROWED_LAWS: tuple[str, ...] = ("textbook_law_groups",)     # NO_C and FORM_TEX read the textbook forms of cube.LAWS

AXES = ("1/c", "hbar", "G", "k_B")
OUTER = ("1/c", "hbar")                   # the outer 2x2; outer_pair_scores() says why
INNER = ("G", "k_B")
INF = math.inf
SYM = {"1/c": "1/c", "hbar": r"\hbar", "G": "G", "k_B": "k_B"}

# The laws of cube.LAWS whose textbook form carries no c: they hold in the slow limit, 1/c -> 0.
NO_C: frozenset[str] = frozenset({
    "Newton", "de Broglie", "Heisenberg", "Schroedinger", "von Klitzing", "ideal gas", "Fermi energy",
    "Boltzmann factor", "equipartition", "COW", "Jeans", "thermal wavelength",
})

# The textbook form of every law of cube.LAWS (as the comment beside each law in cube.py; Coulomb and Ampere through
# alpha hbar c as cube.LAWS writes them; Planck's law with h = 2 pi hbar).
FORM_TEX: dict[str, str] = {name: fill(tex) for name, tex in {
    "Newton": r"$F = G m_1 m_2/r^2$",
    "Schwarzschild": r"$r_s = 2GM/c^2$",
    "Einstein": r"$G_{\mu\nu} = 8\pi G\, T_{\mu\nu}/c^4$",
    "Tolman": r"$T\sqrt{g_{00}} = \mathrm{const}$, $g_{00} = 1 - 2GM/(rc^2)$",
    "Compton": r"$\lambda = \hbar/(mc)$",
    "de Broglie": r"$p = \hbar k$",
    "Heisenberg": r"$\Delta x\,\Delta p \ge \hbar/2$",
    "Dirac": r"$i\hbar\,\partial_t\psi = (c\,\boldsymbol\alpha\cdot\mathbf p + \beta m c^2)\psi$",
    "Schroedinger": r"$i\hbar\,\partial_t\psi = -\tfrac{\hbar^2}{2m}\nabla^2\psi + V\psi$",
    "Coulomb": r"$F = \alpha\hbar c/r^2$",
    "Ampere": r"$F/\ell = 2\alpha\hbar\, I_1 I_2/(e^2 c\, r)$",
    "von Klitzing": r"$R_K = 2\pi\hbar/e^2$",
    "ideal gas": r"$pV = N k_B T$",
    "Fermi energy": r"$E_F = \tfrac{\hbar^2}{2m}(3\pi^2 n)^{2/3}$",
    "Boltzmann factor": r"$P \propto e^{-E/k_B T}$",
    "equipartition": r"$\langle E\rangle = \tfrac12 k_B T$",
    "Unruh": r"$T = \hbar a/(2\pi c\, k_B)$",
    "Wien": r"$\lambda_{\max} T = 2\pi\hbar c/(x_W k_B)$",
    "Planck's law": r"$B_\nu = \dfrac{4\pi\hbar\nu^3/c^2}{e^{2\pi\hbar\nu/k_B T} - 1}$",
    "Hawking temperature": r"$T_H = \hbar c^3/(8\pi G M k_B)$",
    "Bekenstein-Hawking": r"$S = k_B c^3 A/(4 G\hbar)$",
    "Bekenstein bound": r"$S \le 2\pi k_B R E/(\hbar c)$",
    "COW": r"$\Delta\phi = m g h t/\hbar$, $g = GM/r^2$",
    "alpha_G": r"$\alpha_G = G m^2/(\hbar c)$",
    "Planck length": r"$\ell_P^2 = \hbar G/c^3$",
    "Planck mass": r"$m_P^2 = \hbar c/G$",
    "Chandrasekhar": r"$M_{\mathrm{Ch}}\, m_p^2 \propto (\hbar c/G)^{3/2}$",
    "Jeans": r"$\lambda_J^2 = \pi k_B T/(G\rho m)$",
    "Stefan-Boltzmann": r"$\sigma = \pi^2 k_B^4/(\fn{observer.spacetime.evaporation.stefan_boltzmann_pi_squared_denominator}\,\hbar^3 c^2)$",
    "Hawking luminosity": r"$P = \hbar c^6/(\fn{observer.spacetime.evaporation.luminosity_pi_denominator}\,\pi G^2 M^2)$",
    "Hawking lifetime": r"$t = \fn{observer.spacetime.evaporation.lifetime_pi_coefficient}\,\pi G^2 M^3/(\hbar c^4)$",
    "thermal wavelength": r"$\lambda_{\mathrm{th}}^2 = 2\pi\hbar^2/(m k_B T)$",
}.items()}                                     # the whole numbers beside pi from the package (fill), not typed

# name -> ("laws", the laws of cube.LAWS that put it) or ("algebra", the kinematical algebra on the 1/c axis)
THEORIES: dict[str, tuple[str, object]] = {
    "Galilei mechanics": ("algebra", "Galilei"),
    "special relativity": ("algebra", "Poincare"),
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

# the laws of the two cells named by an algebra alone (they carry no hbar, G, k_B; cube.LAWS takes c as the unit)
ALGEBRA_FORM: dict[str, str] = {
    "Galilei mechanics": r"$\mathbf F = m\ddot{\mathbf x}$",
    "special relativity": r"$E^2 = p^2c^2 + m^2c^4$",
}


class Literature(NamedTuple):
    name: str
    form: str                            # the literature's law there, its constants those of the cell
    source: str
    why: str                             # why no law of cube.LAWS stands there


# The cells where no law of cube.LAWS stands, filled by the literature (u over AXES).
LITERATURE: dict[tuple, Literature] = {
    (0, -1, -1, 0): Literature(
        "relativistic statistical mechanics", r"$f(p) \propto e^{-\sqrt{p^2c^2 + m^2c^4}/k_B T}$",
        r"J\"uttner 1911", "every statistical law of cube.LAWS carries no $c$; Stefan--Boltzmann starts here"),
    (-1, 0, -1, 0): Literature(
        "quantum statistical mechanics", r"$\langle n\rangle = 1/(e^{\hbar\Omega/k_B T} - 1)$",
        "Einstein 1907; Bose 1924; Fermi, Dirac 1926",
        "with $c$ it is Planck's law, one cell right; the thermal wavelength ends here"),
    (0, -1, 0, 0): Literature(
        "thermodynamics in general relativity", r"$k_B T\sqrt{g_{00}} = \mathrm{const}$, $g_{00} = 1 - 2GM/(rc^2)$",
        "Tolman, Ehrenfest 1930", "$k_B$ cancels from Tolman's law, so cube.LAWS writes it with $G$ alone, at "
                                  "general relativity"),
    (-1, 0, 0, 0): Literature(
        "self-gravitating quantum gas", r"$k_B T_{\max} \sim G^2 M^{4/3} m_p^{8/3} m_e/\hbar^2$",
        "Fowler 1926; the hottest a contracting star gets before degeneracy holds it",
        "its exponents would put it in-between"),
}

# Okun's cube (Okun 1991), the eight cells with k_B -> 0
OKUN: dict[tuple, str] = {
    (-1, -1, -1, -1): "NM, Newtonian mechanics",
    (0, -1, -1, -1): "SR",
    (-1, -1, 0, -1): "NG, Newtonian gravity",
    (0, -1, 0, -1): "GR",
    (-1, 0, -1, -1): "QM",
    (0, 0, -1, -1): "QFT",
    (-1, 0, 0, -1): "NQG, non-relativistic quantum gravity",
    (0, 0, 0, -1): "TOE, the theory of everything",
}

NOT_PLACED: tuple[tuple[str, str], ...] = (
    ("Maxwell's classical electromagnetism", "cube.LAWS writes Coulomb and Ampere with alpha hbar c, which puts them at "
                                             "hbar; an SI form would put them beside special relativity"),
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


def mirror(u) -> tuple:
    """x -> 1/x on every axis: u -> -u"""
    return tuple(-a for a in u)


@lru_cache(maxsize=1)
def c_axis_names() -> Mapping[int, str]:
    """the kinematical algebra at each point of the 1/c axis (flat), keyed by u of x = 1/c^2: Galilei, Poincare,
    Carroll (kinematics.c_axis keys by c^2, so the mirror)"""
    flat = K.c_axis()["flat"]
    return freeze({-u_of_x(INF if x == K.sp.oo else x): n for x, n in flat.items()})


# ---- laws -----------------------------------------------------------------------------------------------------------

def law_u(name: str) -> tuple:
    """a law's place (u_1/c, u_hbar, u_G, u_kB): u_i = |p_i| / max |p| - 1 over its groups (the largest), 1/c by NO_C"""
    best = [Fraction(-1)] * 3
    for e, _ in cube.LAWS[name]:
        p = cube.primitive(e)
        m = max(abs(a) for a in p)
        best = [max(b, Fraction(abs(a), m) - 1) for b, a in zip(best, p)]
    out = [-1 if name in NO_C else 0] + best
    return tuple(int(a) if Fraction(a).denominator == 1 else Fraction(a) for a in out)


_TOKENS = {"1/c": r"c", "G": r"G(?!_)", "k_B": r"k_B"}


def constants_in(tex: str) -> set[str]:
    """the axes whose constant a written form carries (c for 1/c; G not the Einstein tensor G_mn): upright text and
    commands are taken out first, so every c and G left is the constant"""
    bare = re.sub(r"\\mathrm\{[^}]*\}", "", tex)
    hbar = r"\hbar" in bare
    bare = re.sub(r"\\[A-Za-z]+", "", bare)
    return {a for a, pat in _TOKENS.items() if re.search(pat, bare)} | ({"hbar"} if hbar else set())


@lru_cache(maxsize=1)
def theory_places() -> Mapping[str, tuple]:
    """each named theory's place: the common place of its laws, or its algebra's point on 1/c with the rest at 0"""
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
    return freeze(out)


# ---- the 16 cells ---------------------------------------------------------------------------------------------------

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
                 for u in product((-1, 0), repeat=4))


def corner_at(u) -> Corner:
    (c,) = [c for c in corners() if c.u == tuple(u)]
    return c


class InBetween(NamedTuple):
    law: str
    u: tuple
    axis: str                            # the axis along which it lies between two cells
    ends: tuple[tuple, tuple]            # the cells at u = -1 and u = 0 on that axis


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


# ---- the big sheet's view columns and the cut-away half -------------------------------------------------------------

COLUMN_WORD = {"newton": "Newtonian", "einstein": "relativistic", "quantum": "quantum", "statistical": "statistical"}


def column_cells() -> dict[str, tuple]:
    """the cell of each of the big sheet's view columns, from unskew.column_place (c = oo or 1 there)"""
    out = {}
    for key in unskew.VIEW_LAWS:
        p = unskew.column_place(key).corner
        out[key] = (u_of_x(0 if p["c"] == INF else Fraction(1, p["c"] ** 2)),) + tuple(u_of_x(p[a]) for a in AXES[1:])
    return out


def _cell_name(u) -> str:
    c = corner_at(u)
    return c.names[0] if c.names else LITERATURE[tuple(u)].name


def columns_note() -> str:
    col = column_cells()
    places = "; ".join(rf"{COLUMN_WORD[k]} at {_cell_name(u)}" for k, u in col.items())
    empty = [k for k, u in col.items() if not corner_at(u).laws]
    return (r"\textbf{The big sheet's view columns} (unskew.column\_place) stand at: " + places + ". "
            + "".join(rf"The {COLUMN_WORD[k]} column's cell holds no law of cube.LAWS. " for k in empty)
            + r"Schr\"odinger and the Boltzmann factor carry no $c$ and stand one cell left, at $1/c=0$: "
            rf"{_cell_name(law_u('Schroedinger'))} and {_cell_name(law_u('Boltzmann factor'))}. "
            r"For the big sheet to follow its laws, its quantum column splits (Dirac at $c=1$, Schr\"odinger at "
            r"$1/c=0$) and its statistical column moves to $1/c=0$.")


def cut_away() -> dict[str, str]:
    """what stands at x -> oo of each axis (kinematics.LIMITS): 1/c -> oo is c -> 0"""
    return {"1/c": K.LIMITS["c"][0][0].split(":")[0], **{a: K.LIMITS[a][K.sp.oo][0].split(":")[0] for a in AXES[1:]}}


def mirror_note() -> str:
    cut = cut_away()
    gal = c_axis_names()[-1]
    c_gloss = K.LIMITS["c"][0][0].split(";")[1].strip()
    g_gloss = K.LIMITS["G"][K.sp.oo][0].split(":")[1].split(",")[0].strip()
    return (r"\textbf{The cut-away half.} The mirror $x\mapsto 1/x$, $u\mapsto -u$, carries the sheet onto $x\to\infty$ "
            r"($u=+1$), which meets it only at the machine: "
            rf"$1/c\to\infty$ ($c\to0$): {cut['1/c']}, the dual of {gal} ({c_gloss}); "
            rf"$G\to\infty$: {cut['G']}, {g_gloss}; "
            rf"$\hbar\to\infty$: {cut['hbar']}; $k_B\to\infty$: {cut['k_B']}. "
            r"No law of cube.LAWS stands there: every law has $u\le0$ on every axis.")


# ---- the page -------------------------------------------------------------------------------------------------------

LAW_TEX = {"Schroedinger": r"Schr\"odinger", "Ampere": r"Amp\`ere", "alpha_G": r"$\alpha_G$",
           "Bekenstein-Hawking": "Bekenstein--Hawking", "Stefan-Boltzmann": "Stefan--Boltzmann"}
W, H = 93.0, 56.0                        # a cell, mm
LANE = 0.86                              # the in-between lines run at this fraction of a cell's width


def _frac_tex(a) -> str:
    a = Fraction(a)
    s = "-" if a < 0 else ("+" if a > 0 else "")
    a = abs(a)
    return s + (str(a.numerator) if a.denominator == 1 else rf"\tfrac{{{a.numerator}}}{{{a.denominator}}}")


def _pos(u) -> tuple[float, float]:
    """the grid position (mm) of a place: outer 1/c and hbar in steps of two cells, inner G and k_B in steps of one"""
    uc, uh, ug, uk = (float(a) for a in u)
    return (2 * (uc + 1) + (ug + 1)) * W, (2 * (uh + 1) + (uk + 1)) * H


def _tex_text(s: str) -> str:
    for word, tex in (("hbar", r"$\hbar$"), ("k_B", "$k_B$"), ("oo", r"$\infty$"), ("alpha", r"$\alpha$")):
        s = re.sub(rf"\b{word}\b", lambda _: tex, s)
    return s.replace("->", r"$\to$")


def _law_line(n: str) -> str:
    return rf"{LAW_TEX.get(n, n)}: {FORM_TEX[n]}"


def render() -> str:
    lim0 = {a: K.LIMITS[a][0][0].split(":")[0] for a in ("hbar", "G", "k_B")}
    cols = column_cells()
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
    gw, gh = 4 * W, 4 * H
    a(rf"\node[anchor=south west,font=\Large\bfseries] at (-10,{gh + 12:.1f}) {{The views: Okun's cube of theories "
      rf"with heat, a tesseract of $2^{{{len(AXES)}}}$ cells}};")
    a(rf"\node[anchor=south east,font=\small,align=right] at ({gw + 4:.1f},{gh + 9:.1f}) {{each axis "
      rf"$x\in\{{1/c^2,\ \hbar,\ G,\ k_B\}}$ in the modem's $u=\tanh\varphi=\dfrac{{x-1}}{{x+1}}$, $x=e^{{2\varphi}}$:"
      rf"\\ $x=0$ ($u=-1$): the constant drops out; \ $x=1$ ($u=0$): the machine's unit}};")
    # the machine and the literature's cells
    cx, cy = _pos((0, 0, 0, 0))
    a(rf"\fill[yellow!25] ({cx:.1f},{cy:.1f}) rectangle ({cx + W:.1f},{cy + H:.1f});")
    for u in LITERATURE:
        x0, y0 = _pos(u)
        a(rf"\fill[gray!7] ({x0:.1f},{y0:.1f}) rectangle ({x0 + W:.1f},{y0 + H:.1f});")
    # the grid
    for i in range(5):
        style = "very thick" if i % 2 == 0 else "gray!50"
        a(rf"\draw[{style}] ({i * W:.1f},0) -- ({i * W:.1f},{gh:.1f});")
        a(rf"\draw[{style}] (0,{i * H:.1f}) -- ({gw:.1f},{i * H:.1f});")
    a(rf"\draw[red!70!black,line width=1.2pt] ({cx:.1f},{cy:.1f}) rectangle ({cx + W:.1f},{cy + H:.1f});")
    # outer axis labels: 1/c on top, hbar on the left
    cname = {-1: c_axis_names()[-1], 0: r"Poincar\'e"}
    for uc in (-1, 0):
        x0 = (2 * (uc + 1) + 1) * W
        what = r"$1/c\to0$ ($c\to\infty$)" if uc else r"$1/c=1$"
        a(rf"\node[font=\small,anchor=south] at ({x0:.1f},{gh + 1:.1f}) {{{what}, $u_{{1/c}}={_frac_tex(uc) or '0'}$: "
          rf"\textbf{{{cname[uc]}}}}};")
    for uh in (-1, 0):
        y0 = (2 * (uh + 1) + 1) * H
        what = r"$\hbar\to0$" if uh else r"$\hbar=1$"
        word = lim0["hbar"] if uh else "quantum"
        a(rf"\node[font=\small,rotate=90,anchor=south] at (-1,{y0:.1f}) {{{what}, $u_\hbar={_frac_tex(uh) or '0'}$: "
          rf"\textbf{{{word}}}}};")
    # inner axis labels: G under every column, k_B right of every row
    for i in range(4):
        ug = i % 2 - 1
        what = r"$G\to0$" if ug else r"$G=1$"
        a(rf"\node[font=\scriptsize,anchor=north] at ({(i + 0.5) * W:.1f},-0.5) {{{what}, $u_G={_frac_tex(ug) or '0'}$"
          rf"{': ' + lim0['G'] if ug else ''}}};")
    for j in range(4):
        uk = j % 2 - 1
        what = r"$k_B\to0$" if uk else r"$k_B=1$"
        a(rf"\node[font=\scriptsize,rotate=-90,anchor=south] at ({gw + 0.8:.1f},{(j + 0.5) * H:.1f}) "
          rf"{{{what}, $u_k={_frac_tex(uk) or '0'}$}};")
    # the cells
    for c in corners():
        x0, y0 = _pos(c.u)
        lines = []
        if c.machine:
            lines.append(r"\textbf{\color{red!70!black}the machine: $c = \hbar = G = k_B = 1$}")
        lines += [rf"{{\normalsize\textbf{{{n}}}}}" for n in c.names]
        lit = LITERATURE.get(c.u)
        if lit:
            lines.append(rf"{{\normalsize\textbf{{\color{{black!60}}{lit.name}}}}}")
        tags = []
        if c.u in OKUN:
            tags.append(rf"Okun: {OKUN[c.u]}")
        tags += [rf"the big sheet's {COLUMN_WORD[k]} column" for k, u in cols.items() if u == c.u]
        if tags:
            lines.append(r"{\itshape\color{blue!50!black}" + "; ".join(tags) + "}")
        lines += [_law_line(n) for n in c.laws]
        lines += [rf"{ALGEBRA_FORM[n]}\\{{\color{{black!60}}\itshape no law of cube.LAWS: it carries no $\hbar$, $G$, "
                  rf"$k_B$, and cube.LAWS takes $c$ as the unit}}" for n in c.names if n in ALGEBRA_FORM]
        if lit:
            lines.append(rf"{{\color{{black!60}}{lit.form} \ ({lit.source})}}")
            lines.append(rf"{{\color{{black!60}}\itshape no law of cube.LAWS here: {lit.why}}}")
        body = r"\\[0.3mm]".join(lines)
        a(rf"\node[anchor=north west,align=left,font=\footnotesize,text width={LANE * W - 3:.1f}mm,inner sep=0pt] at "
          rf"({x0 + 1.2:.1f},{y0 + H - 1.2:.1f}) {{{body}}};")
        ustr = ",".join(_frac_tex(v) or "0" for v in c.u)
        a(rf"\node[anchor=south west,font=\tiny,gray,inner sep=0.6pt] at ({x0:.1f},{y0:.1f}) {{$u=({ustr})$}};")
    # in-between laws on their edges (hbar and k_B are both vertical)
    groups: dict[tuple, list[InBetween]] = {}
    for b in in_between():
        groups.setdefault((b.ends, b.u), []).append(b)
    for (ends, u), bs in groups.items():
        (xa, ya), (xb, yb), (xp, yp) = _pos(ends[0]), _pos(ends[1]), _pos(u)
        lx = xa + LANE * W
        pa, pb, pp = (lx, ya + 0.5 * H), (lx, yb + 0.5 * H), (lx, yp + 0.5 * H)
        a(rf"\draw[blue!70!black,densely dashed] ({pa[0]:.1f},{pa[1]:.1f}) -- ({pb[0]:.1f},{pb[1]:.1f});")
        for p in (pa, pb):
            a(rf"\fill[blue!70!black] ({p[0]:.1f},{p[1]:.1f}) circle (0.5);")
        a(rf"\fill[blue!70!black] ({pp[0]:.1f},{pp[1]:.1f}) circle (1.1);")
        i = AXES.index(bs[0].axis)
        label = r"\\".join(rf"{LAW_TEX.get(b.law, b.law)} {FORM_TEX[b.law]}" for b in bs)
        label += rf"\\$u_{{{SYM[bs[0].axis]}}}={_frac_tex(u[i])}$ on this edge"
        mid = ((pa[0] + pb[0]) / 2, (pa[1] + pb[1]) / 2)
        a(rf"\node[font=\tiny,text=blue!70!black,rotate=90,anchor=north,align=center,fill=white,inner sep=0.6pt] at "
          rf"({mid[0] + 2.4:.1f},{mid[1]:.1f}) {{{label}}};")
    # the key
    keys = [
        r"\textbf{Where a law stands.} On $\hbar$, $G$, $k_B$: at $u=0$ on each constant its form carries, at $u=-1$ on "
        r"each it does not (the limit where it drops out). On $1/c$: at $u=0$ (Poincar\'e) if its form carries $c$, at "
        r"$u=-1$ (Galilei, the slow limit) if not. In $u$ the three points $0,1,\infty$ stand at $-1,0,+1$, equal "
        r"steps: drawn whole (run 2560), the half $u>0$ held no law. Shifted by $\tfrac12$ the " + f"{len(corners())} cells are "
        r"$(\pm\tfrac12)^4$, the tesseract of the rotation sheet's corners; the eight with $k_B\to0$ are Okun's cube.",
        r"\textbf{In-between} (blue, on the edge between two cells): $u_i=|p_i|/\max_j|p_j|-1$, $p$ the primitive "
        r"exponents over $(\hbar,G,k_B)$; on every corner law this is its cell. "
        r"\textbf{Grey cells:} no law of cube.LAWS; the literature's theory and law there.",
        columns_note(),
        mirror_note(),
        r"\textbf{Limits at $x=0$:} " + "; ".join(rf"${SYM[x]}\to0$: {lim0[x]}" for x in ("hbar", "G", "k_B"))
        + r"; $1/c\to0$: Galilei. \textbf{Named and not placed:} "
        + "; ".join(rf"{_tex_text(n)} ({_tex_text(w)})" for n, w in NOT_PLACED) + ".",
    ]
    a(rf"\node[anchor=north west,text width={gw + 12:.1f}mm,font=\scriptsize,align=left,inner sep=0pt] at "
      rf"(-10,-6.5) {{{' '.join(k + r'\\[0.6mm]' for k in keys)}}};")
    a(r"""\end{tikzpicture}
\end{document}
""")
    return "\n".join(L)

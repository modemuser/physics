"""The rotation sheet (run 2561): the units' frame on one page, and how each textbook quantity rotates from the axes
into SI.

The sheet draws the SI's frame, where the kelvin is a base unit: the axes time, length, mass and temperature
(T, L, M, Theta), each of length one (physics.math.units.SI_AXES; our base units count the bit in place of temperature,
units.AXES, where k_B is the bit's axis and the four constants span D3 + Z). The four constants with the powers of c
that make them so are roots of D4 over the SI's axes:

    c = L / T,   hbar / c = L M,   G / c^2 = L / M,   k_B / c^2 = M / Theta.

The figure. D4's 24 roots are the vertices of a 24-cell; the 8 axes and the 16 corners of the
tesseract (+-1/2)^4 are the three classes of eight shortest vectors of D4's dual, and together another 24-cell. The
48 together are the roots of F4: D4's roots its long roots, the three classes its short roots, and F4's mirrors are
D4's with triality. The drawing is the projection on F4's Coxeter plane. F4's Coxeter element (the product of the
mirrors of its four simple roots, order 12) keeps the plane and turns it by a twelfth of a full turn; it carries the
axes to the even corners, these to the odd, and these back to the axes, so it is a triality, and on the plane
triality is a turn of the picture. Each set falls on two rings of twelve, the three colours alternating round the
short rings, and no two of the 48 points fall on one another. D4's own Coxeter plane (order 6) lays the three
classes on one hexagon, one over another, with two of each at the centre; the plane of units.triality (which fixes a
plane) lays four of each class on four points. Both hide what F4's plane shows.

The table. A quantity is a point: its vector over the axes, from units.SI, units.root and units.derived(). Its
squared length is its shell: the axes on shell 1, the constants' roots on 2. Over the roots and over the constants it
is the same vector in the textbook's frame (units.to_standard, for any vector); its SI form is that rotation, and its
size in SI the product of the Planck units (si.in_si) to its exponents. A unit with n amperes carries charge to the
n: a charge squared over eps_0 is an energy times a length, so its vector is half of hbar c's, the size carries
eps_0^(n/2), and read in elementary charges it carries alpha^(n/2) (e = (4 pi alpha)^(1/2) sqrt(eps_0 hbar c)).

The universe in Planck units (run 2565). A Planck size is what an observer measures for one axis; the other direction is a
measured thing over its Planck size, a pure number the machine has to explain: m_e/m_P, m_p/m_P, alpha_G = (m_p/m_P)^2,
e/sqrt(eps_0 hbar c) = sqrt(4 pi alpha), T_CMB/T_P, 1/(H0 t_P), t0/t_P, Lambda l_P^2 = 3 Omega_Lambda (H0 t_P)^2, with
the machine's law beside it where the package has one (alpha_G = alpha_em 2^-beth at the hinge, the universe's count).

The tesseract. With its corners at (+-1/2)^4, a k-dimensional face of the tesseract is free in k coordinates and
fixed at +-1/2 in the others, so its centre has k zeros (tesseract()). Doubled, the 8 cell centres (its cubes) are the
axes, the 24 face centres (its squares) the constants' roots, the 32 edge midpoints the shell |v|^2 = 3 where momentum
(-1, 1, 1, 0) sits; the 16 corners are the corners themselves.

The rhyme. The 16 corners (+-1/2)^4 are the vertices of the tesseract and D4's roots are +-e_i +- e_j; E8's 240 roots
(physics.math.e8.ROOTS in orthonormal coordinates, BOURBAKI_E8) are 112 of the form +-e_i +- e_j and 128 corners (+-1/2)^8
with an even number of minus signs: the same construction one level up.
"""
from __future__ import annotations

import math
from fractions import Fraction
from functools import lru_cache
from itertools import product
from typing import NamedTuple

from physics.math import alphabet
from physics.observer import si
from physics.data import codata
from physics.math import units as U
from physics.math.counts import RANK, ROOT_COUNT

Vec = tuple  # four Fractions over the axes (T, L, M, Theta)
TURN = alphabet.turn                                          # the full turn, read at call time: TURN()
TWELVE = 12                                                   # F4's Coxeter number

AXIS_NAME = {"T": "time", "L": "length", "M": "mass", "Theta": "temperature"}
AXIS_TEX = {"T": r"$T$", "L": r"$L$", "M": r"$M$", "Theta": r"$\Theta$"}
ROOT_NAME = {"c": "velocity", "hbar": "mass times length", "G": "length per mass", "k_B": "mass per temperature"}
ROOT_TEX = {"c": r"$c$", "hbar": r"$\hbar/c$", "G": r"$G/c^2$", "k_B": r"$k_B/c^2$"}
CONST_TEX = {"hbar": r"\hbar", "G": "G", "k_B": "k_B", "eps_0": r"\varepsilon_0", "c": "c"}
BASE_TEX = (("M", "kg"), ("L", "m"), ("T", "s"), ("Theta", "K"), ("I", "A"))
UNIT_TEX = {"Hz": "Hz", "N": "N", "Pa": "Pa", "J": "J", "W": "W", "C": "C", "A": "A", "V": "V", "ohm": r"\Omega",
            "S": "S", "F": "F", "H": "H", "Wb": "Wb", "T": "T"}


def _f(v) -> Vec:
    return tuple(Fraction(x) for x in v)


CODATA_READ = ("vacuum electric permittivity", "electron mass", "proton mass", "elementary charge")
"""the only CODATA values this module reads by name; every other size comes from physics.observer.si"""


def eps_0() -> float:
    """the vacuum electric permittivity (CODATA): how charge enters SI"""
    return codata.value("vacuum electric permittivity")[0]


# ---- the figure ---------------------------------------------------------------------------------------------------

F4_SIMPLE = ((0, 1, -1, 0), (0, 0, 1, -1), (0, 0, 0, 1), (Fraction(1, 2), -Fraction(1, 2), -Fraction(1, 2),
                                                           -Fraction(1, 2)))
"""F4's simple roots over the axes: two long (roots of D4), an axis and an odd corner (short)"""


def _mirror(r) -> list[list[Fraction]]:
    r = _f(r)
    rr = sum(x * x for x in r)
    return [[Fraction(int(i == j)) - 2 * r[i] * r[j] / rr for j in range(4)] for i in range(4)]


@lru_cache(maxsize=1)
def _coxeter() -> tuple:
    m = [[Fraction(int(i == j)) for j in range(4)] for i in range(4)]
    for r in reversed(F4_SIMPLE):                             # this order carries axes to the even corners
        m = U._mul(m, _mirror(r))
    return tuple(tuple(row) for row in m)


def coxeter_element() -> list[list[Fraction]]:
    """the product of the mirrors of F4's simple roots (last to first), exact"""
    return [list(r) for r in _coxeter()]


@alphabet.turn_cache(maxsize=1)
def _plane() -> tuple[tuple[float, ...], tuple[float, ...]]:
    """an orthonormal basis (a, b) of F4's Coxeter plane in which the Coxeter element turns by +1/12 of a full turn,
    with the axis L drawn straight up: a + i b = sum_k e^(i k theta) c^k e_L picks c's eigenvalue e^(-i theta)."""
    c = [[float(x) for x in r] for r in _coxeter()]
    u = [float(x == "L") for x in U.SI_AXES]
    a, b, p = [0.0] * 4, [0.0] * 4, u[:]
    turn = TURN()
    for k in range(TWELVE):
        th = turn * k / TWELVE
        a = [x + math.cos(th) * y for x, y in zip(a, p)]
        b = [x + math.sin(th) * y for x, y in zip(b, p)]
        p = [sum(c[i][j] * p[j] for j in range(4)) for i in range(4)]
    na, nb = math.sqrt(sum(x * x for x in a)), math.sqrt(sum(x * x for x in b))
    a, b = [x / na for x in a], [x / nb for x in b]
    # e_L projects on a alone (b . e_L = sum sin = 0); turn by a quarter so it points up
    return tuple(-x for x in b), tuple(a)


def project(v) -> tuple[float, float]:
    a, b = _plane()
    v = [float(x) for x in v]
    return sum(x * y for x, y in zip(v, a)), sum(x * y for x, y in zip(v, b))


class Point(NamedTuple):
    v: Vec
    kind: str                       # root, axis, even, odd
    xy: tuple[float, float]
    label: str = ""


def points() -> list[Point]:
    cls = U.shortest_classes()
    roots = {_f(U.root(n, U.SI_AXES)): ROOT_TEX[n] for n in U.CONSTANTS}
    out = [Point(_f(r), "root", project(r), roots.get(_f(r), "")) for r in sorted(U.lattice_roots(U.SI_AXES), reverse=True)]
    for key, kind in (("axes", "axis"), ("even corners", "even"), ("odd corners", "odd")):
        for v in sorted(cls[key], reverse=True):
            label = ""
            if kind == "axis" and sum(v) == 1:
                label = AXIS_TEX[U.SI_AXES[next(i for i, x in enumerate(v) if x)]]
            out.append(Point(_f(v), kind, project(v), label))
    return out


COLOUR = {"root": "black!70", "axis": "red!75!black", "even": "blue!75!black", "odd": "green!50!black"}
SCALE = 4.9                                                   # cm per unit of length on the page


def _edges(vs: list[Vec], dot: Fraction) -> list[tuple[Vec, Vec]]:
    return [(a, b) for i, a in enumerate(vs) for b in vs[i + 1:] if sum(x * y for x, y in zip(a, b)) == dot]


def figure() -> str:
    """TikZ: the 24 roots (a 24-cell, its 96 edges faint), the 24 short vectors (axes and corners, the other
    24-cell, its 96 edges faint), coloured by class; the four constants and the four axes labelled"""
    pts = points()
    xy = {p.v: p.xy for p in pts}
    roots = [p.v for p in pts if p.kind == "root"]
    short = [p.v for p in pts if p.kind != "root"]
    s = lambda q: f"({SCALE * q[0]:.3f},{SCALE * q[1]:.3f})"
    out = [r"\begin{tikzpicture}"]
    for a, b in _edges(roots, Fraction(1)):
        out.append(rf"\draw[black!14, line width=0.3pt] {s(xy[a])} -- {s(xy[b])};")
    for a, b in _edges(short, Fraction(1, 2)):
        out.append(rf"\draw[orange!30, line width=0.3pt] {s(xy[a])} -- {s(xy[b])};")
    for ring in sorted({round(math.hypot(*p.xy), 6) for p in pts}):
        out.append(rf"\draw[black!10, dashed] (0,0) circle ({SCALE * ring:.3f});")
    out.append(r"\fill[black] (0,0) circle (1.6pt);")
    out.append(r"\node[below right=1pt, font=\scriptsize] at (0,0) {centre: $c=\hbar=G=k_B=1$};")
    for p in pts:
        size = "2.6pt" if p.kind == "root" else "2.2pt"
        shape = "circle" if p.kind == "root" else "circle"
        out.append(rf"\fill[{COLOUR[p.kind]}] {s(p.xy)} {shape} ({size});")
        if p.label:
            r = math.hypot(*p.xy)
            ux, uy = p.xy[0] / r, p.xy[1] / r
            at = (p.xy[0] + 0.07 * ux, p.xy[1] + 0.07 * uy)
            ang = math.degrees(math.atan2(uy, ux))
            weight = r"\bfseries" if p.kind == "axis" else ""
            out.append(rf"\node[anchor={_anchor(ang)}, inner sep=1pt, font=\large{weight}, text={COLOUR[p.kind]}] "
                       rf"at {s(at)} {{{p.label}}};")
    out.append(r"\end{tikzpicture}")
    return "\n".join(out)


def _anchor(deg: float) -> str:
    """the anchor that puts a label outside its point, along the ray from the centre"""
    names = ("west", "south west", "south", "south east", "east", "north east", "north", "north west")
    return names[round((deg % 360) / 45) % 8]


# ---- the table ----------------------------------------------------------------------------------------------------

@lru_cache(maxsize=1)
def _current() -> Vec:
    return U.derived()["A"][0]


class Row(NamedTuple):
    name: str
    group: str
    si_exp: tuple                     # exponents over (M, L, T, Theta, I)
    unit: str = ""                    # a named SI unit (units.SI_DERIVED), if any
    note: str = ""

    @property
    def amperes(self) -> int:
        return self.si_exp[4]

    @property
    def vector(self) -> Vec:
        """over the axes: the mechanical part, and each ampere as a charge per time (Coulomb: half of hbar c)"""
        m, l, t, th, i = self.si_exp
        return tuple(Fraction(a) + i * b for a, b in zip((t, l, m, th), _current()))

    @property
    def alpha(self) -> Fraction:
        return Fraction(self.amperes, 2)

    @property
    def shell(self) -> Fraction:
        return sum(x * x for x in self.vector)

    @property
    def size(self) -> float:
        """the Planck size in SI: the product of the Planck units to the exponents, and eps_0^(n/2) for n amperes"""
        return math.prod(si.in_si(a) ** float(x) for a, x in zip(U.SI_AXES, self.vector)) * eps_0() ** (self.amperes / 2)

    def tex_alpha(self) -> str:
        return "" if not self.alpha else rf"$\alpha$" if self.alpha == 1 else rf"$\alpha^{{{_frac(self.alpha)}}}$"

    @classmethod
    def of(cls, name: str) -> "Row":
        return next(r for r in quantities() if r.name == name)


def _si5(v4, i: int = 0) -> tuple:
    """SI exponents (M, L, T, Theta) as in units.SI, with i amperes"""
    return tuple(v4[:4]) + (i,)


def _sub(a, b) -> tuple:
    return tuple(x - y for x, y in zip(a, b))


def _add(a, b) -> tuple:
    return tuple(x + y for x, y in zip(a, b))


def quantities() -> list[Row]:
    base = lambda u: tuple(int(u == x) for x in ("M", "L", "T", "Theta")) + (0,)
    rows = [Row(AXIS_NAME[a], "the axes", base({"T": "T", "L": "L", "M": "M", "Theta": "Theta"}[a])) for a in U.SI_AXES]
    for n in U.CONSTANTS:
        root_si = _add(U.SI[n][:4], tuple(U.SI_C_POWER[n] * x for x in U.SI["c"][:4]))
        rows.append(Row(ROOT_NAME[n], "the roots", _si5(root_si), note=ROOT_TEX[n]))
    d = U.SI_DERIVED
    mech = [("frequency", "Hz"), ("momentum", None), ("energy", "J"), ("action", None), ("force", "N"),
            ("power", "W"), ("pressure", "Pa"), ("area", None), ("volume", None)]
    other = {"momentum": _si5(_sub(d["J"][:4], U.SI["c"][:4])), "action": _si5(U.SI["hbar"][:4]),
             "area": (0, 2, 0, 0, 0), "volume": (0, 3, 0, 0, 0)}
    for name, unit in mech:
        rows.append(Row(name, "mechanics", d[unit] if unit else other[name], unit or "",
                        note=r"$\hbar$" if name == "action" else ""))
    rows.append(Row("entropy", "heat", _si5(U.SI["k_B"][:4]), note=r"$k_B$; in $k_B$ a count of nats"))
    em = [("charge", "C"), ("current", "A"), ("voltage", "V"), ("resistance", "ohm"), ("conductance", "S"),
          ("capacitance", "F"), ("inductance", "H"), ("magnetic flux", "Wb"), ("magnetic field", "T")]
    for name, unit in em:
        rows.append(Row(name, "charge", d[unit], unit,
                        note=r"$e=(4\pi\alpha)^{1/2}q$" if name == "charge" else ""))
    return rows


def over_roots(v: Vec) -> tuple[Fraction, ...]:
    """v as a combination of the roots of c, hbar/c, G/c^2, k_B/c^2"""
    inv = U._inverse(U._rows(U.SI_AXES))
    return tuple(sum(Fraction(v[j]) * inv[j][i] for j in range(4)) for i in range(4))


def over_constants(v: Vec) -> dict[str, Fraction]:
    """v as a product of powers of c, hbar, G, k_B (units.to_standard for any vector)"""
    coeffs = dict(zip(U.CONSTANTS, over_roots(v)))
    out = {n: x for n, x in coeffs.items() if x and n != "c"}
    cpow = coeffs["c"] + sum(x * U.SI_C_POWER[n] for n, x in out.items())
    if cpow:
        out["c"] = cpow
    return out


def _frac(x: Fraction) -> str:
    x = Fraction(x)
    if x.denominator == 1:
        return str(x.numerator)
    return ("-" if x < 0 else "") + rf"\frac{{{abs(x.numerator)}}}{{{x.denominator}}}"


def _pow(sym: str, k) -> str:
    return sym if k == 1 else f"{sym}^{{{_frac(k)}}}"


def _monomial(e: dict[str, Fraction]) -> str:
    order = ("hbar", "G", "k_B", "eps_0", "c")
    num = " ".join(_pow(CONST_TEX[n], e[n]) for n in order if e.get(n, 0) > 0)
    den = " ".join(_pow(CONST_TEX[n], -e[n]) for n in order if e.get(n, 0) < 0)
    if not den:
        return num or "1"
    if " " in den:
        den = f"({den})"
    return f"{num or '1'}/{den}"


def constants_tex(r: Row) -> str:
    """the row over the constants: whole powers outside, half powers under one root"""
    e = over_constants(r.vector)
    if r.amperes:
        e["eps_0"] = Fraction(r.amperes, 2)
    whole = {n: x for n, x in e.items() if x.denominator == 1}
    half = {n: 2 * x for n, x in e.items() if x.denominator != 1}
    order = ("hbar", "G", "k_B", "eps_0", "c")
    side = lambda d, sign: [_pow(CONST_TEX[n], sign * d[n]) for n in order if sign * d.get(n, 0) > 0]
    num, den = side(whole, 1), side(whole, -1)
    if any(x > 0 for x in half.values()):
        num.append(rf"\sqrt{{{_monomial(half)}}}")
    elif half:
        den.append(rf"\sqrt{{{' '.join(side(half, -1))}}}")
    top = r"\,".join(num) or "1"
    if not den:
        return f"${top}$"
    bottom = den[0] if len(den) == 1 else "(" + r"\,".join(den) + ")"
    return f"${top}/{bottom}$"


def vector_tex(v: Vec) -> str:
    return "$(" + ",".join(_frac(x) if x.denominator == 1 else rf"\tfrac{{{x.numerator}}}{{{x.denominator}}}"
                           for x in v) + ")$"


def roots_tex(v: Vec) -> str:
    return vector_tex(over_roots(v))


def si_tex(r: Row) -> str:
    """the SI form: the base units to the row's exponents, and the named unit"""
    exps = dict(zip(("M", "L", "T", "Theta", "I"), r.si_exp))
    terms = [sym if exps[k] == 1 else f"{sym}^{{{exps[k]}}}" for k, sym in BASE_TEX if exps[k]]
    base = r"\,".join(terms) or "1"
    if r.unit and UNIT_TEX[r.unit] != base:
        return rf"$\mathrm{{{UNIT_TEX[r.unit]}}}=\mathrm{{{base}}}$"
    return rf"$\mathrm{{{base}}}$"


def _unit_word(r: Row) -> str:
    if r.unit:
        return rf"\mathrm{{{UNIT_TEX[r.unit]}}}"
    exps = dict(zip(("M", "L", "T", "Theta", "I"), r.si_exp))
    terms = [sym if exps[k] == 1 else f"{sym}^{{{exps[k]}}}" for k, sym in BASE_TEX if exps[k]]
    return r"\mathrm{" + r"\,".join(terms) + "}"


def size_tex(r: Row) -> str:
    x = r.size
    k = math.floor(math.log10(abs(x)))
    m = x / 10 ** k
    if round(m, 2) >= 10:
        m, k = m / 10, k + 1
    power = "" if k == 0 else rf"\times10^{{{k}}}"
    return rf"${m:.2f}{power}\,{_unit_word(r)}$"


def table() -> str:
    head = (r"quantity & over the axes $(T,L,M,\Theta)$ & $|v|^2$ & over the roots $(c,\frac{\hbar}{c},\frac{G}{c^2},"
            r"\frac{k_B}{c^2})$ & over the constants & $\alpha$ & SI form & Planck size \\")
    out = [r"\begin{tabular}{@{}l l c l l c l r@{}}", r"\toprule", head, r"\midrule"]
    group = None
    for r in quantities():
        if r.group != group:
            if group is not None:
                out.append(r"\addlinespace[2pt]")
            out.append(rf"\multicolumn{{8}}{{@{{}}l}}{{\textit{{{r.group}}}}} \\")
            group = r.group
        name = r.name + (f" ({r.note})" if r.note else "")
        out.append(" & ".join([name, vector_tex(r.vector), f"${_frac(r.shell)}$", roots_tex(r.vector),
                               constants_tex(r), r.tex_alpha(), si_tex(r), size_tex(r)]) + r" \\")
    out += [r"\bottomrule", r"\end{tabular}"]
    return "\n".join(out)


# ---- the universe in Planck units -----------------------------------------------------------------------------------
# The Planck sizes above are what an observer measures for one axis. The other direction: a measured thing over its
# Planck size is a pure number, the number the machine has to explain. Each row is a measured value (physics.data.codata,
# physics.data.planck) over the size of its row in the table, and the machine's law beside it where the package
# has one (the couplings at the hinge, modem.projection; the universe's count, observer.cosmos).


class MeasuredRow(NamedTuple):
    name: str
    formula: str                      # the pure number, and the law that rewrites it
    value: float                      # measured over the Planck size
    test: str                         # the test of tests/observer/sheets/test_rotation_sheet.py that checks the row
    machine: str = ""                 # the machine's law, if the package has one
    machine_value: float | None = None


def _hinge_couplings() -> tuple[Fraction, Fraction]:
    """the machine's alpha_em and alpha_G at the hinge (modem.projection; the halvings put in, config)"""
    from physics.modem import projection as P
    from physics.observer.matter.thermo.modem_information import HINGE_U
    return P.fine_structure(HINGE_U), P.gravitational_coupling(HINGE_U)


def _two_to(x: Fraction, half: bool = False) -> str:
    """a power of two as TeX, read off the Fraction (and its square root)"""
    k = x.denominator.bit_length() - 1
    assert x == Fraction(1, 2 ** k), x
    return f"2^{{-{k}/2}}" if half and k % 2 else f"2^{{-{k // 2 if half else k}}}"


def universe() -> list[MeasuredRow]:
    from physics.observer import cosmos
    from physics.data import planck as M
    mP, tP, TP = si.in_si("M"), si.in_si("T"), si.in_si("Theta")
    me, mp = codata.value("electron mass")[0], codata.value("proton mass")[0]
    e = codata.value("elementary charge")[0]
    H0 = M.hubble()
    age, _ = M.value("t0")
    a_em, a_g = _hinge_couplings()
    return [
        MeasuredRow("electron mass", r"$m_e/m_P=m_e\sqrt{G/\hbar c}$", me / mP, "test_masses_in_planck_units"),
        MeasuredRow("proton mass", r"$m_p/m_P=m_p\sqrt{G/\hbar c}$", mp / mP, "test_masses_in_planck_units",
                 rf"$\alpha_G^{{1/2}}={_two_to(a_g, half=True)}$", math.sqrt(a_g)),
        MeasuredRow("gravity", r"$\alpha_G=Gm_p^2/\hbar c=(m_p/m_P)^2$", (mp / mP) ** 2, "test_gravity_in_planck_units",
                 rf"$\alpha_{{em}}2^{{-\beth}}={_two_to(a_g)}$ (halvings put in)", float(a_g)),
        MeasuredRow("charge", r"$e/\sqrt{\varepsilon_0\hbar c}=\sqrt{4\pi\alpha}$", e / Row.of("charge").size,
                 "test_charge_in_planck_units",
                 rf"$\sqrt{{4\pi\alpha_{{em}}}}$, $\alpha_{{em}}=(1-u^2)/\beth={_two_to(a_em)}$",
                 math.sqrt(2 * alphabet.turn() * a_em)),     # 4 pi alpha: the sphere, two turns
        MeasuredRow("CMB temperature", r"$T_{CMB}/T_P=T_{CMB}\,k_B\sqrt{G/\hbar c^5}$", M.value("Tcmb0")[0] / TP,
                 "test_cosmos_in_planck_units"),
        MeasuredRow("Hubble time", r"$1/H_0t_P$", 1 / (H0 * tP), "test_cosmos_in_planck_units",
                 r"$2N\alpha_G^{1/2}$, $N\alpha_G^2=16\beth$ (put in)", 2 * cosmos.count(a_g) * math.sqrt(a_g)),
        MeasuredRow("age", r"$t_0/t_P$", age * U.PREFIX["G"] * U.JULIAN_YEAR_S / tP, "test_cosmos_in_planck_units"),
        MeasuredRow("cosmological constant", r"$\Lambda l_P^2=3\Omega_\Lambda(H_0t_P)^2$",
                 3 * M.table2("Omega_Lambda")[0] * (H0 * tP) ** 2, "test_cosmos_in_planck_units"),
    ]


def _sci(x: float) -> str:
    """three digits, with a power of ten when far from one"""
    k = math.floor(math.log10(abs(x)))
    if -1 <= k <= 2:
        return f"${x:.3g}$"
    m = x / 10 ** k
    if round(m, 2) >= 10:
        m, k = m / 10, k + 1
    return f"${m:.2f}$" if k == 0 else rf"${m:.2f}\times10^{{{k}}}$"


def measured_table() -> str:
    head = (r"in Planck units & the pure number & measured & the machine's law & machine & measured/machine "
            r"& checked by \\")
    out = [r"\begin{tabular}{@{}l l r l r r l@{}}", r"\toprule", head, r"\midrule"]
    for w in universe():
        m = (_sci(w.machine_value), f"${w.value / w.machine_value:.4f}$") if w.machine_value is not None else ("", "")
        test = r"\texttt{\scriptsize " + w.test.replace("_", r"\_") + "}"
        out.append(" & ".join([w.name, w.formula, _sci(w.value), w.machine, m[0], m[1], test]) + r" \\")
    out += [r"\bottomrule", r"\end{tabular}"]
    return "\n".join(out)


# ---- the rhyme: the tesseract and E8 ------------------------------------------------------------------------------

_H = Fraction(1, 2)
BOURBAKI_E8 = (
    (_H, -_H, -_H, -_H, -_H, -_H, -_H, _H),                   # node 1
    (1, 1, 0, 0, 0, 0, 0, 0),                                 # node 2
    (-1, 1, 0, 0, 0, 0, 0, 0),                                # node 3, then e_(k-1) - e_(k-2) for node k
    (0, -1, 1, 0, 0, 0, 0, 0),
    (0, 0, -1, 1, 0, 0, 0, 0),
    (0, 0, 0, -1, 1, 0, 0, 0),
    (0, 0, 0, 0, -1, 1, 0, 0),
    (0, 0, 0, 0, 0, -1, 1, 0),
)
"""E8's simple roots (physics.math.e8's nodes 1..8, Bourbaki) in orthonormal coordinates; their Gram matrix is e8.CARTAN"""


@lru_cache(maxsize=1)
def e8_roots() -> tuple[tuple[Fraction, ...], ...]:
    """the package's 240 roots (physics.math.e8.ROOTS, coefficients on the simple roots) in orthonormal coordinates"""
    from physics.math import e8
    B = [_f(b) for b in BOURBAKI_E8]
    return tuple(tuple(sum(c * B[k][i] for k, c in enumerate(r)) for i in range(RANK)) for r in e8.ROOTS)


TESSERACT_PARTS = (("cells", 3), ("faces", 2), ("edges", 1), ("corners", 0))
"""the tesseract's parts by their dimension k"""


def tesseract() -> dict[str, set[Vec]]:
    """the centres of the parts of the tesseract [-1/2, 1/2]^4: a k-dimensional part is free in k coordinates and fixed
    at +-1/2 in the others, so its centre has k zeros"""
    return {name: {v for v in product((-_H, Fraction(0), _H), repeat=4) if v.count(0) == k}
            for name, k in TESSERACT_PARTS}


def _tesseract_note() -> str:
    """the four parts of the tesseract and what sits at twice their centres: one sentence for the reading notes"""
    n = {k: len(v) for k, v in tesseract().items()}
    momentum = vector_tex(Row.of("momentum").vector)
    return (r"\item \textbf{The tesseract} $[-\frac12,\frac12]^4$, part by part: twice its "
            rf"{n['cells']} cell centres are the axes, twice its {n['faces']} face centres the constants' roots, "
            rf"twice its {n['edges']} edge midpoints the shell $|v|^2=3$ (momentum {momentum}), and its "
            rf"{n['corners']} vertices the corners.")


def e8_forms() -> dict[str, int]:
    """E8's roots by form: whole (+-e_i +- e_j, as D4's 24 one level down) and half (corners of the 8-cube)"""
    whole = sum(all(x.denominator == 1 for x in r) for r in e8_roots())
    return {"whole": whole, "half": len(e8_roots()) - whole}


def _hinge_u() -> Fraction:
    from physics.observer.matter.thermo.modem_information import HINGE_U
    return HINGE_U


def _corners() -> int:
    """the tesseract's corners (+-1/2)^4: the even and the odd class of D4's shortest dual vectors"""
    return sum(len(v) for k, v in U.shortest_classes().items() if "corners" in k)


def _rhyme() -> str:
    f = e8_forms()
    return (f"The {_corners()} corners " + r"$(\pm\frac12)^4$ are the vertices of a 4-cube, the tesseract, and $D_4$'s "
            r"roots are $\pm e_i\pm e_j$. $E_8$'s " + f"{ROOT_COUNT} roots are built the same way one level up: "
            rf"{f['whole']} of the form $\pm e_i\pm e_j$ and {f['half']} corners $(\pm\frac12)^8$ of the 8-cube "
            r"with an even number of minus signs, there as long as the roots. That is why the pictures rhyme.")


def _not_axes() -> str:
    names = {"mol": "the mole", "cd": "the candela", "degC": r"the degree Celsius"}
    return "; ".join(f"{names[u]} ({why})" for u, why in U.NOT_AXES.items())


def render() -> str:
    """one A3 page: the figure on top, the table below, a few lines on reading it"""
    return "\n".join([
        r"\documentclass[10pt]{article}",
        r"\usepackage[a3paper,margin=1.2cm]{geometry}",
        r"\usepackage{amsmath,amssymb,booktabs,xcolor,tikz}",
        r"\pagestyle{empty}\setlength{\parindent}{0pt}",
        r"\begin{document}",
        r"{\LARGE\bfseries The rotation sheet: the axes and SI}\par\medskip",
        r"In the SI's frame, the kelvin a base unit (ours is the bit, the kelvin an energy per bit), the axes are time $T$, length $L$, mass $M$ and temperature $\Theta$, each of length one (twice the centres of "
        r"the tesseract's eight cubic cells). The constants, "
        r"with the powers of $c$ that make them so, are roots of $D_4$ over them: "
        r"$c=L/T$, $\hbar/c=LM$, $G/c^2=L/M$, $k_B/c^2=M/\Theta$ (determinant 2, Gram determinant 4).\par\smallskip",
        r"\begin{minipage}[c]{0.56\textwidth}\centering",
        figure(),
        r"\end{minipage}\hfill",
        r"\begin{minipage}[c]{0.42\textwidth}\small",
        r"\textcolor{%s}{$\bullet$}~" % COLOUR["root"] + f"the {len(U.lattice_roots(U.SI_AXES))} roots of " + r"$D_4$, the vertices of a 24-cell\\",
        r"\textcolor{%s}{$\bullet$}~the 8 axes $\pm T,\pm L,\pm M,\pm\Theta$\\" % COLOUR["axis"],
        r"\textcolor{%s}{$\bullet$}~8 corners $\frac12(\pm1,\pm1,\pm1,\pm1)$, an even number of minus signs\\"
        % COLOUR["even"],
        r"\textcolor{%s}{$\bullet$}~8 corners, an odd number of minus signs\par\medskip" % COLOUR["odd"],
        r"The projection is on the Coxeter plane of $F_4$, " + f"whose roots are these {len(points())}: " + r"$D_4$'s roots "
        f"the long ones, the axes and the tesseract's {_corners()} corners " + r"(together the dual 24-cell) the short "
        r"ones. $F_4$'s Coxeter element, of order 12, turns the plane by a twelfth of a full turn and carries the axes "
        r"to the even corners, these to the odd and these back to the axes: on this plane triality is a turn of "
        r"the picture, and the three colours alternate round each ring. $D_4$'s own Coxeter plane would lay the three "
        r"classes on one hexagon, one over another. Faint lines: the edges of the two 24-cells.\par\smallskip",
        _rhyme() + r"\par\medskip",
        r"{\large\bfseries Reading it}\par\smallskip",
        r"\begin{itemize}\setlength\itemsep{2pt}\setlength\leftmargin{1em}",
        r"\item \textbf{The machine is the centre.} With $c=\hbar=G=k_B=1$ every axis has its own length, one, and "
        r"every quantity is a pure number: the centre of the figure, all four constants at 1.",
        r"\item \textbf{A quantity is a point}: its vector over the axes. Its squared length is its shell: the axes "
        r"on shell 1, the constants' roots on 2, momentum on 3, energy on 9. A whole combination of the roots lies in "
        r"$D_4$; an axis is a half sum of roots, in $D_4$'s dual.",
        r"\item \textbf{SI is the rotation.} Written over the roots, the same vector is a product of the constants; "
        r"an axis rotated into the standard view is a Planck unit, and a quantity's size in SI is the product of the "
        r"Planck units to its exponents (CODATA 2022, $\hbar=h/2\pi$ from the exact $h$).",
        r"\item \textbf{Charge.} $q^2/\varepsilon_0$ is an energy times a length, so a charge is half of "
        r"$\hbar c$'s vector, and a unit with $n$ amperes carries $\varepsilon_0^{n/2}$ in SI. Read in elementary "
        r"charges it carries $\alpha^{n/2}$: $e=(4\pi\alpha)^{1/2}\,q$ with $q=\sqrt{\varepsilon_0\hbar c}$; "
        r"$\alpha$ is the one pure number charge brings. Resistance is an inverse velocity, and its Planck size "
        r"$1/\varepsilon_0 c$ is the impedance of the vacuum; capacitance is $\varepsilon_0$ times a length.",
        _tesseract_note(),
        r"\item \textbf{Not axes}: " + _not_axes() + ". None of them adds a direction to the frame.",
        r"\end{itemize}",
        r"\end{minipage}\par\medskip",
        r"\begin{center}\renewcommand{\arraystretch}{1.0}",
        table(),
        r"\end{center}",
        r"{\large\bfseries The universe in Planck units}\par\smallskip",
        r"A Planck size is what an observer measures for one axis. The other direction: a measured thing over its "
        r"Planck size is a pure number, the number the machine has to explain (CODATA 2022, Planck 2018). Beside it "
        rf"the machine's law where there is one, at the hinge $u={_frac(_hinge_u())}$.\par",
        r"\begin{center}\renewcommand{\arraystretch}{1.12}",
        measured_table(),
        r"\end{center}",
        r"\end{document}",
    ])

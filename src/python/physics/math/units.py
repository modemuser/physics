"""The four axes and the cube of physics, pure (runs 2545 to 2548, 2769): the math side, which every side may read.

The base units are time, length, mass and the bit (run 2769, 16 Dec: "If we can use a bit as a base unit, it's
much better than temperature ... our machine is a bit machine"). Entropy is counted in bits; temperature is derived,
an energy per bit, eps = k_B T ln 2 (Landauer's energy of one bit), so the kelvin is T^-2 L^2 M bit^-1 and k_B is the
bit's own axis (k_B ln 2 J/K is one bit). The constants, with the powers of c that make them so, are over the axes

    c = L / T,   hbar / c = L M,   G / c^2 = L / M,   k_B = bit.

They have determinant 2 and Gram determinant 4, all of the 2 in c, hbar, G over (T, L, M): the lattice is D3 + Z (twelve
roots, the bit an axis of length one). An axis rotated into the standard view is a Planck unit (L = sqrt(hbar G / c^3)
and so on), and the bit is k_B with no square root.

The SI's frame takes the kelvin as a base unit, SI_AXES = (T, L, M, Theta). There k_B / c^2 = M / Theta is a fourth root
and the four span D4 (determinant -2, Gram determinant 4); D4's dual holds three classes of eight shortest vectors, the
axes and two classes of corners (the tesseract's sixteen corners (+-1/2)^4), and triality (a map of order three)
carries each to the next. That picture is the SI's frame's: over the bit the corners are not in the dual.

Charge adds a unit (current) and two constants (e, eps_0) and exactly one pure number, e^2 / (eps_0 hbar c), which is
4 pi alpha: charge squared sits on hbar's root, and alpha is the number in between. The mole adds a unit and a
constant (N_A) together and no pure number: amount of substance is a count, as the bit is.

Nothing here is measured: the exponents are the SI's definitions, and DEFINITIONS holds the exact numbers that are
definitions, not measurements (decimal prefixes, the Julian year, the astronomical unit, the parsec). The measured
values (CODATA) and the named units built from them are physics.observer.si, on the application side.
"""
from __future__ import annotations

from fractions import Fraction
from itertools import product
from math import gcd, prod

from physics.math import alphabet


AXES = ("T", "L", "M", "bit")                               # the base units: time, length, mass and the bit
SI_AXES = ("T", "L", "M", "Theta")                          # the SI's frame: the kelvin a base unit
SI_UNITS = ("M", "L", "T", "Theta", "I", "N", "J")         # the SI's base units: kg, m, s, K, A, mol, cd
KELVIN = (-2, 2, 1, -1)                                     # the kelvin over AXES: an energy per bit, eps = k_B T ln 2
SI: dict[str, tuple[int, ...]] = {                          # exponents over SI_UNITS
    "c": (0, 1, -1, 0, 0, 0, 0),
    "hbar": (1, 2, -1, 0, 0, 0, 0),
    "G": (-1, 3, -2, 0, 0, 0, 0),
    "k_B": (1, 2, -2, -1, 0, 0, 0),
    "e": (0, 0, 1, 0, 1, 0, 0),
    "eps_0": (-1, -3, 4, 0, 2, 0, 0),
    "N_A": (0, 0, 0, 0, 0, -1, 0),
    "h": (1, 2, -1, 0, 0, 0, 0),
    "mu_0": (1, 1, -2, 0, -2, 0, 0),
    "Delta_nu_Cs": (0, 0, -1, 0, 0, 0, 0),
    "K_cd": (-1, -2, 3, 0, 0, 0, 1),                        # lm / W = cd sr / W
}
CODATA_NAME = {"c": "speed of light in vacuum", "hbar": "reduced Planck constant",
               "G": "Newtonian constant of gravitation", "k_B": "Boltzmann constant"}
CONSTANTS = ("c", "hbar", "G", "k_B")
# the SI's seven defining constants (2019) and where each sits: on the cube (c and h roots, k_B the bit's axis), charge
# through alpha, a count,
# the observer (the eye's weighting), or in between (one atom's line: the masses and alpha)
SI_DEFINING = {"Delta_nu_Cs": "in between: masses and alpha", "c": "root", "h": "root", "e": "alpha",
               "k_B": "the bit", "N_A": "count", "K_cd": "observer"}
C_POWER = {"c": 0, "hbar": -1, "G": -2, "k_B": 0}           # the power of c that makes each a root (k_B: the bit)
SI_C_POWER = {"c": 0, "hbar": -1, "G": -2, "k_B": -2}       # the same in the SI's frame (k_B / c^2 = M / Theta)
_JOULE = (-2, 2, 1, 0)
_LENGTH, _MASS, _TIME = (0, 1, 0, 0), (0, 0, 1, 0), (1, 0, 0, 0)


def over_axes(si: tuple, axes: tuple = AXES) -> tuple:
    """SI exponents (M, L, T, Theta, ...) as a vector over the axes: over (T, L, M, bit) the kelvin is an energy per
    bit (KELVIN); over the SI's frame (T, L, M, Theta) it is its own axis"""
    if axes == SI_AXES:
        return (si[2], si[1], si[0], si[3])
    k = si[3]
    return tuple(x + k * y for x, y in zip((si[2], si[1], si[0], 0), KELVIN))


def root(name: str, axes: tuple = AXES) -> tuple[int, int, int, int]:
    """the constant times its power of c, over the axes"""
    k = (SI_C_POWER if axes == SI_AXES else C_POWER)[name]
    return tuple(a + k * b for a, b in zip(over_axes(SI[name], axes), over_axes(SI["c"], axes)))


def _det(m: list[list[Fraction]]) -> Fraction:
    m = [r[:] for r in m]
    n, d = len(m), Fraction(1)
    for i in range(n):
        p = next((r for r in range(i, n) if m[r][i] != 0), None)
        if p is None:
            return Fraction(0)
        if p != i:
            m[i], m[p] = m[p], m[i]
            d = -d
        d *= m[i][i]
        for r in range(i + 1, n):
            f = m[r][i] / m[i][i]
            m[r] = [a - f * b for a, b in zip(m[r], m[i])]
    return d


def _rows(axes: tuple = AXES) -> list[list[Fraction]]:
    return [[Fraction(x) for x in root(n, axes)] for n in CONSTANTS]


def determinant(axes: tuple = AXES) -> Fraction:
    return _det(_rows(axes))


def gram_determinant(axes: tuple = AXES) -> Fraction:
    r = _rows(axes)
    return _det([[sum(a * b for a, b in zip(u, v)) for v in r] for u in r])


def _in_span(v, rows=None) -> bool:
    """v an integer combination of the constants' roots"""
    rows = rows or _rows()
    inv = _inverse(rows)
    coeffs = [sum(Fraction(v[j]) * inv[j][i] for j in range(4)) for i in range(4)]
    return all(x.denominator == 1 for x in coeffs)


def _inverse(rows: list[list[Fraction]]) -> list[list[Fraction]]:
    """inverse of the 4x4 matrix whose rows are given (v = coeffs . rows  =>  coeffs = v . inverse)"""
    n = len(rows)
    a = [r[:] + [Fraction(int(i == j)) for j in range(n)] for i, r in enumerate(rows)]
    for i in range(n):
        p = next(r for r in range(i, n) if a[r][i] != 0)
        a[i], a[p] = a[p], a[i]
        a[i] = [x / a[i][i] for x in a[i]]
        for r in range(n):
            if r != i and a[r][i] != 0:
                f = a[r][i]
                a[r] = [x - f * y for x, y in zip(a[r], a[i])]
    return [r[n:] for r in a]


def lattice_roots(axes: tuple = AXES) -> list[tuple[int, ...]]:
    """the vectors of squared length 2 in the constants' lattice: twelve over the bit (D3's), 24 in the SI's frame"""
    rows = _rows(axes)
    return [v for v in product(range(-1, 2), repeat=4) if sum(x * x for x in v) == 2 and _in_span(v, rows)]


def to_standard(axis: str) -> dict[str, Fraction]:
    """an axis as a product of powers of c, hbar, G, k_B (the textbook view); "Theta" is read in the SI's frame"""
    axes = SI_AXES if axis == "Theta" else AXES
    power = SI_C_POWER if axes == SI_AXES else C_POWER
    v = [Fraction(int(axis == x)) for x in axes]
    inv = _inverse(_rows(axes))
    coeffs = {n: sum(v[j] * inv[j][i] for j in range(4)) for i, n in enumerate(CONSTANTS)}
    out = {n: x for n, x in coeffs.items() if x}
    # coeffs are of the roots c^k X; put the powers of c back
    for n, x in list(out.items()):
        if n != "c" and power[n]:
            out["c"] = out.get("c", Fraction(0)) + x * power[n]
    return {n: x for n, x in out.items() if x}


# Exact definitions, not measurements: the decimal prefixes, the day of 86 400 s and the Julian year of 365.25 days,
# the astronomical unit (IAU 2012) and the parsec (648 000 / pi astronomical units: 648 000 arcseconds in a half turn).
PREFIX = {"T": 1e12, "G": 1e9, "M": 1e6, "k": 1e3, "": 1.0, "m": 1e-3, "u": 1e-6, "n": 1e-9, "p": 1e-12, "f": 1e-15}
JULIAN_YEAR_S = 365.25 * 86400
AU_M = 149597870700.0


def parsec_m() -> float:
    """the parsec in metres: AU/(one arcsecond in radians) = (648 000/pi) AU, pi the half turn (648 000 arcseconds)"""
    return 648000 / alphabet.half_turn() * AU_M


def mpc_m() -> float:
    """the megaparsec in metres"""
    return 1e6 * parsec_m()


def in_dual(v, axes: tuple = AXES) -> bool:
    """v in the dual of the constants' lattice: v . root whole for every constant"""
    v = [Fraction(x) for x in v]
    return all(sum(a * b for a, b in zip(v, r)).denominator == 1 for r in _rows(axes))


def in_lattice(v, axes: tuple = AXES) -> bool:
    """v an integer combination of the constants' roots over the axes (over the bit, k_B's axis is; T, L, M are not)"""
    return _in_span(v, _rows(axes))


def dual_shortest(axes: tuple = AXES) -> set[tuple]:
    """the shortest nonzero vectors of the dual of the constants' lattice (the dual lies in (1/2) Z^4, det 2): over the
    bit the eight corners (+-1/2)^3 of D3's dual over (T, L, M), squared length 3/4; in the SI's frame D4's dual's 24,
    the axes and the corners (+-1/2)^4, squared length 1 (shortest_classes)"""
    h = Fraction(1, 2)
    vs = [v for v in product((-2 * h, -h, Fraction(0), h, 2 * h), repeat=4) if any(v) and in_dual(v, axes)]
    least = min(sum(x * x for x in v) for v in vs)
    return {v for v in vs if sum(x * x for x in v) == least}


def shortest_classes() -> dict[str, set[tuple]]:
    """in the SI's frame, the three classes of eight shortest vectors of D4's dual (squared length 1): the axes and the
    even and odd corners of the tesseract (+-1/2)^4"""
    h = Fraction(1, 2)
    axes = {tuple(Fraction(s * int(i == j)) for j in range(4)) for i in range(4) for s in (1, -1)}
    corners = {tuple(s * h for s in signs) for signs in product((1, -1), repeat=4)}
    assert all(in_dual(v, SI_AXES) for v in axes | corners)
    even = {v for v in corners if sum(1 for x in v if x < 0) % 2 == 0}
    return {"axes": axes, "even corners": even, "odd corners": corners - even}


def triality() -> list[list[Fraction]]:
    """an orthogonal map of order three that keeps D4 (the SI's frame): the half Hadamard matrix times the sign of the
    last axis"""
    h = Fraction(1, 2)
    had = [[h, h, h, h], [h, h, -h, -h], [h, -h, h, -h], [h, -h, -h, h]]
    flip = [Fraction(1), Fraction(1), Fraction(1), Fraction(-1)]
    return [[had[i][j] * flip[j] for j in range(4)] for i in range(4)]


def _apply(m, v) -> tuple:
    return tuple(sum(m[i][j] * v[j] for j in range(4)) for i in range(4))


def _mul(a, b):
    return [[sum(a[i][k] * b[k][j] for k in range(4)) for j in range(4)] for i in range(4)]


def order(m) -> int:
    one = [[Fraction(int(i == j)) for j in range(4)] for i in range(4)]
    p, k = m, 1
    while p != one:
        p, k = _mul(p, m), k + 1
        if k > 24:
            return 0
    return k


def keeps_roots(m, axes: tuple = SI_AXES) -> bool:
    """m keeps the constants' roots (D4's, in the SI's frame, unless other axes are named)"""
    rs = set(lattice_roots(axes))
    return {tuple(int(x) for x in _apply(m, r)) if all(x.denominator == 1 for x in _apply(m, r)) else None
            for r in rs} == rs


def carry(m, vs: set) -> set:
    return {_apply(m, v) for v in vs}


def pure_numbers(names) -> list[dict[str, int]]:
    """a basis of the products of the named constants that carry no SI unit (primitive, first entry as found)"""
    names = list(names)
    rows = [[Fraction(SI[n][u]) for n in names] for u in range(len(SI_UNITS))]
    piv, r = [], 0
    for j in range(len(names)):
        p = next((i for i in range(r, len(rows)) if rows[i][j] != 0), None)
        if p is None:
            continue
        rows[r], rows[p] = rows[p], rows[r]
        rows[r] = [x / rows[r][j] for x in rows[r]]
        for i in range(len(rows)):
            if i != r and rows[i][j] != 0:
                f = rows[i][j]
                rows[i] = [a - f * b for a, b in zip(rows[i], rows[r])]
        piv.append(j)
        r += 1
    out = []
    for free in (j for j in range(len(names)) if j not in piv):
        v = [Fraction(0)] * len(names)
        v[free] = Fraction(1)
        for i, j in enumerate(piv):
            v[j] = -rows[i][free]
        den = 1
        for x in v:
            den = den * x.denominator // gcd(den, x.denominator)
        w = [int(x * den) for x in v]
        g = 0
        for x in w:
            g = gcd(g, abs(x))
        w = [x // g for x in w]
        if "e" in names and w[names.index("e")] < 0:
            w = [-x for x in w]                 # charge to a positive power
        out.append({n: x for n, x in zip(names, w) if x})
    return out


def charge_squared_root() -> tuple:
    """e^2 / eps_0 over the axes, with its power of c taken out as for hbar: the root it sits on"""
    si = tuple(2 * a - b for a, b in zip(SI["e"], SI["eps_0"]))
    assert si[4] == 0 and si[5] == 0 and si[6] == 0, "current cancels in e^2 / eps_0"
    k = C_POWER["hbar"] - 1                      # e^2/eps_0 has the unit of hbar c
    return tuple(a + k * b for a, b in zip(over_axes(si), over_axes(SI["c"])))


def charge_times_c(j: Fraction) -> tuple:
    """a charge (Gaussian: sqrt(e^2 / eps_0)) times c^j, over the axes"""
    si = tuple(Fraction(2 * a - b, 2) for a, b in zip(SI["e"], SI["eps_0"]))
    return tuple(a + j * b for a, b in zip(over_axes(si), over_axes(SI["c"])))


# The SI's derived units over the axes. Current comes from Coulomb: with eps_0 taken as the unit (Heaviside's
# choice), a charge squared is an energy times a length, and the elementary charge is (4 pi alpha)^(1/2) in
# Planck units. A unit with n powers of the ampere carries charge^n: over the axes half-odd when n is odd, and
# alpha^(n/2) when read in elementary charges.
SI_DERIVED: dict[str, tuple[int, int, int, int, int]] = {     # the SI's exponents over (M, L, T, Theta, I)
    "Hz": (0, 0, -1, 0, 0), "N": (1, 1, -2, 0, 0), "Pa": (1, -1, -2, 0, 0), "J": (1, 2, -2, 0, 0),
    "W": (1, 2, -3, 0, 0), "C": (0, 0, 1, 0, 1), "A": (0, 0, 0, 0, 1), "V": (1, 2, -3, 0, -1),
    "ohm": (1, 2, -3, 0, -2), "S": (-1, -2, 3, 0, 2), "F": (-1, -2, 4, 0, 2), "H": (1, 2, -2, 0, -2),
    "Wb": (1, 2, -2, 0, -1), "T": (1, 0, -2, 0, -1),
}
NOT_AXES = {"mol": "a count", "cd": "the observer: the eye's weighting",
             "degC": "the observer: the kelvin moved by a chosen offset"}


def derived() -> dict[str, tuple[tuple[Fraction, ...], Fraction]]:
    """each derived unit as (vector over the axes (T, L, M, bit), power of alpha in elementary charges); none of
    them carries the kelvin, so they read the same in the SI's frame"""
    charge_sq = (Fraction(-2), Fraction(3), Fraction(1), Fraction(0))        # energy x length over (T, L, M, bit)
    current = tuple(x / 2 for x in charge_sq)
    current = (current[0] - 1,) + current[1:]                                 # a charge per time
    out = {}
    for u, (m, l, t, th, i) in SI_DERIVED.items():
        mech = (Fraction(t), Fraction(l), Fraction(m), Fraction(th))
        out[u] = (tuple(a + i * b for a, b in zip(mech, current)), Fraction(i, 2))
    return out

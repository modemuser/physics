"""The machine's links and the standard view (run 2547).

The links are time, length, mass and temperature, each of length one. The constants, with the powers of c that make
them so, are roots e_i +- e_j of D4 over them:

    c = L / T,   hbar / c = L M,   G / c^2 = L / M,   k_B / c^2 = M / Theta.

They span D4 (determinant 2, Gram determinant 4); the links lie in D4's dual, each a half sum of constants, so a link
rotated into the standard view is a Planck unit (L = sqrt(hbar G / c^3) and so on). D4's dual holds three classes of
eight shortest vectors, the links and two classes of half links, and triality (a map of order three) carries each to
the next.

Charge adds a unit (current) and two constants (e, eps_0) and exactly one pure number, e^2 / (eps_0 hbar c), which is
4 pi alpha: charge squared sits on hbar's root, and alpha is the number in between. The mole adds a unit and a
constant (N_A) together and no pure number: amount of substance is a count.

The exponents of the constants over the SI units are the SI's definitions, not measured; values come from
physics.codata only.
"""
from __future__ import annotations

from fractions import Fraction
from functools import lru_cache
from itertools import product
from math import gcd, pi, prod

from physics import codata

LINKS = ("T", "L", "M", "Theta")
SI_UNITS = ("M", "L", "T", "Theta", "I", "N", "J")         # kg, m, s, K, A, mol, cd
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
# the SI's seven defining constants (2019) and where each sits: a root of the cube, charge through alpha, a count,
# the observer (the eye's weighting), or in between (one atom's line: the masses and alpha)
SI_DEFINING = {"Delta_nu_Cs": "in between: masses and alpha", "c": "root", "h": "root", "e": "alpha",
               "k_B": "root", "N_A": "count", "K_cd": "observer"}
C_POWER = {"c": 0, "hbar": -1, "G": -2, "k_B": -2}          # the power of c that makes each a root


def over_links(si: tuple) -> tuple:
    """SI exponents (M, L, T, Theta, ...) as a vector over the links (T, L, M, Theta)"""
    return (si[2], si[1], si[0], si[3])


def root(name: str) -> tuple[int, int, int, int]:
    """the constant times its power of c, over the links"""
    k = C_POWER[name]
    return tuple(a + k * b for a, b in zip(over_links(SI[name]), over_links(SI["c"])))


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


def _rows() -> list[list[Fraction]]:
    return [[Fraction(x) for x in root(n)] for n in CONSTANTS]


def determinant() -> Fraction:
    return _det(_rows())


def gram_determinant() -> Fraction:
    r = _rows()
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


def lattice_roots() -> list[tuple[int, ...]]:
    """the vectors of squared length 2 in the constants' lattice"""
    return [v for v in product(range(-1, 2), repeat=4) if sum(x * x for x in v) == 2 and _in_span(v)]


def to_standard(link: str) -> dict[str, Fraction]:
    """a link as a product of powers of c, hbar, G, k_B (the textbook view)"""
    v = [Fraction(int(link == x)) for x in LINKS]
    inv = _inverse(_rows())
    coeffs = {n: sum(v[j] * inv[j][i] for j in range(4)) for i, n in enumerate(CONSTANTS)}
    out = {n: x for n, x in coeffs.items() if x}
    # coeffs are of the roots c^k X; put the powers of c back
    for n, x in list(out.items()):
        if n != "c" and C_POWER[n]:
            out["c"] = out.get("c", Fraction(0)) + x * C_POWER[n]
    return {n: x for n, x in out.items() if x}


def value(name: str) -> float:
    """a constant's SI value from CODATA; hbar as h / 2 pi from the exact h (CODATA prints hbar cut off at ten
    digits, 6e-10 short)"""
    if name == "hbar":
        return codata.value("Planck constant")[0] / (2 * pi)
    return codata.value(CODATA_NAME[name])[0]


def in_si(link: str) -> float:
    """the link's size in SI units, from CODATA's constants"""
    return prod(value(n) ** float(x) for n, x in to_standard(link).items())


def in_dual(v) -> bool:
    """v in D4's dual: all coordinates whole or all half-odd, with v . root whole for every constant"""
    v = [Fraction(x) for x in v]
    return all(sum(a * b for a, b in zip(v, r)).denominator == 1 for r in _rows())


def shortest_classes() -> dict[str, set[tuple]]:
    """the three classes of eight shortest vectors of D4's dual (squared length 1)"""
    h = Fraction(1, 2)
    links = {tuple(Fraction(s * int(i == j)) for j in range(4)) for i in range(4) for s in (1, -1)}
    halves = {tuple(s * h for s in signs) for signs in product((1, -1), repeat=4)}
    assert all(in_dual(v) for v in links | halves)
    even = {v for v in halves if sum(1 for x in v if x < 0) % 2 == 0}
    return {"links": links, "even halves": even, "odd halves": halves - even}


def triality() -> list[list[Fraction]]:
    """an orthogonal map of order three that keeps D4: the half Hadamard matrix times the sign of the last link"""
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


def keeps_roots(m) -> bool:
    rs = set(lattice_roots())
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
    """e^2 / eps_0 over the links, with its power of c taken out as for hbar: the root it sits on"""
    si = tuple(2 * a - b for a, b in zip(SI["e"], SI["eps_0"]))
    assert si[4] == 0 and si[5] == 0 and si[6] == 0, "current cancels in e^2 / eps_0"
    k = C_POWER["hbar"] - 1                      # e^2/eps_0 has the unit of hbar c
    return tuple(a + k * b for a, b in zip(over_links(si), over_links(SI["c"])))


def charge_times_c(j: Fraction) -> tuple:
    """a charge (Gaussian: sqrt(e^2 / eps_0)) times c^j, over the links"""
    si = tuple(Fraction(2 * a - b, 2) for a, b in zip(SI["e"], SI["eps_0"]))
    return tuple(a + j * b for a, b in zip(over_links(si), over_links(SI["c"])))


# The SI's derived units over the links. Current comes from Coulomb: with eps_0 taken as the unit (Heaviside's
# choice), a charge squared is an energy times a length, and the elementary charge is (4 pi alpha)^(1/2) in the
# links' units. A unit with n powers of the ampere carries charge^n: over the links half-odd when n is odd, and
# alpha^(n/2) when read in elementary charges.
SI_DERIVED: dict[str, tuple[int, int, int, int, int]] = {     # exponents over (M, L, T, Theta, I)
    "Hz": (0, 0, -1, 0, 0), "N": (1, 1, -2, 0, 0), "Pa": (1, -1, -2, 0, 0), "J": (1, 2, -2, 0, 0),
    "W": (1, 2, -3, 0, 0), "C": (0, 0, 1, 0, 1), "A": (0, 0, 0, 0, 1), "V": (1, 2, -3, 0, -1),
    "ohm": (1, 2, -3, 0, -2), "S": (-1, -2, 3, 0, 2), "F": (-1, -2, 4, 0, 2), "H": (1, 2, -2, 0, -2),
    "Wb": (1, 2, -2, 0, -1), "T": (1, 0, -2, 0, -1),
}
NOT_LINKS = {"mol": "a count", "cd": "the observer: the eye's weighting",
             "degC": "the observer: the kelvin moved by a chosen offset"}


def derived() -> dict[str, tuple[tuple[Fraction, ...], Fraction]]:
    """each derived unit as (vector over the links (T, L, M, Theta), power of alpha in elementary charges)"""
    charge_sq = (Fraction(-2), Fraction(3), Fraction(1), Fraction(0))        # energy x length over (T, L, M, Theta)
    current = tuple(x / 2 for x in charge_sq)
    current = (current[0] - 1,) + current[1:]                                 # a charge per time
    out = {}
    for u, (m, l, t, th, i) in SI_DERIVED.items():
        mech = (Fraction(t), Fraction(l), Fraction(m), Fraction(th))
        out[u] = (tuple(a + i * b for a, b in zip(mech, current)), Fraction(i, 2))
    return out


# ---------------------------------------------------------------- named units
# The units the textbooks use, each a value in SI and a vector over the links (T, L, M, Theta). Every value is built
# from CODATA (physics.codata) and the SI's exact defining constants; a decimal prefix or the day's 86 400 s is a
# definition, not a measurement. Every unit of the package enters through here.

_JOULE = (-2, 2, 1, 0)
_LENGTH, _MASS, _TIME = (0, 1, 0, 0), (0, 0, 1, 0), (1, 0, 0, 0)


def named_units() -> dict[str, tuple[float, tuple[int, int, int, int]]]:
    """{unit: (value in SI, vector over the links (T, L, M, Theta))}.

    Energies (over the joule's links): J; eV = e x 1 V with e the elementary charge (exact in SI; e enters the links
    through alpha, SI_DEFINING["e"]), and keV, MeV, GeV, TeV; E_h the Hartree energy; Ry the Rydberg energy (h c R_inf);
    cm^-1, a wavenumber read as the energy h c / lambda (h c x 100 J, from the exact h and c: CODATA prints its
    wavenumber relationships cut off). Lengths: m, fm, angstrom, a_0 the Bohr radius. Masses: kg, u the atomic mass
    constant, m_e the electron's mass. Time: s and the Julian year (365.25 days of 86 400 s, a definition)."""
    return dict(_named())


@lru_cache(maxsize=1)
def _named() -> tuple:
    q = lambda name: codata.value(name)[0]
    ev = q("elementary charge")                                   # J per eV: e x 1 V
    hc = q("Planck constant") * value("c")                        # J m
    return (
        ("J", (1.0, _JOULE)), ("eV", (ev, _JOULE)), ("keV", (1e3 * ev, _JOULE)), ("MeV", (1e6 * ev, _JOULE)),
        ("GeV", (1e9 * ev, _JOULE)), ("TeV", (1e12 * ev, _JOULE)),
        ("E_h", (q("Hartree energy"), _JOULE)), ("Ry", (q("Rydberg constant times hc in J"), _JOULE)),
        ("cm^-1", (hc * 1e2, _JOULE)),
        ("m", (1.0, _LENGTH)), ("fm", (1e-15, _LENGTH)), ("angstrom", (1e-10, _LENGTH)),
        ("a_0", (q("Bohr radius"), _LENGTH)),
        ("kg", (1.0, _MASS)), ("u", (q("atomic mass constant"), _MASS)), ("m_e", (q("electron mass"), _MASS)),
        ("s", (1.0, _TIME)), ("julian_year", (365.25 * 86400, _TIME)),
    )


def _unit(unit: str) -> tuple[float, tuple[int, int, int, int]]:
    units = named_units()
    if unit not in units:
        raise KeyError(f"no named unit {unit!r}; known: {sorted(units)}")
    return units[unit]


def to_si(x: float, unit: str) -> float:
    """x in the named unit, in SI"""
    return x * _unit(unit)[0]


def from_si(x: float, unit: str) -> float:
    """x in SI, in the named unit"""
    return x / _unit(unit)[0]


def convert(x: float, from_unit: str, to_unit: str) -> float:
    """x from one named unit to another; refused (ValueError) when their vectors over the links differ"""
    (a, va), (b, vb) = _unit(from_unit), _unit(to_unit)
    if va != vb:
        raise ValueError(f"{from_unit} is {va} over the links, {to_unit} is {vb}: not the same quantity")
    return x * a / b


def hbar_c(unit_energy: str = "MeV", unit_length: str = "fm") -> float:
    """hbar c in an energy unit times a length unit (MeV fm unless named), hbar = h / 2 pi from the exact h"""
    (e, ve), (l, vl) = _unit(unit_energy), _unit(unit_length)
    if ve != _JOULE or vl != _LENGTH:
        raise ValueError(f"hbar c takes an energy and a length, not {unit_energy} and {unit_length}")
    return value("hbar") * value("c") / (e * l)

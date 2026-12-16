"""The cube of physics in code (run 2545): constants as exponent vectors, laws at the corners, corner laws by XOR.

A constant is its vector of exponents over the base units (M, L, T, Theta). c, hbar, G and k_B have determinant 2:
none of their products is a pure number, and the units come out of them only through one square root (the Planck
units' 1/2). A further constant adds one pure number for each unit it does not add: Lambda gives Lambda hbar G / c^3.

A law is the list of its dimensionless groups (Buckingham). In each, the constants hbar, G, k_B appear (c = 1) with an
exponent vector e in Z^3, defined up to a power, so taken primitive (divided by the gcd of its entries). The law's
corner is which constants appear (the union of its groups' supports), a vertex of the cube {0, 1}^3.

A corner law: every group's primitive vector has its entries in -1, 0, 1. Then the support is the parity e mod 2, and
parity adds: two corner groups whose product (or quotient) is again a corner group multiply by XOR, a + b mod 2.
An in-between law has a group with an entry beyond 1 (Stefan-Boltzmann's k_B^4 / hbar^3).

The law forms are the textbooks' (config "textbook_law_groups", borrowed); nothing measured is held here.
"""
from __future__ import annotations

from fractions import Fraction
from itertools import combinations
from math import gcd

BORROWED_LAWS: tuple[str, ...] = ("textbook_law_groups",)

UNITS = ("M", "L", "T", "Theta")
CONSTANTS: dict[str, tuple[int, int, int, int]] = {
    "c": (0, 1, -1, 0),
    "hbar": (1, 2, -1, 0),
    "G": (-1, 3, -2, 0),
    "k_B": (1, 2, -2, -1),
    "Lambda": (0, -2, 0, 0),
}
AXES = ("hbar", "G", "k_B")

# Each law: its groups as (exponents of (hbar, G, k_B) in the constant factor as the formula is written, coefficient as
# (rational, power of pi) or None). c is the unit and left out.
LAWS: dict[str, list[tuple[tuple[int, int, int], tuple[Fraction, int] | None]]] = {
    "Newton": [((0, 1, 0), None)],                                   # F = G m1 m2 / r^2
    "Schwarzschild": [((0, 1, 0), (Fraction(2), 0))],                # r_s = 2 G M / c^2
    "Einstein": [((0, 1, 0), (Fraction(8), 1))],                     # G_mn = 8 pi G T_mn / c^4
    "Tolman": [((0, 1, 0), None)],                                   # T sqrt(g00), g00 = 1 - 2 G M / (r c^2)
    "Compton": [((1, 0, 0), None)],                                  # lambda = hbar / (m c)
    "de Broglie": [((1, 0, 0), None)],                               # p = hbar k
    "Heisenberg": [((1, 0, 0), (Fraction(1, 2), 0))],                # dx dp >= hbar / 2
    "Dirac": [((1, 0, 0), None)],                                    # i hbar d psi = (c alpha p + beta m c^2) psi
    "Schroedinger": [((1, 0, 0), None)],                             # i hbar d psi = -(hbar^2 / 2m) lap psi + V psi
    "Coulomb": [((1, 0, 0), None)],                                  # F = e^2/(4 pi eps_0 r^2) = alpha hbar c / r^2
    "Ampere": [((1, 0, 0), None)],                                   # F/l = mu_0 I1 I2/(2 pi r), mu_0 e^2 c = 4 pi alpha hbar
    "von Klitzing": [((1, 0, 0), (Fraction(2), 1))],                 # R_K e^2 = h = 2 pi hbar; R_K = mu_0 c/(2 alpha)
    "ideal gas": [((0, 0, 1), None)],                                # p V = N k_B T
    "Fermi energy": [((2, 0, 0), None)],                             # E_F = hbar^2 (3 pi^2 n)^(2/3) / 2m
    "Boltzmann factor": [((0, 0, -1), None)],                        # exp(-E / k_B T)
    "equipartition": [((0, 0, 1), (Fraction(1, 2), 0))],             # <E> = k_B T / 2 a degree of freedom
    "Unruh": [((1, 0, -1), (Fraction(1, 2), -1))],                   # T = hbar a / (2 pi c k_B)
    "Wien": [((1, 0, -1), None)],                                    # lambda_max T = 2 pi hbar c / (x k_B)
    "Planck's law": [((1, 0, -1), None), ((1, 0, 0), None)],         # B = (hbar nu^3 / c^2) / (exp(hbar nu / k_B T) - 1)
    "Hawking temperature": [((1, -1, -1), (Fraction(1, 8), -1))],    # T_H = hbar c^3 / (8 pi G M k_B)
    "Bekenstein-Hawking": [((-1, 1, 1), (Fraction(4), 1))],          # S = k_B A c^3 / (4 G hbar) = 4 pi k_B G M^2 / (hbar c)
    "Bekenstein bound": [((-1, 0, 1), (Fraction(2), 1))],            # S <= 2 pi k_B R E / (hbar c)
    "COW": [((-1, 1, 0), None)],                                     # phase = m g h t / hbar, g = G M / r^2
    "alpha_G": [((-1, 1, 0), None)],                                 # G m^2 / (hbar c)
    "Planck length": [((1, 1, 0), None)],                            # l_P^2 = hbar G / c^3
    "Planck mass": [((1, -1, 0), None)],                             # m_P^2 = hbar c / G
    "Chandrasekhar": [((3, -3, 0), None)],                           # M m_p^2 ~ (hbar c / G)^(3/2), squared
    "Jeans": [((0, -1, 1), None)],                                   # lambda_J^2 = pi k_B T / (G rho m)
    "Stefan-Boltzmann": [((-3, 0, 4), (Fraction(1, 60), 2))],        # sigma = pi^2 k_B^4 / (60 hbar^3 c^2)
    "Hawking luminosity": [((1, -2, 0), (Fraction(1, 15360), -1))],  # P = hbar c^6 / (15360 pi G^2 M^2)
    "Hawking lifetime": [((-1, 2, 0), (Fraction(5120), 1))],         # t = 5120 pi G^2 M^3 / (hbar c^4)
    "thermal wavelength": [((2, 0, -1), (Fraction(2), 1))],          # lambda_th^2 = 2 pi hbar^2 / (m k_B T)
}


BIT_UNITS = ("M", "L", "T", "S")


def over_bits(e) -> tuple[int, int, int, int]:
    """Exponents over (M, L, T, Theta) rewritten over (M, L, T, S), S entropy counted in bits (k_B T ln 2 a bit) in place
    of temperature (Tom, 16 Dec; run 2768): Theta = M L^2 T^-2 S^-1, so Theta^k -> M^k L^2k T^-2k S^-k. Unimodular."""
    m, l, t, th = e
    return (m + th, l + 2 * th, t - 2 * th, -th)


def determinant(names, base: str = "temperature") -> Fraction:
    """the determinant of the constants' exponent rows over (M, L, T, Theta), or over (M, L, T, S) with base='bits'"""
    rows = {n: (over_bits(CONSTANTS[n]) if base == "bits" else CONSTANTS[n]) for n in names}
    m = [[Fraction(x) for x in rows[n]] for n in names]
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


def pure_numbers(names) -> list[dict[str, int]]:
    """a whole basis of the products of the constants that carry no unit: the kernel of the exponent map, made
    primitive and with its first nonzero entry negative-free as found"""
    names = list(names)
    cols = [[Fraction(CONSTANTS[n][u]) for n in names] for u in range(len(UNITS))]     # units x constants
    rows, piv, r = [row[:] for row in cols], [], 0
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
        out.append({n: x // g for n, x in zip(names, w) if x})
    return out


def primitive(e) -> tuple[int, ...]:
    g = 0
    for x in e:
        g = gcd(g, abs(x))
    return tuple(x // g for x in e) if g else tuple(e)


def support(e) -> tuple[int, ...]:
    return tuple(1 if x else 0 for x in e)


def is_corner_group(e) -> bool:
    return all(abs(x) <= 1 for x in primitive(e))


def is_corner_law(name: str) -> bool:
    return all(is_corner_group(e) for e, _ in LAWS[name])


def corner(name: str) -> tuple[int, int, int]:
    """which of hbar, G, k_B the law needs: the union of its groups' supports"""
    s = [0, 0, 0]
    for e, _ in LAWS[name]:
        s = [a | b for a, b in zip(s, support(e))]
    return tuple(s)


def xor(a, b) -> tuple[int, ...]:
    return tuple((x + y) % 2 for x, y in zip(a, b))


def product(a: str, b: str) -> tuple[tuple[int, ...], tuple[Fraction, int] | None]:
    """the product of two one-group laws as written: exponents add, coefficients multiply"""
    (ea, ca), = LAWS[a]
    (eb, cb), = LAWS[b]
    e = tuple(x + y for x, y in zip(ea, eb))
    c = (ca[0] * cb[0], ca[1] + cb[1]) if ca and cb else None
    return e, c


def xor_closures() -> tuple[dict[tuple[str, str, int], bool], int]:
    """for every pair of corner groups (of corner laws) and both product (+1) and quotient (-1): where the result is
    again a corner group as it stands (entries in -1, 0, 1), whether it sits at the XOR of the two corners"""
    groups = [(n, i, e) for n in LAWS if is_corner_law(n) for i, (e, _) in enumerate(LAWS[n])]
    groups = [(f"{n}#{i}", primitive(e)) for n, i, e in groups]
    closed, total = {}, 0
    for (na, ea), (nb, eb) in combinations(groups, 2):
        for s in (1, -1):
            total += 1
            r = tuple(x + s * y for x, y in zip(ea, eb))
            if all(abs(x) <= 1 for x in r):
                closed[(na, nb, s)] = support(r) == xor(support(ea), support(eb))
    return closed, total


# The rotated cube. With c = 1 (time measured in lengths), the base units are length, mass and temperature, and the
# three constants are diagonals of them: hbar = L M, G = L / M, k_B = M / Theta. These are roots e_i +- e_j of D3.
# FRAME_AXES are the axes of physics.math.units with time left out; AXES above are the cube's switches hbar, G, k_B.
# The Planck units are the half sums, l_P = (hbar + G) / 2, m_P = (hbar - G) / 2, T_P = m_P - k_B, read on exponents.
FRAME_AXES = ("L", "M", "Theta")
ON_FRAME_AXES: dict[str, tuple[int, int, int]] = {"hbar": (1, 1, 0), "G": (1, -1, 0), "k_B": (0, 1, -1)}


def over_axes(name_or_exponents) -> tuple[int, int, int]:
    """a constant (by name) or a group (exponents of hbar, G, k_B) over the axes (L, M, Theta)"""
    e = name_or_exponents
    if isinstance(e, str):
        return ON_FRAME_AXES[e]
    return tuple(sum(x * ON_FRAME_AXES[a][i] for x, a in zip(e, AXES)) for i in range(3))


def gram(names) -> tuple[tuple[int, ...], ...]:
    """the inner products of the constants over the axes (each axis of length 1)"""
    vs = [over_axes(n) for n in names]
    return tuple(tuple(sum(a * b for a, b in zip(u, v)) for v in vs) for u in vs)


def place_on_axes(name: str) -> str:
    """'root' if every group of the law is a root e_i +- e_j over the axes, 'doubled axis' if it is 2 e_i, else
    'neither' (a law with groups of both kinds is listed by its first group that is neither, if any)"""
    kinds = []
    for e, _ in LAWS[name]:
        s = sorted(abs(x) for x in over_axes(primitive(e)))
        kinds.append("root" if s == [0, 1, 1] else "doubled axis" if s == [0, 0, 2] else "neither")
    return "neither" if "neither" in kinds else "doubled axis" if "doubled axis" in kinds else "root"


def positive_roots_filled() -> list[tuple[int, int, int]]:
    """the groups (exponents of hbar, G, k_B, primitive, first nonzero positive) of the corner laws that are roots"""
    out = set()
    for n in LAWS:
        for e, _ in LAWS[n]:
            p = primitive(e)
            p = p if next(x for x in p if x) > 0 else tuple(-x for x in p)
            if sorted(abs(x) for x in over_axes(p)) == [0, 1, 1]:
                out.add(p)
    return sorted(out)

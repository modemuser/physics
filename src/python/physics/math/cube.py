"""The cube of physics in code (run 2545): constants as exponent vectors, laws at the corners, corner laws by XOR.

A constant is its vector of exponents over the base units (M, L, T, bit) (run 2769: entropy counted in bits, temperature
an energy per bit, eps = k_B T ln 2, so k_B is the bit's axis and the kelvin is KELVIN). c, hbar, G and k_B have
determinant -2 (+2 over the SI's (M, L, T, K)), all of it in c, hbar, G over (M, L, T): none of their products is a
pure number, and the units come out of them only through one square root (the Planck units' 1/2). A further constant
adds one pure number for each unit it does not add: Lambda gives Lambda hbar G / c^3.

A law is the list of its dimensionless groups (Buckingham). In each, the constants hbar, G, k_B appear (c = 1) with an
exponent vector e in Z^3, defined up to a power, so taken primitive (divided by the gcd of its entries). The law's
corner is which constants appear (the union of its groups' supports), a vertex of the cube {0, 1}^3.

A corner law: every group's primitive vector has its entries in -1, 0, 1. Then the support is the parity e mod 2, and
parity adds: two corner groups whose product (or quotient) is again a corner group multiply by XOR, a + b mod 2.
An in-between law has a group with an entry beyond 1 (Stefan-Boltzmann's k_B^4 / hbar^3).

The law forms are the textbooks' (config "textbook_law_groups", borrowed), written with k_B and the kelvin; nothing
measured is held here. in_bits writes a law in bits: S in bits and eps for k_B T take k_B out of every law, its power
going into a power of ln 2 (k_B^n -> (ln 2)^-n), and the cube folds onto its hbar-G face. Then Stefan-Boltzmann
(hbar^-3) and the thermal wavelength (hbar^2) are corner laws at hbar; only Hawking's luminosity and lifetime (G^2)
stay in between.
"""
from __future__ import annotations

from fractions import Fraction
from itertools import combinations
from math import gcd

BORROWED_LAWS: tuple[str, ...] = ("textbook_law_groups",)

UNITS = ("M", "L", "T", "bit")
CONSTANTS: dict[str, tuple[int, int, int, int]] = {
    "c": (0, 1, -1, 0),
    "hbar": (1, 2, -1, 0),
    "G": (-1, 3, -2, 0),
    "k_B": (0, 0, 0, 1),                    # the bit: k_B ln 2 J/K is one bit
    "Lambda": (0, -2, 0, 0),
}
KELVIN = (1, 2, -2, -1)                     # the kelvin over UNITS: an energy per bit, eps = k_B T ln 2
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


def determinant(names, units=UNITS) -> Fraction:
    """the determinant of the constants' exponent rows over the named units (M, L, T, bit unless named)"""
    m = [[Fraction(CONSTANTS[n][UNITS.index(u)]) for u in units] for n in names]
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


def in_bits(name: str) -> list[tuple[tuple[int, int, int], tuple[Fraction, int] | None, int]]:
    """the law's groups written in bits (S in bits, eps = k_B T ln 2 for k_B T): (exponents of (hbar, G, k_B) with k_B's
    zero, coefficient, power of ln 2); k_B^n becomes (ln 2)^-n"""
    return [((e[0], e[1], 0), c, -e[2]) for e, c in LAWS[name]]


def _groups(name: str, bits: bool) -> list[tuple[int, int, int]]:
    return [e for e, _, _ in in_bits(name)] if bits else [e for e, _ in LAWS[name]]


def is_corner_law(name: str, bits: bool = False) -> bool:
    """every group a corner group; bits=True reads the law in bits (k_B gone)"""
    return all(is_corner_group(e) for e in _groups(name, bits))


def corner(name: str, bits: bool = False) -> tuple[int, int, int]:
    """which of hbar, G, k_B the law needs: the union of its groups' supports (in bits k_B's is always 0)"""
    s = [0, 0, 0]
    for e in _groups(name, bits):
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


def product_in_bits(a: str, b: str) -> tuple[tuple[int, ...], tuple[Fraction, int] | None, int]:
    """the product of two one-group laws written in bits: exponents add, coefficients multiply, ln 2's powers add"""
    (ea, ca, la), = in_bits(a)
    (eb, cb, lb), = in_bits(b)
    e = tuple(x + y for x, y in zip(ea, eb))
    c = (ca[0] * cb[0], ca[1] + cb[1]) if ca and cb else None
    return e, c, la + lb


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


# The rotated cube. With c = 1 (time measured in lengths), the base units are length, mass and the bit, and over them
# hbar = L M and G = L / M are roots e_i +- e_j, the two diagonals of the length-mass face, while k_B = bit is an axis.
# The Planck units are the half sums, l_P = (hbar + G) / 2, m_P = (hbar - G) / 2, read on exponents; the bit is k_B.
# In the SI's frame (L, M, K), the kelvin a base unit, k_B = M / K was a third root, and the three were roots of D3
# (run 2545); frame="SI" reads that frame. AXES above are the cube's switches hbar, G, k_B.
FRAME_AXES = ("L", "M", "bit")
ON_FRAME_AXES: dict[str, tuple[int, int, int]] = {"hbar": (1, 1, 0), "G": (1, -1, 0), "k_B": (0, 0, 1)}
SI_FRAME_AXES = ("L", "M", "Theta")
ON_SI_FRAME_AXES: dict[str, tuple[int, int, int]] = {"hbar": (1, 1, 0), "G": (1, -1, 0), "k_B": (0, 1, -1)}
# a frame by its name: its axes, and the constants over them
FRAMES: dict[str, tuple[tuple[str, ...], dict[str, tuple[int, int, int]]]] = {
    "bit": (FRAME_AXES, ON_FRAME_AXES), "SI": (SI_FRAME_AXES, ON_SI_FRAME_AXES)}


def over_axes(name_or_exponents, frame: str = "bit") -> tuple[int, int, int]:
    """a constant (by name) or a group (exponents of hbar, G, k_B) over the axes (L, M, bit), or over the SI's
    (L, M, Theta) with frame="SI"
    """
    if frame not in FRAMES:
        raise ValueError(f"frame must be one of {tuple(FRAMES)}, got {frame!r}")
    axes, on = FRAMES[frame]
    e = name_or_exponents
    if isinstance(e, str):
        return on[e]
    return tuple(sum(x * on[a][i] for x, a in zip(e, AXES)) for i in range(len(axes)))


def gram(names, frame: str = "bit") -> tuple[tuple[int, ...], ...]:
    """the inner products of the constants over the axes (each axis of length 1)"""
    vs = [over_axes(n, frame) for n in names]
    return tuple(tuple(sum(a * b for a, b in zip(u, v)) for v in vs) for u in vs)


def place_on_axes(name: str, frame: str = "bit", bits: bool = False) -> str:
    """'root' if every group of the law is a root e_i +- e_j over the axes, 'doubled axis' if it is 2 e_i, 'origin' if
    it carries no constant (pure counting), else 'neither' (a law with groups of several kinds is listed by its first
    group that is neither, then doubled axis, then origin); bits=True reads the law in bits"""
    kinds = []
    for e in _groups(name, bits):
        s = sorted(abs(x) for x in over_axes(primitive(e), frame))
        kinds.append("root" if s == [0, 1, 1] else "doubled axis" if s == [0, 0, 2] else "origin" if s == [0, 0, 0]
                     else "neither")
    return next((k for k in ("neither", "doubled axis", "origin") if k in kinds), "root")


def positive_roots_filled(frame: str = "bit", bits: bool = False) -> list[tuple[int, int, int]]:
    """the groups (exponents of hbar, G, k_B, primitive, first nonzero positive) of the laws that are roots"""
    out = set()
    for n in LAWS:
        for e in _groups(n, bits):
            p = primitive(e)
            if not any(p):
                continue                                    # the origin: no constant
            p = p if next(x for x in p if x) > 0 else tuple(-x for x in p)
            if sorted(abs(x) for x in over_axes(p, frame)) == [0, 1, 1]:
                out.add(p)
    return sorted(out)


# ---------------------------------------------------------------- over the tick and the bit (run 2777)
# The owner, 16 Dec: "The honest base maybe just tick and bit." With c and hbar read as counts (one link a tick, one full
# turn), the axes (M, L, T, bit) fall onto two: a quantity of exponents (m, l, t, k) sits at tick^(t + l - m) bit^k.
# c and hbar go to the origin, k_B to the bit, G to tick^2 (the tick is the Planck time, the square root of G), and
# Lambda to tick^-2. The kernel over (M, L, T) is exactly the whole-number span of c and hbar, so the determinant 2 of
# (c, hbar, G) is G's tick exponent: the one number left.
#
# The walk's mass term (modem.translation.hand_flip) flips a chronon's hand at the Margolus-Levitin time t = pi/(2m):
# a mass of m a tick makes 2m/pi flips a tick, so m = (pi/2) (flips per tick), a quarter turn per flip rate.
TICK_AND_BIT = ("tick", "bit")
ON_TICK_AND_BIT: dict[str, tuple[int, int]] = {"M": (-1, 0), "L": (1, 0), "T": (1, 0), "bit": (0, 1)}
MARGOLUS_LEVITIN_FACTOR = Fraction(1, 4)    # number: of a turn, the walk's rest energy per flip rate (pi/2), hand_flip

# The quantities as the SI defines them, over UNITS (M, L, T, bit) (definitions, nothing measured); temperature is an
# energy per bit (run 2769)
QUANTITIES: dict[str, tuple[int, int, int, int]] = {
    "pure number": (0, 0, 0, 0), "action": (1, 2, -1, 0), "velocity": (0, 1, -1, 0),
    "time": (0, 0, 1, 0), "length": (0, 1, 0, 0),
    "energy": (1, 2, -2, 0), "mass": (1, 0, 0, 0), "momentum": (1, 1, -1, 0), "frequency": (0, 0, -1, 0),
    "acceleration": (0, 1, -2, 0),
    "area": (0, 2, 0, 0), "time squared": (0, 0, 2, 0),
    "force": (1, 1, -2, 0), "power": (1, 2, -3, 0), "curvature": (0, -2, 0, 0), "mass squared": (2, 0, 0, 0),
    "volume": (0, 3, 0, 0), "energy density": (1, -1, -2, 0),
    "entropy": (0, 0, 0, 1), "information": (0, 0, 0, 1), "heat capacity": (0, 0, 0, 1),
    "temperature": KELVIN, "energy per bit": KELVIN, "inverse temperature": tuple(-x for x in KELVIN),
    "entropy rate": (0, 0, -1, 1), "entropy flux": (0, -2, -1, 1), "entropy per energy": (-1, -2, 2, 1),
    "inverse entropy": (0, 0, 0, -1),
}
# The textbook law that says what each occupied cell is (borrowed forms, like LAWS)
CELL_LAWS: dict[tuple[int, int], str] = {
    (0, 0): "hbar and c are counts: one full turn, one link a tick; nu t (Margolus-Levitin) a count",
    (1, 0): "light: one link a tick; Compton: lambda = hbar/(m c) = (2/pi) c tick / nu",
    (-1, 0): "Margolus-Levitin: E = (pi/2) hbar nu; Planck: E = hbar omega; Einstein: E = m c^2",
    (2, 0): "Planck length: l_P^2 = hbar G / c^3 (G is tick^2); lambda_C r_s = 2 l_P^2",
    (-2, 0): "Einstein: G_mn = 8 pi G T_mn (curvature); Planck force c^4/G; Hawking's luminosity hbar c^6/(G^2 M^2)",
    (3, 0): "volume: the cube of a length",
    (-4, 0): "energy density: Einstein's T_00, Stefan-Boltzmann's u = a T^4",
    (0, 1): "Boltzmann: S = k_B ln W; Bekenstein-Hawking: S = A/(4 ln 2 l_P^2) bits",
    (0, -1): "an inverse heat capacity, dT/dE",
    (-1, -1): "Landauer: eps = k_B T ln 2, an energy per bit; Unruh: k_B T = hbar a/(2 pi c); Hawking",
    (1, 1): "Boltzmann's beta = 1/(k_B T), bits per energy",
    (-1, 1): "an entropy rate: bits per tick (Bremermann, Landauer's power eps nu)",
    (-3, 1): "an entropy flux: Stefan-Boltzmann's s = (4/3) sigma T^3",
}


def over_tick_and_bit(x) -> tuple[int, int]:
    """(tick, bit) exponents with c and hbar as counts: a constant by name, a quantity by name, a vector over UNITS
    (M, L, T, bit), or a group (exponents of hbar, G, k_B, with c = 1)."""
    if isinstance(x, str):
        v = CONSTANTS[x] if x in CONSTANTS else QUANTITIES[x]
    elif len(x) == 3:                                       # a group over AXES (hbar, G, k_B)
        v = tuple(sum(e * CONSTANTS[a][i] for e, a in zip(x, AXES)) for i in range(len(UNITS)))
    else:
        v = tuple(x)
    return tuple(sum(e * ON_TICK_AND_BIT[u][j] for e, u in zip(v, UNITS)) for j in range(len(TICK_AND_BIT)))


def law_over_tick_and_bit(name: str, bits: bool = False) -> tuple[tuple[int, int], ...]:
    """where each group of a law of LAWS lands over (tick, bit): its constant factor, made primitive; bits=True reads
    the law in bits (k_B out, its power into ln 2)"""
    return tuple(over_tick_and_bit(primitive(e)) for e in _groups(name, bits))


def kernel_index_of_c_and_hbar() -> int:
    """the index of the whole-number span of c and hbar in the kernel of (m, l, t) -> t + l - m over (M, L, T): the
    kernel has the basis (1, 0, 1), (0, 1, -1); the index is |det| of c, hbar in that basis"""
    def coords(v):                                          # v = a (1, 0, 1) + b (0, 1, -1)
        return v[0], v[1]
    (a1, b1), (a2, b2) = coords(CONSTANTS["c"][:3]), coords(CONSTANTS["hbar"][:3])
    for n in ("c", "hbar"):
        m, l, t = CONSTANTS[n][:3]
        assert t + l - m == 0 and t == m - l, n
    return abs(a1 * b2 - a2 * b1)


def tick_and_bit_table(span: int = 2) -> dict[tuple[int, int], tuple[tuple[str, ...], str]]:
    """{(a, b): (the quantities at tick^a bit^b, the law that says so)} for a, b in -span..span"""
    out = {}
    for a in range(-span, span + 1):
        for b in range(-span, span + 1):
            qs = tuple(q for q in QUANTITIES if over_tick_and_bit(q) == (a, b))
            out[(a, b)] = (qs, CELL_LAWS.get((a, b), "") if qs else "")
    return out


def compton_links(nu) -> float:
    """the reduced Compton length in links of a body of nu flips (bits) a tick: lambda = hbar/(m c) with
    m = (pi/2) nu Planck masses: (2/pi)/nu, ticks per bit"""
    from physics.math import alphabet
    return 1 / (float(MARGOLUS_LEVITIN_FACTOR) * alphabet.turn() * float(nu))


def schwarzschild_links(nu) -> float:
    """the Schwarzschild radius in links of a body of nu flips a tick: r_s = 2 G m / c^2 = 2 m (Planck units) = pi nu,
    bits per tick"""
    from physics.math import alphabet
    (coeff, _), = [c for _, c in LAWS["Schwarzschild"]]
    return float(coeff) * float(MARGOLUS_LEVITIN_FACTOR) * alphabet.turn() * float(nu)


def two_lengths_coefficient(planck: str = "hbar") -> float:
    """lambda_C r_s / l_P^2 as written with hbar (reduced Compton length) or h (Compton wavelength h/(m c)):
    Schwarzschild's coefficient, times a full turn for h"""
    from physics.math import alphabet
    (coeff, _), = [c for _, c in LAWS["Schwarzschild"]]
    return float(coeff) * (alphabet.turn() if planck == "h" else 1.0)


def over_the_tick(x) -> int:
    """the tick exponent with c, hbar and k_B all counts (one link a tick, one full turn, one bit = ln 2 nats): the
    base is one unit, the tick; G lands at 2"""
    return over_tick_and_bit(x)[0]


def kernel_index_of_the_counts() -> int:
    """the index of the whole-number span of c, hbar, k_B in the kernel of (m, l, t, k) -> t + l - m over UNITS: the
    kernel's basis (1, 0, 1, 0), (0, 1, -1, 0), (0, 0, 0, 1); the index is |det| of c, hbar, k_B in that basis"""
    rows = []
    for n in ("c", "hbar", "k_B"):
        m, l, t, k = CONSTANTS[n]
        assert t + l - m == 0, n
        rows.append([Fraction(m), Fraction(l), Fraction(k)])     # coordinates in the kernel's basis
    a = rows
    det = (a[0][0] * (a[1][1] * a[2][2] - a[1][2] * a[2][1]) - a[0][1] * (a[1][0] * a[2][2] - a[1][2] * a[2][0])
           + a[0][2] * (a[1][0] * a[2][1] - a[1][1] * a[2][0]))
    return abs(int(det))


def horizon_area_per_nat() -> Fraction:
    """a horizon's area per nat of entropy in tick-squares (l_P^2), from the laws as written: S = 4 pi G M^2/(hbar c)
    (Bekenstein-Hawking's coefficient) and A = 4 pi r_s^2, r_s = 2 G M/c^2 (Schwarzschild's): 4 pi 2^2 / (4 pi) = 4,
    Schwarzschild's 2 squared"""
    (s_coeff, s_pi), = [c for _, c in LAWS["Bekenstein-Hawking"]]
    (r_coeff, _), = [c for _, c in LAWS["Schwarzschild"]]
    assert s_pi == 1                                        # S's 4 pi against the sphere's 4 pi
    return Fraction(4) * r_coeff ** 2 / s_coeff


def over_the_constants(v) -> dict[str, Fraction]:
    """a vector over UNITS (or a quantity by name) as powers of c, hbar, G, k_B: its Planck unit. G's power is half the
    tick exponent, a half-integer for an odd one: the one square root (the determinant 2)"""
    v = QUANTITIES[v] if isinstance(v, str) else v
    names = ("c", "hbar", "G", "k_B")
    m = [[Fraction(CONSTANTS[n][j]) for n in names] + [Fraction(v[j])] for j in range(len(UNITS))]
    for i in range(4):                                      # Gauss-Jordan on the 4 x 4 (determinant -2, so invertible)
        p = next(r for r in range(i, 4) if m[r][i] != 0)
        m[i], m[p] = m[p], m[i]
        m[i] = [x / m[i][i] for x in m[i]]
        for r in range(4):
            if r != i and m[r][i] != 0:
                f = m[r][i]
                m[r] = [a - f * b for a, b in zip(m[r], m[i])]
    return {n: m[i][4] for i, n in enumerate(names) if m[i][4]}


# ---------------------------------------------------------------- the 2 of the space directions (run 2784)
# Newton's law in d space directions, F = G m1 m2 / r^(d - 1) (the flux of a point mass spread over a sphere of
# dimension d - 1), gives G the exponents (-1, d, -2) over (M, L, T); c and hbar do not depend on d. The 2s that ride on
# G (the determinant of c, hbar, G, G's tick exponent, the Gram determinant, Smarr's 1/2, the square root in
# m/m_P = sqrt(alpha_G)) are d - 1, the dimension of a horizon, at d = 3 (observer.spacetime.higher.space_dim(12)).

def newton_constant(d: int) -> tuple[int, int, int, int]:
    """G's exponents over UNITS (M, L, T, bit) in d space directions: F = G m^2 / r^(d - 1), so M^-1 L^d T^-2"""
    force = (1, 1, -2, 0)
    return tuple(f + (d - 1) * l - 2 * m for f, l, m in zip(force, (0, 1, 0, 0), (1, 0, 0, 0)))


def determinant_in(d: int) -> Fraction:
    """det of c, hbar, G over (M, L, T) with G in d space directions"""
    rows = [list(map(Fraction, CONSTANTS["c"][:3])), list(map(Fraction, CONSTANTS["hbar"][:3])),
            list(map(Fraction, newton_constant(d)[:3]))]
    a = rows
    return (a[0][0] * (a[1][1] * a[2][2] - a[1][2] * a[2][1]) - a[0][1] * (a[1][0] * a[2][2] - a[1][2] * a[2][0])
            + a[0][2] * (a[1][0] * a[2][1] - a[1][1] * a[2][0]))


def tick_exponent_of_newton(d: int) -> int:
    """G's tick exponent with c and hbar counts, in d space directions (over_tick_and_bit of newton_constant(d))"""
    return over_tick_and_bit(newton_constant(d))[0]


def gram_determinant_in(d: int) -> int:
    """the Gram determinant of hbar/c and G/c^2 over the axes (L, M), G in d space directions: hbar = (1, 1),
    G = (d - 2, -1) (c = 1)"""
    def on_lm(v):
        m, l, t, _ = v
        return (l + t, m)                                   # c = 1: a second is a length
    h, g = on_lm(CONSTANTS["hbar"]), on_lm(newton_constant(d))
    hh, hg, gg = h[0] ** 2 + h[1] ** 2, h[0] * g[0] + h[1] * g[1], g[0] ** 2 + g[1] ** 2
    return hh * gg - hg * hg


def mass_power_in_alpha_G(d: int) -> int:
    """k with G m^k / (hbar c) a pure number over the tick, so m/m_P = alpha_G^(1/k): G's tick exponent over a mass's
    (a mass is tick^-1)"""
    return tick_exponent_of_newton(d) // -over_tick_and_bit(QUANTITIES["mass"])[0]


def smarr_ratio(d: int) -> Fraction:
    """T S / (M c^2) of a hole in d space directions, by Euler's theorem on S(M): the horizon's radius from G M / c^2
    (its length exponent d - 2), its entropy the area in Planck units (length exponent d - 1), so S ~ M^p with
    p = (d - 1)/(d - 2) and T = dM/dS gives T S = M / p"""
    m, l, t, _ = (a + b - 2 * c for a, b, c in zip(newton_constant(d), QUANTITIES["mass"], CONSTANTS["c"]))
    assert (m, t) == (0, 0)                                 # G M / c^2 is a length
    radius_power = l                                        # r_s^(d - 2) ~ M
    area_power = d - 1                                      # S ~ A ~ r_s^(d - 1)
    return Fraction(radius_power, area_power)

"""Length and mass from the tick and the bit (run 2777, the owner 16 Dec: "The honest base maybe just tick and bit ... Can we
derive length and mass from tick and bit?"). LEVEL 1 (laws and guards, fast; two CODATA pins: m_e, m_p).

With c and hbar read as the machine's counts (one link a tick, one full turn), the four axes (T, L, M, bit) fall onto
two, (tick, bit): a quantity of exponents (m, l, t, k) sits at tick^(t + l - m) bit^k. G lands at tick^2 (the Planck
time is the square root of G), k_B at the bit. The walk's mass term flips a chronon's hand at the Margolus-Levitin time,
so a mass is (pi/2) hbar (flips per tick) / c^2, and its reduced Compton length (2/pi) c tick / (flips per tick).

Targets (the list comes first; a miss stays an expected failure stating the target):
  0  the base units are the tick and the bit alone, G's 2 the one number left        (the owner, 16 Dec)
  1  every combination tick^a bit^b, a, b in -2..2, tabulated with its quantities and laws
  2  mass is (pi/2) hbar (bits per tick) / c^2: the factor forced by the walk; m_e, m_p, m_p/m_e from the package's counts
  3  the reduced Compton lengths of the electron and the proton from the same counts
  4  lambda_C r_s = 2 l_P^2, and whether its 2 is the cube's determinant
  5  the cube over (tick, bit): where each law of cube.LAWS lands
  6  the 2 left over is the size-two bit (the owner, 16 Dec: "Kind of feels like you're taking 2 steps to enclose a square")
  7  area is bit (the owner, 16 Dec): one bit of horizon is 4 ln 2 tick-squares; one unit (the tick) and counting; the 4
  8  a tick is an empty bit (the owner, 16 Dec): every quantity a count of ticks; mass per tick omega/alpha

Since 18 Dec (math reads nothing of physics, tests/test_sides.py) the tests of this chapter that read the modem or the
observer stand in tests/modem/test_tick_and_bit_modem.py and tests/observer/test_tick_and_bit_observer.py; here stays
what is math alone.
"""
from __future__ import annotations

import sys
from fractions import Fraction

from physics.math import cube as C
from physics.tests.targets import expected_failure, run_module


# ---------------------------------------------------------------- 0: the base units are the tick and the bit alone

def test_the_base_units_are_the_tick_and_the_bit_alone() -> None:
    """Target (the owner, 16 Dec): every constant and every law of cube.LAWS is written over (tick, bit) with c and hbar as
    counts and G's 2 as the one number left. The projection (m, l, t, k) -> (t + l - m, k) takes c and hbar to the
    origin, G to tick^2, k_B to the bit, Lambda to tick^-2; its kernel over (M, L, T) is exactly the whole-number span of
    c and hbar (index 1), so |det(c, hbar, G)| = 2 is G's tick exponent and nothing else; every law's tick exponent is
    a multiple of 2."""
    assert C.over_tick_and_bit("c") == C.over_tick_and_bit("hbar") == (0, 0)
    assert C.over_tick_and_bit("G") == (2, 0)
    assert C.over_tick_and_bit("k_B") == (0, 1)
    assert C.over_tick_and_bit("Lambda") == (-2, 0)
    assert C.kernel_index_of_c_and_hbar() == 1
    assert abs(C.determinant(("c", "hbar", "G"), units=("M", "L", "T"))) == C.over_tick_and_bit("G")[0] == 2
    for name in C.LAWS:
        for (a, b) in C.law_over_tick_and_bit(name):
            assert a % 2 == 0, name


# ---------------------------------------------------------------- 1: every combination, tabulated

def test_every_combination_of_tick_and_bit_is_tabulated() -> None:
    """Target: the 25 combinations tick^a bit^b (a, b in -2..2), each with the quantities that land on it and the
    textbook law that says so. Energy, mass, momentum, frequency at bit/tick's place tick^-1 (Margolus-Levitin, Planck,
    Einstein); time and length at tick (light, Compton); area at tick^2 (Planck length); force, power, curvature at
    tick^-2 (Einstein's equations, Planck's force); entropy at bit (Bekenstein-Hawking, Boltzmann); temperature, an energy
    per bit, at tick^-1 bit^-1 (Landauer, Unruh, Hawking); no textbook quantity with bit^2 or bit^-2."""
    t = C.tick_and_bit_table()
    assert len(t) == 25
    where = {q: cell for cell, (qs, _) in t.items() for q in qs}
    assert {where[q] for q in ("energy", "mass", "momentum", "frequency")} == {(-1, 0)}
    assert where["time"] == where["length"] == (1, 0)
    assert where["area"] == (2, 0)
    assert {where[q] for q in ("force", "power", "curvature")} == {(-2, 0)}
    assert where["entropy"] == (0, 1) and where["temperature"] == (-1, -1)
    assert where["action"] == where["velocity"] == (0, 0)
    assert all(not t[(a, b)][0] for a in range(-2, 3) for b in (-2, 2))
    assert all(t[cell][1] for cell in t if t[cell][0]), "every occupied cell names its law"


@expected_failure("the coefficient 2 of lambda_C r_s is Schwarzschild's (r_s = 2 G M / c^2) and moves with the "
                  "convention (with h: 4 pi; with r_g = G M / c^2: 1) while the determinant does not; the cube's 2 is "
                  "an exponent (l_P^2 = G in ticks^2), the product's 2 a coefficient: only the same number")
def test_the_two_of_the_two_lengths_is_the_cubes_determinant() -> None:
    """Target (lead, run 2777's brief): the 2 of lambda_C r_s = 2 l_P^2 is the determinant -2 of c, hbar, G over
    (M, L, T): so it does not move when hbar is swapped for h (the determinant does not)."""
    det = abs(C.determinant(("c", "hbar", "G"), units=("M", "L", "T")))
    assert C.two_lengths_coefficient(planck="hbar") == det
    assert C.two_lengths_coefficient(planck="h") == det


# ---------------------------------------------------------------- 5: the cube over the tick and the bit

def test_the_cube_folds_onto_four_points_over_the_tick_and_the_bit() -> None:
    """Target (the cube of run 2545 read over (tick, bit)): hbar is a count, so its switch is invisible: the eight
    corners of {hbar, G, k_B} land on four points (the origin, tick^2, the bit, tick^2 bit), each the image of a
    classical and a quantum corner. Written in bits (k_B out) every law lies on the tick axis at 2 e_G, and the laws in
    between are exactly those at tick^+-4: Hawking's luminosity and lifetime."""
    images = {}
    for corner in [(h, g, k) for h in (0, 1) for g in (0, 1) for k in (0, 1)]:
        images.setdefault(C.over_tick_and_bit(corner), []).append(corner)
    assert sorted(images) == [(0, 0), (0, 1), (2, 0), (2, 1)]
    assert all(len(v) == 2 and {c[0] for c in v} == {0, 1} for v in images.values())
    assert C.law_over_tick_and_bit("Newton") == C.law_over_tick_and_bit("alpha_G") == \
        C.law_over_tick_and_bit("Planck length") == ((2, 0),)
    assert C.law_over_tick_and_bit("Bekenstein-Hawking") == ((2, 1),)
    assert C.law_over_tick_and_bit("Hawking temperature") == ((-2, -1),)
    far = {n for n in C.LAWS if any(abs(a) == 4 for a, _ in C.law_over_tick_and_bit(n, bits=True))}
    assert far == {n for n in C.LAWS if not C.is_corner_law(n, bits=True)} == {"Hawking luminosity", "Hawking lifetime"}
    assert all(b == 0 for n in C.LAWS for _, b in C.law_over_tick_and_bit(n, bits=True))


def test_the_cubes_two_is_the_square_spanned_by_two_norm_two_roots() -> None:
    """Target (run 2545's rotated cube): over (L, M, bit) hbar/c = L M and G/c^2 = L/M are the roots e_L + e_M and
    e_L - e_M, orthogonal, each of norm 2; the square they span has area 2 = |det(c, hbar, G)|: two steps enclosing a
    square, the same kind of 2 as <theta, theta> (a root's squared length)."""
    g = C.gram(("hbar", "G"))
    assert g == ((2, 0), (0, 2))
    area = abs(C.over_axes("hbar")[0] * C.over_axes("G")[1] - C.over_axes("hbar")[1] * C.over_axes("G")[0])
    assert area == 2 == abs(C.determinant(("c", "hbar", "G"), units=("M", "L", "T"))) == g[0][0]


@expected_failure("over the one tick an area is tick^2 and a bit is a count (tick^0): a bit is an area only on a "
                  "horizon (Bekenstein-Hawking); an ideal gas's entropy grows with its volume (Sackur-Tetrode), so the "
                  "bit is not an area in general: the tie is a law of horizons, not of the units")
def test_a_bit_is_an_area_of_tick_squares() -> None:
    """Target (the owner, 16 Dec: "Area is just bit"): the tick and the bit are not independent: bit = 4 ln 2 (c tick)^2,
    so over the one tick the bit and an area land on the same power."""
    assert C.over_the_tick("k_B") == C.over_the_tick(C.QUANTITIES["area"])


# ---------------------------------------------------------------- 8: a tick is an empty bit (the owner, 16 Dec)

def test_every_quantity_is_a_count_of_ticks_once_c_hbar_g_are_one() -> None:
    """Target (the owner, 16 Dec: "bit plus tick, usually you can't add units. But since a tick is an empty bit, maybe you
    can"): with c, hbar, G and k_B the one, every quantity is a count: a quantity at tick^a is c^x hbar^y G^(a/2) k_B^z
    times a pure number, G's power half its tick exponent (the one square root, the determinant 2, odd a only), and every
    law of cube.LAWS in bits keeps only its pure coefficient (a fraction, a power of pi, a power of ln 2)."""
    for q in C.QUANTITIES:
        assert C.over_the_constants(q).get("G", Fraction(0)) == Fraction(C.over_the_tick(q), 2), q
    halves = {q for q in C.QUANTITIES if C.over_the_constants(q).get("G", Fraction(0)).denominator == 2}
    assert halves == {q for q in C.QUANTITIES if C.over_the_tick(q) % 2}
    for n in C.LAWS:
        for e, coeff, ln2 in C.in_bits(n):
            assert e[2] == 0 and isinstance(ln2, int)
            assert coeff is None or (isinstance(coeff[0], Fraction) and isinstance(coeff[1], int))


def main() -> int:
    return run_module(globals())


if __name__ == "__main__":
    sys.exit(main())

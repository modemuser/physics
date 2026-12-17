"""Length and mass from the tick and the bit (run 2777, the owner, 16 Dec: "The honest base maybe just tick and bit ... Can we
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
"""
from __future__ import annotations

import math
from fractions import Fraction

import numpy as np

from physics.data import codata
from physics.math import alphabet
from physics.math import cube as C
from physics.tests.targets import expected_failure, run_module


def _value(name: str) -> float:
    return codata.value(name)[0]


def _hbar() -> float:
    return _value("Planck constant") / alphabet.turn()


def _tick_s() -> float:
    from physics.observer import si
    return si.tick_seconds()


def _bits_per_tick(label: str) -> Fraction:
    """the package's bits per tick of a body: the ticks with a bit in a day over its roots, per tick of the day"""
    from physics.modem import readout
    from physics.math.counts import DAY
    from physics.observer import dictionary as D
    return Fraction(sum(readout.counts(r)[1] for r in D.body_roots(label)), DAY)


def _flips_per_tick(label: str) -> float:
    """the body's flips per tick through the step from the chronon's rate to the body's (run 2778): the proton's
    nu_p = (2/pi) sqrt(alpha_G), alpha_G the machine's 2^-127 read by the proton (ansätze gravity_halvings,
    gravity_full_turn); the electron's nu_p over the package's m_p/m_e (numbers.proton_electron_ratio, 6 pi^5, a count
    match)"""
    from physics.modem.demodulation import numbers
    from physics.modem.modulation import mass_scale
    from physics.tests.modem.modulation.test_mass_scale import _alpha_G_read
    nu_p = mass_scale.flips_per_tick(mass_scale.body_over_planck(_alpha_G_read()))
    return {"proton": nu_p, "electron": nu_p / numbers.proton_electron_ratio()}[label]


def _mass_kg(nu: Fraction | float) -> float:
    c = _value("speed of light in vacuum")
    return float(C.MARGOLUS_LEVITIN_FACTOR) * alphabet.turn() * float(nu) * _hbar() / (c * c * _tick_s())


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


# ---------------------------------------------------------------- 2: mass is bits per tick

def test_the_walks_hand_flips_at_the_margolus_levitin_time() -> None:
    """Target (Margolus and Levitin, Physica D 120, 188, 1998): a state of mean energy E above the ground reaches an
    orthogonal state no sooner than t = pi hbar / (2E). On the walk of today's package: the rest state of one hand,
    under W(0, m), keeps the overlap |cos(m t)| and is wholly in the other hand at t = pi/(2m): the bound is reached.
    The walk's rest energy is m a tick (cos w = cos m at q = 0), so the energy per flip rate is pi/2, forced."""
    from physics.modem.translation import hand_flip
    for k in (3, 5, 7):
        m = alphabet.turn() / 4 / k
        ov = hand_flip.overlaps(m, k)
        assert np.allclose(ov, [abs(math.cos(m * t)) for t in range(1, k + 1)], atol=1e-12)
        assert ov[-1] < 1e-12 and min(ov[:-1]) > 1e-3
        assert hand_flip.weight_in_the_other_hand(m, k) > 1 - 1e-12
    for m in (0.01, 0.2, 0.7):
        assert math.isclose(hand_flip.rest_energy(m) / hand_flip.flips_per_tick(m), alphabet.turn() / 4, rel_tol=1e-12)
    assert C.MARGOLUS_LEVITIN_FACTOR == Fraction(1, 4)                     # of a turn: pi/2


@expected_failure("through the halvings (run 2778) nu_e = (2/pi) 2^-127/2 x 1.00244 / (6 pi^5) = 2.6646e-23 gives "
                  "m_e 2.31e-5 heavy (6 pi^5 is 1.88e-5 low, a count match; m_p 4.3e-6 high); run 2777's reading of the "
                  "day's counts (15 of 30 ticks: 1/2) missed by 1.9e22, the step from the chronon's rate to the body's "
                  "skipped")
def test_the_electron_mass_is_pi_over_two_hbar_bits_per_tick() -> None:
    """Target (CODATA 2022): m_e = 9.1093837139e-31 kg = (pi/2) hbar nu_e / (c^2 tick), nu_e the electron's flips per
    tick from the package: the proton's (2/pi) sqrt(alpha_G) over the package's m_p/m_e (run 2778)."""
    m = _mass_kg(_flips_per_tick("electron"))
    assert math.isclose(m, _value("electron mass"), rel_tol=1e-6), m


@expected_failure("through the halvings (run 2778) nu_p = (2/pi) sqrt(alpha_G read by the proton) gives m_p 4.3e-6 "
                  "high: 0.39 of the 1.1e-5 a mass carries from G, but not 1e-6 (no mass in kilograms from the tick "
                  "can beat G's uncertainty); run 2777's day's counts (42 bits a day, 7/5 a tick) missed by 2.9e19")
def test_the_proton_mass_is_pi_over_two_hbar_bits_per_tick() -> None:
    """Target (CODATA 2022): m_p = 1.67262192595e-27 kg = (pi/2) hbar nu_p / (c^2 tick), nu_p the proton's flips per
    tick from the package: (2/pi) sqrt(alpha_G), the halvings (run 2778)."""
    m = _mass_kg(_flips_per_tick("proton"))
    assert math.isclose(m, _value("proton mass"), rel_tol=1e-6), m


@expected_failure("bits per tick: proton 7/5 over electron 1/2 = 2.8, not 1836.15")
def test_the_proton_electron_mass_ratio_is_a_ratio_of_bits_per_tick() -> None:
    """Target (CODATA 2022): m_p/m_e = 1836.152673426 = nu_p / nu_e."""
    r = _bits_per_tick("proton") / _bits_per_tick("electron")
    assert math.isclose(float(r), _value("proton-electron mass ratio"), rel_tol=1e-6), r


# ---------------------------------------------------------------- 3: length is ticks per bit

@expected_failure("through the halvings (run 2778): (2/pi) links / nu_e is 2.31e-5 short of 3.8616e-13 m, the "
                  "electron mass's miss (6 pi^5); run 2777's 1/2 a tick gave 1.27 Planck lengths")
def test_the_electrons_compton_length_is_ticks_per_bit() -> None:
    """Target (CODATA 2022): the electron's reduced Compton wavelength 3.8615926744e-13 m = (2/pi) c tick / nu_e, nu_e
    through the halvings (run 2778)."""
    lam = C.compton_links(_flips_per_tick("electron")) * _value("speed of light in vacuum") * _tick_s()
    assert math.isclose(lam, _value("reduced Compton wavelength"), rel_tol=1e-6), lam


@expected_failure("through the halvings (run 2778): (2/pi) links / nu_p is 4.3e-6 short of 2.103e-16 m, within G's "
                  "share (1.1e-5) but not 1e-6; run 2777's 7/5 a tick gave 0.45 Planck lengths")
def test_the_protons_compton_length_is_ticks_per_bit() -> None:
    """Target (CODATA 2022): the proton's reduced Compton wavelength, the Compton wavelength 1.3214098536e-15 m over a
    turn, = (2/pi) c tick / nu_p, nu_p through the halvings (run 2778)."""
    lam = C.compton_links(_flips_per_tick("proton")) * _value("speed of light in vacuum") * _tick_s()
    assert math.isclose(lam, _value("proton Compton wavelength") / alphabet.turn(), rel_tol=1e-6), lam


# ---------------------------------------------------------------- 4: the two lengths and the 2

def test_the_two_lengths_multiply_to_two_planck_areas() -> None:
    """Target (Compton; Schwarzschild): lambda_C r_s = (hbar/(m c)) (2 G m / c^2) = 2 l_P^2 for every mass. Over the
    tick and the bit: lambda_C = (2/pi)/nu links, r_s = pi nu links (r_s = 2 G m/c^2 with m = (pi/2) nu Planck masses),
    so the product is 2 links^2 whatever nu: one length is ticks per bit, the other bits per tick. CODATA's electron
    (m_e, the reduced Compton wavelength, G, l_P) gives 2 to G's uncertainty."""
    for nu in (Fraction(1, 2), Fraction(7, 5), Fraction(3, 1000)):
        assert math.isclose(C.compton_links(nu) * C.schwarzschild_links(nu), 2, rel_tol=1e-14)
    c, G = _value("speed of light in vacuum"), _value("Newtonian constant of gravitation")
    r_s = 2 * G * _value("electron mass") / c ** 2
    assert math.isclose(_value("reduced Compton wavelength") * r_s / _value("Planck length") ** 2, 2, rel_tol=5e-5)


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


# ---------------------------------------------------------------- 6: the 2 left over and the size-two bit

def test_the_size_two_bit_is_theta_read_against_itself() -> None:
    """Target (Cauchy-Schwarz on E8's norm-2 roots): |g_t(a)| = |<w^t a, theta>| = 2 exactly when w^t a = +-theta, so the
    size-two bit is <theta, theta> = 2, the read-out read against itself. At every tick exactly two roots carry it (one
    at theta, one at -theta); over a day they are the 60 roots Q and Qbar, once each."""
    from physics.machine import tick
    from physics.modem import readout
    from physics.math.e8 import ROOTS, THETA, inner
    from physics.observer import dictionary as D
    assert inner(THETA, THETA) == 2
    w = tick.tick_matrix()
    th = np.array(THETA)
    per_tick = [0] * 30
    carriers = set()
    for r in ROOTS:
        v = np.array(r)
        for t, g in enumerate(readout.bits(r)):
            assert (abs(g) == 2) == (np.array_equal(v, th) or np.array_equal(v, -th)), (r, t)
            if abs(g) == 2:
                per_tick[t] += 1
                carriers.add(r)
            v = w @ v
    assert per_tick == [2] * 30
    assert len(carriers) == 60 and {D.name(r) for r in carriers} == {"Q", "Qbar"}


def test_the_cubes_two_is_the_square_spanned_by_two_norm_two_roots() -> None:
    """Target (run 2545's rotated cube): over (L, M, bit) hbar/c = L M and G/c^2 = L/M are the roots e_L + e_M and
    e_L - e_M, orthogonal, each of norm 2; the square they span has area 2 = |det(c, hbar, G)|: two steps enclosing a
    square, the same kind of 2 as <theta, theta> (a root's squared length)."""
    g = C.gram(("hbar", "G"))
    assert g == ((2, 0), (0, 2))
    area = abs(C.over_axes("hbar")[0] * C.over_axes("G")[1] - C.over_axes("hbar")[1] * C.over_axes("G")[0])
    assert area == 2 == abs(C.determinant(("c", "hbar", "G"), units=("M", "L", "T"))) == g[0][0]


@expected_failure("lambda_C r_s = 2 l_P^2 holds for every mass, and the electron's root (L) and every lepton have no "
                  "size-two bit: the 2 is a root's squared length in both places (E8's theta, the cube's hbar and G), "
                  "the same kind of number, with no mechanism found that carries the quark's bit into G")
def test_the_two_left_over_is_the_size_two_bit() -> None:
    """Target (the owner, 16 Dec): the 2 left over in the tick-and-bit base (det(c, hbar, G), lambda_C r_s = 2 l_P^2) is the
    size-two bit (|g| = 2 on Q and Qbar): so a body's 2 in lambda_C r_s counts its size-two bits a day (two a tick)."""
    from physics.modem import readout
    from physics.observer import dictionary as D
    for label in ("electron", "proton"):
        size_two = sum(1 for r in D.body_roots(label) for g in readout.bits(r) if abs(g) == 2)
        nu = _bits_per_tick(label)
        assert C.compton_links(nu) * C.schwarzschild_links(nu) == _two_of(size_two)


def _two_of(size_two_bits: int) -> int:
    """the 2 a body would carry if it were its size-two bits: two for each (one +2, one -2 a tick)"""
    return 2 * size_two_bits


# ---------------------------------------------------------------- 7: area is bit (the owner, 16 Dec: "Area is just bit")

def test_one_bit_of_horizon_is_four_ln_two_tick_squares() -> None:
    """Target (Bekenstein 1973, Hawking 1975: S = k_B A c^3/(4 G hbar)): one bit of a horizon's entropy (S = k_B ln 2)
    is an area of 4 ln 2 l_P^2 = 4 ln 2 (c tick)^2, the tick Planck's time; measured c, hbar, G from CODATA (the tick
    from them, CODATA's Planck time to its six digits). The 4 is Schwarzschild's 2 squared: from S = 4 pi G M^2/(hbar c)
    and A = 4 pi r_s^2, r_s = 2 G M/c^2, A/S = 4 pi 2^2/(4 pi) = 4 tick-squares a nat."""
    c, G, hbar = _value("speed of light in vacuum"), _value("Newtonian constant of gravitation"), _hbar()
    area_per_bit = 4 * G * hbar / c ** 3 * math.log(2)                      # A = 4 l_P^2 S/k_B, S = k_B ln 2
    assert math.isclose(area_per_bit / (c * _tick_s()) ** 2, 4 * math.log(2), rel_tol=1e-12)
    assert math.isclose(area_per_bit / (c * _value("Planck time")) ** 2, 4 * math.log(2), rel_tol=5e-5)
    assert C.horizon_area_per_nat() == 4 == C.two_lengths_coefficient() ** 2


def test_the_base_is_one_unit_the_tick_and_counting() -> None:
    """Target (the owner, 16 Dec): with c, hbar and k_B all counts (one link a tick, one full turn, one bit = ln 2 nats) the
    base is ONE unit, the tick, and counting: every constant and every law lands on a power of the tick; c, hbar, k_B
    span the kernel exactly (index 1); G alone is left, at tick^2, and fixes the tick: the tick is sqrt(hbar G/c^5),
    Planck's time, from the measured constants."""
    assert {n: C.over_the_tick(n) for n in ("c", "hbar", "k_B", "G")} == {"c": 0, "hbar": 0, "k_B": 0, "G": 2}
    assert C.kernel_index_of_the_counts() == 1
    assert all(C.over_the_tick(primitive_e) % 2 == 0 for n in C.LAWS for primitive_e in
               (C.primitive(e) for e, _ in C.LAWS[n]))
    c, G, hbar = _value("speed of light in vacuum"), _value("Newtonian constant of gravitation"), _hbar()
    assert math.isclose(_tick_s(), math.sqrt(hbar * G / c ** 5), rel_tol=1e-12)
    assert math.isclose(_tick_s(), _value("Planck time"), rel_tol=5e-5)


@expected_failure("over the one tick an area is tick^2 and a bit is a count (tick^0): a bit is an area only on a "
                  "horizon (Bekenstein-Hawking); an ideal gas's entropy grows with its volume (Sackur-Tetrode), so the "
                  "bit is not an area in general: the tie is a law of horizons, not of the units")
def test_a_bit_is_an_area_of_tick_squares() -> None:
    """Target (the owner, 16 Dec: "Area is just bit"): the tick and the bit are not independent: bit = 4 ln 2 (c tick)^2,
    so over the one tick the bit and an area land on the same power."""
    assert C.over_the_tick("k_B") == C.over_the_tick(C.QUANTITIES["area"])


@expected_failure("the 4 of S = A/4 is Schwarzschild's 2 squared, and that 2 holds for every mass, the leptons' too, "
                  "which have no size-two bit; 4 = <theta, theta>^2 is only the same number")
def test_the_four_of_a_bit_of_horizon_is_the_size_two_bit_squared() -> None:
    """Target (the owner, 16 Dec: "two steps to enclose a square"): the 4 tick-squares of a nat of horizon is the size-two
    bit squared, so a body without a size-two bit would carry another number."""
    from physics.modem import readout
    from physics.observer import dictionary as D
    for label in ("electron", "proton"):
        size_two = sum(1 for r in D.body_roots(label) for g in readout.bits(r) if abs(g) == 2)
        assert C.horizon_area_per_nat() == (2 * size_two) ** 2, label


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


@expected_failure("the walk forces m = (pi/2) flips per tick (hand_flip), not omega/alpha; and either reading of the "
                  "day's shares gives Planck-scale masses: the electron's L root has omega/alpha = 1, omega = 1/2, "
                  "while m_e is 4.19e-23 Planck masses")
def test_a_bodys_mass_per_tick_is_omega_over_alpha() -> None:
    """Target (the owner, 16 Dec; CODATA m_e): with a bit a carrying tick, bits per tick is the pure number omega/alpha = 1/N
    (N the clock alpha/omega), and the electron's mass is omega/alpha of its roots in Planck masses."""
    from physics.modem import readout
    from physics.observer import dictionary as D
    E = sum(readout.counts(r)[0] for r in D.body_roots("electron"))
    Q = sum(readout.counts(r)[1] for r in D.body_roots("electron"))
    planck_mass = math.sqrt(_hbar() * _value("speed of light in vacuum") / _value("Newtonian constant of gravitation"))
    assert math.isclose(Q / E, _value("electron mass") / planck_mass, rel_tol=1e-6)


def main() -> int:
    return run_module(globals())


if __name__ == "__main__":
    raise SystemExit(main())

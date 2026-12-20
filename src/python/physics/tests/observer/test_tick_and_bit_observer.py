"""Length and mass from the tick and the bit (run 2777, the owner 16 Dec: "The honest base maybe just tick and bit ... Can we
derive length and mass from tick and bit?"). LEVEL 1 (laws and guards, fast; two CODATA pins: m_e, m_p).

The observer's part of tests/math/test_tick_and_bit.py (18 Dec: math reads nothing of physics, and a test that reads the
observer stands under tests/observer); the math stays in tests/math/test_tick_and_bit.py."""
from __future__ import annotations

import sys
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


@expected_failure("through the halvings (run 2778) nu_e = (2/pi) 2^-127/2 x 1.00244 / (6 pi^5) = 2.6646e-23 gives "
                  "m_e 2.31e-5 heavy (6 pi^5 is 1.88e-5 low, a count match; m_p 4.3e-6 high); run 2777's reading of the "
                  "day's counts (15 of 30 ticks: 1/2) missed by 1.9e22, the step from the chronon's rate to the body's "
                  "skipped")
def test_the_electron_mass_is_pi_over_two_hbar_bits_per_tick() -> None:
    """Target (CODATA 2022): m_e = (pi/2) hbar nu_e / (c^2 tick) within CODATA uncertainty, nu_e the electron's flips
    per tick from the package: the proton's (2/pi) sqrt(alpha_G) over the package's m_p/m_e (run 2778)."""
    m = _mass_kg(_flips_per_tick("electron"))
    target, unc, _ = codata.value("electron mass")
    assert abs(m - target) <= unc, m


@expected_failure("through the halvings (run 2778) nu_p = (2/pi) sqrt(alpha_G read by the proton) gives m_p 4.3e-6 "
                  "high: 0.39 of the 1.1e-5 a mass carries from G, not CODATA's 3.1e-10 uncertainty (no mass in "
                  "kilograms from the tick can beat G's uncertainty); run 2777's day's counts (42 bits a day, 7/5 a "
                  "tick) missed by 2.9e19")
def test_the_proton_mass_is_pi_over_two_hbar_bits_per_tick() -> None:
    """Target (CODATA 2022): m_p = (pi/2) hbar nu_p / (c^2 tick) within CODATA uncertainty, nu_p the proton's flips
    per tick from the package: (2/pi) sqrt(alpha_G), the halvings (run 2778)."""
    m = _mass_kg(_flips_per_tick("proton"))
    target, unc, _ = codata.value("proton mass")
    assert abs(m - target) <= unc, m


@expected_failure("bits per tick: proton 7/5 over electron 1/2 = 2.8, not CODATA's m_p/m_e")
def test_the_proton_electron_mass_ratio_is_a_ratio_of_bits_per_tick() -> None:
    """Target (CODATA 2022): m_p/m_e = nu_p / nu_e within CODATA uncertainty."""
    r = _bits_per_tick("proton") / _bits_per_tick("electron")
    target, unc, _ = codata.value("proton-electron mass ratio")
    assert abs(float(r) - target) <= unc, r


# ---------------------------------------------------------------- 3: length is ticks per bit

@expected_failure("through the halvings (run 2778): (2/pi) links / nu_e is 2.31e-5 short of CODATA's electron "
                  "reduced Compton wavelength, the electron mass's miss (6 pi^5); run 2777's 1/2 a tick gave 1.27 "
                  "Planck lengths")
def test_the_electrons_compton_length_is_ticks_per_bit() -> None:
    """Target (CODATA 2022): the electron's reduced Compton wavelength = (2/pi) c tick / nu_e within CODATA
    uncertainty, nu_e through the halvings (run 2778)."""
    lam = C.compton_links(_flips_per_tick("electron")) * _value("speed of light in vacuum") * _tick_s()
    target, unc, _ = codata.value("reduced Compton wavelength")
    assert abs(lam - target) <= unc, lam


@expected_failure("through the halvings (run 2778): (2/pi) links / nu_p is 4.3e-6 short of CODATA's proton reduced "
                  "Compton wavelength, within G's share (1.1e-5) but not CODATA's 3.1e-10 uncertainty; run 2777's "
                  "7/5 a tick gave 0.45 Planck lengths")
def test_the_protons_compton_length_is_ticks_per_bit() -> None:
    """Target (CODATA 2022): the proton's reduced Compton wavelength (proton Compton wavelength over a turn) = "
    "(2/pi) c tick / nu_p within CODATA uncertainty, nu_p through the halvings (run 2778)."""
    lam = C.compton_links(_flips_per_tick("proton")) * _value("speed of light in vacuum") * _tick_s()
    target, unc, _ = codata.value("proton Compton wavelength")
    assert abs(lam - target / alphabet.turn()) <= unc / alphabet.turn(), lam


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


# ---------------------------------------------------------------- 6: the 2 left over and the size-two bit

def test_the_size_two_bit_is_theta_read_against_itself() -> None:
    """Target (Cauchy-Schwarz on E8's norm-2 roots): |g_t(a)| = |<w^t a, theta>| = 2 exactly when w^t a = +-theta, so the
    size-two bit is <theta, theta> = 2, the read-out read against itself. At every tick exactly two roots carry it (one
    at theta, one at -theta), 60 roots over a day (named Q and Qbar in test_orders_observer.py)."""
    from physics.machine import tick
    from physics.modem import readout
    from physics.math.e8 import ROOTS, THETA, inner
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
    assert len(carriers) == 60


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
    me, dme, _ = codata.value("electron mass")
    G, dG, _ = codata.value("Newtonian constant of gravitation")
    planck_mass = math.sqrt(_hbar() * _value("speed of light in vacuum") / G)
    target = me / planck_mass
    unc = target * math.hypot(dme / me, 0.5 * dG / G)
    assert abs(Q / E - target) <= unc


def main() -> int:
    return run_module(globals())


if __name__ == "__main__":
    sys.exit(main())

"""The mass scale: from the chronon's rate to the body's (run 2778). LEVEL 1 (laws; CODATA pins m_p, m_e).

Run 2777 read the electron as nu = 15/30 flips per tick and got 10^22 times CODATA: the step from the chronon's own rate
to the body's was skipped. The package has that step: alpha_G = alpha(u) 2^-gravity_halvings (an ansatz, config), 2^-127
at the hinge u = -1/4 (run 2530). With G fixing the tick (the tick is the Planck time), alpha_G = G m_p^2/(hbar c) =
(m_p/m_P)^2, so m_p/m_P = sqrt(alpha_G), and the proton's flips per tick are nu_p = (2/pi) sqrt(alpha_G) (hand_flip:
m = (pi/2) flips a tick).

Targets (CODATA 2022 from physics.data; the list comes first; a miss stays an expected failure stating the target):
  1  m_p = m_P sqrt(alpha_G), alpha_G from the package (bare 2^-127; read by the proton, run 2760), within G's
     uncertainty (m_P carries half of G's relative uncertainty, and so does m_p through alpha_G)
  2  m_e = m_p / (the package's m_p/m_e): the bare holon's 1 (config mass_ratio_mp_me), the count match 6 pi^5
  3  nu = (2/pi) m/m_P = 2^-n, n a count of the stack: n = 127/2 for the halvings, the year and alpha_em's 7
"""
from __future__ import annotations

import math
from fractions import Fraction

from physics.data import codata
from physics.tests.targets import expected_failure, run_module


def _value(name: str) -> float:
    return codata.value(name)[0]


def _sigma_mass() -> float:
    """the relative standard uncertainty a mass carries from G when the tick (the Planck time) is fixed by G: half
    of G's"""
    g, dg, _ = codata.value("Newtonian constant of gravitation")
    return dg / g / 2


def _planck_mass() -> float:
    from physics.math import alphabet
    hbar = _value("Planck constant") / alphabet.turn()
    return math.sqrt(hbar * _value("speed of light in vacuum") / _value("Newtonian constant of gravitation"))


def _alpha_G_read() -> float:
    from physics.modem.projection.reading_point import reading_point
    from physics.modem.translation import screening
    from physics.tests.observer.atoms.test_alpha_from_the_hinge import _pairs_and_scales
    pairs, m = _pairs_and_scales()
    return screening.gravitational_coupling_read_by_the_proton(reading_point(), m["Z"], pairs, m["W"])


def _alpha_G_bare() -> Fraction:
    from physics.modem.modulation import tick_laws
    from physics.modem.projection.reading_point import reading_point
    return tick_laws.gravitational_coupling(reading_point())


# ---------------------------------------------------------------- 1: the proton

def test_the_proton_mass_is_the_planck_mass_times_the_root_of_the_coupling_the_proton_reads() -> None:
    """Target (CODATA 2022 m_p = 1.67262192595e-27 kg): m_P sqrt(alpha_G), alpha_G the machine's 2^-127 read by the
    proton (run 2760, ansätze gravity_halvings and gravity_full_turn), within the mass's share of G's uncertainty.
    This is alpha_G = (m_p/m_P)^2 restated in kilograms: the hierarchy m_p/m_P = 7.7e-20 IS the halvings."""
    from physics.modem.modulation import mass_scale
    m = _planck_mass() * mass_scale.body_over_planck(_alpha_G_read())
    assert abs(m / _value("proton mass") - 1) < _sigma_mass(), m / _value("proton mass") - 1


@expected_failure("the bare 2^-127 gives m_P 2^-63.5 = 1.6686e-27 kg, 0.243 per cent below CODATA's m_p (half of "
                  "alpha_G's 0.488); the proton's own screening over a full turn closes it (run 2760)")
def test_the_proton_mass_is_the_planck_mass_halved_sixty_three_and_a_half_times() -> None:
    """Target (CODATA 2022 m_p): m_P 2^-127/2, the bare halvings at the hinge, within the mass's share of G's
    uncertainty."""
    from physics.modem.modulation import mass_scale
    m = _planck_mass() * mass_scale.body_over_planck(_alpha_G_bare())
    assert abs(m / _value("proton mass") - 1) < _sigma_mass(), m / _value("proton mass") - 1


# ---------------------------------------------------------------- 2: the electron

@expected_failure("m_p/(6 pi^5) is 2.31e-5 heavier than CODATA's m_e, 2.1 times the mass's share of G's uncertainty "
                  "(1.1e-5): 6 pi^5 is 1.88e-5 low and m_p 4.3e-6 high; and 6 pi^5 is a count match, not derived "
                  "(CRY-NEW-171)")
def test_the_electron_mass_is_the_protons_over_six_pi_to_the_fifth() -> None:
    """Target (CODATA 2022 m_e = 9.1093837139e-31 kg): m_p from the halvings (read by the proton) over the package's
    count m_p/m_e = 6 pi^5 (modem.demodulation.numbers.proton_electron_ratio), within the mass's share of G's
    uncertainty."""
    from physics.modem.demodulation import numbers
    from physics.modem.modulation import mass_scale
    m = _planck_mass() * mass_scale.body_over_planck(_alpha_G_read()) / numbers.proton_electron_ratio()
    assert abs(m / _value("electron mass") - 1) < _sigma_mass(), m / _value("electron mass") - 1


@expected_failure("the bare holon weighs every root alike (config mass_ratio_mp_me: machine 1, CRY-NEW-178): m_e = m_p, "
                  "1836 times CODATA's m_e")
def test_the_electron_mass_is_the_protons_over_the_bare_holons_ratio() -> None:
    """Target (CODATA 2022 m_e): m_p from the halvings over the bare holon's m_p/m_e."""
    from physics import config
    from physics.modem.modulation import mass_scale
    ratio = config.PRICES["mass_ratio_mp_me"].machine
    m = _planck_mass() * mass_scale.body_over_planck(_alpha_G_read()) / ratio
    assert abs(m / _value("electron mass") - 1) < _sigma_mass(), m / _value("electron mass") - 1


# ---------------------------------------------------------------- 3: the flip rate per tick as a power of two

def test_the_halvings_make_the_proton_two_to_the_minus_sixty_three_and_a_half_planck_masses() -> None:
    """Fact (the package's counts): sqrt(alpha_G) = 2^-n at the hinge with n = (gravity_halvings + log2(1/alpha_em))/2
    = (120 + 7)/2 = 127/2 exactly: the year ℶ = 120 of halvings and 1/alpha_em = 128 = 2^7 at u = -1/4 (the only
    rational u with a power of two, run 2766, besides u = 7/8). Comparison against CODATA's m_p/m_P is the expected
    failure test_the_proton_mass_is_the_planck_mass_halved_sixty_three_and_a_half_times above."""
    from physics import config
    from physics.math.alphabet import BETH
    from physics.modem.modulation import mass_scale, tick_laws
    from physics.modem.projection.reading_point import reading_point
    u = reading_point()
    inv_alpha = 1 / tick_laws.fine_structure(u)
    assert inv_alpha.denominator == 1 and not (inv_alpha.numerator & (inv_alpha.numerator - 1))
    log2_inv_alpha = inv_alpha.numerator.bit_length() - 1
    n = mass_scale.halvings_exponent(u)
    assert n == Fraction(127, 2) == Fraction(config.get("gravity_halvings") + log2_inv_alpha, 2) == Fraction(BETH + log2_inv_alpha, 2)


@expected_failure("nu_p = (2/pi) 2^-127/2 = 2^-64.1515: the walk's quarter turn pi/2 puts log2(pi/2) = 0.6515 into the "
                  "exponent, not a count")
def test_the_protons_flips_per_tick_are_a_whole_power_of_two() -> None:
    """Target (the owner's brief: 'one halving every tick of the year'): the proton's flips per tick nu_p = (2/pi) m_p/m_P is
    2^-n with n a count of the stack (a whole or half-whole number)."""
    from physics.modem.modulation import mass_scale
    n = mass_scale.flip_exponent(mass_scale.body_over_planck(_alpha_G_bare()))
    assert abs(2 * n - round(2 * n)) < 1e-9, n


@expected_failure("CODATA's m_e gives nu_e = 2^-74.990, 0.66 per cent from 2^-75 (75 = 5 x 120/8): a count to look at, "
                  "no mechanism and outside CODATA's precision")
def test_the_electrons_flips_per_tick_are_two_to_the_minus_seventy_five() -> None:
    """Target (a count seen in this run, CODATA 2022 m_e): nu_e = (2/pi) m_e/m_P = 2^-75, within the mass's share of
    G's uncertainty."""
    from physics.modem.modulation import mass_scale
    n = mass_scale.flip_exponent(_value("electron mass") / _planck_mass())
    assert abs(2.0 ** (75 - n) - 1) < _sigma_mass(), n


# ---------------------------------------------------------------- 4: the halvings and the weak count, one constraint

def test_the_weak_count_halved_is_two_to_the_minus_the_year() -> None:
    """Target (run 2796, CRY-NEW-579; the bare alpha_G = 2^-127 of run 2530, exact in fractions):
    weak_per_day x 2^-gravity_halvings = 2^-ℶ, ℶ = 4ℸ = 120 the year (tick_laws.weak_count_halved, tick_laws.year).
    The two settings enter gravity's coupling only through this one number: for every u,
    alpha_G(u) = (1 - u^2)/(4ℸ) x weak_per_day 2^-gravity_halvings. Either setting changed alone breaks it (run this
    module under PHYSICS_SET="weak_per_day=2" or "gravity_halvings=121"); both moved along it keep it
    (PHYSICS_SET="weak_per_day=2;gravity_halvings=121")."""
    from physics import config
    from physics.math.alphabet import DALETH
    from physics.modem.modulation import tick_laws
    from physics.modem.projection.reading_point import reading_point
    year = tick_laws.year()
    held = Fraction(1, 2 ** year)
    assert year == 4 * DALETH
    assert tick_laws.weak_count_halved() == held, (tick_laws.weak_count_halved(), held)
    u_read = reading_point()
    assert tick_laws.gravitational_coupling(u_read) == (1 - u_read * u_read) / (4 * DALETH) * held
    w, h = int(config.get("weak_per_day")), int(config.get("gravity_halvings"))
    bare = {u: tick_laws.gravitational_coupling(u) for u in (Fraction(0), u_read, Fraction(1, 3), Fraction(7, 8))}
    for u, a in bare.items():                                       # the two settings only through the one number
        assert a == (1 - u * u) / (4 * DALETH) * tick_laws.weak_count_halved(), u
    with config.override(weak_per_day=2 * w):                       # one setting alone: broken, by a factor of two
        assert tick_laws.weak_count_halved() == 2 * held
    with config.override(gravity_halvings=h + 1):
        assert tick_laws.weak_count_halved() == held / 2
    for k in (1, 2):                                                # along the relation: (121, 2), (122, 4) at defaults
        with config.override(weak_per_day=2 ** k * w, gravity_halvings=h + k):
            assert tick_laws.weak_count_halved() == held
            assert {u: tick_laws.gravitational_coupling(u) for u in bare} == bare


def test_the_weak_and_the_electric_coupling_tell_the_points_of_the_relation_apart() -> None:
    """What breaks the relation's level set back to one point (run 2796, CRY-NEW-579): along
    weak_per_day x 2^-gravity_halvings = 2^-ℶ gravity's bare coupling does not move, but alpha_W = weak_per_day/ℸ and
    alpha_em(u) = alpha_W (1 - u^2)/4 double with every step, so the measured alpha_W and alpha_em (and through
    1/alpha_em the proton's screening of alpha_G) pin the weak count, and the relation then pins the halvings."""
    from physics import config
    from physics.modem.modulation import tick_laws
    from physics.modem.projection.reading_point import reading_point
    u = reading_point()
    w, h = int(config.get("weak_per_day")), int(config.get("gravity_halvings"))
    a_w, a_em, a_g = tick_laws.weak_coupling(), tick_laws.fine_structure(u), tick_laws.gravitational_coupling(u)
    with config.override(weak_per_day=2 * w, gravity_halvings=h + 1):
        assert tick_laws.gravitational_coupling(u) == a_g
        assert tick_laws.weak_coupling() == 2 * a_w and tick_laws.fine_structure(u) == 2 * a_em


def main() -> int:
    return run_module(globals())


if __name__ == "__main__":
    raise SystemExit(main())

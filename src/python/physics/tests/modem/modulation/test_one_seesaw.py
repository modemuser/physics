"""The electron's mass the same way as the proton's, on one seesaw (run 2779). LEVEL 1 (laws; CODATA pins m_p, m_e).

The owner, 17 Dec: "Why can't we get the electron mass the same way as we got the proton's mass? ... the electron is the
opposite of the proton. They are on the same seesaw." The proton's mass is green (run 2778): m_p = m_P sqrt(alpha_G),
alpha_G read by the proton (screening.gravitational_coupling_read_by_the_proton, run 2760),

    alpha_G(u) = alpha_em(u) 2^-120 (1/alpha(0)) / (1/alpha(0) - (2/3) q^2),     alpha_em(u) = (1 - u^2)/120,

at the reading point u = -1/4 (config reading_share), q^2 = 1. On the seesaw the electron's root is the proton's
opposite, seesaws.electron(k) = -proton(k) (p + e = 0).

Targets (CODATA 2022 from physics.data; the list comes first; a miss stays an expected failure stating the target):
  1  the same way: m_e = m_P sqrt(alpha_G read by the electron), the proton's function given the electron's root (its
     charge squared), at the reading point, at the opposite point u = +1/4, and at the root's own swing
  2  the seesaw: (a) a pivot P, m_p m_e = P^2, at 2^-(1/alpha(0)) or 2^-(128 + 10) Planck masses squared (guides);
     (b) m_p/m_e as the seesaw masses m^2 = 4 E_e E_o of the two ends (the slot's electron, the dictionary's e);
     (c) m_p/m_e as the two ends read at u and -u through alpha(u)
  3  m_p/m_e = 1836.15267343 (CODATA 2022) at CODATA's precision; 6 pi^5 stays a count match
  4  the point of the projection where the proton's function would read the electron is one the package names (or, a
     guide seen here, eight Mercator units beyond the proton's)

The odd reading (run 2780; the owner, 17 Dec: "try the odd reading for the electron"). Every reading above is even under
r -> -r; a reading odd under the flip is tried, each kind the brief names:
  5  (a) the shares swap at the other end, (alpha, omega) -> (omega, alpha): on the roots' own counts, and at the reading
     point through the clock N = alpha/omega (and any monomial alpha^a omega^b); (b) the sign of u linear, per carrying
     tick of the day (e^-u, e^-phi); (c) the day sum f = <alpha, b>, odd, counted in halvings; (d) the walk's hand flip
  6  the reading points u = 0, +-1/4, +-1/2, +-1: 1/alpha_em = 120, 128, 160, the pole, each against PDG's 1/alpha(M_Z)
     (run 2766 has the power-of-two points, u = -1/4 and -7/8: test_reading_point, not repeated here)
"""
from __future__ import annotations

import math
from fractions import Fraction

from physics.data import codata
from physics.tests.targets import expected_failure, run_module
from physics.observer import dictionary


def _value(name: str) -> float:
    return codata.value(name)[0]


def _sigma_mass() -> float:
    """the relative standard uncertainty a mass carries from G when the tick (the Planck time) is fixed by G: half
    of G's"""
    g, dg, _ = codata.value("Newtonian constant of gravitation")
    return dg / g / 2


def _sigma_ratio() -> float:
    v, dv, _ = codata.value("proton-electron mass ratio")
    return dv / v


def _planck_mass() -> float:
    from physics.math import alphabet
    hbar = _value("Planck constant") / alphabet.turn()
    return math.sqrt(hbar * _value("speed of light in vacuum") / _value("Newtonian constant of gravitation"))


def _scales():
    from physics.tests.observer.atoms.test_alpha_from_the_hinge import _pairs_and_scales
    pairs, m = _pairs_and_scales()
    return m["Z"], pairs, m["W"]


def _proton():
    from physics.observer.nuclei import seesaws
    return seesaws.proton(seesaws.all_slots()[0])


def _electron():
    from physics.observer.nuclei import seesaws
    return seesaws.electron(seesaws.all_slots()[0])


def _dictionary_e():
    from physics.math import kind
    return next(p.root for p in kind.all_particles() if dictionary.name(p) == "e")


def _hinge() -> Fraction:
    from physics.modem.projection.reading_point import reading_point
    return reading_point()


def _mass_read_by(root, u) -> float:
    """m_P sqrt(alpha_G), alpha_G the proton's function read by this root at u"""
    from physics.modem.modulation import mass_scale
    return _planck_mass() * mass_scale.body_over_planck(mass_scale.coupling_read_by(root, u, *_scales()))


def _proton_mass() -> float:
    return _mass_read_by(_proton(), _hinge())


# ---------------------------------------------------------------- 1: the same way

def test_the_proton_mass_is_read_the_same_way_by_its_root() -> None:
    """Target (CODATA 2022 m_p): the proton's function given the proton's root on the seesaw (its charge squared read
    from the root, not the literal) gives m_P sqrt(alpha_G) within the mass's share of G's uncertainty (run 2778)."""
    m = _proton_mass()
    assert abs(m / _value("proton mass") - 1) < _sigma_mass(), m / _value("proton mass") - 1


@expected_failure("the proton's function reads only q^2 and u^2 from a reader; the electron's root -proton(k) has "
                  "q^2 = 1 like the proton's: alpha_G(e) = alpha_G(p), m_e = m_p, 1836.15 times CODATA's m_e")
def test_the_electron_mass_is_the_planck_mass_times_the_root_of_the_coupling_the_electron_reads() -> None:
    """Target (CODATA 2022 m_e = 9.1093837139e-31 kg): m_P sqrt(alpha_G), alpha_G read by the electron's root
    (seesaws.electron(k) = -proton(k)) with the proton's function at the reading point, within the mass's share of G's
    uncertainty."""
    m = _mass_read_by(_electron(), _hinge())
    assert abs(m / _value("electron mass") - 1) < _sigma_mass(), m / _value("electron mass")


@expected_failure("alpha_em(u) = (1 - u^2)/120 is even in u: at the opposite end u = +1/4 it is 1/128 again, so "
                  "alpha_G(+1/4) = alpha_G(-1/4) and m_e = m_p, 1836.15 times CODATA's m_e")
def test_the_electron_mass_is_read_at_the_opposite_end_of_the_projection() -> None:
    """Target (CODATA 2022 m_e): the electron at the opposite end of the seesaw read at the opposite reading point,
    u = +1/4 for the proton's -1/4, through the proton's function."""
    m = _mass_read_by(_electron(), -_hinge())
    assert abs(m / _value("electron mass") - 1) < _sigma_mass(), m / _value("electron mass")


@expected_failure("the root's own swing u = (E_e - E_o)/(E_e + E_o) is -1/5 for the proton's root and for the "
                  "electron's (the sides of r and -r are equal): alpha_em = 1/125 for both, m_e = m_p, 1858 times CODATA's m_e "
                  "(and the proton read there is 1.2 per cent heavy)")
def test_the_electron_mass_is_read_at_its_roots_own_swing() -> None:
    """Target (CODATA 2022 m_e): the electron's root read at its own swing u (CRY-NEW-285, CRY-NEW-342) through the
    proton's function."""
    from physics.modem.modulation import mass_scale
    e = _electron()
    m = _mass_read_by(e, mass_scale.own_swing(e))
    assert abs(m / _value("electron mass") - 1) < _sigma_mass(), m / _value("electron mass")


# ---------------------------------------------------------------- 2: the seesaw

@expected_failure("log2(m_p m_e/m_P^2) = -137.835 from CODATA; the package's 1/alpha(0) = 137.058 is 0.78 bits away "
                  "(CODATA's 137.036, 0.80): m_e from the pivot is 1.71 times CODATA's")
def test_the_seesaw_pivot_is_the_planck_mass_halved_by_the_inverse_fine_structure() -> None:
    """Target (CODATA 2022 m_e, a guide from the owner's brief): m_p m_e = P^2 with P^2 = m_P^2 2^-(1/alpha(0)), 1/alpha(0)
    the package's (the hinge read at M_Z the modem's way); m_e = P^2/m_p with the package's m_p."""
    from physics.modem.translation import screening
    from physics.modem.modulation import tick_laws
    inv0 = screening.inverse_alpha_at_zero_read_by_the_modem(1 / float(tick_laws.fine_structure(_hinge())), *_scales())
    m = _planck_mass() ** 2 * 2.0 ** -inv0 / _proton_mass()
    assert abs(m / _value("electron mass") - 1) < _sigma_mass(), m / _value("electron mass")


@expected_failure("log2(m_p m_e/m_P^2) = -137.835; 128 + 10 = 138 is 0.165 bits away: m_e from the pivot is 0.89 of "
                  "CODATA's; and the 10 has no source in the package")
def test_the_seesaw_pivot_is_the_planck_mass_halved_a_hundred_and_thirty_eight_times() -> None:
    """Target (CODATA 2022 m_e, a guide from the owner's brief): m_p m_e = m_P^2 2^-(128 + 10), where 128 is
    1/alpha_em at the hinge and 10 is an un-derived guide from the brief (lead: no source in the package)."""
    from physics.modem.modulation import tick_laws
    inv_alpha = int(1 / tick_laws.fine_structure(_hinge()))
    extra_halvings = 10  # lead: un-derived guide from owner's brief (no source in package)
    m = _planck_mass() ** 2 * 2.0 ** -(inv_alpha + extra_halvings) / _proton_mass()
    assert abs(m / _value("electron mass") - 1) < _sigma_mass(), m / _value("electron mass")


def test_the_pivot_carries_the_ratio_it_is_meant_to_explain() -> None:
    """Target (the identity behind every pivot, CODATA 2022): log2(m_p m_e/m_P^2) = 2 log2(m_p/m_P) - log2(m_p/m_e),
    -137.835 = -126.993 - 10.843: a pivot at a count reaches m_e only if it already holds log2 1836."""
    from physics.modem.modulation import mass_scale
    mp, me = _value("proton mass") / _planck_mass(), _value("electron mass") / _planck_mass()
    n = mass_scale.pivot_exponent(mp, me)
    assert math.isclose(n, -2 * math.log2(mp) + math.log2(_value("proton-electron mass ratio")), rel_tol=1e-12)
    assert abs(n - 137.835) < 1e-3, n


@expected_failure("m^2 = 4 E_e E_o is even on the seesaw: the proton's root and the electron's root -proton(k) both "
                  "have sides (6, 9), m^2 = 216: m_p/m_e = 1, not 1836.15 (CRY-NEW-178, CRY-NEW-285)")
def test_the_seesaw_masses_of_the_two_ends_give_the_ratio() -> None:
    """Target (CODATA 2022 m_p/m_e = 1836.15267343): sqrt(m^2(proton root)/m^2(electron root)), the seesaw masses of the
    two ends of one seesaw (each read through the same halvings, which cancel), at CODATA's precision."""
    from physics.modem.modulation import mass_scale
    r = math.sqrt(mass_scale.seesaw_mass_squared(_proton()) / mass_scale.seesaw_mass_squared(_electron()))
    assert abs(r / _value("proton-electron mass ratio") - 1) < _sigma_ratio(), r


@expected_failure("the dictionary's e (a singlet, sides (3, 3)) has m^2 = 36 against the proton root's 216: "
                  "m_p/m_e = sqrt 6 = 2.449, not 1836.15 (CRY-NEW-287: bare seesaw ratios are of order one)")
def test_the_seesaw_masses_of_the_proton_root_and_the_dictionarys_electron_give_the_ratio() -> None:
    """Target (CODATA 2022 m_p/m_e): sqrt(m^2(proton root)/m^2(the dictionary's e)) at CODATA's precision."""
    from physics.modem.modulation import mass_scale
    r = math.sqrt(mass_scale.seesaw_mass_squared(_proton()) / mass_scale.seesaw_mass_squared(_dictionary_e()))
    assert abs(r / _value("proton-electron mass ratio") - 1) < _sigma_ratio(), r


@expected_failure("alpha_G(u)/alpha_G(-u) = 1 for every u (1 - u^2 is even): m_p/m_e = 1, not 1836.15")
def test_the_two_ends_read_at_u_and_minus_u_give_the_ratio() -> None:
    """Target (CODATA 2022 m_p/m_e): sqrt(alpha_G read by the proton at u/alpha_G read by the electron at -u), u the
    reading point -1/4, at CODATA's precision."""
    from physics.modem.modulation import mass_scale
    p = mass_scale.coupling_read_by(_proton(), _hinge(), *_scales())
    e = mass_scale.coupling_read_by(_electron(), -_hinge(), *_scales())
    r = math.sqrt(p / e)
    assert abs(r / _value("proton-electron mass ratio") - 1) < _sigma_ratio(), r


# ---------------------------------------------------------------- 3: the ratio

@expected_failure("6 pi^5 = 1836.118 is 1.88e-5 below CODATA's 1836.15267343 (110 000 times its uncertainty 1.7e-10), "
                  "and a count match, not derived (CRY-NEW-164, CRY-NEW-171)")
def test_the_proton_electron_mass_ratio_is_codatas() -> None:
    """Target (CODATA 2022 m_p/m_e = 1836.15267343(11)): the package's m_p/m_e, at CODATA's precision. The package's only
    value is modem.demodulation.numbers.proton_electron_ratio, 6 pi^5."""
    from physics.modem.demodulation import numbers
    r = numbers.proton_electron_ratio()
    assert abs(r / _value("proton-electron mass ratio") - 1) < _sigma_ratio(), r


# ---------------------------------------------------------------- 4: where the function would read the electron

@expected_failure("the proton's function gives CODATA's m_e only at 1 - u^2 = 2.8e-7, u = 1 - 1.4e-7 (Mercator "
                  "phi = 8.24): the edge of the projection, none of the package's points (0, -1/4, +-1/5, +-7/8)")
def test_the_point_where_the_function_reads_the_electron_is_one_the_package_names() -> None:
    """Target (CODATA 2022 m_e): the u >= 0 at which the bare alpha_em(u) 2^-120 equals (m_e/m_P)^2 is a point the
    package reads at: 0, 1/4 (the reading point, either end), 1/5 (the root's own swing), 7/8 (run 2766).
    tolerance: 1e-6 is a numerical root-matching tolerance against the exact rational named points {0, 1/5, 1/4, 7/8}."""
    from physics.modem.modulation import mass_scale
    from physics.modem.projection.reading_point import rational_power_of_two_points
    u = mass_scale.reading_for_coupling((_value("electron mass") / _planck_mass()) ** 2)
    named = [0.0, abs(float(mass_scale.own_swing(_electron())))] + [abs(float(p)) for _, p in rational_power_of_two_points()]
    assert any(abs(u - x) < 1e-6 for x in named), (u, 1 - u * u, math.atanh(u))


@expected_failure("cosh(phi_p + 8)/cosh(phi_p) = 1863, 1.5 per cent above CODATA's m_p/m_e: the electron needs 7.983 Mercator "
                  "units beyond the proton's point, not 8; and 8 (E8's rank) is a count seen in this run, a guide")
def test_the_electron_is_read_eight_mercator_units_beyond_the_proton() -> None:
    """Target (CODATA 2022 m_p/m_e, a guide seen in this run): with m proportional to sqrt(1 - u^2) = 1/cosh phi, the
    electron read at |phi| = atanh(1/4) + 8 (E8's rank beyond the reading point) gives m_p/m_e, at CODATA's precision."""
    from physics.modem.modulation import mass_scale, tick_laws
    phi = math.atanh(abs(float(_hinge()))) + 8
    p = float(tick_laws.gravitational_coupling(_hinge()))
    e = float(tick_laws.gravitational_coupling(Fraction(math.tanh(phi))))
    r = mass_scale.body_over_planck(p) / mass_scale.body_over_planck(e)
    assert abs(r / _value("proton-electron mass ratio") - 1) < _sigma_ratio(), r

# ---------------------------------------------------------------- 5: the odd reading (run 2780)

def _ratio_target(r: float) -> None:
    assert abs(r / _value("proton-electron mass ratio") - 1) < _sigma_ratio(), r


def test_the_counts_are_even_on_the_seesaw_and_the_day_sums_odd() -> None:
    """Law (the readings sorted by the flip, all 240 roots): the counts (E, Q) of -r are those of r (g_t -> -g_t keeps
    which ticks carry a bit), so the tick shares (alpha, omega) and the clock N are even; the day sum f = <alpha, b>,
    the alternating sum s2 and the stack's level after a day are odd. On the proton's seesaw E = Q = 15, f = -+3."""
    from physics.math.e8 import ROOTS
    from physics.modem import day_sums, readout
    from physics.modem.stack import levels
    for r in ROOTS:
        m = tuple(-x for x in r)
        assert readout.counts(m) == readout.counts(r)
        assert day_sums.day_sum(m) == -day_sums.day_sum(r)
        assert day_sums.alternating_sum(m) == -day_sums.alternating_sum(r)
        assert levels.level_after_a_day(m) == -levels.level_after_a_day(r)
    p, e = _proton(), _electron()
    assert readout.counts(p) == readout.counts(e) == (15, 15)
    assert (day_sums.day_sum(p), day_sums.day_sum(e)) == (-3, 3)


def test_the_shares_swap_is_the_mercator_flip() -> None:
    """Law: (alpha, omega) -> (omega, alpha) is u -> -u (u = omega - alpha), the Mercator's phi -> -phi (u = tanh phi), and
    the clock N = alpha/omega = (1 - u)/(1 + u) = e^(-2 phi) goes to 1/N; at the reading point N = 5/3, at the other end
    3/5. The ends' ratio of any monomial alpha^a omega^b is N(u)^(a - b) (mass_scale.ends_by_the_shares)."""
    from physics.math import alphabet
    from physics.modem.modulation import mass_scale
    u = _hinge()
    a, w = alphabet.alpha_omega_from_u(u)
    assert alphabet.alpha_omega_from_u(-u) == (w, a)
    assert alphabet.clock(-u) == 1 / alphabet.clock(u) and alphabet.clock(u) == Fraction(5, 3)
    assert math.isclose(float(alphabet.clock(u)), math.exp(-2 * math.atanh(u)), rel_tol=1e-14)
    for x, y in ((1, 0), (0, 1), (1, -1), (2, 3), (-2, 5)):
        assert mass_scale.ends_by_the_shares(u, x, y) == alphabet.clock(u) ** (x - y)


@expected_failure("the proton's root and the electron's both have E = Q = 15 (alpha = omega = 1/2, N = 1, psi = 1): the "
                  "swap (alpha, omega) -> (omega, alpha) is the identity on their own shares, m_p/m_e = 1, not 1836.15")
def test_the_ends_read_through_their_own_shares_swapped_give_the_ratio() -> None:
    """Target (CODATA 2022 m_p/m_e = 1836.15267343): the clock N = alpha/omega of the proton's root over the same read with
    the shares swapped at the electron's end, at CODATA's precision."""
    from physics.modem.modulation import mass_scale
    _ratio_target(float(mass_scale.own_clock(_proton()) / (1 / mass_scale.own_clock(_electron()))))


@expected_failure("the shares at the reading point swapped at the other end: N(-1/4)/N(+1/4) = (5/3)/(3/5) = 25/9 = 2.78, "
                  "not 1836.15 (psi = 2 omega gives 3/5, the light speed N/psi^2 gives (5/3)^4 = 7.7)")
def test_the_ends_read_through_the_clock_at_the_reading_point_give_the_ratio() -> None:
    """Target (CODATA 2022 m_p/m_e): the mass read through the clock, m proportional to N = alpha/omega, the proton at the
    reading point u = -1/4 and the electron with the shares swapped (u = +1/4), at CODATA's precision."""
    from physics.modem.modulation import mass_scale
    _ratio_target(float(mass_scale.ends_by_the_shares(_hinge(), 1, -1)))


@expected_failure("every monomial alpha^a omega^b read at the two ends gives (5/3)^(a - b); 1836.15 needs a - b = 14.712, "
                  "not a whole number (15 gives 2126.8, 14 gives 1276.1): the exponent would be a free number put in")
def test_the_ratio_is_a_whole_power_of_the_clock_at_the_reading_point() -> None:
    """Target (CODATA 2022 m_p/m_e): ln(m_p/m_e)/ln N(u) at the reading point is a whole number k, so that a reading in
    the shares with a - b = k gives the ratio (mass_scale.share_exponent_for)."""
    from physics.modem.modulation import mass_scale
    k = mass_scale.share_exponent_for(_value("proton-electron mass ratio"), _hinge())
    assert abs(k - round(k)) < 1e-6, k


@expected_failure("a factor e^(-u) per carrying tick (Q = 15 at both ends) gives e^(2 Q |u|) = e^(15/2) = 1808.04, 1.53 per "
                  "cent below CODATA's 1836.15 (the exponent 7.515 needs |u| = 0.25051): a guide seen here, no mechanism")
def test_the_ends_read_linearly_in_u_per_carrying_tick_give_the_ratio() -> None:
    """Target (CODATA 2022 m_p/m_e): m proportional to e^(-Q u), Q the root's carrying ticks, u its end of the reading
    point (the proton -1/4, the electron +1/4), at CODATA's precision."""
    from physics.modem.modulation import mass_scale
    u = _hinge()
    _ratio_target(mass_scale.per_carrying_tick(_proton(), u, "linear") / mass_scale.per_carrying_tick(_electron(), -u, "linear"))


@expected_failure("a factor e^(-phi) = sqrt N per carrying tick gives (5/3)^15 = 2126.8, 15.8 per cent above CODATA's "
                  "1836.15")
def test_the_ends_read_on_the_mercator_per_carrying_tick_give_the_ratio() -> None:
    """Target (CODATA 2022 m_p/m_e): m proportional to e^(-Q phi), phi = atanh u the Mercator coordinate (odd), Q the root's
    carrying ticks, the proton at u = -1/4 and the electron at +1/4, at CODATA's precision."""
    from physics.modem.modulation import mass_scale
    u = _hinge()
    _ratio_target(mass_scale.per_carrying_tick(_proton(), u, "mercator") / mass_scale.per_carrying_tick(_electron(), -u, "mercator"))


@expected_failure("the day sum is odd, f_p = -3 and f_e = +3, and a halving per unit of f gives 2^(f_e - f_p) = 64; "
                  "1836.15 needs 1.807 halvings per unit (log2 1836.15/6), not a whole number")
def test_the_ends_read_in_halvings_of_the_day_sum_give_the_ratio() -> None:
    """Target (CODATA 2022 m_p/m_e): m proportional to 2^-f, f = <alpha, b> the root's day sum (the stack's level falls by f
    a day), the two ends of the seesaw, at CODATA's precision."""
    from physics.modem.modulation import mass_scale
    _ratio_target(float(mass_scale.halvings_of_the_day_sum(_proton()) / mass_scale.halvings_of_the_day_sum(_electron())))


@expected_failure("the walk's hand flip is even in the mass: at m and -m the rest energy is m and the overlaps |cos(m t)| "
                  "are the same, only the sense of the flip turns: the ratio is 1, not 1836.15")
def test_the_hand_tells_the_ends_apart() -> None:
    """Target (CODATA 2022 m_p/m_e): the rest energies of the walk's hand flip (run 2777) at the two ends' masses m and -m
    (the seesaw's flip read on the walk's mass term), their ratio at CODATA's precision."""
    from physics.modem.translation import hand_flip
    m = 0.3
    assert hand_flip.overlaps(m, 5) == hand_flip.overlaps(-m, 5)
    _ratio_target(hand_flip.rest_energy(m) / hand_flip.rest_energy(-m))


# ---------------------------------------------------------------- 6: the reading points

_POINTS = (Fraction(0), Fraction(1, 4), Fraction(1, 2), Fraction(1))


def test_the_fine_structure_at_the_named_points() -> None:
    """Law: 1/alpha_em(u) = ℶ/(1 - u^2) = 120, 128, 160 at u = 0, +-1/4, +-1/2, and alpha_em(+-1) = 0 (the pole of
    1/alpha_em), each even in u. Only +-1/4 of these is a whole power of two (run 2766 found u = -1/4 and -7/8 over all
    rational points: test_reading_point.test_only_two_rational_points_give_a_power_of_two_for_inverse_alpha_em)."""
    from physics.modem.modulation import tick_laws
    a = [tick_laws.fine_structure(u) for u in _POINTS]
    assert all(tick_laws.fine_structure(-u) == x for u, x in zip(_POINTS, a))
    assert [1 / x for x in a[:3]] == [120, 128, 160] and a[3] == 0
    powers = [u for u, x in zip(_POINTS, a) if x and (1 / x).denominator == 1 and not (1 / x).numerator & ((1 / x).numerator - 1)]
    assert powers == [Fraction(1, 4)]


def _inverse_alpha_at_point_is_the_pdgs(u: Fraction) -> None:
    from physics.data import pdg
    from physics.modem.modulation import tick_laws
    target = pdg.review("inverse_alpha_msbar_mz_2022")
    a = tick_laws.fine_structure(u)
    assert a != 0, f"alpha_em({u}) = 0: 1/alpha_em has its pole"
    assert abs(float(1 / a) - target.value) < target.error_positive, (float(1 / a), target.value)


@expected_failure("1/alpha_em(0) = 120, 7.95 below PDG's 127.951(9)")
def test_the_inverse_fine_structure_at_the_middle_is_the_pdgs_at_the_z() -> None:
    """Target (PDG 2024, review 93, eq. 93.4: 1/alpha(M_Z) = 127.951(9), MS-bar): 1/alpha_em at u = 0 within its error."""
    _inverse_alpha_at_point_is_the_pdgs(_POINTS[0])


@expected_failure("1/alpha_em(+-1/4) = 128, 0.049 above PDG's 127.951(9), 5.4 of its errors: the nearest of the points, "
                  "not within the error (the running from the anchor is test_screening_targets')")
def test_the_inverse_fine_structure_at_the_reading_point_is_the_pdgs_at_the_z() -> None:
    """Target (PDG 2024, review 93, eq. 93.4: 1/alpha(M_Z) = 127.951(9)): 1/alpha_em at u = +-1/4 within its error."""
    _inverse_alpha_at_point_is_the_pdgs(_POINTS[1])


@expected_failure("1/alpha_em(+-1/2) = 160, 32.05 above PDG's 127.951(9)")
def test_the_inverse_fine_structure_at_the_half_is_the_pdgs_at_the_z() -> None:
    """Target (PDG 2024, review 93, eq. 93.4: 1/alpha(M_Z) = 127.951(9)): 1/alpha_em at u = +-1/2 within its error."""
    _inverse_alpha_at_point_is_the_pdgs(_POINTS[2])


@expected_failure("alpha_em(+-1) = 0: 1/alpha_em has its pole at the edge of the projection")
def test_the_inverse_fine_structure_at_the_edge_is_the_pdgs_at_the_z() -> None:
    """Target (PDG 2024, review 93, eq. 93.4: 1/alpha(M_Z) = 127.951(9)): 1/alpha_em at u = +-1 within its error."""
    _inverse_alpha_at_point_is_the_pdgs(_POINTS[3])


def main() -> int:
    return run_module(globals())


if __name__ == "__main__":
    raise SystemExit(main())

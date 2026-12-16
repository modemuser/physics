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
    return next(p.root for p in kind.all_particles() if p.name == "e")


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
    """Target (CODATA 2022 m_e, a guide from the owner's brief): m_p m_e = m_P^2 2^-(128 + 10)."""
    m = _planck_mass() ** 2 * 2.0 ** -(128 + 10) / _proton_mass()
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
    package reads at: 0, 1/4 (the reading point, either end), 1/5 (the root's own swing), 7/8 (run 2766)."""
    from physics.modem.modulation import mass_scale
    u = mass_scale.reading_for_coupling((_value("electron mass") / _planck_mass()) ** 2)
    named = (0.0, 0.25, 0.2, 0.875)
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


def main() -> int:
    return run_module(globals())


if __name__ == "__main__":
    raise SystemExit(main())

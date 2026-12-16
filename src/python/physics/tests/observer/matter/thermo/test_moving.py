"""The temperature of a moving body (open since 1907) and the microwave sky seen in motion (run 2711).

The chapter. The measured target first: a reader moving through the sky's count sees a black body in every direction,
T(theta) = T0/(gamma (1 - beta cos theta)) (the cosmic microwave background, Planck 2018 I, A&A 641, A1; FIRAS T0,
Fixsen 2009, ApJ 707, 916). The package gives it from its own objects: the count per mode (a count of the observer's
grid, n = 1/(e^(E/T) - 1), whole counts as in observer.spacetime.evaporation) is left as it is, and the energy it is read against
goes through the lens (observer.screen_boost, the boost on the screen). Then the question of 1907 in the package's
terms: the package's temperature is the log of a ratio of two counts per unit of energy (1/T = ln(alpha/omega) = dH/d
omega); counts do not depend on the reader, so the temperature is the rest one (Landsberg 1966), and what a moving
reader sees is that temperature times the lens's Doppler factor, direction by direction. Planck and Einstein's T/gamma
and Ott's gamma T are components of four-vectors built from it: readings, not the package's temperature.

    1. TARGET  black body in every direction, T0 D(theta) (Planck 2018 I)        test_01_target_black_body_in_every_direction
    2. TARGET  the dipole T0 beta = 3362.08 +- 0.99 uK (Planck 2018 I, Table 2)  test_02_target_the_dipole_amplitude
    3. TARGET  one beta for Doppler and aberration (Planck 2013 XXVII)          test_03_target_the_aberration_measures_the_same_beta
    4. fact    the quadrupole (2/3) T0 beta^2 (no measurement: Planck 2018 I)    test_04_the_kinematic_quadrupole
    5. TARGET  the monopole from the moving Earth is FIRAS's T0                 test_05_target_the_monopole_seen_in_motion_is_firas_T0
    6. fact    the moving body's temperature is the rest one (Landsberg)         test_06_the_temperature_of_a_moving_body_is_the_rest_one
    7. reading Planck-Einstein's T/gamma: the time component of U/T              test_07_planck_einstein_is_the_time_component_of_U_over_T
    8. reading Ott's gamma T: the time component of T U                          test_08_ott_is_the_time_component_of_T_U
    9. fact    the sides' 1/T = ln(E_o/E_e) moves with the reader by -2y         test_09_the_sides_ratio_reads_the_motion
   10. Unruh   uniform motion transforms the count, acceleration makes T = g/TURN test_10_uniform_motion_transforms_acceleration_heats
"""
from __future__ import annotations

import math
import sys

from physics.math import alphabet
from physics import observer
from physics.data import codata, planck
from physics.observer.spacetime import horizons
from physics.tests.targets import run_module
from physics.observer.matter.thermo import moving as Mv

BETAS = (0.0, 1e-3, 0.1, 0.5, 0.9)
COSINES = (-1.0, -0.7, -0.2, 0.0, 0.3, 0.8, 1.0)


def _beta_sun() -> float:
    """the Sun's speed through the sky's count, v/c (Planck 2018 I, Table 3; c from CODATA)"""
    v, _, _, unit = planck.cmb("v_sun")
    assert unit == "km/s"
    return v * 1e3 / codata.value("speed of light in vacuum")[0]


def test_01_target_black_body_in_every_direction() -> None:
    """TARGET (Planck 2018 I; the usual reading of the dipole as the Doppler boost of the monopole): a reader moving at
    beta sees a black body in every direction with T(theta) = T0/(gamma (1 - beta cos theta)), theta from the direction
    of motion. The package: the lens's Doppler factor D (observer.screen_boost) is 1/(gamma (1 - beta cos theta)); the
    count per mode is kept, so ln(1 + 1/n) is linear in the seen energy with no intercept, slope 1/(T0 D), in every
    direction; and the lens keeps the cell d^3p/E (Jacobian 1), so a count per cell is a count per mode."""
    T0 = planck.cmb("T0")[0]
    for beta in BETAS:
        g = 1 / math.sqrt(1 - beta * beta)
        for c in COSINES:
            D = Mv.doppler(beta, c)
            assert math.isclose(D, 1 / (g * (1 - beta * c)), rel_tol=1e-12), (beta, c, D)
            for E in (0.1 * T0, T0, 3 * T0, 10 * T0):
                n = Mv.seen_count(E, beta, c, T0)
                assert math.isclose(Mv.seen_temperature(E, beta, c, T0), T0 * D, rel_tol=1e-10)
                assert math.isclose(math.log(1 + 1 / n), E / (T0 * D), rel_tol=1e-10)
        for c in COSINES[1:-1]:
            assert math.isclose(Mv.cell_jacobian(beta, c), 1.0, rel_tol=1e-6), (beta, c)


def test_02_target_the_dipole_amplitude() -> None:
    """TARGET (Planck 2018 I, Table 2): the dipole amplitude 3362.08 +- 0.99 uK, the l = 1 coefficient of T(theta), from
    the package's sky T0 D(theta) at the Sun's beta (Table 3) with FIRAS's T0 (Fixsen 2009). Not independent: Planck
    turned the amplitude into beta with A = beta T0; the test checks the package's Doppler against that conversion,
    with the uncertainty of A and the 0.02 per cent of T0 the table leaves out."""
    T0, sT0, _, _ = planck.cmb("T0")
    A, sA, _, unit = planck.cmb("dipole_amplitude")
    assert unit == "uK_CMB"
    a = Mv.multipoles(T0, _beta_sun(), 2)
    dip = a[1] * 1e6
    assert abs(dip - A) < math.hypot(sA, A * sT0 / T0), (dip, A)


def test_03_target_the_aberration_measures_the_same_beta() -> None:
    """TARGET (Planck 2013 XXVII, A&A 571, A27): the lens that Doppler-shifts the sky also moves its directions,
    cos theta' = (cos theta + beta)/(1 + beta cos theta); Planck measured the speed from the aberration and modulation of
    the small scales alone, 384 +- 78 (stat) +- 115 (syst) km/s. The package's lens gives both from one beta: its
    aberration is the formula's, and the beta its dipole needs for Planck's amplitude (with FIRAS's T0) lies within
    that measurement."""
    for beta in BETAS:
        for c in COSINES:
            cs = Mv.aberration(beta, c)
            assert math.isclose(cs, (c + beta) / (1 + beta * c), rel_tol=1e-12, abs_tol=1e-12)
    T0 = planck.cmb("T0")[0]
    A = planck.cmb("dipole_amplitude")[0] * 1e-6
    beta = Mv.beta_from_dipole(A, T0)
    v = beta * codata.value("speed of light in vacuum")[0] / 1e3
    va, stat, syst, unit = planck.cmb("v_aberration")
    assert unit == "km/s" and abs(v - va) < math.hypot(stat, syst), (v, va)


def test_04_the_kinematic_quadrupole() -> None:
    """Fact of the package: the l = 2 coefficient of T0 D(theta) is (2/3) T0 beta^2 (cos 2 theta coefficient T0
    beta^2/2) to order beta^4, about 2.8 uK at the Sun's beta; the monopole moves by -T0 beta^2/6. Planck 2018 I,
    Sect. 5.1: the induced quadrupole is subtracted from the maps and its amplitude was not estimated, only checked as
    broadly consistent; so this is the package's number, not yet a target with a measurement."""
    T0 = planck.cmb("T0")[0]
    beta = _beta_sun()
    a = Mv.multipoles(T0, beta, 2)
    assert math.isclose(a[2], 2 * T0 * beta ** 2 / 3, rel_tol=1e-5)
    assert math.isclose(a[0] - T0, -T0 * beta ** 2 / 6, rel_tol=1e-5)
    assert math.isclose(a[1], T0 * beta, rel_tol=1e-5)


def test_05_target_the_monopole_seen_in_motion_is_firas_T0() -> None:
    """TARGET (FIRAS, Fixsen 2009: T0 = 2.72548 +- 0.00057 K, measured from the moving Earth): the monopole the moving
    reader sees is T0 within the measurement, whichever average is meant: the sky's mean temperature T0 artanh(beta)/
    (gamma beta) = T0 (1 - beta^2/6), the photon number's gamma^(1/3) T0 = T0 (1 + beta^2/6), the energy's (gamma^2
    (1 + beta^2/3))^(1/4) T0 = T0 (1 + beta^2/3); and the rest T0 comes back exactly from the reader's counts."""
    T0, sT0, _, _ = planck.cmb("T0")
    beta = _beta_sun()
    g = 1 / math.sqrt(1 - beta * beta)
    m = Mv.sky_means(T0, beta)
    assert math.isclose(m["mean"], T0 * math.atanh(beta) / (g * beta), rel_tol=1e-12)
    assert math.isclose(m["number"], T0 * g ** (1 / 3), rel_tol=1e-12)
    assert math.isclose(m["energy"], T0 * (g * g * (1 + beta * beta / 3)) ** 0.25, rel_tol=1e-12)
    for k in ("mean", "number", "energy", "rms", "harmonic"):
        assert abs(m[k] - T0) < sT0, (k, m[k])
    assert math.isclose(Mv.rest_temperature(T0, beta), T0, rel_tol=1e-12)


def test_06_the_temperature_of_a_moving_body_is_the_rest_one() -> None:
    """Fact of the package, the answer to 1907 in its terms (Landsberg 1966): the package's temperature is the log of
    a ratio of two counts per unit of energy; counts are the observer's grid's and no reader changes them, only the
    energy they are read against goes through the lens. The moving reader's counts give 1/T(n) = a - b.n in every
    direction n, exactly linear (the inverse-temperature four-vector (a, b) = U/T0), and its invariant sqrt(a^2 - b^2)
    is 1/T0 at every beta: the temperature of a moving body is its rest temperature. Also the sky's root-mean-square
    temperature and the geometric mean of the hottest and coldest direction are T0."""
    T0 = 2.0
    for beta in BETAS:
        a, b, resid = Mv.inverse_temperature_vector(T0, beta)
        assert resid < 1e-12, (beta, resid)
        assert math.isclose(1 / math.sqrt(a * a - sum(x * x for x in b)), T0, rel_tol=1e-10)
        assert math.isclose(Mv.rest_temperature(T0, beta), T0, rel_tol=1e-10)
        assert math.isclose(Mv.sky_means(T0, beta)["rms"], T0, rel_tol=1e-10)
        assert math.isclose(math.sqrt(Mv.sky_temperature(T0, beta, 1.0) * Mv.sky_temperature(T0, beta, -1.0)), T0,
                            rel_tol=1e-12)


def test_07_planck_einstein_is_the_time_component_of_U_over_T() -> None:
    """Reading (Planck 1908, Einstein 1907: T' = T/gamma): T0/gamma is 1/a, the reciprocal of the time component of the
    inverse-temperature four-vector U/T0 in the reader's frame; equally the sky's harmonic mean (<1/T(theta)> = gamma/T0)
    and the temperature read against the reader's energy at fixed momentum, dE' - v dp' = dE/gamma. It changes with the
    reader: a component, not the package's temperature."""
    T0 = 2.0
    for beta in BETAS:
        g = 1 / math.sqrt(1 - beta * beta)
        a, _, _ = Mv.inverse_temperature_vector(T0, beta)
        assert math.isclose(1 / a, T0 / g, rel_tol=1e-10)
        assert math.isclose(Mv.planck_einstein(T0, beta), T0 / g, rel_tol=1e-10)
        assert math.isclose(Mv.sky_means(T0, beta)["harmonic"], T0 / g, rel_tol=1e-10)
        dE, dp = Mv.heat_on_the_sides(beta)
        assert math.isclose(dE - beta * dp, 1 / g, rel_tol=1e-12)


def test_08_ott_is_the_time_component_of_T_U() -> None:
    """Reading (Ott 1963: T' = gamma T): gamma T0 is the time component of the other four-vector T0 U, a/(a^2 - b^2) in
    the reader's frame; equally the temperature read against the whole energy the reader sees added, dE' = gamma dE.
    It changes with the reader: a component, not the package's temperature."""
    T0 = 2.0
    for beta in BETAS:
        g = 1 / math.sqrt(1 - beta * beta)
        a, b, _ = Mv.inverse_temperature_vector(T0, beta)
        assert math.isclose(a / (a * a - sum(x * x for x in b)), g * T0, rel_tol=1e-10)
        assert math.isclose(Mv.ott(T0, beta), g * T0, rel_tol=1e-10)
        dE, _ = Mv.heat_on_the_sides(beta)
        assert math.isclose(dE, g, rel_tol=1e-12)


def test_09_the_sides_ratio_reads_the_motion() -> None:
    """Fact of the package: the sides (E_e, E_o) are light-cone counts, and the lens stretches them by e^(+-y); so the
    seesaw's 1/T = ln(E_o/E_e) moves with the reader, 1/T' = 1/T - 2y (ln N = 2 ln D: the laws' test
    test_einstein_inverse_T_is_twice_the_log_of_the_doppler_factor). It reads the motion of one root, not the heat of a
    crowd: a crowd at rest in all directions has 1/T_sides = 0 at every temperature."""
    for sides in ((3, 2), (9, 10), (1, 1), (1, 2)):
        for y in (0.0, 0.3, -0.7, 1.2):
            inv = Mv.sides_inverse_temperature(sides, y)
            assert math.isclose(inv, math.log(sides[1] / sides[0]) - 2 * y, rel_tol=1e-9, abs_tol=1e-9), (sides, y)


def test_10_uniform_motion_transforms_acceleration_heats() -> None:
    """Unruh 1976 tied to the moving body: a reader at constant rapidity y reads every outside turn at one pitch, the
    lens's D; an empty count (T0 = 0) stays empty in every direction, so uniform motion makes no temperature, it only
    rescales one. A reader whose rapidity grows as y = g t reads the turns behind it at the pitch e^(-g t), which is the
    lens's backward Doppler factor; that falling pitch is horizons.reader_weight's, and it weighs -nu against +nu by
    e^(-TURN nu/g): T = g/TURN, a temperature made by the acceleration."""
    for beta in BETAS:
        for c in COSINES:
            assert Mv.sky_temperature(0.0, beta, c) == 0.0
    for g in (0.5, 1.0, 2.0):
        for t in (0.0, 0.4, 1.3):
            assert math.isclose(Mv.pitch(g, t), math.exp(-g * t), rel_tol=1e-12)
        assert math.isclose(horizons.reader_temperature(g), g / alphabet.turn(), rel_tol=1e-6)
        assert math.isclose(horizons.unruh_temperature(g), g / alphabet.turn(), rel_tol=1e-12)


def main() -> int:
    return run_module(globals())


if __name__ == "__main__":
    sys.exit(main())

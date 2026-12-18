"""Relativity's measured bounds as targets (run 2755, the Answers page's low-hanging experiments, 16 Dec 2026).

The TARGETS come first, each with its source (the rows of physics.data.published, read at the papers):
  1. the shadow of Sgr A* and of M87* (EHT 2022, 2019) from the package's light circle, b_c^2 = 27 M^2, and the
     masses and distances measured from stars;
  2. the walk's quadratic dispersion within the gamma-ray-burst bounds (LHAASO 2024, Vasileiou 2013): needs the length
     of a link, a put-in not yet in config;
  3. the walk's anisotropy of light within the cavity bound (Nagel 2015): the same;
  4. a moving muon's lifetime dilated by gamma (Bailey 1977) through the package's lens;
  5. Ives and Stilwell: the forward and backward Doppler factors multiply to one (Botermann 2014, |alpha-hat| < 2e-8);
  6. the clock shift for 33 cm of height (Chou 2010) from the package's clock N^2 = 1 - 2M/R;
  7. gravity's inverse square with no Yukawa term above 38.6 micrometres (Lee 2020) from E12's Green's function;
  8. four spacetime dimensions seen by gravitational waves (Pardo 2018, GW170817);
  9. a guard (CRY-583): a turn of the diagram above E9 is an isometry, so turns alone give no e-folds.
A target not reached is an expected failure stating it. Run: PYTHONPATH=src/python python -m physics.tests.observer.spacetime.test_relativity_bounds
"""
from __future__ import annotations

import math
from fractions import Fraction

import numpy as np

from physics import config
from physics.data import codata, gwtc, planck
from physics.data import pdg as PM
from physics.data import published as PB
from physics.tests.targets import expected_failure, run_module

SIGMAS = 2   # agreement: within two standard deviations of the measured value


def _c() -> float:
    return codata.value("speed of light in vacuum")[0]


def _shadow_over_theta_g() -> float:
    """The package's shadow diameter in units of theta_g = GM/(c^2 D): 2 b_c/M with b_c^2 = R^2/N^2 at the light
    circle R = 3M (observer.spacetime.evaporation.capture_cross_section_over_pi): 2 sqrt27."""
    from physics.observer.spacetime import evaporation
    return 2 * math.sqrt(float(evaporation.capture_cross_section_over_pi(Fraction(1))))


def test_the_sgr_a_shadow_is_ehts() -> None:
    """Target: the shadow of Sgr A* measured by the EHT, d_sh = 48.7 +- 7.0 microarcsec (ring 51.8 +- 2.3; ApJL 930, L12,
    2022), from the package's light circle and the mass-to-distance theta_g = 5.125 microarcsec of the GRAVITY stellar
    orbits. Reached: 2 sqrt27 theta_g = 53.3 microarcsec. The light circle rests on the Schwarzschild clock, which the
    package has given two working rules (CRY-188)."""
    th = PB.value("eht_sgra_theta_g_gravity")
    d = _shadow_over_theta_g() * th
    for key in ("eht_sgra_shadow_diameter", "eht_sgra_ring_diameter"):
        r = PB.row(key)
        sigma = math.hypot(r.err_plus, _shadow_over_theta_g() * PB.row("eht_sgra_theta_g_gravity").err_plus)
        assert abs(d - r.value) < SIGMAS * sigma, (key, d, r.value)


def test_the_m87_shadow_is_ehts() -> None:
    """Target: the ring of M87*, 42 +- 3 microarcsec (EHT, ApJL 875, L1, 2019), from the package's light circle with
    the stellar-dynamics mass 6.2 (+1.1 -0.6) e9 solar masses at 16.8 Mpc (Gebhardt et al. 2011 as re-derived by the
    EHT). Reached: 37.9 microarcsec, within the mass's error."""
    G = codata.value("Newtonian constant of gravitation")[0]
    gm = PB.value("eht_m87_mass_stars") * gwtc.gw("sun", "GM_nominal")[0]
    D = PB.value("eht_m87_distance") * planck.mpc()
    microarcsec = math.radians(1) / 3600 / 1e6
    th = gm / (_c() ** 2 * D) / microarcsec
    d = _shadow_over_theta_g() * th
    ring = PB.row("eht_m87_ring_diameter")
    up = d * PB.row("eht_m87_mass_stars").err_plus / PB.value("eht_m87_mass_stars")
    assert G > 0 and abs(d - ring.value) < SIGMAS * math.hypot(ring.err_plus, up), (d, ring.value)


def _link_length() -> float:
    assert "link_length" in config.DEFAULTS, "the length of a link (in metres) is not a setting in config"
    return float(config.get("link_length"))


def _walk_speed(k: float, direction: tuple[float, float, float]) -> float:
    """The massless walk's phase speed omega/|k| (modem.translation.walk_omega) along a direction, k in radians a link."""
    from physics.modem import translation
    n = np.asarray(direction, dtype=float) / np.linalg.norm(direction)
    return translation.walk_omega(0.0, *(k * n)) / k


@expected_failure("the length of a link is not in config: without it the walk's quartic term has no energy scale "
                  "(with a link of one Planck length E_QG,2 would lie near 1e19 GeV, eight decades above LHAASO's bound)")
def test_the_walks_quadratic_dispersion_is_within_the_grb_bounds() -> None:
    """Target: light's speed departs from c at most as (E/E_QG,2)^2 with E_QG,2 > 6.9e11 GeV (LHAASO, GRB 221009A,
    PRL 133, 071501, 2024; Vasileiou 2013 gave 1.3e11 GeV): the walk's departure along the body diagonal, read with
    the link's length, gives its E_QG,2 above both."""
    ell = _link_length()
    k = 1e-2
    s = abs(_walk_speed(k, (1, 1, 1)) / _walk_speed(k / 10, (1, 1, 1)) - 1) / k ** 2
    hbar_c = codata.value("reduced Planck constant times c in MeV fm")[0] * 1e-3 * 1e-15   # GeV m
    e_qg2 = hbar_c / (ell * math.sqrt(s))
    assert e_qg2 > max(PB.limit("lhaaso_eqg2_sub"), PB.limit("vasileiou_eqg2_sub")), e_qg2


@expected_failure("the length of a link is not in config: the walk's anisotropy at the laser's wave number cannot be "
                  "read in metres (with a Planck-length link it would be near 1e-57)")
def test_the_walks_anisotropy_of_light_is_within_the_cavity_bound() -> None:
    """Target: the speed of light is the same along every direction to (9.2 +- 10.7) e-19 (Nagel et al., Nat. Commun.
    6, 8174, 2015, 1064 nm): the walk's speed along an axis and along the body diagonal at that wave number differ by
    less than the bound."""
    ell = _link_length()
    k = 2 * math.pi / PB.value("nagel_laser_wavelength") * ell     # the paper's pi
    dc = abs(_walk_speed(k, (1, 0, 0)) - _walk_speed(k, (1, 1, 1))) / _walk_speed(k, (1, 0, 0))
    r = PB.row("nagel_isotropy_dc_over_c")
    assert dc < abs(r.value) + r.err_plus, dc


def _gamma_of_the_lens(beta: float) -> float:
    """gamma read from the package's lens (observer.matter.thermo.moving.doppler): the forward and backward Doppler factors are
    gamma (1 + beta) and gamma (1 - beta), so their mean is gamma."""
    from physics.observer.matter.thermo import moving
    return (moving.doppler(beta, 1.0) + moving.doppler(beta, -1.0)) / 2


def test_the_muons_lifetime_in_flight_is_baileys() -> None:
    """Target: muons in the CERN ring at gamma = 29.33 live 64.419(58) microseconds (mu+) and 64.368(29) (mu-),
    special relativity holding to 2e-3 at 95 per cent (Bailey et al., Nature 268, 301, 1977): the package's lens
    dilates the PDG's rest lifetime (2.1969811 microseconds) by its own gamma at the ring's speed. Reached."""
    g = PB.value("bailey_gamma")
    beta = math.sqrt(1 - 1 / g ** 2)
    tau0 = PM.value("S004T").value * 1e6
    tau = _gamma_of_the_lens(beta) * tau0
    for key in ("bailey_tau_muplus_flight", "bailey_tau_muminus_flight"):
        r = PB.row(key)
        assert abs(tau / r.value - 1) < PB.limit("bailey_sr_agreement"), (key, tau, r.value)


def test_ives_stilwell_is_botermanns() -> None:
    """Target: the forward and backward Doppler shifts of ions at beta = 0.338 multiply to the rest frequency squared,
    nu_a nu_p / nu_0^2 = 1, to |alpha-hat| <= 2.0e-8 (Botermann et al., PRL 113, 120405, 2014; the Robertson-
    Mansouri-Sexl alpha-hat, nu_a nu_p / nu_0^2 = 1 + 2 alpha-hat beta^2). Reached: the package's lens gives one."""
    from physics.observer.matter.thermo import moving
    beta = PB.value("botermann_beta")
    product = moving.doppler(beta, 1.0) * moving.doppler(beta, -1.0)
    alpha_hat = (product - 1) / (2 * beta ** 2)
    assert abs(alpha_hat) <= PB.limit("botermann_alpha_hat"), alpha_hat


def test_the_clock_shift_at_33_cm_is_chous() -> None:
    """Target: an aluminium-ion clock raised by 33 cm runs fast by (4.1 +- 1.6) e-17 (Chou, Hume, Rosenband, Wineland,
    Science 329, 1630, 2010), predicted g h/c^2 = 3.6e-17 with g = 9.80 m/s^2. From the package's clock,
    N^2 = 1 - 2M/R (observer.spacetime.gravity.schwarzschild_clock_squared, exact in fractions), read through
    modem.translation.redshift, with M/R^2 = g/c^2 at the lower clock. Reached within the measured error."""
    from physics.modem import translation
    from physics.observer.spacetime import gravity
    h = Fraction(PB.value("chou_height"))
    R = h * 10 ** 7                                     # the field's radius: any R >> h, the shift is g h/c^2 to h/R
    M = Fraction(PB.value("chou_g")) * R * R / Fraction(_c()) ** 2
    one_plus_z_sq = translation.redshift(gravity.schwarzschild_clock_squared(M, R),
                                         gravity.schwarzschild_clock_squared(M, R + h))
    z = float(one_plus_z_sq - 1) / 2
    r = PB.row("chou_shift_33cm")
    assert abs(z - r.value) < SIGMAS * r.err_plus, (z, r.value)


def test_gravity_is_an_inverse_square_with_no_yukawa_term_above_38_microns() -> None:
    """Target: no gravitational-strength Yukawa term (|alpha| = 1) with a range above 38.6 micrometres (Lee,
    Adelberger, Cook, Fleischer, Heckel, PRL 124, 101101, 2020). Reached: at E12 (three directions of space) the
    Green's function falls as a pure power, r^-(d-2) = r^-1, with no length in it (observer.spacetime.higher.green_falloff), so
    the Yukawa strength is zero at every range above the link."""
    from physics.observer.spacetime import higher, net
    g = higher.green_falloff(higher.space_dim(12))
    assert g["kind"] == "power" and g["exponent"] == 1 and g["force_exponent"] == 2
    yukawa_range_m = 0.0 if g["kind"] == "power" else float("inf")
    assert yukawa_range_m < PB.limit("lee_yukawa_lambda_alpha1")
    green, _ = net.green_table(128)
    assert all(abs(r * green[r, 0, 0] - 1.0) < 1.0 / (r * r) for r in (12, 20, 28))


def test_gravitational_waves_see_four_dimensions() -> None:
    """Target: GW170817's amplitude against its electromagnetic distance gives D = 4.02 (+0.07 -0.10) spacetime
    dimensions with the SH0ES H0 and 3.98 (+0.07 -0.09) with Planck's (Pardo, Fishbach, Holz, Spergel, JCAP 07 (2018)
    048). Reached: E12's complement of E8 has d = 3 directions of space and one of time (observer.spacetime.higher.space_dim)."""
    from physics.observer.spacetime import higher
    D = higher.space_dim(12) + 1
    for key in ("pardo_D_shoes", "pardo_D_planck"):
        r = PB.row(key)
        assert r.value - r.err_minus <= D <= r.value + r.err_plus, (key, D)


def test_a_turn_above_e9_keeps_every_distance() -> None:
    """Guard (CRY-583, run 1642): the turn of the diagram on E10 to E13 stretches by lambda_n > 1 but is an isometry of
    the diagram's form, C^T A C = A (C acting on the roots' coefficients), so a cascade of turns alone changes no distance between places and gives no
    e-folds: inflation would need places rescaled (the candidate is tested in test_first_cascade)."""
    from physics.math.e8 import series
    for n in range(10, 14):
        A, C = series.cartan(n), series.coxeter_element(n)
        assert np.allclose(C.T @ A @ C, A), n
        assert max(abs(np.linalg.eigvals(C))) > 1 + 1e-3, n


def main() -> int:
    return run_module(globals())


if __name__ == "__main__":
    raise SystemExit(main())

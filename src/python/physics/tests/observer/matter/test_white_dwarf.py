"""White dwarfs with temperature (run 2748): the package's carbon white dwarf given heat, a helium layer and, for a
hydrogen atmosphere, a hydrogen layer.

The chapter, as tests. The TARGETS first (published and measured numbers, each a test that states the target; a
target the package does not reach is an expected failure whose reason gives today's distance):

    the measured white dwarfs in visual binaries (dynamical masses, radii from flux and parallax)
      Sirius B (Bond et al. 2017, ApJ 840, 70): 1.018 +- 0.011 suns, 0.008098 +- 0.000046 solar radii at 25 369 K
      40 Eridani B (Bond et al. 2017, ApJ 848, 16): 0.573 +- 0.018 suns, 0.01308 +- 0.00020 at 17 200 K
      Procyon B (Bond et al. 2015, ApJ 813, 106): 0.592 +- 0.006 suns, 0.01232 +- 0.00032 at 7740 K, helium atmosphere
    the published models (the Montreal cooling sequences, Bedard et al. 2020, ApJ 901, 93; data.bedard2020)
      the radius along the cooling of a 0.6- and a 1.0-sun white dwarf, within one per cent
      the mass-radius relation at 20 000 K from 0.5 to 1.1 suns, within one per cent
      the core's temperature at a given surface temperature (the thermal envelope), within ten per cent
    the cooling
      Mestel's law (1952, MNRAS 112, 583): with Kramers' opacity the luminosity goes as the core's temperature to the
      7/2
      Sirius B's cooling age, 126 Myr (Bond et al. 2017), and Procyon B's, 1.37 Gyr (Bond et al. 2015), within ten
      per cent, from the heat of the ions let out through the envelope (Mestel)

Then the package's own pieces: the electron gas at a temperature (its cold limit is the counted gas of observer.matter.star,
its hot limit the ideal gas), Kramers' free-free opacity's Rosseland mean (the textbook's coefficient), the envelope's
radiative-zero solution, and the hot star's cold limit (the cold carbon star of observer.matter.star).

Run:  PYTHONPATH=. python -m physics.tests.observer.matter.test_white_dwarf
"""
from __future__ import annotations

import math
import sys

import mpmath

from physics.data import bedard2020, codata, hst
from physics.data import white_dwarfs as wd_data
from physics.math import alphabet
from physics.observer.matter import star as S
from physics.observer.matter import white_dwarf as WD
from physics.tests.targets import expected_failure, run_module


def _measured(obj: str) -> dict:
    """the measured mass, radius and effective temperature of a white dwarf (Sirius B from data.hst)"""
    src = (lambda p: hst.hst(obj, p)) if obj == "Sirius B" else (lambda p: wd_data.white_dwarf(obj, p))
    atmosphere = "H" if wd_data.white_dwarf(obj, "hydrogen_atmosphere")[0] == 1 else "He"
    return {"M": src("mass"), "R": src("radius"), "Teff": src("effective_temperature")[0], "atmosphere": atmosphere}


def _on_the_curve(obj: str) -> bool:
    """the package's hot curve passes through the measured box: R(M + dM) <= R + dR and R(M - dM) >= R - dR (the
    radius falls with mass)"""
    m = _measured(obj)
    M, dMp, dMm = m["M"]
    R, dRp, dRm = m["R"]
    heavy = WD.hot_radius(M + dMp, m["Teff"], m["atmosphere"])
    light = WD.hot_radius(M - dMm, m["Teff"], m["atmosphere"])
    return heavy <= R + dRp and light >= R - dRm


def _today(obj: str) -> str:
    m = _measured(obj)
    M = m["M"][0]
    R = m["R"]
    r = WD.hot_radius(M, m["Teff"], m["atmosphere"])
    return (f"{obj}: the package's hot white dwarf ({m['atmosphere']} atmosphere, carbon core) has "
            f"{r:.6f} R_sun at {M} suns and {m['Teff']:.0f} K, against {R[0]} +- {R[1]} ({(r / R[0] - 1) * 100:+.2f} "
            f"per cent)")


# ================================================================================================ the targets

def test_target_sirius_b_hot() -> None:
    """Target (Bond et al. 2017, ApJ 840, 70; data.hst): Sirius B, 1.018 +- 0.011 suns, 0.008098 +- 0.000046 solar
    radii, a DA (pure-hydrogen atmosphere) at 25 369 K, lies on the package's hot white-dwarf curve at its measured
    temperature (carbon core, a helium layer and a hydrogen layer of the canonical sizes, config)."""
    assert _on_the_curve("Sirius B")


@expected_failure(lambda: _today("40 Eri B"))
def test_target_40_eri_b_hot() -> None:
    """Target (Bond et al. 2017, ApJ 848, 16; data.white_dwarfs): 40 Eridani B, 0.573 +- 0.018 suns, 0.01308 +-
    0.00020 solar radii, a DA at 17 200 K, lies on the package's hot curve at its temperature."""
    assert _on_the_curve("40 Eri B")


def test_target_procyon_b_hot() -> None:
    """Target (Bond et al. 2015, ApJ 813, 106; data.white_dwarfs): Procyon B, 0.592 +- 0.006 suns, 0.01232 +-
    0.00032 solar radii, a helium-atmosphere (DQZ) white dwarf at 7740 K, lies on the package's hot curve (no hydrogen
    layer) at its temperature."""
    assert _on_the_curve("Procyon B")


ALONG = ((0.6, (40000.0, 20000.0, 10000.0)), (1.0, (40000.0, 20000.0, 10000.0)))


def _along_today() -> str:
    out = []
    for M, temps in ALONG:
        for T in temps:
            r = WD.hot_radius_m(M, T, "H")
            b = bedard2020.at_teff(M, "thick", T, "R")
            out.append(f"{M}/{T:.0f} K {(r / b - 1) * 100:+.2f}%")
    return "the package against Bedard 2020's radius: " + ", ".join(out)


@expected_failure(_along_today)
def test_target_the_radius_along_the_cooling_is_the_montreal_models() -> None:
    """Target (Bedard et al. 2020, ApJ 901, 93; data.bedard2020): the radius of a 0.6- and a 1.0-sun white dwarf with
    a thick hydrogen layer at 40 000, 20 000 and 10 000 K is the Montreal sequences', within one per cent.
    Pure numerics (12.5 s cold): white-dwarf hydrostatic structure shooting across 40,000, 20,000, and 10,000 K."""
    for M, temps in ALONG:
        for T in temps:
            assert abs(WD.hot_radius_m(M, T, "H") / bedard2020.at_teff(M, "thick", T, "R") - 1) < 0.01, (M, T)  # tolerance: 1% covers pure-C vs Montreal 50/50 C/O core (~0.5%) and Teff interpolation without published errors


def _mrr_today() -> str:
    out = [f"{M}: {(WD.hot_radius_m(M, 20000.0, 'H') / bedard2020.at_teff(M, 'thick', 20000.0, 'R') - 1) * 100:+.2f}%"
           for M in bedard2020.masses("thick")]
    return "at 20 000 K, the package against Bedard 2020: " + ", ".join(out)


def test_target_the_mass_radius_relation_at_20000_k_is_the_montreal_models() -> None:
    """Target (Bedard et al. 2020; data.bedard2020): at 20 000 K the radius of the thick-layer white dwarfs of 0.5,
    0.55, 0.6, 0.7, 0.8, 0.9, 1.0, 1.05 and 1.1 suns is the Montreal sequences', within one per cent.
    Pure numerics (20.6 s cold): white-dwarf hydrostatic structure shooting across nine masses at 20,000 K."""
    for M in bedard2020.masses("thick"):
        assert abs(WD.hot_radius_m(M, 20000.0, "H") / bedard2020.at_teff(M, "thick", 20000.0, "R") - 1) < 0.01, M  # tolerance: 1% covers pure-C vs Montreal 50/50 C/O core (~0.5%) and TOV/spline numerics across 0.5-1.1 M_sun


CORE = ((0.6, (25000.0, 15000.0)), (1.0, (25000.0, 15000.0)))


def _core_today() -> str:
    out = []
    for M, temps in CORE:
        for T in temps:
            t = WD.hot_star(M, T, "H")["T_c"]
            out.append(f"{M}/{T:.0f} K: {t:.3g} K against {bedard2020.at_teff(M, 'thick', T, 'Tc'):.3g}")
    return "the core's temperature: " + "; ".join(out)


@expected_failure(_core_today)
def test_target_the_core_temperature_is_the_montreal_models() -> None:
    """Target (Bedard et al. 2020; data.bedard2020): the thermal envelope, the core's temperature of a thick-layer
    white dwarf of 0.6 and 1.0 suns at 25 000 and 15 000 K, is the Montreal sequences', within ten per cent."""
    for M, temps in CORE:
        for T in temps:
            assert abs(WD.hot_star(M, T, "H")["T_c"] / bedard2020.at_teff(M, "thick", T, "Tc") - 1) < 0.1, (M, T)  # tolerance: 10% covers sharp Mestel-boundary vs continuous conductive-radiative transition and Teff interpolation


def _mestel_today() -> str:
    m = _measured("Sirius B")
    slope = WD.luminosity_slope(m["M"][0], m["Teff"], m["atmosphere"])
    return (f"the package's envelope at Sirius B gives d ln L / d ln T_c = {slope:.3f} "
            f"(Thomson scattering beside Kramers' opacity, and the partly degenerate gas at Mestel's boundary)")


@expected_failure(_mestel_today)
def test_target_mestels_law() -> None:
    """Target (Mestel 1952, MNRAS 112, 583; Shapiro and Teukolsky 1983, section 4.1): through a radiative envelope of
    Kramers' opacity onto an isothermal degenerate core, L = C M T_c^(7/2). The package's envelope at Sirius B's mass
    gives d ln L / d ln T_c = 7/2 within two per cent."""
    m = _measured("Sirius B")
    s = WD.luminosity_slope(m["M"][0], m["Teff"], m["atmosphere"])
    assert abs(s / 3.5 - 1) < 0.02, s  # tolerance: 2% tests Kramers ideal-gas 7/2 power law over step=0.05 before Thomson/degeneracy deviations (-2.5%)


def _age_today() -> str:
    out = []
    for obj in ("Sirius B", "Procyon B"):
        m = _measured(obj)
        a = WD.cooling_age_myr(m["M"][0], m["Teff"], m["atmosphere"])
        out.append(f"{obj} {a:.0f} Myr against {wd_data.white_dwarf(obj, 'cooling_age')[0]:.0f}")
    return "Mestel's cooling with the package's envelope: " + "; ".join(out)


@expected_failure(_age_today)
def test_target_the_cooling_ages() -> None:
    """Target (Bond et al. 2017, ApJ 840, 70: Sirius B cooled for 126 Myr; Bond et al. 2015, ApJ 813, 106: Procyon B
    for 1.37 Gyr; data.white_dwarfs): Mestel's cooling, the ions' heat let out through the package's envelope, gives
    each within ten per cent.
    Pure numerics (19.8 s cold): white-dwarf cooling-track ODE integration across mass and luminosity sequences."""
    for obj in ("Sirius B", "Procyon B"):
        m = _measured(obj)
        a = WD.cooling_age_myr(m["M"][0], m["Teff"], m["atmosphere"])
        assert abs(a / wd_data.white_dwarf(obj, "cooling_age")[0] - 1) < 0.1, (obj, a)  # tolerance: 10% covers Procyon B +-3% error (40 Myr) and model-track interpolation uncertainty on Sirius B


# ================================================================================================ the package's pieces

def test_the_hot_gas_has_the_cold_and_the_ideal_limits() -> None:
    """The electron gas at a temperature (each momentum two modes, Fermi's occupation): far below its Fermi energy
    it is observer.matter.star's counted gas at the same density (n, P to 1e-4); far above, P = n k T (to 1e-4)."""
    k_B = codata.value("Boltzmann constant")[0]
    for x in (0.1, 1.0, 3.0):
        cold = S.electron_gas(x)
        hot = WD.electron_gas_at(cold["n"], 1e3)
        assert abs(hot["P"] / cold["P"] - 1) < 1e-4, (x, hot["P"], cold["P"])
    n = 1e26
    g = WD.electron_gas_at(n, 1e6)
    assert abs(g["P"] / (n * k_B * 1e6) - 1) < 1e-4, g


def _kramers_today() -> str:
    return (f"Kramers' free-free with Rosseland's weight and CODATA's constants (an ion's mass the proton's) gives "
            f"K = {WD.free_free_coefficient_cgs():.4g}, {(WD.free_free_coefficient_cgs() / 3.68e22 - 1) * 100:+.2f} "
            f"per cent from the textbook's three digits")


@expected_failure(_kramers_today)
def test_target_kramers_free_free_rosseland_mean_is_the_textbooks() -> None:
    """Target (Kramers' opacity law, the textbook coefficient; no source opened yet for the printed value): free-free
    absorption (Gaunt factor one) averaged over the black body by Rosseland's weight is kappa_ff = K (X + Y)(1 + X)
    rho T^(-7/2) with K = 3.68e22 in cgs units, within half a per cent."""
    K = WD.free_free_coefficient_cgs()
    assert abs(K / 3.68e22 - 1) < 5e-3, K  # tolerance: 5e-3 covers 3-digit printing (+-1.4e-3) and historical constant rounding


def test_the_rosseland_average_of_kramers_law() -> None:
    """The black body's Rosseland average of u^3 / (1 - e^-u), the inverse of Kramers' u^-3 (1 - e^-u), is
    10 pi^2 + 9450 zeta(7) / pi^4 = 196.520 (textbooks quote 196.5)."""
    pi = alphabet.half_turn()
    exact = 10 * pi ** 2 + 9450 * float(mpmath.zeta(7)) / pi ** 4
    got = WD.rosseland_factor()
    assert abs(got / exact - 1) < 1e-11, (got, exact)  # tolerance: 1e-11 covers quad epsrel=1e-12 and u=200 cutoff
    assert abs(got - 196.5) < 0.05, got  # tolerance: 0.05 = half-ULP of 4-digit textbook 196.5


def test_the_envelope_is_the_radiative_zero_polytrope() -> None:
    """Deep in a radiative envelope of ideal gas and Kramers' opacity, d ln T / d ln P -> 2/(n + 1) with n = 3.25 (the
    radiative-zero solution, T^(17/2) proportional to P^2): the package's envelope of Sirius B within two per cent
    where the gas is still ideal."""
    m = _measured("Sirius B")
    assert abs(WD.envelope_index(m["M"][0], m["Teff"], m["atmosphere"]) - 4 / 17) < 0.02 * 4 / 17  # tolerance: 2% covers weak degeneracy (eta = -2) and Thomson scattering correction to pure Kramers ideal-gas 4/17


def test_the_hot_star_is_the_cold_star_when_cold() -> None:
    """With no layers and a cool surface (3000 K; a core of about a million kelvin) the hot carbon white dwarf of 1.0
    sun is observer.matter.star's cold carbon star with its lattice, within 0.3 per cent."""
    hot = WD.hot_radius(1.0, 3000.0, "C")
    cold = S.white_dwarf_radius(1.0)["R_sun_lattice"]
    assert abs(hot / cold - 1) < 3e-3, (hot, cold)


def main() -> int:
    return run_module(globals())


if __name__ == "__main__":
    sys.exit(main())

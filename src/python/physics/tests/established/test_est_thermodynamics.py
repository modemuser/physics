"""Established physics targets for Chapter 15 (Thermodynamics).

**TEST-DRIVEN PHYSICS. Every run, every brief, every agent, no exception:**
**1. The test list comes FIRST, as the chapter: the published and measured TARGETS, each a test that states the target.**
**2. Run it, see it RED. Then write the physics in the package until it turns green.**
**3. A target not reached stays an EXPECTED FAILURE (tests/targets.py) stating the target. Never a passing test that asserts the miss. It turns green, and its mark goes, when the target is reached.**
**4. Every brief to an agent opens with these four lines, copied verbatim.**
"""
from __future__ import annotations

import importlib
import math
import sys

from physics.data import codata
from physics.math import alphabet
from physics.tests.targets import expected_failure, run_module


def _absent(module: str, lacks: str) -> str:
    try:
        importlib.import_module(module)
        return f"{module} exists but does not reach the target: {lacks}"
    except ImportError:
        return f"{module} does not exist: {lacks}"


@expected_failure(_absent("physics.observer.matter.thermo.laws", "no derived first/second laws or fundamental thermodynamic identity from walk counting"))
def test_target_H_178_thermodynamic_laws() -> None:
    """Target (Clausius 1865, doi:10.1002/andp.18652010702): first and second laws of thermodynamics from
    walk counting: Clausius entropy production delta S >= 0 for irreversible closed evolution and dE = T dS - P dV."""
    from physics.observer.matter.thermo import laws  # type: ignore[attr-defined]
    procs = laws.sample_processes()
    assert len(procs) >= 2 and any(p.delta_s_total > 0 for p in procs)
    for p in procs:
        assert p.delta_s_total >= 0.0
        rhs = p.temperature_k * p.delta_s - p.pressure_pa * p.delta_v
        assert abs(p.delta_e - rhs) <= 1e-9 * max(1.0, abs(p.delta_e), abs(rhs))


@expected_failure(_absent("physics.observer.matter.thermo.blackbody", "no dynamical Planck blackbody distribution derived from walk photon equilibrium"))
def test_target_H_179_planck_blackbody_spectrum() -> None:
    """Target (Planck 1901, doi:10.1002/andp.19013090310): equilibrium spectral radiance B_nu(T) with
    2 h nu^3 / c^2 / (exp(h nu / k_B T) - 1) across thermal frequencies without putting in the Boltzmann factor."""
    from physics.observer.matter.thermo import blackbody  # type: ignore[attr-defined]
    h, _, _ = codata.value("Planck constant")
    c, _, _ = codata.value("speed of light in vacuum")
    kb, _, _ = codata.value("Boltzmann constant")
    for temp_k in (2.725, 10.0, 300.0, 5772.0):
        for x in (0.5, 1.5, 3.0, 6.0):
            nu = x * kb * temp_k / h
            want = 2.0 * h * (nu ** 3) / (c ** 2) / (math.exp(x) - 1.0)
            pred = blackbody.spectral_radiance(nu=nu, temperature_k=temp_k)
            # tolerance: 1e-6 allows numerical mode-occupation / finite-volume convergence of walk photon equilibrium
            assert abs(pred / want - 1.0) < 1e-6, (temp_k, x, pred, want)


@expected_failure(_absent("physics.observer.matter.thermo.blackbody", "depends on Planck spectrum (H-179) to fix Stefan-Boltzmann and Wien displacement constants"))
def test_target_H_180_stefan_boltzmann_wien_limits() -> None:
    """Target (Boltzmann 1884, doi:10.1002/andp.18842580616; Wien 1893): integrated flux M = sigma T^4 and
    peak frequency nu_max / T matching CODATA constants within relative uncertainty."""
    from physics.observer.matter.thermo import blackbody  # type: ignore[attr-defined]
    sigma_obs, _, _ = codata.value("Stefan-Boltzmann constant")
    wien_nu_obs, _, _ = codata.value("Wien frequency displacement law constant")
    sigma_pred = blackbody.stefan_boltzmann_constant()
    wien_pred = blackbody.wien_frequency_constant()
    # tolerance: 1e-6 allows numerical spectrum-integration / peak-finding convergence (CODATA printed cutoff is ~2e-10 relative)
    assert abs(sigma_pred - sigma_obs) / sigma_obs < 1e-6
    assert abs(wien_pred - wien_nu_obs) / wien_nu_obs < 1e-6


@expected_failure(_absent("physics.observer.matter.thermo.landauer", "no closed heat-bath bit-erasure dynamics proving Q >= k_B T ln 2"))
def test_target_H_027_landauer_bound() -> None:
    """Target (Landauer 1961, doi:10.1147/rd.53.0183; Berut et al. 2012, doi:10.1038/nature10872): erasing n
    bits dissipates at least n k_B T ln 2 of heat into the environment."""
    from physics.observer.matter.thermo import landauer  # type: ignore[attr-defined]
    for n_bits in (1, 2, 4, 8):
        assert landauer.erasure_heat_per_kt(bits=n_bits) >= n_bits * math.log(2.0), n_bits


@expected_failure(_absent("physics.observer.matter.thermo.statistics", "no thermal grand-canonical Bose-Einstein and Fermi-Dirac distributions from walk counting"))
def test_target_H_181_quantum_statistics_distributions() -> None:
    """Target (Bose 1924, doi:10.1007/BF01327326; Fermi 1926, doi:10.1007/BF01400221): Bose-Einstein and
    Fermi-Dirac mean mode occupations 1 / (exp((E - mu)/(k_B T)) -/+ 1) derived from walk multiplicity."""
    from physics.observer.matter.thermo import statistics  # type: ignore[attr-defined]
    for x in (0.1, 0.5, 1.0, 2.5, 5.0):
        # tolerance: 1e-9 allows grand-canonical walk-multiplicity summation / float64 rounding
        assert abs(statistics.bose_occupation(x=x) - 1.0 / (math.exp(x) - 1.0)) < 1e-9, x
    for x in (-3.0, -1.0, -0.2, 0.0, 0.5, 1.0, 3.0):
        # tolerance: 1e-9 allows grand-canonical walk-multiplicity summation / float64 rounding
        assert abs(statistics.fermi_occupation(x=x) - 1.0 / (math.exp(x) + 1.0)) < 1e-9, x


@expected_failure(_absent("physics.observer.matter.thermo.response", "no dynamical linear-response Callen-Welton fluctuation-dissipation theorem"))
def test_target_H_182_fluctuation_dissipation_theorem() -> None:
    """Target (Callen & Welton 1951, doi:10.1103/PhysRev.83.34): linear response dissipation Im chi(omega) is fixed
    by the equilibrium noise power spectrum S(omega) coth(hbar omega / 2 k_B T) without putting in thermal equilibrium."""
    from physics.observer.matter.thermo import response  # type: ignore[attr-defined]
    hbar, _, _ = codata.value("reduced Planck constant")
    kb, _, _ = codata.value("Boltzmann constant")
    for temp_k in (1.0, 10.0, 300.0):
        for omega in (1e10, 1e12, 1e13):
            im_chi = response.susceptibility_imag(omega=omega, temperature_k=temp_k)
            noise = response.noise_power(omega=omega, temperature_k=temp_k)
            want = hbar * im_chi / math.tanh(hbar * omega / (2.0 * kb * temp_k))
            # tolerance: 1e-9 allows linear-response spectrum / float64 rounding
            assert im_chi > 0.0 and abs(noise / want - 1.0) < 1e-9, (omega, temp_k, noise, want)


# ---- the bit as the base unit (run 2769, 16 Dec: "If we can use a bit as a base unit, it's much better than
# temperature"). Entropy is counted in bits; temperature is derived, an energy per bit, eps = k_B T ln 2 (Landauer's
# energy of one bit). The textbook laws keep their published forms: each is checked against its SI form, k_B and the
# kelvin put back by S_SI = k_B ln 2 S_bits and T = eps / (k_B ln 2).

def _rel(a: float, b: float) -> float:
    return abs(a / b - 1)


def test_target_boltzmann_entropy_in_bits() -> None:
    """Target (Boltzmann 1877; Planck 1901: S = k_B ln W): in bits S = log2 W for explicit microstate counts
    W = 2^k, W = 6, W = 10^23, and k_B ln 2 S_bits = k_B ln W."""
    from physics.data import codata
    from physics.observer.matter.thermo import bits
    kb = codata.value("Boltzmann constant")[0]
    for k in (0, 1, 8, 20, 76):
        assert bits.boltzmann_entropy(2 ** k) == float(k), k
    for w in (6.0, 1e23):
        assert bits.boltzmann_entropy(w) == math.log2(w), w
        assert _rel(kb * math.log(2.0) * bits.boltzmann_entropy(w), kb * math.log(w)) < 1e-15, w
    assert abs(bits.boltzmann_entropy(6.0) - (bits.boltzmann_entropy(2.0) + bits.boltzmann_entropy(3.0))) < 1e-15


def test_target_landauer_bound_in_bits() -> None:
    """Target (Landauer 1961, doi:10.1147/rd.53.0183): erasing one bit costs at least k_B T ln 2; in bits the energy
    per bit IS the temperature, eps, so erasing n bits costs n eps (at 300 K eps = 2.87e-21 J, checked against CODATA k_B)."""
    from physics.data import codata
    from physics.observer.matter.thermo import bits
    eps_codata = codata.value("Boltzmann constant")[0] * 300.0 * math.log(2.0)
    eps = bits.energy_per_bit(300.0)
    # tolerance: 1e-15 allows IEEE-754 float64 rounding (k_B is exact in CODATA 2022)
    assert _rel(eps, eps_codata) < 1e-15 and 2.87e-21 < eps < 2.88e-21
    assert bits.landauer_heat(1, eps_codata) == eps_codata and bits.landauer_heat(5, eps_codata) == 5 * eps_codata
    # tolerance: 1e-15 allows IEEE-754 float64 rounding in kelvin conversion
    assert _rel(bits.kelvin(eps_codata), 300.0) < 1e-15


def test_target_stefan_boltzmann_in_bits() -> None:
    """Target (Stefan 1879, Boltzmann 1884; CODATA 2022 sigma = 5.670374419e-8 W m^-2 K^-4): j = sigma T^4 with
    sigma = pi^2 k_B^4 / (60 hbar^3 c^2). In bits j = sigma_bits eps^4, sigma_bits = pi^2 / (60 hbar^3 c^2 (ln 2)^4):
    no k_B; with eps = k_B T ln 2 it is CODATA's sigma."""
    from physics.data import codata
    from physics.observer.matter.thermo import bits
    sigma, dsigma, _ = codata.value("Stefan-Boltzmann constant")
    for t in (300.0, 5772.0):                                         # room probe and IAU 2015 nominal solar T_eff
        j_bits = bits.stefan_boltzmann_flux(bits.energy_per_bit(t))
        # tolerance: CODATA 10-digit printed truncation cutoff (1e-17, ~1.8e-10 relative) and 1e-12 relative float64 rounding
        assert abs(j_bits / t ** 4 - sigma) <= max(dsigma, codata.cut_off("Stefan-Boltzmann constant"), 1e-12 * sigma), (t, j_bits / t ** 4, sigma)


def test_target_bekenstein_hawking_entropy_in_bits() -> None:
    """Target (Bekenstein 1973, doi:10.1103/PhysRevD.7.2333; Hawking 1975): S = k_B A / (4 l_P^2) = 4 pi k_B (M / m_P)^2.
    In bits S = S_SI / (k_B ln 2), for 2e30 kg (about the Sun) 1.5e77 bits, checked against CODATA h, G, c, k_B,
    CODATA Planck mass, and M^2 scaling."""
    from physics.data import codata
    from physics.observer.matter.thermo import bits
    m = 2e30                                                           # about a solar mass in kg, only a probe value
    g = codata.value("Newtonian constant of gravitation")[0]
    c = codata.value("speed of light in vacuum")[0]
    hbar = codata.value("Planck constant")[0] / alphabet.turn()
    kb = codata.value("Boltzmann constant")[0]
    r_s = 2 * g * m / c ** 2
    s_si = kb * 4 * math.pi * r_s ** 2 * c ** 3 / (4 * g * hbar)     # the paper's pi
    s_pred = bits.bekenstein_hawking_entropy(m)
    assert _rel(s_pred, s_si / (kb * math.log(2.0))) < 1e-12
    assert 1.4e77 < s_pred < 1.6e77
    m_p, dm_p, _ = codata.value("Planck mass")
    s_ref_mp = 4.0 * alphabet.half_turn() * (m / m_p) ** 2 / math.log(2.0)
    # tolerance: 3 sigma propagated from CODATA Planck mass uncertainty
    assert _rel(s_pred, s_ref_mp) <= 3.0 * (2.0 * dm_p / m_p)
    # tolerance: 1e-15 allows IEEE-754 float64 rounding on exact M^2 scaling
    assert _rel(bits.bekenstein_hawking_entropy(2.0 * m), 4.0 * s_pred) < 1e-15


def test_target_hawking_temperature_in_bits() -> None:
    """Target (Hawking 1974, doi:10.1038/248030a0): T_H = hbar c^3 / (8 pi G M k_B). In bits eps_H = k_B T_H ln 2,
    and Smarr's eps_H S_bits = M c^2 / 2, the ln 2 cancelling."""
    from physics.data import codata
    from physics.observer.matter.thermo import bits
    m = 2e30                                                           # about a solar mass in kg, only a probe value
    g = codata.value("Newtonian constant of gravitation")[0]
    c = codata.value("speed of light in vacuum")[0]
    hbar = codata.value("Planck constant")[0] / alphabet.turn()
    kb = codata.value("Boltzmann constant")[0]
    assert _rel(bits.kelvin(bits.hawking_energy_per_bit(m)), hbar * c ** 3 / (8 * math.pi * g * m * kb)) < 1e-12     # the paper's pi
    m_p, dm_p, _ = codata.value("Planck mass")
    t_p, dt_p, _ = codata.value("Planck temperature")
    t_h_ref = m_p * t_p / (8.0 * alphabet.half_turn() * m)
    eps_ref = kb * math.log(2.0) * t_h_ref
    rel_unc = math.hypot(dm_p / m_p, dt_p / t_p)
    assert _rel(bits.hawking_energy_per_bit(m), eps_ref) <= 3.0 * rel_unc
    # tolerance: 1e-15 allows IEEE-754 float64 rounding in kelvin conversion
    assert _rel(bits.kelvin(eps_ref), t_h_ref) < 1e-15
    # tolerance: 1e-12 allows IEEE-754 float64 rounding across hbar, G, c, pi, ln 2 in Smarr identity (actual ~4.4e-16)
    assert _rel(bits.hawking_energy_per_bit(m) * bits.bekenstein_hawking_entropy(m), m * c ** 2 / 2) < 1e-12


def test_target_ideal_gas_in_bits() -> None:
    """Target (Clapeyron 1834; CODATA 2022: R = N_A k_B = 8.314462618 J mol^-1 K^-1, molar volume 22.41396954 L at
    273.15 K and 101.325 kPa): p V = N k_B T. In bits p V = N eps / ln 2: one mole at 273.15 K in CODATA's molar
    volume is at 101.325 kPa (to ten digits)."""
    from physics.data import codata
    from physics.observer.matter.thermo import bits
    n_a = codata.value("Avogadro constant")[0]
    r = codata.value("molar gas constant")[0]
    v_m = codata.value("molar volume of ideal gas (273.15 K, 101.325 kPa)")[0]
    p = bits.ideal_gas_pressure(n_a, v_m, bits.energy_per_bit(273.15))
    assert _rel(p, 101325.0) < 1e-9 and _rel(p, r * 273.15 / v_m) < 1e-9, p

def main() -> int:
    return run_module(globals())


if __name__ == "__main__":
    sys.exit(main())

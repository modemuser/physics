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
    assert laws.clausius_entropy_production() >= 0
    assert laws.fundamental_identity_residual() == 0


@expected_failure(_absent("physics.observer.matter.thermo.blackbody", "no dynamical Planck blackbody distribution derived from walk photon equilibrium"))
def test_target_H_179_planck_blackbody_spectrum() -> None:
    """Target (Planck 1901, doi:10.1002/andp.19013090310): equilibrium spectral radiance B_nu(T) with
    2 h nu^3 / c^2 / (exp(h nu / k_B T) - 1) across thermal frequencies without putting in the Boltzmann factor."""
    from physics.observer.matter.thermo import blackbody  # type: ignore[attr-defined]
    assert blackbody.spectral_residual(temperature_k=10.0) < 1e-6


@expected_failure(_absent("physics.observer.matter.thermo.blackbody", "depends on Planck spectrum (H-179) to fix Stefan-Boltzmann and Wien displacement constants"))
def test_target_H_180_stefan_boltzmann_wien_limits() -> None:
    """Target (Boltzmann 1884, doi:10.1002/andp.18842580616; Wien 1893): integrated flux M = sigma T^4 and
    peak frequency nu_max / T matching CODATA constants within relative uncertainty."""
    from physics.observer.matter.thermo import blackbody  # type: ignore[attr-defined]
    sigma_obs, _, _ = codata.value("Stefan-Boltzmann constant")
    wien_nu_obs, _, _ = codata.value("Wien frequency displacement law constant")
    sigma_pred = blackbody.stefan_boltzmann_constant()
    wien_pred = blackbody.wien_frequency_constant()
    assert abs(sigma_pred - sigma_obs) / sigma_obs < 1e-6
    assert abs(wien_pred - wien_nu_obs) / wien_nu_obs < 1e-6


@expected_failure(_absent("physics.observer.matter.thermo.landauer", "no closed heat-bath bit-erasure dynamics proving Q >= k_B T ln 2"))
def test_target_H_027_landauer_bound() -> None:
    """Target (Landauer 1961, doi:10.1147/rd.53.0183; Berut et al. 2012, doi:10.1038/nature10872): erasing one
    bit dissipates at least k_B T ln 2 of heat into the environment."""
    from physics.observer.matter.thermo import landauer  # type: ignore[attr-defined]
    assert landauer.erasure_heat_per_kt(bits=1) >= math.log(2.0)


@expected_failure(_absent("physics.observer.matter.thermo.statistics", "no thermal grand-canonical Bose-Einstein and Fermi-Dirac distributions from walk counting"))
def test_target_H_181_quantum_statistics_distributions() -> None:
    """Target (Bose 1924, doi:10.1007/BF01327326; Fermi 1926, doi:10.1007/BF01400221): Bose-Einstein and
    Fermi-Dirac mean mode occupations 1 / (exp((E - mu)/(k_B T)) -/+ 1) derived from walk multiplicity."""
    from physics.observer.matter.thermo import statistics  # type: ignore[attr-defined]
    assert abs(statistics.bose_occupation(x=1.0) - 1.0 / (math.e - 1.0)) < 1e-9
    assert abs(statistics.fermi_occupation(x=1.0) - 1.0 / (math.e + 1.0)) < 1e-9


@expected_failure(_absent("physics.observer.matter.thermo.response", "no dynamical linear-response Callen-Welton fluctuation-dissipation theorem"))
def test_target_H_182_fluctuation_dissipation_theorem() -> None:
    """Target (Callen & Welton 1951, doi:10.1103/PhysRev.83.34): linear response dissipation Im chi(omega) is fixed
    by the equilibrium noise power spectrum S(omega) coth(hbar omega / 2 k_B T) without putting in thermal equilibrium."""
    from physics.observer.matter.thermo import response  # type: ignore[attr-defined]
    assert response.fdt_residual(omega=1.0, temperature_k=1.0) < 1e-9


def main() -> int:
    return run_module(globals())


if __name__ == "__main__":
    sys.exit(main())

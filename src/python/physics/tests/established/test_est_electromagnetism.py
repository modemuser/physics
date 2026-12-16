"""Established physics targets for Chapter 18 (Electromagnetism and light).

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

from physics.math import alphabet
from physics.data import codata
from physics.tests.targets import expected_failure, run_module


def _absent(module: str, lacks: str) -> str:
    try:
        importlib.import_module(module)
        return f"{module} exists but does not reach the target: {lacks}"
    except ImportError:
        return f"{module} does not exist: {lacks}"


@expected_failure(_absent("physics.observer.light.maxwell", "no dynamical 3+1 Maxwell U(1) gauge dynamics derived from counts"))
def test_target_H_193_maxwell_equations() -> None:
    """Target (Maxwell 1865, doi:10.1098/rstl.1865.0008): dynamical 3+1 classical Maxwell equations
    div E = rho / eps0, curl B - d_t E / c^2 = mu0 J derived from discrete U(1) link dynamics."""
    from physics.observer.light import maxwell  # type: ignore[attr-defined]
    assert maxwell.field_equations_residual() == 0


@expected_failure(_absent("physics.observer.light.maxwell", "depends on dynamical Maxwell equations (H-193); observer.atoms.field currently puts 1/r in statically"))
def test_target_H_194_coulomb_static_limit() -> None:
    """Target (Coulomb 1785; Maxwell 1865 static limit): Gauss's law / Coulomb 1/r^2 static electrostatic
    field E(r) = q r_hat / (4 pi eps0 r^2) emerging as the static limit of Maxwell dynamics (H-193)."""
    from physics.observer.light import maxwell  # type: ignore[attr-defined]
    assert abs(maxwell.coulomb_exponent(distance=10.0) + 2.0) < 1e-6


@expected_failure(_absent("physics.observer.light.lorentz_force", "no dynamical coupled walker Lorentz force dp/dt = q(E + v x B)"))
def test_target_H_195_lorentz_force_law() -> None:
    """Target (Maxwell 1865 / Lorentz 1895): relativistic Lorentz force dp/dt = q (E + v x B) on a
    charged walker coupled to dynamical gauge links."""
    from physics.observer.light import lorentz_force  # type: ignore[attr-defined]
    assert lorentz_force.equation_residual() < 1e-9


@expected_failure(_absent("physics.observer.light.larmor", "free walkers in an external field cannot radiate (H-088/CRY-666)"))
def test_target_H_088_larmor_radiation() -> None:
    """Target (Larmor 1897, doi:10.1080/14786449708621095): accelerated charge radiates energy flux at
    Larmor rate P = (2/3) q^2 a^2 (Gaussian units, c = 1) into dynamical EM modes."""
    from physics.observer.light import larmor  # type: ignore[attr-defined]
    pred = larmor.radiated_power(charge=1.0, acceleration=1.0)
    assert abs(pred - 2.0 / 3.0) < 1e-6


@expected_failure(_absent("physics.observer.light.compton", "no dynamical photon-electron QED Compton / Klein-Nishina scattering"))
def test_target_H_196_compton_klein_nishina() -> None:
    """Target (Compton 1923, doi:10.1103/PhysRev.21.483; Klein-Nishina 1929, doi:10.1007/BF01366453):
    Compton wavelength shift h/(m_e c) (1 - cos theta) matching CODATA Compton wavelength and full
    Klein-Nishina differential cross section."""
    from physics.observer.light import compton  # type: ignore[attr-defined]
    lam_c, unc, _ = codata.value("Compton wavelength")
    pred_lam = compton.compton_wavelength_m()
    assert abs(pred_lam - lam_c) <= 3.0 * unc
    assert compton.klein_nishina_residual() < 1e-6


@expected_failure(_absent("physics.observer.light.compton", "depends on Klein-Nishina scattering (H-196) to take the low-energy Thomson limit"))
def test_target_H_197_thomson_scattering_limit() -> None:
    """Target (Thomson 1906; Klein-Nishina omega -> 0 limit): low-energy photon scattering total
    cross section reduces to CODATA Thomson cross section sigma_T."""
    from physics.observer.light import compton  # type: ignore[attr-defined]
    sigma_t, unc, _ = codata.value("Thomson cross section")
    pred = compton.thomson_limit_cross_section_m2()
    assert abs(pred - sigma_t) <= 3.0 * unc


@expected_failure(_absent("physics.observer.light.casimir", "no regularized vacuum mode sum on dynamical EM fields between boundaries"))
def test_target_H_198_casimir_vacuum_force() -> None:
    """Target (Casimir 1948; Mohideen & Roy 1998, doi:10.1103/PhysRevLett.81.4549): vacuum zero-point
    pressure between conducting rasters F/A = -pi^2 hbar c / (240 d^4)."""
    from physics.observer.light import casimir  # type: ignore[attr-defined]
    prefactor = -(alphabet.half_turn() ** 2) / (2 * math.factorial(5))
    assert abs(casimir.dimensionless_pressure_prefactor() - prefactor) < 1e-6


def main() -> int:
    return run_module(globals())


if __name__ == "__main__":
    sys.exit(main())

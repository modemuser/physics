"""Established physics targets for Chapter 17 (Quantum mechanics: the walk).

**TEST-DRIVEN PHYSICS. Every run, every brief, every agent, no exception:**
**1. The test list comes FIRST, as the chapter: the published and measured TARGETS, each a test that states the target.**
**2. Run it, see it RED. Then write the physics in the package until it turns green.**
**3. A target not reached stays an EXPECTED FAILURE (tests/targets.py) stating the target. Never a passing test that asserts the miss. It turns green, and its mark goes, when the target is reached.**
**4. Every brief to an agent opens with these four lines, copied verbatim.**
"""
from __future__ import annotations

import importlib
import sys

from physics.tests.targets import expected_failure, run_module


def _absent(module: str, lacks: str) -> str:
    try:
        importlib.import_module(module)
        return f"{module} exists but does not reach the target: {lacks}"
    except ImportError:
        return f"{module} does not exist: {lacks}"


@expected_failure(_absent("physics.observer.quantum.schrodinger", "no general Schrodinger slow limit with external potentials from the Dirac walk"))
def test_target_H_188_schrodinger_slow_limit() -> None:
    """Target (Schrodinger 1926, doi:10.1002/andp.19263840404): non-relativistic Schrodinger evolution
    i hbar d_t psi = (-hbar^2 nabla^2 / (2 m) + V) psi as the slow long-wavelength limit of the Dirac walk (H-065)."""
    from physics.observer.quantum import schrodinger  # type: ignore[attr-defined]
    assert schrodinger.slow_limit_residual(mass=1.0) < 1e-6


@expected_failure(_absent("physics.observer.quantum.commutation", "no dynamical canonical operator algebra proving [x, p] = i hbar on walk states"))
def test_target_H_189_commutation_uncertainty() -> None:
    """Target (Born-Jordan 1925, doi:10.1007/BF01328531; Heisenberg 1927, doi:10.1007/BF01397280;
    Robertson 1929, doi:10.1103/PhysRev.34.163): canonical [x, p] = i hbar and uncertainty product >= hbar/2."""
    from physics.observer.quantum import commutation  # type: ignore[attr-defined]
    assert commutation.canonical_commutator_residual() < 1e-9
    assert commutation.uncertainty_product_over_hbar() >= 0.5


@expected_failure(_absent("physics.observer.quantum.schrodinger", "depends on Schrodinger evolution (H-188) to derive Ehrenfest expectation laws"))
def test_target_H_190_ehrenfest_theorem_limit() -> None:
    """Target (Ehrenfest 1927, doi:10.1007/BF01329203): classical expectation-value law d<p>/dt = -<grad V>
    derived as the packet-center limit of Schrodinger evolution (H-188)."""
    from physics.observer.quantum import schrodinger  # type: ignore[attr-defined]
    assert schrodinger.ehrenfest_residual() < 1e-6


@expected_failure(_absent("physics.observer.quantum.aharonov_bohm", "no gauge-invariant topological flux phase on a dynamical walk"))
def test_target_H_191_aharonov_bohm_phase() -> None:
    """Target (Aharonov & Bohm 1959, doi:10.1103/PhysRev.115.485): gauge-invariant phase shift
    Delta phi = q Phi_B / hbar around a field-free solenoid on the gauged walk."""
    from physics.observer.quantum import aharonov_bohm  # type: ignore[attr-defined]
    assert abs(aharonov_bohm.phase_per_flux(flux=1.0) - 1.0) < 1e-9


@expected_failure(_absent("physics.observer.quantum.path_integral", "discrete walk sum gives Feynman-Kac / lattice propagator in observer.atoms.walkers, not continuum action path integral"))
def test_target_H_192_feynman_path_integral() -> None:
    """Target (Feynman 1948, doi:10.1103/RevModPhys.20.367): continuum propagator recovered from discrete
    sum over walk paths weighted by exp(i S / hbar) without putting in continuum quantum action."""
    from physics.observer.quantum import path_integral  # type: ignore[attr-defined]
    assert path_integral.continuum_propagator_residual() < 1e-6


@expected_failure(_absent("physics.observer.quantum.hom", "composite photon dip visibility V depends on unresolved boson exchange / composite pair choice (H-130/CRY-2044)"))
def test_target_H_130_hong_ou_mandel_dip() -> None:
    """Target (Hong, Ou, Mandel 1987, doi:10.1103/PhysRevLett.59.2044): two indistinguishable photons at a
    50:50 beam splitter give unit dip visibility V = 1 and zero coincidence probability P_c = 0 dynamically."""
    from physics.observer.quantum import hom  # type: ignore[attr-defined]
    assert abs(hom.dip_visibility() - 1.0) < 1e-6
    assert abs(hom.coincidence_probability()) < 1e-6


def main() -> int:
    return run_module(globals())


if __name__ == "__main__":
    sys.exit(main())

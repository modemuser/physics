"""Established physics targets for Chapter 17 (Quantum mechanics: the walk).

**TEST-DRIVEN PHYSICS. Every run, every brief, every agent, no exception:**
**1. The test list comes FIRST, as the chapter: the published and measured TARGETS, each a test that states the target.**
**2. Run it, see it RED. Then write the physics in the package until it turns green.**
**3. A target not reached stays an EXPECTED FAILURE (tests/targets.py) stating the target. Never a passing test that asserts the miss. It turns green, and its mark goes, when the target is reached.**
**4. Every brief to an agent opens with these four lines, copied verbatim.**
"""
from __future__ import annotations

import cmath
import importlib
import sys

from physics.math import alphabet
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
    import numpy as np
    for mass in (0.5, 1.0, 2.5):
        s = schrodinger.slow_limit_sample(mass=mass)
        lhs = alphabet.i() * s.hbar * np.asarray(s.dt_psi, dtype=complex)
        rhs = -(s.hbar ** 2) / (2.0 * mass) * np.asarray(s.lap_psi, dtype=complex) + np.asarray(s.potential) * np.asarray(s.psi, dtype=complex)
        # tolerance: 1e-6 allows finite-step / long-wavelength O((k a)^2) discretization residual in the slow walk limit
        assert float(np.max(np.abs(lhs - rhs))) < 1e-6, mass


@expected_failure(_absent("physics.observer.quantum.commutation", "no dynamical canonical operator algebra proving [x, p] = i hbar on walk states"))
def test_target_H_189_commutation_uncertainty() -> None:
    """Target (Born-Jordan 1925, doi:10.1007/BF01328531; Heisenberg 1927, doi:10.1007/BF01397280;
    Robertson 1929, doi:10.1103/PhysRev.34.163): canonical [x, p] = i hbar and uncertainty product >= hbar/2."""
    from physics.observer.quantum import commutation  # type: ignore[attr-defined]
    import numpy as np
    x_op = commutation.position_operator()
    p_op = commutation.momentum_operator()
    hbar = commutation.hbar()
    states = commutation.test_states()
    assert len(states) >= 2
    for psi in states:
        psi_arr = np.asarray(psi, dtype=complex)
        comm = np.asarray(x_op(p_op(psi_arr)), dtype=complex) - np.asarray(p_op(x_op(psi_arr)), dtype=complex)
        # tolerance: 1e-9 allows numerical operator / float64 rounding on walk states
        assert float(np.max(np.abs(comm - alphabet.i() * hbar * psi_arr))) < 1e-9
        assert commutation.uncertainty_product_over_hbar(psi_arr) >= 0.5


@expected_failure(_absent("physics.observer.quantum.schrodinger", "depends on Schrodinger evolution (H-188) to derive Ehrenfest expectation laws"))
def test_target_H_190_ehrenfest_theorem_limit() -> None:
    """Target (Ehrenfest 1927, doi:10.1007/BF01329203): classical expectation-value law d<p>/dt = -<grad V>
    derived as the packet-center limit of Schrodinger evolution (H-188)."""
    from physics.observer.quantum import schrodinger  # type: ignore[attr-defined]
    samples = schrodinger.ehrenfest_samples()
    assert len(samples) >= 2
    for s in samples:
        # tolerance: 1e-6 allows wavepacket-width / discrete time-step truncation in the Ehrenfest limit
        assert abs(s.d_exp_p_dt - (-s.exp_grad_v)) < 1e-6
        assert abs(s.d_exp_x_dt - s.exp_p / s.mass) < 1e-6


@expected_failure(_absent("physics.observer.quantum.aharonov_bohm", "no gauge-invariant topological flux phase on a dynamical walk"))
def test_target_H_191_aharonov_bohm_phase() -> None:
    """Target (Aharonov & Bohm 1959, doi:10.1103/PhysRev.115.485): gauge-invariant phase shift
    Delta phi = q Phi_B / hbar around a field-free solenoid on the gauged walk."""
    from physics.observer.quantum import aharonov_bohm  # type: ignore[attr-defined]
    for flux in (0.25, 0.5, 1.0, 2.5, -1.7):
        # tolerance: 1e-9 allows numerical path-phase / float64 rounding around the solenoid
        assert abs(aharonov_bohm.phase_per_flux(flux=flux) - 1.0) < 1e-9, flux


@expected_failure(_absent("physics.observer.quantum.path_integral", "discrete walk sum gives Feynman-Kac / lattice propagator in observer.atoms.walkers, not continuum action path integral"))
def test_target_H_192_feynman_path_integral() -> None:
    """Target (Feynman 1948, doi:10.1103/RevModPhys.20.367): continuum propagator recovered from discrete
    sum over walk paths weighted by exp(i S / hbar) without putting in continuum quantum action."""
    from physics.observer.quantum import path_integral  # type: ignore[attr-defined]
    hbar = path_integral.hbar()
    for x_a, x_b, t, mass in ((0.0, 0.0, 1.0, 1.0), (0.0, 0.5, 1.2, 1.0), (-0.3, 0.4, 0.8, 2.0)):
        want = cmath.sqrt(mass / (alphabet.turn() * alphabet.i() * hbar * t)) * cmath.exp(
            alphabet.i() * mass * ((x_b - x_a) ** 2) / (2.0 * hbar * t)
        )
        pred = path_integral.discrete_propagator(x_a=x_a, x_b=x_b, t=t, mass=mass)
        # tolerance: 1e-6 allows discrete-lattice time-slicing convergence error against the continuum propagator
        assert abs(pred - want) < 1e-6 * abs(want), (x_a, x_b, t, mass, pred, want)


@expected_failure(_absent("physics.observer.quantum.hom", "composite photon dip visibility V depends on unresolved boson exchange / composite pair choice (H-130/CRY-2044)"))
def test_target_H_130_hong_ou_mandel_dip() -> None:
    """Target (Hong, Ou, Mandel 1987, doi:10.1103/PhysRevLett.59.2044): two indistinguishable photons at a
    50:50 beam splitter give unit dip visibility V = 1 and zero coincidence probability P_c = 0 dynamically."""
    from physics.observer.quantum import hom  # type: ignore[attr-defined]
    # tolerance: 1e-6 allows numerical wavepacket overlap / beam-splitter evolution rounding
    assert abs(hom.dip_visibility() - 1.0) < 1e-6
    assert abs(hom.coincidence_probability()) < 1e-6


def main() -> int:
    return run_module(globals())


if __name__ == "__main__":
    sys.exit(main())

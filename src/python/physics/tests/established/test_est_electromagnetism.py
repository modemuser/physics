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
    eps0, _, _ = codata.value("vacuum electric permittivity")
    mu0, _, _ = codata.value("vacuum mag. permeability")
    c, _, _ = codata.value("speed of light in vacuum")
    samples = maxwell.probe_fields()
    assert len(samples) >= 2 and any(s.rho != 0.0 and any(j != 0.0 for j in s.j) for s in samples)
    for s in samples:
        assert abs(s.div_e - s.rho / eps0) <= 1e-9 * max(1.0, abs(s.rho / eps0))
        assert abs(s.div_b) < 1e-9
        for i in range(3):
            assert abs(s.curl_e[i] + s.d_t_b[i]) < 1e-9
            lhs = s.curl_b[i] - s.d_t_e[i] / (c * c)
            rhs = mu0 * s.j[i]
            assert abs(lhs - rhs) <= 1e-9 * max(1.0, abs(rhs))


@expected_failure(_absent("physics.observer.light.maxwell", "depends on dynamical Maxwell equations (H-193); observer.atoms.field currently puts 1/r in statically"))
def test_target_H_194_coulomb_static_limit() -> None:
    """Target (Coulomb 1785; Maxwell 1865 static limit): Gauss's law / Coulomb 1/r^2 static electrostatic
    field E(r) = q r_hat / (4 pi eps0 r^2) emerging as the static limit of Maxwell dynamics (H-193)."""
    from physics.observer.light import maxwell  # type: ignore[attr-defined]
    eps0, _, _ = codata.value("vacuum electric permittivity")
    for r in (5.0, 10.0, 20.0, 50.0):
        # tolerance: 1e-6 allows discrete-lattice / continuum-limit solver residual at finite r
        assert abs(maxwell.coulomb_exponent(distance=r) + 2.0) < 1e-6, r
        for q in (1.0, -2.5):
            want = q / (2.0 * alphabet.turn() * eps0 * r * r)
            pred = maxwell.static_electric_field(charge=q, distance=r)
            # tolerance: 1e-6 allows discrete-lattice / continuum-limit solver residual at finite r
            assert abs(pred / want - 1.0) < 1e-6, (q, r, pred, want)


@expected_failure(_absent("physics.observer.light.lorentz_force", "no dynamical coupled walker Lorentz force dp/dt = q(E + v x B)"))
def test_target_H_195_lorentz_force_law() -> None:
    """Target (Maxwell 1865 / Lorentz 1895): relativistic Lorentz force dp/dt = q (E + v x B) on a
    charged walker coupled to dynamical gauge links."""
    from physics.observer.light import lorentz_force  # type: ignore[attr-defined]
    cases = (
        (1.0, (0.3, 0.0, 0.0), (0.5, -0.2, 0.1), (0.0, 0.4, -0.3)),
        (-2.0, (0.1, -0.2, 0.3), (-0.4, 0.3, 0.2), (0.5, -0.1, 0.2)),
    )
    for q, v, e_f, b_f in cases:
        v_cross_b = (
            v[1] * b_f[2] - v[2] * b_f[1],
            v[2] * b_f[0] - v[0] * b_f[2],
            v[0] * b_f[1] - v[1] * b_f[0],
        )
        want = tuple(q * (e_f[i] + v_cross_b[i]) for i in range(3))
        pred = lorentz_force.momentum_rate(charge=q, velocity=v, e_field=e_f, b_field=b_f)
        # tolerance: 1e-9 allows numerical step / float64 rounding in coupled walker momentum rate
        assert all(abs(pred[i] - want[i]) < 1e-9 for i in range(3)), (q, pred, want)


@expected_failure(_absent("physics.observer.light.larmor", "free walkers in an external field cannot radiate (H-088/CRY-666)"))
def test_target_H_088_larmor_radiation() -> None:
    """Target (Larmor 1897, doi:10.1080/14786449708621095): accelerated charge radiates energy flux at
    Larmor rate P = (2/3) q^2 a^2 (Gaussian units, c = 1) into dynamical EM modes."""
    from physics.observer.light import larmor  # type: ignore[attr-defined]
    for q, a in ((1.0, 1.0), (2.0, 1.0), (1.0, 3.0), (0.5, 2.5), (-1.5, 2.0)):
        want = (2.0 / 3.0) * q * q * a * a
        pred = larmor.radiated_power(charge=q, acceleration=a)
        # tolerance: 1e-6 allows numerical far-field flux integration / discrete mode-sum rounding
        assert abs(pred - want) < 1e-6 * max(1.0, want), (q, a, pred, want)


@expected_failure(_absent("physics.observer.light.compton", "no dynamical photon-electron QED Compton / Klein-Nishina scattering"))
def test_target_H_196_compton_klein_nishina() -> None:
    """Target (Compton 1923, doi:10.1103/PhysRev.21.483; Klein-Nishina 1929, doi:10.1007/BF01366453):
    Compton wavelength shift h/(m_e c) (1 - cos theta) matching CODATA Compton wavelength and full
    Klein-Nishina differential cross section."""
    from physics.observer.light import compton  # type: ignore[attr-defined]
    lam_c, unc, _ = codata.value("Compton wavelength")
    r_e, _, _ = codata.value("classical electron radius")
    m_e_mev, _, _ = codata.value("electron mass energy equivalent in MeV")
    pred_lam = compton.compton_wavelength_m()
    assert abs(pred_lam - lam_c) <= 3.0 * unc
    turn = alphabet.turn()
    for theta in (0.0, turn / 12.0, turn / 4.0, turn / 3.0, turn / 2.0):
        # tolerance: 1e-6 allows numerical scattering/kinematic evaluation error (far above CODATA ~3e-10 relative uncertainty)
        assert abs(compton.wavelength_shift_m(theta=theta) - lam_c * (1.0 - math.cos(theta))) <= 1e-6 * lam_c
        for e_mev in (0.05, 0.511, 2.0):
            ratio = 1.0 / (1.0 + (e_mev / m_e_mev) * (1.0 - math.cos(theta)))
            want_ds = 0.5 * (r_e ** 2) * (ratio ** 2) * (ratio + 1.0 / ratio - math.sin(theta) ** 2)
            pred_ds = compton.differential_cross_section_m2(energy_mev=e_mev, theta=theta)
            # tolerance: 1e-6 allows numerical QED scattering evaluation error (far above CODATA ~5e-10 relative uncertainty)
            assert abs(pred_ds / want_ds - 1.0) < 1e-6, (e_mev, theta, pred_ds, want_ds)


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
    # tolerance: 1e-6 allows numerical vacuum mode-sum regularization / cutoff convergence error
    assert abs(casimir.dimensionless_pressure_prefactor() - prefactor) < 1e-6


def main() -> int:
    return run_module(globals())


if __name__ == "__main__":
    sys.exit(main())

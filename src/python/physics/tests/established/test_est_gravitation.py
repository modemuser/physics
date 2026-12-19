"""Established physics targets for Chapter 14 (Gravitation).

**TEST-DRIVEN PHYSICS. Every run, every brief, every agent, no exception:**
**1. The test list comes FIRST, as the chapter: the published and measured TARGETS, each a test that states the target.**
**2. Run it, see it RED. Then write the physics in the package until it turns green.**
**3. A target not reached stays an EXPECTED FAILURE (tests/targets.py) stating the target. Never a passing test that asserts the miss. It turns green, and its mark goes, when the target is reached.**
**4. Every brief to an agent opens with these four lines, copied verbatim.**
"""
from __future__ import annotations

from fractions import Fraction
import importlib
import math
import sys

from physics.math import alphabet
from physics.data import gwtc
from physics.observer.spacetime import gravity
from physics.tests.targets import expected_failure, run_module


def _absent(module: str, lacks: str) -> str:
    try:
        importlib.import_module(module)
        return f"{module} exists but does not reach the target: {lacks}"
    except ImportError:
        return f"{module} does not exist: {lacks}"


@expected_failure(_absent("physics.observer.spacetime.einstein", "no dynamical metric field equation G_{mu nu} = 8 pi G T_{mu nu} derived from the discrete construction"))
def test_target_H_173_einstein_field_equations() -> None:
    """Target (Einstein 1916, doi:10.1002/andp.19163540702): full nonlinear Einstein field equations
    G_{mu nu} = 8 pi G T_{mu nu} derived from the discrete construction without putting in GR dynamics."""
    from physics.observer.spacetime import einstein  # type: ignore[attr-defined]
    sol = einstein.probe_solution()
    assert any(abs(sol.ricci_tensor[mu][nu]) > 1e-6 for mu in range(4) for nu in range(4))
    for mu in range(4):
        for nu in range(4):
            g_ein = sol.ricci_tensor[mu][nu] - 0.5 * sol.ricci_scalar * sol.metric[mu][nu]
            rhs = 4.0 * alphabet.turn() * sol.g_newton * sol.stress_energy[mu][nu]
            assert abs(g_ein - rhs) <= 1e-9 * max(1.0, abs(rhs)), (mu, nu, g_ein, rhs)


def test_target_H_174_newton_inverse_square_limit() -> None:
    """Target (Newton 1687; Einstein 1916 limit): in the weak-field slow limit rho >> M, the clock gradient
    static_acceleration(M, rho) reproduces Newton's 1/rho^2 inverse-square law."""
    for mass in (Fraction(1), Fraction(3), Fraction(7, 2)):
        errs = []
        for scale in (10 ** 4, 10 ** 5, 10 ** 6):
            far = mass * scale
            acc = gravity.static_acceleration(mass, far)
            ratio = acc * far * far / mass
            err = abs(ratio - 1)
            # tolerance: exact post-Newtonian correction 1 - (1 + M/(2 rho))^-2 < M/rho = 1/scale
            assert err < Fraction(1, scale), (mass, scale, err)
            errs.append(err)
        assert errs[-1] < errs[0]


def test_target_H_175_kepler_third_law_limit() -> None:
    """Target (Kepler 1619 / Newton 1687 limit): circular-orbit specific angular momentum squared
    L^2 = M R^2 / (R - 3M) approaches Newton's Keplerian L^2 = M R (omega^2 R^3 = M) at large radius R >> M."""
    for mass in (Fraction(1), Fraction(2), Fraction(5, 2)):
        errs = []
        for scale in (10 ** 4, 10 ** 5, 10 ** 6):
            radius = mass * scale
            l_sq = gravity.circular_angular_momentum_sq(mass, radius)
            n_sq = gravity.schwarzschild_clock_squared(mass, radius)
            omega_sq = (n_sq * l_sq / (radius ** 4)) / (1 + l_sq / (radius ** 2))
            assert omega_sq * (radius ** 3) == mass
            err = abs(l_sq / (mass * radius) - 1)
            # tolerance: exact GR shift 3M/(R - 3M) = 3/(scale - 3) < 4/scale for scale >= 12
            assert err < Fraction(4, scale), (mass, scale, err)
            errs.append(err)
        assert errs[-1] < errs[0]


@expected_failure(_absent("physics.observer.spacetime.kerr", "Kerr rotating geometry is only checked when put in (kerr_newman), not derived from counts"))
def test_target_H_176_kerr_rotating_black_hole() -> None:
    """Target (Kerr 1963, doi:10.1103/PhysRevLett.11.237; Bardeen-Press-Teukolsky 1972, doi:10.1086/151796):
    axisymmetric rotating Kerr black-hole metric and spin-dependent ISCO radius derived from counts (not put in)."""
    from physics.observer.spacetime import kerr  # type: ignore[attr-defined]
    for a in (-0.9, -0.5, 0.0, 0.5, 0.9, 0.99):
        z1 = 1.0 + ((1.0 - a * a) ** (1.0 / 3.0)) * ((1.0 + a) ** (1.0 / 3.0) + (1.0 - a) ** (1.0 / 3.0))
        z2 = math.sqrt(3.0 * a * a + z1 * z1)
        sgn = -1.0 if a < 0.0 else 1.0
        want_isco = 3.0 + z2 - sgn * math.sqrt((3.0 - z1) * (3.0 + z1 + 2.0 * z2))
        # tolerance: 1e-6 allows numerical root-finding / effective-potential extremum precision for ISCO radius
        assert abs(kerr.isco_radius(a=a) - want_isco) < 1e-6, (a, want_isco)
    turn = alphabet.turn()
    for a in (0.5, 0.9):
        for r in (4.0, 10.0):
            for theta in (turn / 8.0, turn / 4.0):
                sigma = r * r + (a * math.cos(theta)) ** 2
                s2 = math.sin(theta) ** 2
                g = kerr.metric(r=r, theta=theta, m=1.0, a=a)
                # tolerance: 1e-9 allows float64 rounding on Boyer-Lindquist Kerr metric components
                assert abs(g["tt"] - (-(1.0 - 2.0 * r / sigma))) < 1e-9
                assert abs(g["tphi"] - (-2.0 * a * r * s2 / sigma)) < 1e-9
                assert abs(g["phiphi"] - ((r * r + a * a + 2.0 * a * a * r * s2 / sigma) * s2)) < 1e-9


@expected_failure(_absent("physics.observer.spacetime.gw_remnants", "no binary black hole merger remnant prediction from the discrete dynamics"))
def test_target_H_177_gwtc1_remnants_table() -> None:
    """Target (LIGO/Virgo GWTC-1, Abbott et al., PRX 9 031040, 2019, doi:10.1103/PhysRevX.9.031040): merger remnant
    masses, spins, and redshifts matching the GW150914 GWTC-1 Table III rows with max |delta| / sigma <= 2."""
    from physics.observer.spacetime import gw_remnants  # type: ignore[attr-defined]
    params = ("final_mass_source", "final_spin", "redshift")
    devs = []
    for p in params:
        val, err_p, err_m = gwtc.gw("GW150914", p)
        pred = gw_remnants.predict("GW150914", p)
        devs.append(abs(pred - val) / max(err_p, err_m))
    assert max(devs) <= 2.0


def main() -> int:
    return run_module(globals())


if __name__ == "__main__":
    sys.exit(main())

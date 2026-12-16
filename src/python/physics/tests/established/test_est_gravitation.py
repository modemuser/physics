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
import sys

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
    assert einstein.field_equation_residual() == 0


def test_target_H_174_newton_inverse_square_limit() -> None:
    """Target (Newton 1687; Einstein 1916 limit): in the weak-field slow limit rho >> M, the clock gradient
    static_acceleration(M, rho) reproduces Newton's 1/rho^2 inverse-square law."""
    mass = Fraction(1)
    far = Fraction(10) ** 4
    acc = gravity.static_acceleration(mass, far)
    ratio = acc * far * far / mass
    assert abs(ratio - 1) < Fraction(1, 10 ** 3)


def test_target_H_175_kepler_third_law_limit() -> None:
    """Target (Kepler 1619 / Newton 1687 limit): circular-orbit specific angular momentum squared
    L^2 = M R^2 / (R - 3M) approaches Newton's Keplerian L^2 = M R (omega^2 R^3 = M) at large radius R >> M."""
    mass = Fraction(1)
    radius = Fraction(10) ** 4
    l_sq = gravity.circular_angular_momentum_sq(mass, radius)
    assert abs(l_sq / (mass * radius) - 1) < Fraction(1, 10 ** 3)


@expected_failure(_absent("physics.observer.spacetime.kerr", "Kerr rotating geometry is only checked when put in (kerr_newman), not derived from counts"))
def test_target_H_176_kerr_rotating_black_hole() -> None:
    """Target (Kerr 1963, doi:10.1103/PhysRevLett.11.237; Bardeen-Press-Teukolsky 1972, doi:10.1086/151796):
    axisymmetric rotating Kerr black-hole metric and spin-dependent ISCO radius derived from counts (not put in)."""
    from physics.observer.spacetime import kerr  # type: ignore[attr-defined]
    assert abs(kerr.isco_radius(a=0.0) - 6.0) < 1e-6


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

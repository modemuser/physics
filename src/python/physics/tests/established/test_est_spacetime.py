"""Established physics targets for Chapter 6 (Spacetime: E10 to E12).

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

import sympy as sp

from physics.modem import projection
from physics.observer.spacetime import kinematics as Kn
from physics.tests.targets import expected_failure, run_module


def _absent(module: str, lacks: str) -> str:
    try:
        importlib.import_module(module)
        return f"{module} exists but does not reach the target: {lacks}"
    except ImportError:
        return f"{module} does not exist: {lacks}"


@expected_failure(_absent("physics.observer.spacetime.lorentz", "boosts are proved along one axis only; no 3+1 SO+(3,1) group or rotations on the walk's states"))
def test_target_H_163_full_lorentz_group() -> None:
    """Target (Einstein 1905, doi:10.1002/andp.19053221004): the full 3+1 proper orthochronous Lorentz group
    SO+(3,1) on the walk's states (rotations and non-collinear boosts composing with Wigner rotation)."""
    from physics.observer.spacetime import lorentz  # type: ignore[attr-defined]
    b1 = lorentz.boost((0.3, 0.0, 0.0))
    b2 = lorentz.boost((0.0, 0.4, 0.0))
    comp = b2 @ b1
    assert lorentz.is_lorentz(comp) and not lorentz.is_pure_boost(comp)


def test_target_H_164_galilean_limit() -> None:
    """Target (Einstein 1905, doi:10.1002/andp.19053221004): Galilean velocity addition and absolute time in the
    v/c -> 0 limit of relativistic kinematics (projection rapidity addition and Poincare -> Galilei contraction)."""
    eps = 1e-4
    u1, u2 = 2.0 * eps, 3.0 * eps
    u_sum = math.tanh(projection.phi_of_u(u1) + projection.phi_of_u(u2))
    assert abs((u_sum - (u1 + u2)) / (-(u1 + u2) * u1 * u2) - 1.0) < 1e-5
    assert abs(float(projection.clock(eps)) - 1.0) < 3 * eps
    c = sp.symbols("c", positive=True)
    gal = Kn.table(*[sp.limit(v, c, sp.oo) for v in Kn.physical(c, sp.oo, 1)])
    assert Kn.jacobi_defects(gal) == [] and Kn.centre_dim(gal) == 0


@expected_failure(_absent("physics.observer.spacetime.lorentz", "no 3+1 non-collinear boost composition gives Thomas precession"))
def test_target_H_165_thomas_precession() -> None:
    """Target (Nature 117, 514, 1926, doi:10.1038/117514a0): Thomas precession rate omega_T = (gamma - 1)(v x a)/v^2 from
    non-collinear boosts in SO+(3,1)."""
    from physics.observer.spacetime import lorentz  # type: ignore[attr-defined]
    v = (0.6, 0.0, 0.0)
    a = (0.0, 0.1, 0.0)
    gamma = 1.0 / math.sqrt(1.0 - 0.36)
    want = (gamma - 1.0) * (0.6 * 0.1) / 0.36
    assert abs(lorentz.thomas_precession(v, a)[2] - want) < 1e-12


def main() -> int:
    return run_module(globals())


if __name__ == "__main__":
    sys.exit(main())

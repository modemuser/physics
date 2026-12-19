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

import numpy as np
import sympy as sp

from physics.math import alphabet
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
    eta = np.diag([1.0, -1.0, -1.0, -1.0])

    def _check_so_plus(m: np.ndarray) -> None:
        assert float(np.max(np.abs(m.T @ eta @ m - eta))) < 1e-12
        assert abs(float(np.linalg.det(m)) - 1.0) < 1e-12
        assert float(m[0, 0]) >= 1.0 - 1e-12
        assert lorentz.is_lorentz(m)

    turn = alphabet.turn()
    rots = [lorentz.rotation(axis, turn / d) for axis, d in (((1.0, 0.0, 0.0), 5.0), ((0.0, 1.0, 0.0), 6.0), ((0.0, 0.0, 1.0), 7.0))]
    for r in rots:
        _check_so_plus(r)
        assert abs(float(r[0, 0]) - 1.0) < 1e-12
    _check_so_plus(rots[1] @ rots[0])
    assert abs(float((rots[1] @ rots[0])[0, 0]) - 1.0) < 1e-12
    for v1, v2 in (((0.3, 0.0, 0.0), (0.0, 0.4, 0.0)), ((0.3, 0.1, -0.2), (-0.1, 0.4, 0.25))):
        comp = lorentz.boost(v2) @ lorentz.boost(v1)
        _check_so_plus(comp)
        assert float(np.max(np.abs(comp - comp.T))) > 1e-3
        assert not lorentz.is_pure_boost(comp)


def test_target_H_164_galilean_limit() -> None:
    """Target (Einstein 1905, doi:10.1002/andp.19053221004): Galilean velocity addition and absolute time in the
    v/c -> 0 limit of relativistic kinematics (projection rapidity addition and Poincare -> Galilei contraction)."""
    clk_errs = []
    for eps in (1e-2, 1e-3, 1e-4, 1e-5):
        u1, u2 = 2.0 * eps, 3.0 * eps
        u_sum = math.tanh(projection.phi_of_u(u1) + projection.phi_of_u(u2))
        # tolerance: exact relativistic correction is -u1 u2 / (1 + u1 u2) = O(eps^2) (< 10 eps^2), with 1e-6 floor for float64 cancellation at eps=1e-5
        assert abs((u_sum - (u1 + u2)) / (-(u1 + u2) * u1 * u2) - 1.0) < max(10.0 * eps ** 2, 1e-6), eps
        clk_err = abs(float(projection.clock(eps)) - 1.0)
        # tolerance: exact clock shift |N(eps) - 1| = 2 eps / (1 + eps) < 3 eps
        assert clk_err < 3.0 * eps, eps
        clk_errs.append(clk_err)
    assert clk_errs[-1] < clk_errs[0]
    c = sp.symbols("c", positive=True)
    gal = Kn.table(*[sp.limit(v, c, sp.oo) for v in Kn.physical(c, sp.oo, 1)])
    assert Kn.jacobi_defects(gal) == [] and Kn.centre_dim(gal) == 0


@expected_failure(_absent("physics.observer.spacetime.lorentz", "no 3+1 non-collinear boost composition gives Thomas precession"))
def test_target_H_165_thomas_precession() -> None:
    """Target (Nature 117, 514, 1926, doi:10.1038/117514a0): Thomas precession rate omega_T = (gamma - 1)(v x a)/v^2 from
    non-collinear boosts in SO+(3,1)."""
    from physics.observer.spacetime import lorentz  # type: ignore[attr-defined]
    for v, a in (
        ((0.6, 0.0, 0.0), (0.0, 0.1, 0.0)),
        ((0.3, 0.2, -0.1), (0.05, 0.1, 0.07)),
        ((0.4, 0.0, 0.0), (0.1, 0.0, 0.0)),
    ):
        v2 = sum(x * x for x in v)
        gamma = 1.0 / math.sqrt(1.0 - v2)
        v_cross_a = (
            v[1] * a[2] - v[2] * a[1],
            v[2] * a[0] - v[0] * a[2],
            v[0] * a[1] - v[1] * a[0],
        )
        want = tuple((gamma - 1.0) * c / v2 for c in v_cross_a)
        pred = lorentz.thomas_precession(v, a)
        # tolerance: 1e-12 allows float64 rounding in SO+(3,1) boost-composition extraction
        assert all(abs(pred[i] - want[i]) < 1e-12 for i in range(3)), (v, a, pred, want)


def main() -> int:
    return run_module(globals())


if __name__ == "__main__":
    sys.exit(main())

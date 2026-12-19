"""The sum over ways with the observer's phases (observer.spacetime.ways, run 2444). Experiments."""
from __future__ import annotations

import sys

import numpy as np

from physics.math import alphabet, e8
from physics.observer.spacetime import ways as Wy


def test_the_observers_clock_has_three_phases() -> None:
    """Eight ticks of the default order read with E12's form: the three unit-circle phases in (0, 1/2] of the exact
    characteristic polynomial (x - 1)^4 (x^2 + x + 1) (x^6 - 6x^5 - x^4 - 4x^3 - x^2 - 6x + 1), namely 1/3 and the two
    angles with 2 cos(2 pi a) solving y^3 - 6y^2 - 4y + 8 = 0."""
    import math
    import sympy as sp
    from physics.modem.stack import e12_tick as F, links as L

    x = sp.Symbol("x")
    cp = sp.Matrix(F.product(L.DEFAULT, 8)).charpoly(x)
    exact: list[float] = []
    for fac, _ in sp.factor_list(cp.as_expr(), x)[1]:
        poly = sp.Poly(fac, x)
        if poly.eval(1) == 0:
            continue
        for rt in poly.nroots(n=30):
            c = complex(rt)
            if abs(abs(c) - 1) < 1e-12:
                ang = math.atan2(c.imag, c.real) / alphabet.turn()
                if 1e-12 < ang <= 0.5 + 1e-12:
                    exact.append(ang)
    exact.sort()
    angles = [a for a, _ in Wy.clock()]
    assert len(angles) == len(exact) == 3
    assert all(abs(a - b) < 1e-12 for a, b in zip(angles, exact))
    assert abs(angles[1] - 1 / 3) < 1e-12
    for a in (angles[0], angles[2]):
        y = 2 * math.cos(alphabet.turn() * a)
        assert abs(y ** 3 - 6 * y ** 2 - 4 * y + 8) < 1e-12


def test_with_the_modems_tick_every_place_is_in_phase() -> None:
    """Control: with the restricted tick every way to a place has the same E8 part w^n alpha, so the same phase:
    coherence 1 exactly, for every root tried and every circle phase."""
    for i in range(0, 240, 40):
        v = Wy.ways(6, e8.ROOTS[i], "restricted")
        for _, row in Wy.clock():
            sc = Wy.screen(v, row)
            assert abs(sc.coherence() - 1) < 1e-12
            # in phase, every place shows I = |S|^2 / n = n, and the ratio sum |S|^2 / sum n is the mean ways a place
            assert np.allclose(sc.visibility, sc.count)
            m = sc.count >= 2
            assert abs(sc.ratio() - (sc.count[m] ** 2).sum() / sc.count[m].sum()) < 1e-9


def test_with_the_full_tick_ways_to_one_place_partly_decohere() -> None:
    """With the full tick ways to one place carry different E8 parts: coherence for root 0 at six ticks (~0.50-0.64)
    lies well above the random-phase floor (~0.0034, > 20x) and below full phase-locked coherence (1)."""
    v = Wy.ways(6, e8.ROOTS[0])
    rnd = Wy.screen(v, phases=np.exp(1j * alphabet.turn() * np.random.default_rng(1).random(len(v)))).coherence()
    for _, row in Wy.clock():
        c = Wy.screen(v, row).coherence()
        # tolerance: 20 * rnd (~0.07) separates partial coherence (~0.50-0.64) above random-phase noise (~0.0034), and 0.99 separates it from full coherence (1)
        assert 20 * rnd < c < 0.99


def main() -> int:
    for k, t in list(globals().items()):
        if k.startswith("test_"):
            t()
            print("ok", k, flush=True)
    return 0


if __name__ == "__main__":
    sys.exit(main())

"""The sum over ways with the observer's phases (observer.spacetime.ways, run 2444). Experiments."""
from __future__ import annotations

import sys

import numpy as np

from physics.math import alphabet, e8
from physics.observer.spacetime import ways as Wy


def test_the_observers_clock_has_three_phases() -> None:
    """Eight ticks of the default order read with E12's form: circle phases 0.1737793, 1/3, 0.3679564 of a turn."""
    angles = [a for a, _ in Wy.clock()]
    assert len(angles) == 3
    assert abs(angles[0] - 0.1737793) < 1e-6 and abs(angles[1] - 1 / 3) < 1e-9 and abs(angles[2] - 0.3679564) < 1e-6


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
    """With the full tick ways to one place carry different E8 parts: coherence for root 0 at six ticks lies well
    between random phases (about 1 / ways per place) and 1."""
    v = Wy.ways(6, e8.ROOTS[0])
    rnd = Wy.screen(v, phases=np.exp(1j * alphabet.turn() * np.random.default_rng(1).random(len(v)))).coherence()
    for _, row in Wy.clock():
        c = Wy.screen(v, row).coherence()
        assert 20 * rnd < c < 0.99


def main() -> int:
    for k, t in list(globals().items()):
        if k.startswith("test_"):
            t()
            print("ok", k, flush=True)
    return 0


if __name__ == "__main__":
    sys.exit(main())

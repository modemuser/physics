"""The sum over ways with the observer's phases (spacetime.ways, run 2444). Experiments."""
from __future__ import annotations

import sys

import numpy as np

from physics import alphabet, e8
from physics.spacetime import ways as Wy


def test_the_observers_clock_has_three_phases() -> None:
    """Eight ticks of the default order read with E12's form: circle phases 0.1737793, 1/3, 0.3679564 of a turn."""
    angles = [a for a, _ in Wy.clock()]
    assert len(angles) == 3
    assert abs(angles[0] - 0.1737793) < 1e-6 and abs(angles[1] - 1 / 3) < 1e-9 and abs(angles[2] - 0.3679564) < 1e-6


def test_with_the_modems_tick_every_place_is_in_phase() -> None:
    """Control: with the restricted tick every way to a place has the same E8 part W^n alpha, so the same phase:
    coherence 1 exactly, for every root tried and every circle phase."""
    for i in range(0, 240, 40):
        v = Wy.ways(6, e8.ROOTS[i], "restricted")
        for _, row in Wy.clock():
            assert abs(Wy.screen(v, row).coherence() - 1) < 1e-12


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

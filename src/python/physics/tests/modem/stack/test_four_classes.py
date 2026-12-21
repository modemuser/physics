"""Four classes of a left electron's switches, kept in time and in a mirror (run 2851; modem.stack.both_hands).

A mass is the same at every moment and in a mirror. The tick is time, so a count that can be a mass must be kept by
the tick; and kept by the mirrors (the day read backwards). Quantum mechanics reads a mass as a steady rate of
phase, not a phase: here the mean phase lead of the right hand over the left. The target is established: three
generations of charged leptons.
"""
from __future__ import annotations

import sys
from collections import Counter
from fractions import Fraction

import numpy as np

from physics.machine import tick
from physics.modem.stack import both_hands as BH
from physics.modem.stack import halves_mirror as HM
from physics.tests.targets import expected_failure, run_module

JOINS = BH.joins()


def test_the_mean_lead_is_the_mean_of_the_gap_above_its_floor() -> None:
    """With the drift taken out, the gap between the hands is on its floor or one level above it; its mean over the
    left hand's own period is 1/5 or 2/5 of a level, the right hand ahead: the mean phase lead between the hands."""
    for a, b in JOINS:
        assert BH.mean_lead(a, b) in (Fraction(1, 5), Fraction(2, 5))
        assert BH.mean_lead(a, b) == Fraction(BH.ticks_ahead(a, b), 10)


def test_four_classes_kept_by_the_tick_and_by_every_mirror() -> None:
    """(the left frame's shape, the mean lead, |hand|): row middle 5, row ends 10, split lone 5, split pair 10.
    Two ticks (every label kept, the pentagon two corners on) and every one of the fifteen mirrors carry each
    switch to a switch of the same class."""
    assert Counter(BH.switch_class(a, b) for a, b in JOINS) == {
        ("row", Fraction(1, 5), 0): 5, ("row", Fraction(2, 5), 1): 10,
        ("split", Fraction(2, 5), 0): 5, ("split", Fraction(1, 5), 1): 10}
    have = set(JOINS)
    two = np.linalg.matrix_power(np.array(tick.tick_matrix(), dtype=np.int64), 2)
    for g in (two,) + HM.keeping():
        for a, b in JOINS:
            image = (HM.apply(g, a), HM.apply(g, b))
            assert image in have and BH.switch_class(*image) == BH.switch_class(a, b)


def test_the_plane_swap_pairs_the_classes_and_the_running_tick_tells_the_planes_apart() -> None:
    """The fifteen symmetries that keep every kind and charge and carry the tick to its seventh power (they swap
    the pentagon's two planes, run 2843) carry every switch to a switch and a row to a split; they keep |hand| and
    swap the mean lead, 1/5 with 2/5. So the classes go in two pairs, and the four stay four: a count of the running
    tick tells the two planes apart, where the hand alone (run 2843) did not."""
    have = set(JOINS)
    seen = Counter()
    for g in HM.keeping(7):
        for a, b in JOINS:
            image = (HM.apply(g, a), HM.apply(g, b))
            assert image in have
            before, after = BH.switch_class(a, b), BH.switch_class(*image)
            assert after[0] != before[0] and after[2] == before[2] and after[1] == Fraction(3, 5) - before[1]
            seen[(before, after)] += 1
    assert len(seen) == 4


def _four() -> str:
    return ("the counts kept by the tick and by the mirrors give four classes of a left electron's switches (row "
            "middle, row ends, split lone, split pair), not three; the plane swap pairs them two and two")


@expected_failure(_four)
def test_target_three_generations() -> None:
    """Target (established: three generations of charged leptons): the switches fall into three classes kept by
    the tick and by every mirror."""
    assert len({BH.switch_class(a, b) for a, b in JOINS}) == 3, _four()


def main() -> int:
    return run_module(globals())


if __name__ == "__main__":
    sys.exit(main())

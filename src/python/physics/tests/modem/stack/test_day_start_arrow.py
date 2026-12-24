"""The start of the day as an arrow (run 2850; modem.stack.both_hands).

Run 2849: three mirrors fix every left electron and swap two of its partners, so three masses need something that
tells the day's two directions apart. Here: the day's start (the reader theta's tick 0) with counting forward from
it. The target is established: the three charged leptons have three different masses, each the same for every
electron of its kind.
"""
from __future__ import annotations

import sys
from collections import Counter

from physics.modem.stack import both_hands as BH
from physics.modem.stack import halves_mirror as HM
from physics.tests.targets import expected_failure, run_module


def _swapped(a):
    g = BH.fixing_mirrors(a)[0]
    return tuple(b for b in BH.partners(a) if HM.apply(g, b) != b)


def test_the_fifteen_mirrors_reverse_the_day_about_the_fifteen_even_ticks() -> None:
    """Each mirror reads bit t as bit s - t for one s; the fifteen take the fifteen even ticks once each. A left
    electron's three fixing mirrors reverse about s, s + 10, s + 20; for two of the ten left frames these include
    the day's start."""
    points = sorted(BH.reversal_point(g) for g in HM.keeping())
    assert points == list(range(0, 30, 2))
    kept_start = 0
    for a in BH.left():
        ss = sorted(BH.reversal_point(g) for g in BH.fixing_mirrors(a))
        assert [s - ss[0] for s in ss] == [0, 10, 20]
        kept_start += 0 in ss
    assert kept_start == 2


def test_counted_forward_from_the_start_the_swapped_partners_differ() -> None:
    """Both hands at level 0 at the day's start: over the day the gap between a left frame and each of its two
    mirror-swapped partners runs differently, in all ten left frames. Forward from an anchored start is an arrow:
    it tells apart what the mirrors swap."""
    for a in BH.left():
        b, c = _swapped(a)
        assert BH.anchored_gaps(a, b) != BH.anchored_gaps(a, c)


def test_what_the_arrow_tells_apart_is_a_phase_not_a_role() -> None:
    """The five left frames of one shape are carried into each other by six ticks, which moves them against the
    day's start. Over those five the same role has five different anchored days, and the first-tick-apart of the
    two swapped roles has the same values in all: the arrow labels where in the day a frame is, not which
    partner it is."""
    for shape, (one, other) in (("row", ("first", "last")), ("split", ("pair first", "pair second"))):
        firsts = {one: Counter(), other: Counter()}
        days = {one: set(), other: set()}
        for a in BH.left():
            for b in BH.partners(a):
                kind, role = BH.role(a, b)
                if kind == shape and role in firsts:
                    firsts[role][BH.first_tick_apart(a, b)] += 1
                    days[role].add(BH.anchored_gaps(a, b))
        assert len(days[one]) == len(days[other]) == 5
        assert firsts[one] == firsts[other]


def _phase_not_role() -> str:
    return ("forward from the day's start the mirror-swapped partners differ in every left frame, but by the frame's "
            "phase against the start: six ticks move it, the same role takes five values over the five frames of a "
            "shape, and over them the two swapped roles have the same values; nothing anchored is the same for a role "
            "in every frame and different between the swapped two")


@expected_failure(_phase_not_role)
def test_target_three_masses_one_for_each_role() -> None:
    """Target (established: three different masses, the same for every electron of a kind): an anchored count that
    is the same for a role in all five frames of a shape and differs between the two swapped roles."""
    for shape, (one, other) in (("row", ("first", "last")), ("split", ("pair first", "pair second"))):
        values = {one: set(), other: set()}
        for a in BH.left():
            for b in BH.partners(a):
                kind, role = BH.role(a, b)
                if kind == shape and role in values:
                    values[role].add(BH.first_tick_apart(a, b))
        assert len(values[one]) == len(values[other]) == 1 and values[one] != values[other], _phase_not_role()


def main() -> int:
    return run_module(globals())


if __name__ == "__main__":
    sys.exit(main())

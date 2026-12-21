"""A left electron's three switches, told apart by what the machine counts (run 2848; modem.stack.both_hands).

Each left-handed electron frame has three right-handed partners, one on each of its three corners (run 2847). Here
each partner gets its role relative to the left frame and the tick's order of the corners (three in a row: first,
middle, last; a pair and one apart: pair first, pair second, lone), and the switches are compared in what the
machine counts. The target is established: the three generations of charged leptons have three different masses.
"""
from __future__ import annotations

import sys
from collections import Counter

from physics.modem.stack import both_hands as BH
from physics.modem.stack import ring_five as RF
from physics.modem.readout import bits
from physics.tests.targets import expected_failure, run_module


def test_every_count_that_does_not_depend_on_the_start_is_the_same_for_all_thirty() -> None:
    """The day's products of the two hands (3), of the left hand and the joining frame (-12), the energy of the two
    hands together (27), the joining frame's corner shape and its rung (0): the same for all thirty switches."""
    seen = set()
    for a, b in BH.joins():
        h = BH.joining_frame(a, b)
        seen.add((sum(x * y for x, y in zip(bits(a), bits(b))), sum(x * y for x, y in zip(bits(a), bits(h))),
                  RF.two_readings(tuple(x + y for x, y in zip(a, b)))["energy by the clocks"],
                  tuple(sorted(RF.address(h)[4:])), RF.rung(h)))
    assert seen == {(3, -12, 27, (0, 0, 1, 1, 1), 0)}


def test_each_partner_has_a_role() -> None:
    """Five left frames have their corners three in a row and five a pair and one apart (in the tick's order of
    the corners); each of the thirty switches has one role, and each role five switches."""
    roles = Counter(BH.role(a, b) for a, b in BH.joins())
    assert roles == {("row", "first"): 5, ("row", "middle"): 5, ("row", "last"): 5,
                     ("split", "pair first"): 5, ("split", "pair second"): 5, ("split", "lone"): 5}


def test_the_hands_run_apart_in_one_of_two_shapes() -> None:
    """With the drift taken out (the right hand goes a level further every ten ticks) the gap between the two
    hands comes back every ten ticks, the left hand's own period. Up to where in the day one starts it has one of
    two shapes: the right hand one level ahead for 4 ticks of the 10, or for 2. Each shape is its own mirror
    image (read backwards in time and turned round)."""
    shares = Counter(BH.ticks_ahead(a, b) for a, b in BH.joins())
    assert shares == {4: 15, 2: 15}
    for a, b in BH.joins():
        assert BH.wiggle_shape(a, b) == BH.mirrored_shape(a, b)


def test_the_roles_sort_into_the_two_shapes_two_and_one() -> None:
    """In a row the first and the last run ahead 4 ticks of 10 and the middle 2; a pair and one apart, the lone
    one 4 and the pair 2. So every left electron's three switches split two and one: never three ways. Predicted
    before the run and wrong: that first and last would differ in a count with a direction in time; they are the
    same."""
    by_role = {}
    for a, b in BH.joins():
        by_role.setdefault(BH.role(a, b), set()).add(BH.ticks_ahead(a, b))
    assert by_role == {("row", "first"): {4}, ("row", "middle"): {2}, ("row", "last"): {4},
                       ("split", "pair first"): {2}, ("split", "pair second"): {2}, ("split", "lone"): {4}}
    for a in BH.left():
        assert sorted(BH.ticks_ahead(a, b) for b in BH.partners(a)) in ([2, 4, 4], [2, 2, 4])


def _two_and_one() -> str:
    return ("every count the machine keeps splits a left electron's three switches two and one (the right hand "
            "ahead 4 or 2 ticks of its left hand's 10), never three ways; first and last in a row are the same")


@expected_failure(_two_and_one)
def test_target_a_left_electron_s_three_switches_differ_three_ways() -> None:
    """Target (established: the three generations of charged leptons have three different masses): the three
    switches of a left electron differ three ways in what the machine counts."""
    for a in BH.left():
        assert len({BH.ticks_ahead(a, b) for b in BH.partners(a)}) == 3, _two_and_one()


def main() -> int:
    return run_module(globals())


if __name__ == "__main__":
    sys.exit(main())

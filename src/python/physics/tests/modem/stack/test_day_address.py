"""The address is the day read through its clocks; the stack's direction and light (run 2836).

A root at a level of the stack is carried by the tick; its day is thirty bits (modem.readout.bits), and over a day
its level moves by their sum (CRY-056). Here the nine numbers of the address (run 2831) are read off the thirty
bits, and the photon's tests are put to the stack: two halves any distance apart, and the direction that reads
charge. Targets are established observation, without a number.
"""
from __future__ import annotations

import sys
from collections import Counter

from physics.math import e8
from physics.modem import kind as P
from physics.modem.readout import bits
from physics.modem.stack import levels
from physics.modem.stack import ring_five as RF
from physics.modem.stack import two_fives as TF
from physics.tests.targets import expected_failure, run_module

ROOTS = [tuple(int(x) for x in r) for r in e8.ROOTS]


def test_the_address_is_the_day_read_through_its_clocks() -> None:
    """On every root, with g the thirty bits and T their sum: T is the corners' total; the bits summed over the
    ticks t = k modulo five are 6 c - T on the corners (six turns a day); modulo three, T/3 - 10 (x_i - mean) on
    the colour links (ten turns); modulo two, the two sums differ by 15 x_4 (fifteen turns). So the nine numbers
    are the day's steady part and its three carriers, and nothing else is in the day."""
    for r in ROOTS:
        g, a = bits(r), RF.address(r)
        assert sum(g) == sum(a[4:])
        assert RF.day_sums(g, 5) == tuple(6 * a[4 + (1 - k) % 5] - sum(g) for k in range(5))
        assert tuple(3 * m for m in RF.day_sums(g, 3)) == tuple(
            sum(g) - 10 * (3 * a[i] - a[0] - a[1] - a[2]) for i in (1, 0, 2))
        assert RF.day_sums(g, 2)[1] - RF.day_sums(g, 2)[0] == 15 * a[3]
        assert RF.address_from_day(g) == a


def test_the_time_part_is_the_way_along_the_stack() -> None:
    """Over a day a root's level on the stack moves by minus the corners' total. The sections of run 2832 on the
    stack: with a time part a root moves on (leptons three or six levels a day, quarks one, two or four, the
    X-like twelve five); without one it is back at its level every day: the W, the gluons, the neutral ring
    roots."""
    moved = Counter()
    for r in ROOTS:
        assert levels.level_after_a_day(r) == -sum(RF.address(r)[4:])
        moved[(RF.section(r), abs(levels.level_after_a_day(r)))] += 1
    assert moved == {(("colourless", "time"), 3): 40, (("colourless", "time"), 6): 10,
                     (("coloured", "time"), 1): 60, (("coloured", "time"), 2): 60, (("coloured", "time"), 4): 30,
                     (("coloured", "time"), 5): 12,
                     (("colourless", "no time"), 0): 22, (("coloured", "no time"), 0): 6}


def test_target_two_halves_any_distance_apart_are_a_day_of_nothing() -> None:
    """Target (established: light has no charge of any kind and no mass, and crosses any distance unchanged): a
    root at one level and its opposite at any other level. The opposite's day is the day reversed bit by bit, so
    the two together are thirty zeros: nothing on the steady part and nothing on any carrier, the address all
    zero, whatever the root and however far apart the levels (CRY-1930: k steps of the stack's null direction,
    which every tick leaves alone)."""
    for r in ROOTS:
        opposite = tuple(-x for x in r)
        together = tuple(x + y for x, y in zip(bits(r), bits(opposite)))
        assert together == (0,) * 30 and RF.address_from_day(together) == (0,) * 9
        assert levels.level_after_a_day(r) == -levels.level_after_a_day(opposite)


def test_the_direction_that_reads_charge_rides_on_the_steady_part_and_the_clock_of_two() -> None:
    """The charge direction (run 2834) as a day, the sum of the days of its three frames: a steady part (total
    -15) and the carrier of two (the two halves of the day differ by 45); nothing on the carrier of three and
    nothing on the carrier of five. Light does not see colour or the corners because its direction is not on
    their clocks."""
    frames = TF.frames_adding_to(TF.charge_vector_thrice(), 3)[0]
    day = tuple(sum(x) for x in zip(*(bits(r) for r in frames)))
    assert RF.address_from_day(day) == RF.address(TF.charge_vector_thrice())
    assert sum(day) == -15 and len(set(RF.day_sums(day, 5))) == 1 and len(set(RF.day_sums(day, 3))) == 1
    assert abs(RF.day_sums(day, 2)[1] - RF.day_sums(day, 2)[0]) == 45


def test_what_changes_a_corner_rides_on_the_clock_of_five_alone() -> None:
    """A neutral ring root's day: total 0, nothing on the clocks of two and three, the carrier of five alone. The
    W's: the clock of two and three together; a gluon's: the clock of three alone."""
    for r in ROOTS:
        g = bits(r)
        on = (sum(g) != 0, len(set(RF.day_sums(g, 2))) > 1, len(set(RF.day_sums(g, 3))) > 1, len(set(RF.day_sums(g, 5))) > 1)
        k = P.particle(r).kind
        if k == (0, 0, 0):
            assert on == (False, False, False, True)
        if k == (0, 2, 0):
            assert on == (False, False, True, False)
        if k == (0, 0, 2):
            assert on[0] is False and on[1] is True and on[3] is False


def _two_halves_push_on_nothing() -> str:
    return ("two halves a root and its opposite make a day of zeros: they push on nothing; the direction that reads "
            "charge is one of eight the null direction can carry (CRY-1930, by hand), and the map does not say which "
            "pairs carry it")


@expected_failure(_two_halves_push_on_nothing)
def test_target_the_two_halves_push_on_charge_alone() -> None:
    """Target (established: light couples to electric charge and to nothing else): the pair of halves, as the map
    reads it, has a product with every root in proportion to its charge, not all zero."""
    r = ROOTS[0]
    pair = tuple(x - x for x in r)
    assert any(e8.inner(pair, s) != 0 for s in ROOTS), _two_halves_push_on_nothing()


def main() -> int:
    return run_module(globals())


if __name__ == "__main__":
    sys.exit(main())

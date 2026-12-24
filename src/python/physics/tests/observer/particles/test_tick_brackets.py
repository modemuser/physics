"""Mirrors are brackets around ticks (run 2926). An EQUATION chapter, written first.

One root, the hub's, is carried round by the day: a(0), a(1), ... a(29). A bracket around ticks is a sum of it: filled,
over ticks one after the other, or with two opposite ends, a(0) - a(k). Every mirror of E8 is one. Put one of them beside
the day and let colour's turn survive: which loops are there?

Targets, established physics: E8 has 120 mirrors and 240 roots (Killing, Cartan); Q = T3 + Y; one photon;
m_W^2/m_Z^2 = 5/8 where the forces are one.
"""
from __future__ import annotations

import importlib
import sys
from fractions import Fraction

from physics.tests.targets import run_module


def _m():
    return importlib.import_module("physics.observer.particles.tick_brackets")


def test_one_root_goes_round_in_a_day() -> None:
    """two roots complete the day's seven mirrors to E8's diagram, and they are one round, read up and down: the second is
    the opposite of a root in the first one's day; thirty ticks, thirty roots"""
    m = _m()
    assert m.roots_that_complete_the_day() == 2 and m.they_are_one_round() and m.roots_in_a_day() == 30


def test_two_ends_are_the_forces() -> None:
    """a(0) - a(k) is a root for a half, a third and a fifth of a day and for no other span; 24 is a fifth back"""
    m = _m()
    assert m.spans() == {"weak": {15}, "colour": {10, 20}, "ring": {6, 12, 18, 24}}
    assert m.roots_with_two_ends() == {"weak": 2, "colour": 6, "ring": 20}


def test_half_a_day_is_the_weak_mirror() -> None:
    assert _m().half_a_day_is_the_weak_mirror()


def test_thirty_ticks_are_a_step_along_the_frames() -> None:
    """home in E8, so no mirror; on the stack the hub's root stands one frame on, a filled bracket of k ticks k frames"""
    assert _m().frames_a_day() == {0: 28, 1: 60, 2: 60, 3: 40, 4: 30, 5: 12, 6: 10}


def test_target_every_mirror_is_a_bracket_around_ticks() -> None:
    """filled ones have one to six ticks; seven are never a root; with two ends 14, together 120"""
    m = _m()
    assert m.mirrors_by_bracket() == {"two ends": 14, 1: 30, 2: 30, 3: 20, 4: 15, 5: 6, 6: 5}
    assert m.filled_is_a_root(7) is False


def test_three_ticks_in_a_row_are_the_mirror_that_came_in() -> None:
    """the ten neighbours of run 2925, the neutral ones at every second start; made by the hub's mirrors there and back"""
    m = _m()
    assert m.three_in_a_row_are_the_ten() and m.neutral_at_every_second_start() and m.made_by_the_hubs_mirrors()


def test_it_is_e8s_own_bracket() -> None:
    """[[E(0), E(1)], E(2)] is the new mirror's own state, [E(0), E(-k)] the force's, up to a sign"""
    assert _m().brackets_land_on_their_roots()


def test_target_one_bracket_beside_the_day_gives_two_loops_only() -> None:
    """all 120 mirrors beside any number of the day's ticks, one direction still, colour's turn kept: the day itself with
    the half day's bracket, and 24 ticks with cos^2 = 5/8 with the bracket filled over three"""
    assert _m().loops_with_one_bracket() == {(30, Fraction(1)): {"weak"}, (24, Fraction(5, 8)): {3}}


def test_target_the_photon() -> None:
    """the second loop: one bracket of three ticks beside sixteen ticks of the day; Q = T3 + Y still, one of run 2924's"""
    m = _m()
    assert m.second_loop_leaves_the_charge_still() and m.is_one_of_the_exchanges()


def main() -> int:
    return run_module(globals())


if __name__ == "__main__":
    sys.exit(main())

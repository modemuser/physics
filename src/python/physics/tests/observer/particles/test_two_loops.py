"""Two loops, thirty and twenty-four, joined by colour (run 2922). An EQUATION chapter, written first.

The day's loop is weak, colour and ring, and leaves the hypercharge still. A second loop keeps colour's turn of three and
leaves another direction still between weak and hypercharge. That direction is searched for, not named.

Targets, established physics: the charge is Q = T3 + Y (Gell-Mann 1956, Nishijima 1955); one photon stays massless
(Weinberg 1967); cos^2 of the mixing angle is 5/8 where the forces are one (Georgi, Quinn, Weinberg 1974).
"""
from __future__ import annotations

import importlib
import sys
from fractions import Fraction

from physics.tests.targets import run_module


def _m():
    return importlib.import_module("physics.observer.particles.two_loops")


def test_the_loop_of_thirty_leaves_the_hypercharge_still() -> None:
    m = _m()
    assert m.day_loop() == (30, 1) and m.still_under_the_day() == "Y"


def test_every_direction_between_weak_and_hypercharge() -> None:
    """a loop is every mirror at right angles to a direction, made once; it leaves that direction alone still only here:
    ticks of the loop, and the length squared of the direction's shortest whole vector"""
    assert _m().loops() == {(18, 2), (8, 8), (24, 12), (20, 20), (30, 30)}


def test_two_loops_keep_colours_turn() -> None:
    """one of their powers is the three colours taken round and nothing else"""
    assert _m().loops_that_keep_colour() == {(24, 12), (30, 30)}


def test_target_the_second_loop_leaves_the_charge_still() -> None:
    """Q = T3 + Y, or with the weak pair's two members exchanged Y - T3; no other"""
    assert _m().second_still_directions() == {"Y + T3", "Y - T3"}


def test_target_the_mixing_angle() -> None:
    assert _m().cosine_squared() == Fraction(5, 8)


def test_target_the_mirrors_come_out() -> None:
    """those at right angles to the still direction and to colour's turn are the equation's twenty; one direction beside
    them and the gluons is left: one photon"""
    m = _m()
    assert m.mirrors_from_the_loop() == m.equations_mirrors() and m.photons() == 1


def test_the_loops_meet_in_a_year() -> None:
    """120 ticks, and it is the same colour turn in both"""
    m = _m()
    assert m.meet_after() == 120 and m.share_colours_turn()


def test_no_loop_makes_the_turn_by_the_charge() -> None:
    """a lifted mirror has whole numbers, and so has every product; T has not"""
    m = _m()
    assert m.lifted_mirrors_have_whole_numbers() and not m.charge_turn_has_whole_numbers()


def main() -> int:
    return run_module(globals())


if __name__ == "__main__":
    sys.exit(main())

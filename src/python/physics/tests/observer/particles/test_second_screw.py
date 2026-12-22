"""The second loop is a screw on E9, and its axis makes the turn by the charge (run 2923). An EQUATION chapter, written
first.

On E9 a loop turns and climbs. After the ticks in which only colour has turned, the screw's axis stands off the middle of
colour's plane, and the turn S and the turn by the axis, C, leave the whole turn by the charge, T.

Targets, established physics: nothing is massless but the photon and eight gluons; every free charge is whole and
thirds go with colour (Gell-Mann, Zweig 1964); m_W^2/m_Z^2 = 5/8 where the forces are one.
"""
from __future__ import annotations

import importlib
import sys
from fractions import Fraction

from physics.tests.targets import run_module


def _m():
    return importlib.import_module("physics.observer.particles.second_screw")


def test_both_loops_are_screws() -> None:
    """for a first step by any root r: the thirty climbs <r, 6Y> 6Y, the twenty-four 2 <r, 3Q> 3Q, exactly"""
    m = _m()
    assert m.climbs_as_said("day") and m.climbs_as_said("second")


def test_only_eight_and_sixteen_ticks_turn_colour_alone() -> None:
    assert _m().ticks_that_turn_colour_alone() == (8, 16)


def test_the_axis_gives_each_colour_its_own_third() -> None:
    m = _m()
    assert m.axis_thirds(1) == {Fraction(0), Fraction(1, 3), Fraction(2, 3)} and m.axis_thirds(3) == {Fraction(0)}


def test_target_the_turn_by_the_charge_comes_out() -> None:
    """for each of the 240 first steps, at 8 and at 16 ticks: T, its reverse, or nothing where the step's 3Q is a
    multiple of three; with the smallest climb never nothing"""
    m = _m()
    assert m.order_is_the_charge_turn()
    assert m.turns_left(1) | m.turns_left(-1) == {Fraction(1, 3), Fraction(2, 3)} and m.turns_left(3) == {Fraction(0)}


def test_target_nine_massless() -> None:
    """the twenty mirrors and what the screw leaves: the photon, eight gluons, and the carriers' masses as before"""
    m = _m()
    assert m.unmoved() == 9 and m.unmoved(with_the_screw=False) == 15 and m.carriers_as_before()


def test_other_ticks_would_break_the_w() -> None:
    """after k ticks the axis leaves k/4 of a turn by the charge; the W comes back only at every fourth tick, and of
    those only 8 and 16 turn colour alone"""
    m = _m()
    assert m.ticks_that_bring_the_w_back() == (4, 8, 12, 16, 20, 24)


def test_the_twenty_four_is_no_choice() -> None:
    """E8 has eight loops that leave one direction still; two have a power that is one plane's third of a turn"""
    m = _m()
    assert m.eight_loops() == {30: True, 24: True, 20: False, 18: False, 14: False, 12: False, 8: False}


def test_target_the_photon_is_the_nearest() -> None:
    """twenty-seven places for the twenty-four with colour's turn kept; cos^2 to the day's still direction"""
    m = _m()
    assert m.places() == {Fraction(5, 8): 2, Fraction(2, 5): 5, Fraction(1, 10): 10, Fraction(1, 40): 10}
    assert m.nearest_is_the_charge()


def main() -> int:
    return run_module(globals())


if __name__ == "__main__":
    sys.exit(main())

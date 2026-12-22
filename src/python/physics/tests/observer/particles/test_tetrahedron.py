"""The tetrahedron no mirror sees, and the own mirror's three ticks (run 2932). An EQUATION chapter, written first.

Targets, established physics: the lepton is the fourth colour of an SU(4) (Pati and Salam 1974); the charges 1 and -1/3, and
2/3 for the up quark; a regular tetrahedron's corners stand at cosine -1/3.
"""
from __future__ import annotations

import importlib
import sys
from fractions import Fraction

from physics.tests.targets import run_module

THIRD = Fraction(1, 3)


def _m():
    return importlib.import_module("physics.observer.particles.tetrahedron")


def test_target_what_no_mirror_and_no_step_sees_is_an_su4() -> None:
    """twelve roots of rank three commute with the twenty mirrors and with the step: the gluons and the X, charge 4/3"""
    assert _m().unseen() == {"roots": 12, "rank": 3, "charges": {Fraction(0): 6, Fraction(4, 3): 6}}


def test_no_mirror_and_no_step_tells_an_electron_from_a_down_quark() -> None:
    """an X takes each half of each generation's electron to a half of the same generation's down quark, or its opposite"""
    assert _m().x_joins_electron_and_down()


def test_the_ticks_do() -> None:
    """neither the day's loop nor the second loop commutes with the X"""
    assert _m().loops_that_see_the_x() == {"day", "second"}


def test_target_four_corners_of_a_regular_tetrahedron() -> None:
    """a generation's positron and its three down quarks, for the left and for the right halves"""
    m = _m()
    assert m.cosines_between_corners() == {-THIRD} and m.corners_add_to_nought()


def test_target_the_charge_is_the_height_on_the_positrons_axis() -> None:
    assert _m().heights() == {"positron": {Fraction(1)}, "down": {-THIRD}, "up": {2 * THIRD}}


def test_up_quarks_and_their_opposites_are_the_middles_of_the_edges() -> None:
    assert _m().ups_on_the_edges() == 6


def test_turned_by_fifteen_ticks_the_downs_are_ups() -> None:
    """the owner's bet, written before it was looked at: fifteen of the day's ticks, an eighth of a year, leave the
    positron where it is and take the three down quarks to the three up quarks, a tetrahedron again; its carriers have
    charge 1/3, and the mirrors do see them. The electron with three up quarks is none: E8 has no carrier of charge 5/3"""
    m = _m()
    assert m.turned() == {"ticks": 15, "corners": {"positron": 1, "up": 3}, "cosines": {-THIRD}, "carriers": {THIRD},
                          "seen by the mirrors": True}
    assert m.is_a_tetrahedron("positron", "up") and not m.is_a_tetrahedron("electron", "up")


def test_the_own_mirror_is_three_ticks_one_for_each_colour() -> None:
    m = _m()
    assert m.ticks_in_the_own_mirror() == {"leptons": {3}, "down": {3}, "up": {3}} and m.one_for_each_colour()


def test_the_squares_of_the_ticks_in_the_own_mirror() -> None:
    """averaged over colours and over the generations the mirror moves, the same in all the ways to fill it; the down
    quarks' excess over the leptons is colour's own part, two thirds on each half"""
    m = _m()
    assert m.squares() == {"leptons": (Fraction(5, 3), Fraction(1)), "down": (Fraction(7, 3), Fraction(5, 3)),
                           "up": (Fraction(5, 3), Fraction(1))}
    assert m.colours_part() == {"leptons": (0, 0), "down": (2 * THIRD, 2 * THIRD), "up": (2 * THIRD, 2 * THIRD)}


def main() -> int:
    return run_module(globals())


if __name__ == "__main__":
    sys.exit(main())

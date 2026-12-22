"""The second loop is the day with one bracket (run 2924). An EQUATION chapter, written first.

The day's loop is seven mirrors: weak one, colour two, ring four. One of them, the weak one, is exchanged for another
mirror, and colour's turn of three is to survive. What the second loop is and where the photon stands comes out.

Targets, established physics: Q = T3 + Y (Gell-Mann, Nishijima); what takes the weak force's place is neutral, without
colour and a weak doublet, the Higgs's place (Weinberg 1967); m_W^2/m_Z^2 = 5/8 where the forces are one.
"""
from __future__ import annotations

import importlib
import sys
from fractions import Fraction

from physics.tests.targets import run_module


def _m():
    return importlib.import_module("physics.observer.particles.one_exchange")


def test_the_day_is_seven_mirrors() -> None:
    m = _m()
    assert m.mirrors_of_the_day() == {"weak": 1, "colour": 2, "ring": 4} and m.ticks_of_the_day() == 30


def test_target_the_exchange_gives_twenty_four_and_the_charge() -> None:
    """every other mirror tried in the weak one's place, 107 of them: with colour's turn kept, the weak one itself and
    ten more, all of 24 ticks, five with Y + T3 still and five with Y - T3"""
    m = _m()
    assert m.tried() == 107
    assert m.kept() == {(30, "Y"): 1, (24, "Y + T3"): 5, (24, "Y - T3"): 5}


def test_target_what_takes_the_weak_mirrors_place() -> None:
    """neutral, no colour, a weak doublet with half a hypercharge; all five among the equation's twenty"""
    m = _m()
    assert m.names_of_the_five() == {(Fraction(0), Fraction(1, 2), Fraction(1, 2), "no colour")}
    assert m.the_five_are_in_the_equation()


def test_it_is_a_bracket() -> None:
    """L = (s_h s_W) H, and s_h s_W is a turn of three just because W and h have a bracket in E8"""
    m = _m()
    assert m.second_is_bracket_times_day() and m.bracket_is_a_turn_of_three() and m.w_and_h_have_a_bracket()


def test_it_is_the_second_loop_of_before() -> None:
    """24 ticks, colour alone at 8 and 16, its mirrors those at right angles to the charge: for each of the five"""
    assert _m().same_loop_as_before()


def test_that_it_is_the_weak_mirror_has_to_be_said() -> None:
    """a colour mirror exchanged gives back the day only; a ring mirror gives loops that keep colour's turn with other
    still directions, cos^2 to the hypercharge"""
    m = _m()
    assert m.exchanged("colour") == {(30, Fraction(1))}
    assert m.exchanged("weak") == {(30, Fraction(1)), (24, Fraction(5, 8))}
    ring = m.exchanged("ring")
    assert {c for n, c in ring if n == 24} == {Fraction(2, 5), Fraction(1, 10)}
    assert (30, Fraction(16, 25)) in ring and Fraction(5, 8) not in {c for _, c in ring}


def test_five_pseudo_frames_in_a_year() -> None:
    """24 ticks of the day bring weak and colour home and move the ring by one place; five of them are four days"""
    m = _m()
    assert m.a_pseudo_frame_moves_the_ring_alone() and m.pseudo_frames_in_a_year() == 5


def test_the_twenty_four_is_not_the_days_ticks_regrouped() -> None:
    """day and second loop do not commute: for each of the five the order of the two is a turn of two ticks, two mirrors"""
    assert _m().order_of_day_and_second() == {(2, 2)}


def test_brackets_go_down_to_the_tick() -> None:
    """lifted to the 248 both loops keep the bracket, close after 60 and 24 ticks, and grades by the tick add"""
    m = _m()
    assert m.lifted_ticks() == {"day": 60, "second": 24} and m.grades_add_error() < 1e-8


def main() -> int:
    return run_module(globals())


if __name__ == "__main__":
    sys.exit(main())

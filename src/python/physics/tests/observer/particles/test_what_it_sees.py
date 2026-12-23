"""What the central equation can see (run 2950). An EQUATION chapter, written first.

A mass may hang only on what the equation's parts can tell apart. Asked here of the tick's clocks, one by one, of a pair of
ticks, and of the coloured mirrors, which the equation leaves out.

Targets, established physics and mathematics: colour is a symmetry no mass sees (Fritzsch, Gell-Mann 1973); spin one half comes
back after two turns; a rule for a pair that no choice of axes changes is a number and the exchange (Schur 1901, Weyl 1939).
"""
from __future__ import annotations

import importlib
import sys
from fractions import Fraction

from physics.tests.targets import run_module

SECTORS = ("leptons", "down", "up")


def _m():
    return importlib.import_module("physics.observer.particles.what_it_sees")


def _f():
    return importlib.import_module("physics.observer.particles.one_formula")


# ---- the clocks ---------------------------------------------------------------------------------------------------------

def test_target_thirty_ticks_turn_the_steady_part_alone() -> None:
    """every root is back, and its state's sign is the steady sum's, odd minus, even plus: minus on the weak doublets only"""
    m = _m()
    assert m.back_after_a_frame()
    assert m.sign_is_the_steady_sums() and m.minus_after_a_frame() == {"weak doublets"}


def test_one_clock_at_a_time() -> None:
    """so many lifted ticks turn one clock and leave the others, signs and all"""
    assert _m().ticks_of_one_clock() == {"two": 45, "three": 40, "five": 36}


def test_target_the_clock_of_three_is_not_seen() -> None:
    """(the generations' step, how many of the eight turns)"""
    m = _m()
    assert m.seen_by("three") == (False, 0) and m.leaves_what_has_no_colour()
    assert m.seen_by("two") == (False, 4) and m.seen_by("five") == (True, 8)


def test_a_count_that_follows_colour_would_hang_on_it() -> None:
    """412/2601 for a down quark whose ticks go through the colours, 650/2601 when colour is turned back at every tick"""
    m = _m()
    assert m.following_colour("down", turned_back=False) == Fraction(412, 2601)
    assert m.following_colour("down", turned_back=True) == _f().body_phase("down")


# ---- a pair of ticks ----------------------------------------------------------------------------------------------------

def test_target_two_rules_for_a_pair() -> None:
    """a number and the exchange; of the plane's four directions taken twice three are symmetric, one is not"""
    m = _m()
    assert m.rules_for_a_pair() == 2 and m.symmetric_and_not() == (3, 1)


def test_delta_is_a_pairs_share_in_the_one() -> None:
    for s in SECTORS:
        assert _m().share_in_the_one(s) == _f().phase(s), s


# ---- the coloured mirrors -----------------------------------------------------------------------------------------------

def test_the_coloured_mirrors_by_charge() -> None:
    """there and back over the three colours: colour, the generations' step and the eight turns are left alone"""
    m = _m()
    assert m.charges() == (Fraction(1, 3), Fraction(2, 3), Fraction(4, 3))
    assert all(m.left_alone(q) == {"colour", "step", "turns"} for q in m.charges())


def test_for_each_charge_there_is_one_sum_and_it_takes_all_alike() -> None:
    """so no group of them can be picked that spares the electron and not the down quark"""
    m = _m()
    assert {m.sums_left_alone(q) for q in m.charges()} == {(1, True)}


def test_which_generations_they_see() -> None:
    """what is on the heaviest mode more than on the two others, left and right half alike"""
    m = _m()
    third, two, four = m.charges()
    assert [m.more_on_the_heaviest(third, s) for s in SECTORS] == [6, 4, 0]
    assert [m.more_on_the_heaviest(two, s) for s in SECTORS] == [0, 0, 4]
    assert [m.more_on_the_heaviest(four, s) for s in SECTORS] == [0, 0, 0]


def main() -> int:
    return run_module(globals())


if __name__ == "__main__":
    sys.exit(main())

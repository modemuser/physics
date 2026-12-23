"""The extra mirror is not put in: every body needs its other half, and the least moved wins (run 2957). An EQUATION
chapter, written first.

Targets: a mass joins opposite hands (Dirac 1928); photon and gluons stay still, Q = T3 + Y (Glashow 1961, Weinberg
1967); cos^2 = 5/8 at one scale (Georgi, Glashow 1974); the equation's twenty mirrors.
"""
from __future__ import annotations

import importlib
import sys
from fractions import Fraction

from physics.tests.targets import run_module


def _m():
    return importlib.import_module("physics.observer.particles.least_moved")


def test_the_day_gives_no_body_its_other_half() -> None:
    """its fourteen mirrors leave the hypercharge still, and a body's halves differ in it: so at least one more is needed"""
    m = _m()
    assert len(m.day_mirrors()) == 14 and m.joined_by(m.day_mirrors()) == 0


def test_the_other_mirrors_are_of_six_kinds() -> None:
    """by the hypercharge in sixths; the day's own mirrors take each kind round in itself"""
    assert _m().kinds() == {1: 30, 2: 30, 3: 20, 4: 15, 5: 6, 6: 5}
    assert _m().kinds_are_whole()


def test_target_two_kinds_give_every_body_its_other_half() -> None:
    """one turn each, for all left-handed matter; a mirror acts with all that leave still what it leaves still"""
    m = _m()
    assert m.matter() == 100
    assert {k for k in m.kinds() if m.joined_by_kind(k) == m.matter()} == {2, 3}


def test_target_the_least_moved_leaves_photon_and_gluons() -> None:
    """of the twelve directions of the forces seven stay still or nine; by size 14/5 is moved or 9/5"""
    m = _m()
    assert {k: m.left_still(k) for k in (2, 3)} == {2: 7, 3: 9}
    assert {k: m.moved_by_size(k) for k in (2, 3)} == {2: Fraction(14, 5), 3: Fraction(9, 5)}
    assert m.picked_kind() == 3 and m.gluons_stay() and m.still_direction() == "Q"


def test_target_the_equations_twenty_mirrors_and_five_eighths() -> None:
    m = _m()
    assert m.acting_are_the_equations() and abs(m.cosine_squared() - 5 / 8) < 1e-12


def test_target_the_generations_step_leaves_one_and_it_is_the_electrons() -> None:
    """so the second loop, 24 ticks with colour's turn in it, follows"""
    m = _m()
    assert m.is_the_loops_mirror() and m.loop_with_the_day() == (24, True)


def test_the_fewest_ticks_would_pick_colour() -> None:
    """the other way to be simple does not do it: a mirror of kind n is a bracket filled over n ticks"""
    m = _m()
    assert {k: m.ticks_in_the_bracket(k) for k in (2, 3)} == {2: 2, 3: 3}


def test_no_mirror_is_put_in() -> None:
    f = importlib.import_module("physics.observer.particles.one_formula")
    assert len(f.PUT_IN) == 3 and not any("beside the day" in p or "colour's turn" in p for p in f.PUT_IN)
    assert any("moves the least" in p for p in f.PUT_IN)


def main() -> int:
    return run_module(globals())


if __name__ == "__main__":
    sys.exit(main())

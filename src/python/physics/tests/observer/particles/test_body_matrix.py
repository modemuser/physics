"""The body matrix in the central equation (run 2928). An EQUATION chapter, written first.

Half a day is a quarter turn J between the two ends of the weak bracket. Each tick puts the square of its value on the end
the quarter turns have reached; the day's sum is a two by two matrix. Its trace is the energy, four times its determinant
the mass squared, and the determinant over the trace squared is delta. The shift is made through this matrix.

Targets, established physics: E^2 - p^2 = m^2; a spin one half comes back after two whole turns, not one (Cartan 1913);
Weyl's relation (Weyl 1927), whose turn is an area; one mass for a particle and its antiparticle.
"""
from __future__ import annotations

import importlib
import sys
from fractions import Fraction

from physics.tests.targets import run_module

SECTORS = ("leptons", "down", "up")


def _m():
    return importlib.import_module("physics.observer.particles.body_matrix")


def _f():
    return importlib.import_module("physics.observer.particles.one_formula")


def test_target_half_a_day_is_a_quarter_turn() -> None:
    """on the states, not on the roots: up to down to minus up on the 112 of the weak doublets; twice that is minus one
    after a day, one after two"""
    m = _m()
    assert m.quarter_turns() == {((0, -1), (1, 0)): 112} and m.days_to_return() == {1: 128, 2: 112}


def test_who_needs_two_days_has_unequal_ends() -> None:
    """on all 240 roots: back after one day exactly when the two ends' squares are equal"""
    assert _m().two_days_means_unequal_ends()


def test_only_a_quarter_brings_the_shift_back() -> None:
    """the two ends some way apart on the coil: a body with unequal ends has its shift back after two days only when they
    are a quarter round apart, one way or the other, and never after one; with equal ends one day does, half a round apart"""
    m = _m()
    assert all(m.quarters_that_close(m.matrix_of(s), days=2) == {1, 3} for s in SECTORS)
    assert all(m.quarters_that_close(m.matrix_of(s), days=1) == set() for s in SECTORS)
    assert m.quarters_that_close(((3, 0), (0, 3)), days=1) == {2}


def test_the_ticks_make_the_matrix() -> None:
    m = _m()
    assert {s: m.matrix_of(s) for s in SECTORS} == {"leptons": ((18, 0), (0, 9)), "down": ((18, 0), (0, 9)),
                                                    "up": ((20, 0), (0, 15))}      # the down's is the proton's, run 2963
    assert m.half_a_day_is_the_weak_partner()


def test_target_energy_momentum_and_mass() -> None:
    """tr M = E, the ends' difference p up to one sign for all, 4 det M = m^2: on the roots and on sums of two"""
    m = _m()
    assert m.trace_is_the_energy() and m.difference_is_the_momentum() and m.determinant_is_the_mass()


def test_target_delta_is_the_determinant() -> None:
    m, f = _m(), _f()
    assert all(m.delta(s) == f.phase(s) for s in SECTORS) and m.delta("leptons") == Fraction(2, 9)


def test_no_way_and_no_order_of_ticks_is_named() -> None:
    """the turn of a step through the matrix is one for every pair of directions at right angles, delta forward and minus
    delta back; and two days close a path that turns by twice delta"""
    m, f = _m(), _f()
    for s in SECTORS:
        assert m.turns_in_any_frame(s) == {f.phase(s)} and m.two_days(s) == (True, 2 * f.phase(s))


def test_tick_after_tick_is_not_delta() -> None:
    """in the order of time two days close too, and turn by another angle: the matrix is read, not the path"""
    m, f = _m(), _f()
    for s in SECTORS:
        paths = m.two_days_tick_by_tick(s)
        assert all(closed for closed, _ in paths) and 2 * f.phase(s) not in {abs(t) for _, t in paths}


def test_the_year_is_where_the_two_loops_meet() -> None:
    """on the states the day's loop has sixty ticks and the second twenty-four; both are back after a year, not before"""
    counts = importlib.import_module("physics.math.counts")
    assert _m().rounds_until_both_are_back() == (counts.YEAR, {"day": 2, "second": 5})


def main() -> int:
    return run_module(globals())


if __name__ == "__main__":
    sys.exit(main())

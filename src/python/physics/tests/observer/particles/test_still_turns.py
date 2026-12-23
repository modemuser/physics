"""The turns the generation step leaves still (run 2935). An EQUATION chapter, written first.

A mass joins one left state to one right state. The equation added squares over twenty mirrors one by one, and the up
quark has three mirrors of its own, so one left state had two right ones. The generation step P moves those three round.
What P leaves still is their sum over sqrt3.

Targets, established physics: one mass term a flavour, a left state with one right state (Dirac 1928); the two halves of
a particle have one mass; photon and gluons have none; the W's mass squared to the Z's is 5/8 where sin^2 is 3/8
(Georgi, Glashow 1974). No mass ratio is judged here (test_one_formula_ratios).
"""
from __future__ import annotations

import importlib
import sys
from fractions import Fraction

from physics.tests.targets import run_module

SECTORS = ("leptons", "down", "up")
TOL = 1e-8


def _m():
    return importlib.import_module("physics.observer.particles.still_turns")


def _f():
    return importlib.import_module("physics.observer.particles.one_formula")


def test_target_a_left_state_has_one_right_state() -> None:
    """one turn joins a sector's halves; with the mirrors one by one the up quark has three, and two right states to a
    left one"""
    m = _m()
    assert {s: m.joins(s) for s in SECTORS} == {"leptons": 1, "down": 1, "up": 1}
    assert {s: m.joins_by_mirrors(s) for s in SECTORS} == {"leptons": 1, "down": 1, "up": 3}
    assert {s: m.partners_by_mirrors(s) for s in SECTORS} == {"leptons": {1}, "down": {1}, "up": {2}}


def test_target_a_generation_mode_goes_over_whole_or_not_at_all() -> None:
    """the join's share on each mode: one, or nought on the up quarks' still one"""
    m = _m()
    assert {s: m.shares(s) for s in SECTORS} == {"leptons": (1, 1, 1), "down": (1, 1, 1), "up": (0, 1, 1)}


def test_the_step_moves_the_twenty_mirrors_in_threes_and_leaves_two() -> None:
    m = _m()
    assert sorted(len(t.mirrors) for t in m.turns()) == [1, 1, 3, 3, 3, 3, 3, 3]
    assert len({h for t in m.turns() for h in t.mirrors}) == 20
    assert m.moved_mirrors() == 18 and m.all_still()


def test_each_still_turn_is_a_mirror_again() -> None:
    """a quarter turn on 112, two on 2, none on 134 of the 248, as any mirror of E8"""
    m = _m()
    assert all(m.tally(t) == {0: 134, 1: 112, 2: 2} for t in m.turns())


def test_the_eight_close_and_one_is_the_step_itself() -> None:
    """so(4) and two turns that commute with all: the step's own, a third of a turn of which is P, and the up quarks'"""
    m = _m()
    assert m.closes() and m.dimension() == 8 and m.brackets_span() == 6
    assert m.names_of_the_central_two() == {"the step", "up"} and m.step_error() < TOL


def test_target_photon_and_gluons_keep_none_and_w_to_z_is_five_eighths() -> None:
    """on every one of the eight, so no weight of theirs matters"""
    m = _m()
    assert set(m.w_and_z_by_turn()) == {(Fraction(0), Fraction(0)), (Fraction(1), Fraction(8, 5))}
    c = m.carriers_squared()
    assert c["photon"] == c["gluon"] == 0 and c["W"] / c["Z"] == Fraction(5, 8)


def test_target_left_and_right_half_have_one_mass() -> None:
    m = _m()
    for s in SECTORS:
        a, b = m.masses_squared(s, 0), m.masses_squared(s, 1)
        assert max(abs(x - y) for x, y in zip(a, b)) < TOL, (s, a, b)


def test_leptons_and_down_quarks_keep_their_masses() -> None:
    m = _m()
    assert all(m.against_the_mirrors(s) < TOL for s in ("leptons", "down"))


def test_every_mass_is_the_bracket_squared_times_the_share() -> None:
    m, f = _m(), _f()
    for s in SECTORS:
        want = sorted(h * b ** 4 for h, b in zip(m.shares(s), f.bracket(s)))
        assert max(abs(x - y) for x, y in zip(m.masses_squared(s), want)) < TOL, s


def test_the_equation_uses_them() -> None:
    """leptons and down quarks; the up quarks have two turns in one go besides (test_two_in_one_go, run 2939). The mirror goes there
    and back since run 2940 (test_mirror_both_ways), which leaves sin(delta/2) of every mass, and each of the
    four ways in C counts one quarter (test_split_and_join, run 2946)"""
    import math
    m, f = _m(), _f()
    for s in ("leptons", "down"):
        left = math.sin(float(f.phase(s)) / 2) ** 2
        assert max(abs(64 * x * x - left * y) for x, y in zip(f.masses(s), m.masses_squared(s))) < TOL, s
    c = f.carrier_masses()
    assert abs(c["W"] ** 2 / c["Z"] ** 2 - 5 / 8) < TOL and c["photon"] == c["gluon"] == 0
    assert abs(4 * c["W"] ** 2 - 3 * float(m.carriers_squared()["W"])) < TOL   # one of four leads onto matter (test_one_spin)


def main() -> int:
    return run_module(globals())


if __name__ == "__main__":
    sys.exit(main())

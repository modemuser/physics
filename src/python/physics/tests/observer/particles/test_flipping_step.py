"""One rule for the turn of one mirror and of two (run 2944). An EQUATION chapter, written first.

A mirror's step was given the turn of a generation's step, delta, since it is as long. The turn is an area between the step at
one quarter of the coil and at the next, and in between, half a frame, the state has become its weak partner. Asked here: what
does a step turn by whose part on the clock of two turns over on the way?

Targets, established physics: a state that is back is back whole (Bloch 1928; the shifts close); what is measured is its own
conjugate (Dirac 1930); both halves of a particle have one mass (Dirac 1928).
"""
from __future__ import annotations

import importlib
import math
import sys
from fractions import Fraction

from physics.tests.targets import run_module

SECTORS = ("leptons", "down", "up")
HALF = Fraction(1, 2)
TOL = 1e-7


def _m():
    return importlib.import_module("physics.observer.particles.flipping_step")


def test_half_a_frame_is_the_weak_mirror() -> None:
    """fifteen ticks: colour's clock and the ring's are home, the clock of two is over; on the roots and on the lifted states"""
    m = _m()
    assert m.half_a_frame_is_the_weak_mirror() and m.left_halves_become_their_weak_partners()


def test_target_the_shifts_close() -> None:
    m = _m()
    assert all(m.closes(s) for s in SECTORS)


def test_a_generations_step_keeps_delta() -> None:
    """it lies in the ring and has no part on the clock of two"""
    m = _m()
    for s in SECTORS:
        assert m.generation_step_in_delta(s) == 1, s


def test_one_rule_for_one_mirror_and_two() -> None:
    """half of delta and three halves: n less the step's part on the clock of two"""
    m = _m()
    for s in SECTORS:
        assert m.mass_step_in_delta(s) == {1: HALF, 2: 3 * HALF}, s


def test_the_turns_of_single_mirrors_add_up_to_it() -> None:
    """a mirror with a part on the clock of two half, one without it whole: two in one go are one of each"""
    m = _m()
    assert m.still_turns_in_delta() == {"weak": {HALF}, "step": {Fraction(1)}}
    assert m.pairs_in_delta() == {3 * HALF}


def test_what_is_left_there_and_back() -> None:
    from physics.observer.particles import mass_in_ticks as MT
    for s in SECTORS:
        d = float(MT.delta(s))
        assert abs(MT.left_there_and_back(s, 1) - math.sin(d / 2)) < TOL
        assert abs(MT.left_there_and_back(s, 2) - math.cos(3 * d / 2)) < TOL


def test_target_the_mirror_is_its_own_conjugate_and_halves_have_one_mass() -> None:
    from physics.observer.particles import each_way_half as EH
    from physics.observer.particles import mirror_both_ways as MB
    for s in SECTORS:
        assert MB.own_conjugate(s)
        assert max(abs(x - y) for x, y in zip(EH.masses_squared(s, 0), EH.masses_squared(s, 1))) < TOL, s


def test_the_equation_uses_it() -> None:
    from physics.observer.particles import mass_in_ticks as MT
    from physics.observer.particles import one_formula as F
    for s in SECTORS:
        assert max(abs(x - y) for x, y in zip(MT.masses(s), F.masses(s))) < TOL, s


def main() -> int:
    return run_module(globals())


if __name__ == "__main__":
    sys.exit(main())

"""A particle's body is its own two halves (run 2943). An EQUATION chapter, written first.

The body whose ticks give delta was "a left and a right of a generation that E8 joins". For electrons and down quarks that is the
particle; for the up quarks it was two up quarks of unlike colour, with charge 4/3.

Targets, established physics: a Dirac particle is one left and one right state of the same charge and colour (Dirac 1928; Glashow
1961, Weinberg 1967); the gluons turn both halves alike (Fritzsch, Gell-Mann 1973).
"""
from __future__ import annotations

import importlib
import math
import sys
from fractions import Fraction

from physics.tests.targets import run_module

SECTORS = ("leptons", "down", "up")
CHARGE = {"leptons": Fraction(-1), "down": Fraction(-1, 3), "up": Fraction(2, 3)}
TOL = 1e-7


def _m():
    return importlib.import_module("physics.observer.particles.own_halves")


def _f():
    from physics.observer.particles import one_formula as F
    return F


def test_target_a_body_has_twice_its_particles_charge_and_one_colour() -> None:
    """left and right half fused: the charge of each is the particle's, and the colour the same"""
    m = _m()
    for s in SECTORS:
        assert m.charges_of_the_halves(s) == {(CHARGE[s], CHARGE[s], True)}, s


def test_the_mass_step_joins_the_same_two_halves() -> None:
    """the body is left plus right, the step left less right (mass_in_ticks)"""
    from physics.observer.particles import mass_in_ticks as MT
    m = _m()
    for s in SECTORS:
        assert m.steps_of_the_bodies(s) == {MT.steps(s)}, s


def test_energy_and_momentum_of_the_three_bodies() -> None:
    f = _f()
    assert {s: f.energy_momentum(s) for s in SECTORS} == {"leptons": (27, 9), "down": (51, 1), "up": (35, 5)}


def test_delta_of_the_three() -> None:
    from physics.observer.particles import mass_in_ticks as MT
    f, want = _f(), {"leptons": Fraction(2, 9), "down": Fraction(650, 2601), "up": Fraction(12, 49)}
    assert {s: f.phase(s) for s in SECTORS} == want == {s: MT.delta(s) for s in SECTORS}


def test_the_clock_of_three_is_in_delta() -> None:
    """its ten c^2 stand on both kinds of tick alike, so it draws delta towards one quarter; without it a quark's body has another"""
    m = _m()
    assert m.delta_without_the_clock_of_three("leptons") == Fraction(2, 9)
    for s in ("down", "up"):
        assert m.delta_without_the_clock_of_three(s) < _f().phase(s) < Fraction(1, 4), s


def test_target_the_gluons_turn_both_halves_alike() -> None:
    """every part of the equation commutes with all eight gluons, so between two steps the clock of three drops out"""
    assert _m().every_part_commutes_with_the_gluons()


def test_muon_and_charm_quark_are_told_apart() -> None:
    f = _f()
    assert f.masses("up")[1] / f.masses("leptons")[1] - 1 > 0.1             # a difference, no digit of rounding


def test_the_equation_uses_it() -> None:
    from physics.observer.particles import mass_in_ticks as MT
    f = _f()
    for s in SECTORS:
        assert max(abs(x - y) for x, y in zip(f.masses(s), MT.masses(s))) < TOL, s
    assert abs(MT.left_there_and_back("up", 2) - math.cos(18 / 49)) < TOL   # number: three halves of delta


def main() -> int:
    return run_module(globals())


if __name__ == "__main__":
    sys.exit(main())

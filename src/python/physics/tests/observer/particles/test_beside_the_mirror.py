"""Why the generations' step stands beside the mirror, and why it stays still (run 2959). An EQUATION chapter, written first.

Targets: three generations of one charge and colour (PDG); Koide 1982, 2/3, at every angle.
"""
from __future__ import annotations

import importlib
import sys
from fractions import Fraction

from physics.tests.targets import run_module

CHARGED = ("leptons", "down", "up")


def _m():
    return importlib.import_module("physics.observer.particles.beside_the_mirror")


def test_target_mirror_and_step_are_equally_near() -> None:
    """what one turn reaches in the three generations, charge and colour kept: (the same half of the others, the own other
    half, the others' other half); from either half"""
    m = _m()
    assert {s: m.one_turn_away(s) for s in CHARGED} == {"leptons": (2, 1, 0), "down": (2, 1, 0), "up": (2, 0, 2)}


def test_the_three_other_halves_are_not_equally_near() -> None:
    """(own, the others'), by the square of the distance"""
    m = _m()
    assert {s: m.other_halves(s) for s in CHARGED} == {"leptons": (2, 4), "down": (2, 4), "up": (4, 2)}


def test_target_koide_from_four_ways_alike() -> None:
    """mirror and step, there and back, a quarter each: 2/3 whatever the angle; the three neighbours alike do not"""
    m = _m()
    assert all(abs(m.koide(twelfths) - 2 / 3) < 1e-12 for twelfths in range(12))
    assert abs(m.koide(1, by_neighbours=True) - 2 / 3) > 0.5


def test_an_exchange_of_two_generations_turns_the_step_round() -> None:
    m = _m()
    assert all(m.is_an_exchange(i) for i in range(3))


def test_what_acts_tells_no_generation_from_another() -> None:
    """every exchange takes each of the eight turns to itself or to itself turned back, and no sense is told"""
    m = _m()
    assert all(set(m.eight_under_exchange(i)) <= {1, -1} and len(m.eight_under_exchange(i)) == 8 for i in range(3))


def test_an_exchange_turns_delta_over_and_keeps_the_masses() -> None:
    m = _m()
    assert all(m.masses_under_exchange_off(s) < 1e-9 for s in CHARGED)


def test_round_the_three_the_sum_of_steps_has_a_sign() -> None:
    """left loose: the ring's three one-turns added go round to 1 or to -1; the equation's step to 1 on every half"""
    m = _m()
    assert m.round_the_three() == {"leptons": (1, 1), "down": (-1, -1), "up": (-1, 1)}
    assert m.the_equations_step_goes_round_to() == Fraction(1)


def main() -> int:
    return run_module(globals())


if __name__ == "__main__":
    sys.exit(main())

"""Every tick stands at a right angle to the last one (run 2954). An EQUATION chapter, written first.

Targets: Einstein 1905, E^2 - p^2 = m^2, on every root and every body; Pythagoras; Cauchy and Binet 1812.
"""
from __future__ import annotations

import importlib
import sys

from physics.tests.targets import run_module

SECTORS = ("leptons", "down", "up")


def _m():
    return importlib.import_module("physics.observer.particles.right_angles")


def test_every_step_is_at_a_right_angle_to_the_last() -> None:
    assert _m().each_at_a_right_angle_to_the_last()


def test_target_only_a_right_angle_gives_the_mass() -> None:
    """steps a tick apart turned by k sixtieths of a round: four times the areas squared are E^2 - p^2 on all vectors for
    a quarter round and for three, and for no other"""
    assert _m().angles_that_give_the_mass() == (15, 45)


def test_target_energy_is_the_diagonal_and_mass_the_rectangle() -> None:
    """the even ticks one side, the odd ticks the other: diagonal squared E, area m/2, on every body"""
    m = _m()
    for s in SECTORS:
        assert m.diagonal_squared(s) == m.energy(s) and 4 * m.area_squared(s) == m.mass_squared(s)


def test_delta_is_two_brackets_of_the_diagonal() -> None:
    """with the diagonal at the angle f to a side, delta = cos^2 f sin^2 f = b(2f) b(2f + half a turn)"""
    m = _m()
    assert all(abs(m.by_brackets(s) - float(m.delta(s))) < 1e-12 for s in SECTORS)


def test_not_all_ticks_are_at_right_angles_to_each_other() -> None:
    """then the areas would give nearly a half for every body; even ticks lie along even ones"""
    m = _m()
    assert all(m.with_all_at_right_angles(s) > 0.45 for s in SECTORS)


def main() -> int:
    return run_module(globals())


if __name__ == "__main__":
    sys.exit(main())

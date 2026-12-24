"""The generations' boost: the one direction of E8 that nothing in the equation sees, and what a stretch along it does (run
2964). An EQUATION chapter, written first; the owner's: build it in.

Targets: a boost's Doppler factors (Einstein 1905); Georgi and Jarlskog 1979, the light mass times the middle one alike for
down quarks and leptons, as a relation; E8 over E7, 248 = 1 + 56 + 134 + 56 + 1 (Freudenthal 1954).
"""
from __future__ import annotations

import importlib
import sys
from fractions import Fraction

from physics.tests.targets import run_module

F = Fraction
SECTORS = ("leptons", "down", "up")


def _m():
    return importlib.import_module("physics.observer.particles.boost_of_the_wheel")


def test_one_direction_of_e8_is_seen_by_nothing() -> None:
    """how many commute with the generations' step; with the eight turns too; with the gluons too; with the W too"""
    assert _m().unseen_directions() == (134, 17, 3, 1)


def test_target_e8_over_e7() -> None:
    """that direction reads 2, 1, 0, -1, -2 on 1, 56, 134, 56, 1 states"""
    assert _m().grades() == {2: 1, 1: 56, 0: 134, -1: 56, -2: 1}


def test_on_matter_it_is_the_wheels_own() -> None:
    """0, 1, -1 on the heaviest, the lightest and the middle one, both halves; J of run 2952 but on two states"""
    m = _m()
    assert all(m.on_the_wheel(s) == (0, 1, -1) for s in SECTORS)
    assert m.states_where_j_differs() == 2


def test_a_turn_along_it_changes_no_mass() -> None:
    m = _m()
    assert all(m.off_after_a_turn(s, by) < 1e-9 for s in SECTORS for by in (0.3, 1.0))


def test_target_any_stretch_along_it_keeps_the_balance() -> None:
    """the light mass times the middle one, and the heaviest, stay, whatever the size; one is times k, the other over k"""
    m = _m()
    for s in SECTORS:
        for k in (1.5, 3.0, 7.0):
            heavy, light, middle = m.stretched(s, k)
            assert max(abs(heavy - 1), abs(light / k - 1), abs(middle * k - 1)) < 1e-7, (s, k)


def test_target_it_is_a_boost() -> None:
    """Doppler's factors ahead and behind, of a speed of 0, 4/5 and 5/13 for electron, down and up quark"""
    m = _m()
    assert {s: m.speed(s) for s in SECTORS} == {"leptons": 0, "down": F(4, 5), "up": F(5, 13)}
    assert m.off_dopplers_law() < 1e-12


def test_the_size_is_the_share_of_the_whole() -> None:
    """of the second loop's sum: an electron is its own whole, a quark's is the proton"""
    assert {s: _m().share(s) for s in SECTORS} == {"leptons": 1, "down": F(1, 3), "up": F(2, 3)}


def test_with_it_the_masses_are_those_of_run_2952() -> None:
    m, dh = _m(), importlib.import_module("physics.observer.particles.day_and_height")
    assert all(abs(a / b - 1) < 1e-7 for s in SECTORS for a, b in zip(m.masses(s), dh.masses(s)))


def main() -> int:
    return run_module(globals())


if __name__ == "__main__":
    sys.exit(main())

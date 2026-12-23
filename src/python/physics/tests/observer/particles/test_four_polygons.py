"""Four polygons and one whole number: energy, momentum and mass in halves, thirds, fifths and thirtieths, and three
generations as five corners less two (run 2960). An EQUATION chapter, written first; the owner's.

Targets: the lengths of SU(p)'s weights, k (p - k)/p (Cartan 1913); the charges of one generation (PDG; Glashow 1961);
E^2 - p^2 = m^2 (Einstein 1905); three generations (LEP 1989 to 2006, PDG).
"""
from __future__ import annotations

import importlib
import sys
from fractions import Fraction

from physics.tests.targets import run_module

F = Fraction


def _m():
    return importlib.import_module("physics.observer.particles.four_polygons")


def _f():
    return importlib.import_module("physics.observer.particles.one_formula")


def test_target_the_length_of_corners() -> None:
    """one corner of the two-gon, one or two of the triangle, one or two of the pentagon"""
    m = _m()
    assert m.length(1, 2) == F(1, 2) and m.length(1, 3) == m.length(2, 3) == F(2, 3)
    assert (m.length(1, 5), m.length(2, 5)) == (F(4, 5), F(6, 5)) and m.length(0, 5) == 0


def test_target_one_number_says_which_matter() -> None:
    """n is six times the hypercharge's size; n mod 2, 3 and 5 are the corners: PDG's five kinds of matter, and the X"""
    assert _m().kinds_by_number() == {
        1: "a weak pair, coloured, on one corner", 2: "coloured, on a pair", 3: "a weak pair, on a pair",
        4: "coloured, on one corner", 5: "a weak pair, coloured", 6: "on one corner"}


def test_every_root_outside_the_day_follows_its_number() -> None:
    """lengths and energy, 212 roots"""
    assert _m().roots_that_follow() == (212, 212)


def test_only_six_numbers_have_a_roots_length() -> None:
    """so the mirrors outside the day are of six kinds (least_moved.py)"""
    m, lm = _m(), importlib.import_module("physics.observer.particles.least_moved")
    assert m.numbers_of_length(2, up_to=60) == (1, 2, 3, 4, 5, 6) == tuple(lm.kinds())


def test_target_energy_and_momentum_of_everything() -> None:
    """E = 30 (two-gon/2 + triangle/3 + pentagon/5 + n^2/900), p^2 = 2 (two-gon) n^2, so p = n on one corner of the two-gon
    and nought off it; on all roots and bodies"""
    m = _m()
    assert m.energy_off() == 0 and m.momentum_off() == 0


def test_target_the_three_bodies() -> None:
    """(n, E, p) and delta = (E^2 - p^2)/4 E^2"""
    m, f = _m(), _f()
    assert {s: m.body(s) for s in ("leptons", "down", "up")} == {"leptons": (9, 27, 9), "down": (1, 51, 1), "up": (5, 35, 5)}
    assert all(m.delta(s) == f.body_phase(s) for s in ("leptons", "down", "up"))


def test_target_three_generations_are_five_corners_less_the_mirrors_two() -> None:
    """each of the ten mirrors alone: it stands on a pair, and joins the halves of the electrons and of the down quarks,
    colour by colour, on the three other corners and of no others"""
    m = _m()
    assert m.mirrors_stand_on() == {2} and len(m.joined_alone("leptons")) == 10
    for s in ("leptons", "down"):
        assert m.joined_alone(s) == [(3, True)] * 10, s


def test_the_up_quarks_it_joins_stand_on_its_own_two() -> None:
    """so this is no count of the up quarks' generations"""
    assert _m().joined_alone("up") == [(2, False)] * 10


def main() -> int:
    return run_module(globals())


if __name__ == "__main__":
    sys.exit(main())

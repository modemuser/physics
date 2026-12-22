"""The central equation with fewer put-ins (run 2920). An EQUATION chapter, written first.

Two sentences less: the mirrors' counts add because their symmetry has one invariant; where a mass lands is the
textbook's rule, opposite hands, among the three observed generations.

Targets, established physics: a Dirac particle's left and right half have one mass (Dirac 1928), for every charged
fermion; a mass joins opposite hands, or a neutral particle to its own antiparticle (Majorana 1937); photon and gluons
have none; the W's mass squared to the Z's is cos^2 of the mixing angle, 5/8 where sin^2 is 3/8 (Georgi, Glashow 1974).
"""
from __future__ import annotations

import importlib
import sys
from fractions import Fraction

from physics.tests.targets import run_module

SECTORS = ("leptons", "down", "up")
NEUTRINO_ANGLES = (Fraction(42, 169), Fraction(6, 25))


def _m():
    return importlib.import_module("physics.observer.particles.fewer_put_ins")


def test_the_mirrors_close_and_have_one_invariant() -> None:
    """twenty generators, closed; of all weights a mirror could have, only equal ones keep the symmetry"""
    m = _m()
    assert m.closes() and m.dimension() == 20 and m.free_weights() == 1 and m.equal_weights_are_kept()


def test_the_counts_are_that_invariant() -> None:
    m = _m()
    assert m.count_is_the_invariant() < 1e-7
    assert m.values() == {0: 15, 8: 60, 10: 128, 12: 20, 16: 25}


def test_the_turn_by_the_charge_is_the_one_still_direction_left() -> None:
    """no mirror and no gluon carries charge, and beside their still directions there is one more"""
    m = _m()
    assert m.other_still_directions() == 1 and m.the_other_is_the_charge()


def test_target_w_to_z() -> None:
    """5/8 with the mirrors; with every turn of their D5 counted it would be 45/64, so the mirrors alone act"""
    m = _m()
    assert m.every_turn_is_an_invariant()
    assert m.w_to_z() == Fraction(5, 8) and m.w_to_z(every_turn=True) == Fraction(45, 64)


def test_target_left_and_right_half_have_one_mass() -> None:
    """the whole equation, read from the left half and from the right half"""
    m = _m()
    for s in SECTORS:
        a, b = m.masses_squared(s, 0), m.masses_squared(s, 1)
        assert max(abs(x - y) for x, y in zip(a, b)) < 1e-9, (s, a, b)


def test_every_ring_place_would_split_the_halves() -> None:
    """a mirror's strength from each half: with all five ring places the electron's and the down's halves differ (the
    up's do not), with the three generations every pair agrees"""
    m = _m()
    assert {s: (m.strength(s, 0, "five"), m.strength(s, 1, "five")) for s in SECTORS} == {
        "leptons": (3, 6), "down": (6, 3), "up": (4, 4)}
    assert {s: (m.strength(s, 0), m.strength(s, 1)) for s in SECTORS} == {"leptons": (1, 1), "down": (1, 1), "up": (2, 2)}


def test_the_hands_rule_lands_a_neutrino_where_it_was_put() -> None:
    """on its antineutrino and on the two ring roots that are steps between the generations"""
    m = _m()
    assert m.neutrino_lands() == {("antineutrino", 1), ("step", 2)} and m.steps_are_the_partners()


def test_the_masses_are_the_equations() -> None:
    m = _m()
    assert all(m.against_the_equation(s) < 1e-9 for s in SECTORS)
    assert all(m.neutrinos_against_the_equation(d) < 1e-9 for d in NEUTRINO_ANGLES)


def main() -> int:
    return run_module(globals())


if __name__ == "__main__":
    sys.exit(main())

"""The neutrinos under the Higgs's mirrors (run 2914). An EQUATION chapter, written first; no mass ratio in it.

    m^2 = sum over the mirrors S of |C S C x|^2 onto what is the state's own: its other half, and its antiparticle

Targets, established physics: no charged state turns into its antiparticle (charge conservation); a neutrino's mass by
itself takes two Higgs steps (Weinberg 1979: T3 and Y change by one, the charge by nought); every neutrino has a mass
(PDG: at least two of three); a particle and its antiparticle have one mass.
"""
from __future__ import annotations

import importlib
import sys
from fractions import Fraction

from physics.tests.targets import run_module

ANGLES = (0.0, 0.2, 1.0, 2.5)


def _m():
    return importlib.import_module("physics.observer.particles.neutrino_mirror")


def test_target_no_charged_state_is_turned_into_its_antiparticle() -> None:
    """a mirror reverses the root it stands in and no other; the Higgs's four are neutral"""
    m = _m()
    assert m.reversed_by_the_higgs() == m.higgs_roots_and_opposites()
    assert m.charges_of(m.reversed_by_the_higgs()) == {0}


def test_target_a_neutrino_is_reversed_in_two_higgs_steps() -> None:
    m = _m()
    assert all(step == (0, Fraction(1), Fraction(1)) for step in m.steps_of_reversal())


def test_no_higgs_mirror_reverses_a_partner() -> None:
    """the partners' six roots are reversed by the mirrors of the generations' triangle alone"""
    m = _m()
    assert not m.partners() & m.reversed_by_the_higgs()
    assert m.partners() == m.reversed_by_the_triangle()


def test_neutrinos_partners_and_antineutrinos_are_one_closed_set() -> None:
    """twelve roots, kept as a set by the three up mirrors and by the triangle's three: the roots of an A3"""
    m = _m()
    assert m.closed_set() == (12, 3)


def test_each_neutrino_two_ways_onto_partners_and_one_onto_itself() -> None:
    assert _m().ways() == ((2, 1), (2, 1), (2, 1))


def test_target_every_neutrino_has_a_mass() -> None:
    m = _m()
    assert all(min(m.masses_squared(d)) > 1e-9 for d in ANGLES)


def test_target_neutrino_and_antineutrino_have_one_mass() -> None:
    m = _m()
    assert all(abs(a - b) < 1e-9 for d in ANGLES for a, b in zip(m.masses_squared(d), m.masses_squared(d, True)))


def test_the_same_rule_leaves_the_charged_sectors_as_they_are() -> None:
    """the antiparticle's part is nought on them"""
    m = _m()
    assert all(m.own_antiparticle_part(s) < 1e-12 for s in ("leptons", "down", "up"))


def test_a_reversal_counts_one_as_a_step_and_two_as_quarter_turns() -> None:
    """the mirror swaps neutrino and antineutrino: one mixture of the two makes two quarter turns, the other none; so
    on this root alone the rule of matter and the rule of the carriers count differently"""
    m = _m()
    assert m.reversal_counts() == (1, 2) and m.quarter_turns_of_the_mixtures() == (0, 2)


def test_a_partner_goes_to_neutrinos_only_and_is_not_heavy() -> None:
    """two mirrors take each partner to a neutrino or an antineutrino, the other two leave it: no mass by itself"""
    assert _m().partner_ways() == ((2, 0),) * 6


def main() -> int:
    return run_module(globals())


if __name__ == "__main__":
    sys.exit(main())

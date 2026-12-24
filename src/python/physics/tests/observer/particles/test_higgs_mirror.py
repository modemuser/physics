"""The Higgs as mirrors (run 2913). An EQUATION chapter, written first; no mass ratio of matter in it.

A mirror in a root, lifted to the 248, is a turn of order four. It turns a state by nought, one or two quarter turns;
    m^2 = the mean of (quarter turns)^2, added over the Higgs's mirrors, C on either side on matter.
Targets, established physics: photon and gluons massless; m_W = m_Z cos(theta_W); a particle and its antiparticle have
one mass; every charged fermion has a mass.
"""
from __future__ import annotations

import importlib
import sys
from fractions import Fraction

from physics.tests.targets import run_module

SECTORS = ("leptons", "down", "up")
ANGLES = (0.0, 0.2, 1.0, 2.5)


def _m():
    return importlib.import_module("physics.observer.particles.higgs_mirror")


def test_a_mirror_turns_by_nought_one_or_two_quarters() -> None:
    m = _m()
    assert all(m.quarter_turns(h) == {0: 134, 1: 112, 2: 2} for h in m.mirrors("all"))


def test_one_mirror_joins_every_electron_and_down_to_its_own_right_half() -> None:
    """and leaves the up quarks and the gluons where they are"""
    m = _m()
    assert len(m.mirrors("lepton")) == 1
    assert m.own_half("leptons", "lepton") == m.own_half("down", "lepton") == ((1, 0, 0), (0, 1, 0), (0, 0, 1))
    assert m.moved("Q_up", "lepton") == m.moved("u", "lepton") == m.moved("gluon", "lepton") == 0


def test_three_mirrors_join_the_up_quarks_each_two_of_three() -> None:
    """the generation cycle carries them round; left g and right g' are joined by one mirror if g and g' differ"""
    m = _m()
    assert len(m.mirrors("up")) == 3 and m.cycle_carries_round("up")
    assert m.own_half("up", "up") == ((0, 1, 1), (1, 0, 1), (1, 1, 0))


def test_target_the_carriers() -> None:
    """under every mirror by itself, so under any number of them"""
    m = _m()
    for h in m.mirrors("all"):
        c = m.carriers_squared(h)
        assert c == {"photon": 0, "gluon": 0, "W": 1, "Z": Fraction(8, 5)}
        assert c["W"] == c["Z"] * (1 - Fraction(3, 8))


def test_target_particle_and_antiparticle() -> None:
    m = _m()
    assert all(m.particle_against_opposite(s, d) < 1e-9 for s in SECTORS for d in ANGLES)


def test_target_every_charged_fermion_has_a_mass() -> None:
    m = _m()
    assert {s: m.strengths_squared(s) for s in SECTORS} == {"leptons": (1, 1, 1), "down": (1, 1, 1), "up": (2, 2, 2)}
    assert all(min(m.masses_squared(s, d)) > 1e-9 for s in SECTORS for d in (0.2, 1.0))


def test_leptons_and_down_quarks_are_the_earlier_equations() -> None:
    m = _m()
    assert all(m.earlier_error(s) < 1e-10 for s in ("leptons", "down"))


def test_an_up_mirror_turns_its_own_generations_neutrino_into_the_antineutrino() -> None:
    """its root is that neutrino's root or the opposite; the other two neutrinos go to roots with no charge"""
    assert _m().neutrinos_under_up_mirrors() == (("opposite", "neutral", "neutral"), ("neutral", "opposite", "neutral"),
                                                 ("neutral", "neutral", "opposite"))


def main() -> int:
    return run_module(globals())


if __name__ == "__main__":
    sys.exit(main())

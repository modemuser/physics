"""The turn about the photon's own direction, by the charge (run 2916). An EQUATION chapter, written first.

A state of charge q is turned by q times the angle. Its quarter turns squared are added to the mirrors' (all_mirrors).
Targets, established physics: photon and gluons massless, nothing else; m_W = m_Z cos(theta_W); a particle and its
antiparticle have one mass.
"""
from __future__ import annotations

import importlib
import sys
from fractions import Fraction

from physics.tests.targets import run_module


def _m():
    return importlib.import_module("physics.observer.particles.charge_turn")


def test_the_turn_commutes_with_every_allowed_mirror() -> None:
    assert _m().commutes_with_the_mirrors()


def test_the_w_allows_whole_turns_only() -> None:
    """of the angles up to three turns, in twelfths of a turn, m_W = m_Z cos(theta_W) holds at the whole turns, and of
    these three turns do nothing; so the least angle that acts is one turn, and nobody picks it"""
    m = _m()
    twelfths = [Fraction(k, 12) for k in range(1, 37)]
    assert [t for t in twelfths if m.w_and_z_hold(t)] == [1, 2, 3]
    assert [t for t in twelfths if m.w_and_z_hold(t) and m.unmoved(t) == 9] == [1, 2]


def test_target_the_carriers() -> None:
    c = _m().carriers_squared()
    assert c["photon"] == c["gluon"] == 0 and c["W"] == c["Z"] * (1 - Fraction(3, 8)) == 10
    assert c["X"] == Fraction(16, 9)


def test_target_nothing_massless_but_photon_and_gluons() -> None:
    assert _m().unmoved() == 9


def test_target_particle_and_antiparticle() -> None:
    m = _m()
    assert all(m.quarter_turns(q) == m.quarter_turns(-q) for q in m.charges())


def test_one_turn_moves_what_has_colour_like_a_quark() -> None:
    """by a third of a turn, all of them alike; whole charges and the gluons are back where they were"""
    m = _m()
    assert m.turned() == {"whole charge": {0}, "third of a charge": {Fraction(4, 3)}}


def test_the_masses_of_matter_do_not_change() -> None:
    m = _m()
    assert all(m.matter_error(s, d) < 1e-9 for s in ("leptons", "down", "up") for d in (0.0, 0.2, 1.0))


def main() -> int:
    return run_module(globals())


if __name__ == "__main__":
    sys.exit(main())

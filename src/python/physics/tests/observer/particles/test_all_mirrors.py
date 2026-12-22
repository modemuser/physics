"""Every mirror at once (run 2915). An EQUATION chapter, written first; no mass ratio of matter in it.

E8 has 120 mirrors. Targets, established physics: photon and gluons massless, so no mirror that acts stands in a root
with charge or colour; m_W = m_Z cos(theta_W). That nothing else is massless takes the turn by the charge
besides (test_charge_turn).
"""
from __future__ import annotations

import importlib
import sys
from fractions import Fraction

from physics.tests.targets import run_module


def _m():
    return importlib.import_module("physics.observer.particles.all_mirrors")


def test_twenty_of_the_120_mirrors_leave_photon_and_gluons() -> None:
    """the roots without charge and colour: forty, spanning five of the eight dimensions, a D5"""
    m = _m()
    assert (len(m.every()), len(m.allowed())) == (120, 20)
    assert m.shape(m.allowed()) == (40, 5) and m.is_d5()


def test_the_equation_has_seven_of_them() -> None:
    """four of the Higgs, three of the generations' triangle: closed under one another, four dimensions"""
    m = _m()
    assert len(m.in_the_equation()) == 7 and set(m.in_the_equation()) <= set(m.allowed())
    assert m.closed(m.in_the_equation()) and m.shape(m.in_the_equation()) == (14, 4)


def test_target_the_carriers_with_all_twenty() -> None:
    m = _m()
    c = m.carriers_squared()
    assert c["photon"] == c["gluon"] == 0 and c["W"] == c["Z"] * (1 - Fraction(3, 8)) != 0


def test_what_no_allowed_mirror_moves() -> None:
    """an SU(4): eight gluons, the photon, and six coloured carriers of charge 4/3"""
    m = _m()
    assert (m.unmoved(m.in_the_equation()), m.unmoved(m.allowed())) == (19, 15)
    assert m.unmoved_roots() == {(False, Fraction(0)): 6, (True, Fraction(4, 3)): 6}


def test_with_all_twenty_matter_is_told_apart_by_charge_alone() -> None:
    """how many of the twenty move a state: one number for all generations; the electron's is the W's and the down's"""
    m = _m()
    assert m.counts() == {"electron": {10}, "down": {10}, "W": {10}, "up": {8}}


def test_the_charged_masses_are_the_same_with_all_twenty() -> None:
    """of the twenty only the Higgs's four take a charged state to its own other half: nobody picks them"""
    m = _m()
    assert all(m.matter_error(s, d) < 1e-9 for s in ("leptons", "down", "up") for d in (0.0, 0.2, 1.0, 2.5))
    assert m.joining_own_halves() == m.the_higgs_mirrors()


def test_neutrinos_and_partners_count_alike() -> None:
    """thirteen mirrors move each, one of them reverses it: the generations' mirrors give the partners the mass by
    themselves that the Higgs's give the neutrinos, and no more, so they are not heavy"""
    m = _m()
    assert m.neutral_counts() == {"neutrino": {(13, 1)}, "partner": {(13, 1)}}


def test_only_a_turn_about_the_photon_is_left() -> None:
    """what commutes with photon and gluons has 46 dimensions, the twenty mirrors' D5 has 45; the one left is charge"""
    m = _m()
    assert m.commuting_with_photon_and_gluons() == 46 == m.shape(m.allowed())[0] + 5 + 1


def main() -> int:
    return run_module(globals())


if __name__ == "__main__":
    sys.exit(main())

"""Koide's wheel on the electron's three switches (run 2877): the chapter, written first.

The package's lepton masses come from Koide's wheel, d 1 + c P + conj(c) P^-1 on a cycle of three families, P the
fused hour w* (modem.translation.trinification; observer.particles.koide_table, ONE-412: Koide's Q, Brannen's phase
and the lepton ratios reached), its phase the fused Dirac pair's side product 2/9 (ONE-375, ONE-418). An electron's
three switches (ONE-598 to ONE-607) behave as that wheel at phase 0 (2 + 1, equal rates). Here: is the wheel's cycle the
switches' cycle? Targets: the measured charged leptons (PDG S003, S004, S035) from the wheel on the switches.
"""
from __future__ import annotations

import importlib
import sys
from fractions import Fraction

from physics.tests.targets import expected_failure, run_module


def _module():
    return importlib.import_module("physics.observer.particles.switch_wheel")


def test_reflections_in_the_partners_differences_cycle_the_switches_and_keep_the_electron() -> None:
    m = _module()
    assert all(m.switch_cycle_works(a) for a in m.electrons())


def test_every_switch_is_a_fused_pair_at_a_third_reproducing_one_375() -> None:
    """A reproduction (ONE-375, ONE-418): every switch's fused pair has |u| = 1/3, side product 2/9."""
    m = _module()
    assert m.switch_side_products() == {Fraction(2, 9)}


def test_the_switch_cycle_keeps_every_name_and_is_two_ring_reflections() -> None:
    m = _module()
    assert all(m.switch_cycle_keeps_every_name(a) for a in m.electrons())


def test_the_ring_roots_are_the_a4_beside_the_forces() -> None:
    """The family symmetry of the labels is W(A4): all 120 permutations of the five ring places, not only the tick's
    pentagon (5 turns and 5 mirrors). A left electron holds two ring places, its three partners the other three."""
    m = _module()
    assert m.ring_roots_are_the_pool()


def _why() -> str:
    return _module().why_not_the_turn()


@expected_failure(_why)
def test_target_the_familys_turn_cycles_an_electrons_three_switches() -> None:
    """The package's family cycle w* (or a power) keeps some electron and carries its three partners round."""
    m = _module()
    assert m.electrons_whose_switches_the_family_turn_cycles(), _why()


@expected_failure(_why)
def test_target_the_lepton_ratios_from_the_wheel_on_the_switches() -> None:
    """With the switches' own cycle as P and the package's lepton table, m_mu/m_e and m_tau/m_mu within 1e-4 (PDG),
    for an electron whose switches the family turn cycles."""
    m = _module()
    assert m.ratio_miss_on_the_switches() < 1e-4, _why()


def test_target_the_lepton_ratios_from_the_wheel_on_the_switches_own_cycle() -> None:
    """Target (PDG): m_mu/m_e and m_tau/m_mu within 1e-4, from the wheel whose cycle is the switches' own name-keeping
    cycle and whose phase is the switches' side product 2/9; d and |c| (Q = 2/3) are the package's lepton table
    (koide_table, ONE-412), so the numbers follow once the cycle and phase are the switches': the new content is where
    the wheel sits."""
    m = _module()
    assert m.ratio_miss_on_the_own_cycle() < 1e-4


def main() -> int:
    return run_module(globals())


if __name__ == "__main__":
    sys.exit(main())

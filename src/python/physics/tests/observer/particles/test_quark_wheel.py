"""The quarks' wheels, built as the electron's (run 2881): the chapter, written first.

The electron's masses composed from pieces (ONE-615, ONE-616): three partners, equal hops, the event of two's half
share, the switch's side product as phase, one sense from the tick, the square as two halves. The same pieces read on
the quarks. The electron's three sits on its left hand (a left electron on a pair, three right electrons on places);
a right down quark sits on a pair and has three left partners, its three on the other hand; an up quark has four
partners on either hand.

Targets (PDG via quark_angle at one scale, within N_SIGMA errors as koide_table's T5 and T6): the down and the up
quarks' Koide amplitude r and Brannen phase delta from the construction.
"""
from __future__ import annotations

import importlib
import sys

from physics.tests.targets import expected_failure, run_module


def _m():
    return importlib.import_module("physics.observer.particles.quark_wheel")


def test_a_right_down_quark_has_three_left_partners() -> None:
    m = _m()
    assert {len(m.partners(r, "down")) for r in m.right_downs()} == {3}


def test_an_up_quark_has_four_partners_on_either_hand() -> None:
    m = _m()
    assert {len(m.partners(r, "up")) for r in m.right_ups()} == {4}
    assert {len(m.left_partners_of_up(a)) for a in m.left_ups()} == {4}


def test_the_down_partners_are_equally_far_apart() -> None:
    m = _m()
    assert {m.partner_gram(r) for r in m.right_downs()} == {((2, 1, 1), (1, 2, 1), (1, 1, 2))}


def test_two_ring_reflections_cycle_the_down_partners_keeping_every_name() -> None:
    m = _m()
    assert all(m.down_cycle_keeps_every_name(r) for r in m.right_downs())


def test_the_tick_runs_the_down_wheel_against_the_electrons() -> None:
    """Predicted (a guess): the down wheel sits on the other hand, so the tick's first return goes round it as P,
    the electron's P^-1 reversed; both halves (partners and their CP images) alike."""
    m = _m()
    assert {m.half_senses(r) for r in m.right_downs()} == {(1, 1)}


def _down() -> str:
    return _m().down_report()


def _up() -> str:
    return _m().up_report()


@expected_failure(_down)
def test_target_the_down_quarks_from_the_electrons_construction() -> None:
    m = _m()
    assert m.down_hits(), m.down_report()


@expected_failure(_up)
def test_target_the_up_quarks_from_a_wheel_on_their_partners() -> None:
    m = _m()
    assert m.up_hits(), m.up_report()


def main() -> int:
    return run_module(globals())


if __name__ == "__main__":
    sys.exit(main())

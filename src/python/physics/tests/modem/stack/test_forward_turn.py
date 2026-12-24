"""The forward turn (run 2868): the chapter, written first.

The tick w commutes with the clock of five A = w^6, so it keeps A's two turning planes and turns each by its own angle
psi_k (modem.stack.handed_angle). Time runs one way: a switch a -> b is read as the least number of ticks t (0 to 29)
with w^t carrying the left electron's turning parts onto its partner's in both planes at once. Targets: the three
generations (measured) have three different masses in one order, lightest to heaviest, for the electron, the muon and
the tau; so every left electron's three switches read three different forward turns, and the order of its odd, ahead
and behind switches by forward turn is the same for every electron.
"""
from __future__ import annotations

import importlib
import sys

from physics.tests.targets import expected_failure, run_module


def _module():
    return importlib.import_module("physics.modem.stack.forward_turn")


def test_the_tick_turns_each_plane_by_a_whole_thirtieth() -> None:
    """On each turning plane W is a turn by a whole number of thirtieths of a full turn, six of which make A's turn."""
    m = _module()
    for k in (1, 2):
        c = m.tick_turn(k)
        assert c == int(c) and (c - k) % 5 == 0


def _not_whole() -> str:
    return _module().why_not_whole()


def test_each_switch_is_whole_in_one_plane_with_forward_ticks_0_and_a_pair() -> None:
    """An edge electron's switches are whole on plane 1 only, with forward ticks odd 0, behind 1, ahead 4; a diagonal
    electron's on plane 2 only, odd 0, ahead 2, behind 3. Three different numbers, the two alike switches t and 5 - t."""
    m = _module()
    assert m.in_whole_plane() == {
        ("edge", "odd"): {((1, 0),)}, ("edge", "behind"): {((1, 1),)}, ("edge", "ahead"): {((1, 4),)},
        ("diagonal", "odd"): {((2, 0),)}, ("diagonal", "ahead"): {((2, 2),)}, ("diagonal", "behind"): {((2, 3),)},
    }


@expected_failure(_not_whole)
def test_target_every_electrons_three_switches_take_three_different_forward_turns() -> None:
    m = _module()
    assert m.distinct_per_electron() == {3}, _not_whole()


@expected_failure(_not_whole)
def test_target_the_order_of_odd_ahead_behind_is_the_same_for_every_electron() -> None:
    m = _module()
    assert len(m.orders()) == 1, _not_whole()


def main() -> int:
    return run_module(globals())


if __name__ == "__main__":
    sys.exit(main())

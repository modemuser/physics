"""What selects the switches' three-cycle (run 2878): the chapter, written first.

Koide's wheel sits on an electron's three switches with a name-keeping three-cycle P made of two ring reflections
(ONE-611); the tick's day sees the families only as a pentagon. Here the machine is searched for what selects P: the
tick's own order by first return (the ring step w^6 carries every right electron one ring place on; from one partner,
step until the next partner), and the other turn H (math.e8.icosian.hubless_turn). Koide's wheel needs a circulant:
three equal hops round the cycle. Target: the lepton masses (PDG) through Koide's form, so a selected cycle with equal
hops.
"""
from __future__ import annotations

import importlib
import sys

from physics.tests.targets import expected_failure, run_module


def _module():
    return importlib.import_module("physics.observer.particles.family_selector")


def test_the_ring_step_carries_the_right_electrons_round_the_five_places() -> None:
    m = _module()
    assert m.ring_step_is_a_five_cycle_on_the_right_electrons()


def test_the_first_return_is_the_switch_cycle_or_its_inverse() -> None:
    m = _module()
    assert all(m.first_return_is_the_switch_cycle(a) for a in m.electrons())


def test_the_loop_round_the_three_partners_lasts_one_day() -> None:
    m = _module()
    assert all(sum(m.waits(a)) * 6 == 30 for a in m.electrons())


def test_the_waits_are_one_one_three_or_one_two_two() -> None:
    m = _module()
    assert {tuple(sorted(m.waits(a))) for a in m.electrons()} == {(1, 1, 3), (1, 2, 2)}


def _why() -> str:
    return _module().why_not()


@expected_failure(_why)
def test_target_the_tick_selects_a_cycle_with_equal_hops() -> None:
    m = _module()
    assert any(len(set(m.waits(a))) == 1 for a in m.electrons()), _why()


@expected_failure(_why)
def test_target_a_power_of_the_other_turn_keeps_every_name_and_turns_three_families() -> None:
    m = _module()
    assert m.other_turn_three_cycles(), _why()


def main() -> int:
    return run_module(globals())


if __name__ == "__main__":
    sys.exit(main())

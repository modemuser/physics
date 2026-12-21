"""Time's direction as the hand (run 2871): the chapter, written first.

The machine can run either way (every step undone by the reverse tick) but runs one way: W, never W^-1. The fifteen
mirrors that read the day backwards and keep every kind and charge (ONE-573, CRY-1107) carry the tick to its reverse;
if they are the pentagon's mirrors, the mirror twin of a switch is the switch run backwards, and the 2 + 1 of every
direction-blind reading (ONE-596, ONE-600, ONE-604) is time's symmetry. Targets: the three generations (measured)
differ in mass, one order for all; read forward only, an electron's three switches close at three different rates in a
day, in one order for every electron. A mass is the rate of the electron's jumping (ONE-592).
"""
from __future__ import annotations

import importlib
import sys

from physics.tests.targets import expected_failure, run_module


def _module():
    return importlib.import_module("physics.modem.stack.time_direction")


def test_the_fifteen_mirrors_reverse_the_clock_of_five_and_reflect_the_family_pentagon() -> None:
    """Each mirror g has g W^6 g^-1 = W^-6, and on the five family SO(10)s it is a reflection: one kept, two pairs
    swapped."""
    m = _module()
    assert m.mirrors_reverse_the_clock_of_five()
    assert m.mirrors_reflect_the_family_pentagon()


def test_a_mirror_fixing_an_electron_swaps_its_ahead_and_behind_and_keeps_its_odd() -> None:
    m = _module()
    assert m.fixing_mirror_swaps_the_pair()


def _why() -> str:
    return _module().why_equal()


@expected_failure(_why)
def test_target_read_forward_the_three_switches_close_at_three_different_rates() -> None:
    """Counting forward through a day, the ticks at which each switch closes (W^s carries the left electron's turning
    part onto its partner's in the switch's whole plane, ONE-602) number differently for odd, ahead and behind."""
    m = _module()
    assert m.distinct_rates_per_electron() == {3}, _why()


@expected_failure(_why)
def test_target_the_rates_order_the_switches_alike_for_every_electron() -> None:
    m = _module()
    assert len(m.rate_orders()) == 1, _why()


def main() -> int:
    return run_module(globals())


if __name__ == "__main__":
    sys.exit(main())

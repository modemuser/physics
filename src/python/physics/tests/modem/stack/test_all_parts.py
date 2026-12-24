"""All the parts (run 2872): the chapter, written first.

The clock of five splits E8 into a still part (rank 4) and two turning planes (modem.stack.fifth_rung). On the planes
the tick has order 5 and an electron's three switches close six times a day each, at different delays (ONE-605). Here
every part is read the same way, and the whole: a switch a -> b closes at the ticks s of a day (0..29) with
w^s (part of a) = (part of b), the part being the still part, plane 1, plane 2, or all of E8 (w^s a = b). Targets:
three masses (measured), so three different closing rates for an electron's three switches in some part, in one order
for every electron.
"""
from __future__ import annotations

import importlib
import sys

from physics.math import alphabet
from physics.tests.targets import expected_failure, run_module


def _module():
    return importlib.import_module("physics.modem.stack.all_parts")


def test_the_tick_on_the_still_part_is_the_clocks_of_two_and_three() -> None:
    """On the still part w^6 is the identity and W has order 6: only the clocks of two and three move it."""
    m = _module()
    assert m.order_on("still") == 6


def test_left_electrons_are_golden_right_electrons_even() -> None:
    """Every switch: the left electron's parts are 4/5 still and 2 phi^(-2)/5, 2 phi^2/5 on the planes (in either
    order), the right electron's 6/5 still and 2/5, 2/5."""
    import math
    from physics.modem.stack import both_hands as BH
    m = _module()
    phi = (1 + math.sqrt(5)) / 2
    lo, hi = round(2 / phi ** 2 / 5, 9), round(2 * phi ** 2 / 5, 9)
    shapes = {m.lengths(a, b) for a, b in BH.joins()}
    assert shapes == {(("still", 0.8, 1.2), ("plane 1", lo, 0.4), ("plane 2", hi, 0.4)),
                      (("still", 0.8, 1.2), ("plane 1", hi, 0.4), ("plane 2", lo, 0.4))}


def test_by_direction_every_part_reads_the_three_switches_alike() -> None:
    """On the switch's whole plane six alignments a day, on the other none (best cos 36 degrees), on the still part
    none (best cos sqrt(3/8)), for odd, ahead and behind alike."""
    import math
    m = _module()
    still = round(math.sqrt(3 / 8), 9)
    fifth = round(math.cos(alphabet.half_turn() / 5), 9)
    for place in ("odd", "ahead", "behind"):
        assert {r[1:] for r in m.alignments_by_place() if r[0] == place} == {
            ((0, still), (6, 1.0), (0, fifth)), ((0, still), (0, fifth), (6, 1.0))}


def _why() -> str:
    return _module().why_alike()


@expected_failure(_why)
def test_target_some_part_closes_the_three_switches_at_three_different_rates() -> None:
    m = _module()
    assert any(m.distinct_rates(part) == {3} for part in m.PARTS), _why()


@expected_failure(_why)
def test_target_that_part_orders_the_switches_alike_for_every_electron() -> None:
    m = _module()
    assert any(m.distinct_rates(part) == {3} and len(m.orders(part)) == 1 for part in m.PARTS), _why()


def main() -> int:
    return run_module(globals())


if __name__ == "__main__":
    sys.exit(main())

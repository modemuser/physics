"""The fifth rung (run 2862): the chapter, written first.

In fifths of a day (six ticks) only the clock of five moves (ONE-595). It splits every vector of E8 into a still part
(frequency 0) and two turning parts (frequency 1 and 2: one or two corners of the pentagon per six ticks). A left
electron's three switches each go through a neutrino frame (ONE-580). Target: the three generations, three charged
leptons with three different masses (measured), so three different readings of the three switches at this rung.
"""
from __future__ import annotations

import importlib
import sys

from physics.tests.targets import expected_failure, run_module


def _module():
    return importlib.import_module("physics.modem.stack.fifth_rung")


def test_the_clock_of_five_splits_e8_into_still_and_two_frequencies() -> None:
    """The projectors P_0, P_1, P_2 built from W^6 add to the identity, are orthogonal in E8's form, and have ranks 4,
    2, 2 (the still A4's span; the turning A4's two planes)."""
    m = _module()
    assert m.projectors_add_up()
    assert m.ranks() == (4, 2, 2)


def test_every_switch_reads_whole_in_its_three_parts() -> None:
    """For every left electron and each of its three switches the joining neutrino frame's squared lengths in the three
    parts add to 2, its whole length."""
    m = _module()
    assert all(sum(parts) == 2 for parts in m.readings().values())


def test_every_switch_is_four_fifths_still_and_golden_in_its_turn() -> None:
    """Every switch's neutrino frame is 4/5 still, and its turning parts are 2 phi^2/5 and 2 phi^-2/5, one at each
    frequency (ratio phi^4); the row's ends and the split's lone corner carry 2 phi^2/5 at frequency 1, the row's middle
    and the split's pair at frequency 2: heavy at frequency 1 exactly when the mean lead is 2/5 (ONE-584)."""
    m = _module()
    shapes = {m.in_phi(r) for r in m.readings().values()}
    assert shapes == {("4/5", "2 phi^2/5", "2 phi^-2/5"), ("4/5", "2 phi^-2/5", "2 phi^2/5")}
    assert m.heavy_at_one_matches_the_lead()


def _three() -> str:
    m = _module()
    return f"the three switches of a left electron read, at the fifth rung (still, frequency 1, frequency 2): {m.per_electron_summary()}"


@expected_failure(_three)
def test_target_the_three_switches_read_three_different_values() -> None:
    """For every left electron the three switches give three different readings at the fifth rung: three generations."""
    m = _module()
    assert m.distinct_per_electron() == {3}, _three()


def main() -> int:
    return run_module(globals())


if __name__ == "__main__":
    sys.exit(main())

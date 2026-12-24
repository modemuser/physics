"""Three times stronger on the middle generation (run 2905): the chapter, written first.

The down quarks from the leptons' masses need the factors 1, 3, 1/3 on tau, mu, e (Georgi and Jarlskog 1979; ONE-635:
22.97 and 50.45). Needed: one thing in E8 that does it. Worked backwards: no single join (E8 has no 45 of SU(5)); a
direction inserted in E_h reads b Q + t T3 + J, and the pattern asks for opposite values on the two: 6 Q - 8 T3 + J
(-2 + J on the charged leptons, +2 + J on the down quarks) or 3 Q - 4 T3 + 2 J (-1 + 2J, +1 + 2J).
Targets: the measured down ratios; the leptons' own ratios with the direction in place.
"""
from __future__ import annotations

import importlib
import sys
from fractions import Fraction

from physics.tests.targets import expected_failure, run_module


def _m():
    return importlib.import_module("physics.observer.particles.three_on_the_middle")


def test_no_single_join_tells_leptons_from_down_quarks() -> None:
    """every colourless neutral element that joins left to right has the same table on the three generations of both"""
    m = _m()
    assert m.neutral_joins() > 0 and m.tables_agree()


def test_the_direction_keeps_the_generations_colour_and_charge() -> None:
    assert _m().commutes_with(("cycle", "charge", "colour"))


def test_its_values_are_minus_two_and_plus_two_with_the_circle() -> None:
    m = _m()
    assert sorted(m.values("L")) == [-3, -2, -1] and sorted(m.values("Q_down")) == [1, 2, 3]
    assert m.values("L")[0] == -2 and m.values("Q_down")[0] == 2


def test_it_gives_one_three_and_a_third() -> None:
    m = _m()
    assert {m.factors(*k) for k in m.CHOICES} == {(Fraction(1), Fraction(3), Fraction(1, 3))}


def test_two_mixes_of_charge_isospin_and_circle_do_it() -> None:
    """up to length, sign and the circle's sense"""
    assert _m().solutions() == {(Fraction(6), Fraction(-8)), (Fraction(3, 2), Fraction(-2))}


def test_they_are_the_smallest_whole_ones_that_leave_nobody_massless() -> None:
    m = _m()
    assert m.smallest_without_a_massless() == set(m.CHOICES)


@expected_failure(lambda: _m().report_leptons())
def test_target_the_leptons_keep_their_ratios() -> None:
    """the direction stands in the leptons' masses too"""
    m = _m()
    assert m.lepton_change() < 1e-4, m.report_leptons()


@expected_failure(lambda: _m().report())
def test_target_the_down_quarks() -> None:
    m = _m()
    assert m.hits(), m.report()


def main() -> int:
    return run_module(globals())


if __name__ == "__main__":
    sys.exit(main())

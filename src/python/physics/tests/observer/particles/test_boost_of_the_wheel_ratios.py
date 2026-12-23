"""The height the measured masses ask for (run 2964). A RATIO chapter, written first.

With the equation's angle and a boost along the wheel each measured ratio of a kind of quark asks for a height: two of a kind
must ask for one. That tests the shape without the share. The four ratios with the share are in test_day_and_height_ratios.
Targets: the quark masses at one scale (Huang and Zhou 2021; Bazavov et al. 2018, physics.data.quark_masses).
"""
from __future__ import annotations

import importlib
import sys

from physics.tests.targets import expected_failure, run_module


def _m():
    return importlib.import_module("physics.observer.particles.boost_of_the_wheel")


def _one_height(sector: str) -> None:
    m = _m()
    assert m.errors_apart(sector) <= 2, m.report(sector)


def test_target_the_down_quarks_ask_for_one_height() -> None:
    _one_height("down")


@expected_failure(lambda: _m().report("up"))
def test_target_the_up_quarks_ask_for_one_height() -> None:
    _one_height("up")


@expected_failure(lambda: _m().report("down"))
def test_target_the_down_quarks_height_is_their_share() -> None:
    m = _m()
    assert m.share_hits("down"), m.report("down")


@expected_failure(lambda: _m().report("up"))
def test_target_the_up_quarks_height_is_their_share() -> None:
    m = _m()
    assert m.share_hits("up"), m.report("up")


def test_target_the_down_quarks_boost_against_the_up_quarks() -> None:
    """the two heights ln k against each other, each the mean of its two ratios: a share says ln 3 over ln 3/2"""
    m = _m()
    value, error = m.heights_asked_down_over_up()
    assert abs(value - m.heights_by_share_down_over_up()) <= 2 * error, (value, error)


def main() -> int:
    return run_module(globals())


if __name__ == "__main__":
    sys.exit(main())

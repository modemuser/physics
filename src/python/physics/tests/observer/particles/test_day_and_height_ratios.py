"""The mass ratios with the day's angle and the second loop's height (run 2952). A RATIO chapter, written first.

Both rules were seen after the measured ratios were, so a hit is no prediction. Targets: PDG's charged leptons; the quarks at
one scale (Huang and Zhou 2021; Bazavov et al. 2018, physics.data.quark_masses), each ratio within two errors; Georgi and
Jarlskog 1979, the light times the middle mass over the heaviest squared alike for down quarks and leptons.
"""
from __future__ import annotations

import importlib
import sys

from physics.tests.targets import expected_failure, run_module


def _m():
    return importlib.import_module("physics.observer.particles.day_and_height")


def _hits(name: str) -> None:
    m = _m()
    assert m.hits(name), m.report(name)


def test_target_the_charged_leptons() -> None:
    """within 1e-4 of PDG"""
    assert _m().leptons_off() < 1e-4


@expected_failure(lambda: _m().report("c/u"))
def test_target_charm_over_up() -> None:
    _hits("c/u")


@expected_failure(lambda: _m().report("t/c"))
def test_target_top_over_charm() -> None:
    _hits("t/c")


@expected_failure(lambda: _m().report("s/d"))
def test_target_strange_over_down() -> None:
    _hits("s/d")


@expected_failure(lambda: _m().report("b/s"))
def test_target_bottom_over_strange() -> None:
    _hits("b/s")


def test_target_down_quarks_and_leptons_are_balanced() -> None:
    """m_d m_s/m_b^2 = m_e m_mu/m_tau^2, measured, within two errors, and exact in the equation with the two rules"""
    m = _m()
    value, error = m.balance_measured("down")
    assert abs(value - 1) < 2 * error, m.report_balance()
    assert abs(m.balance("down") - 1) < 1e-9


def test_target_the_extended_koide_relation_on_the_measured_up_quarks() -> None:
    """the sum that is 6 on the wheel, within two errors, with the top's two mirrors and the height 2/3"""
    m = _m()
    assert m.extended_hits("up"), m.report_extended()


@expected_failure(lambda: _m().report_extended())
def test_target_the_extended_koide_relation_on_the_measured_down_quarks() -> None:
    """Koide's own 2/3 on m_d/3, 3 m_s and m_b"""
    m = _m()
    assert m.extended_hits("down"), m.report_extended()


def main() -> int:
    return run_module(globals())


if __name__ == "__main__":
    sys.exit(main())

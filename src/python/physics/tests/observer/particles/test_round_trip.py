"""The down quark's way to the up and back (run 2904): the chapter, written first.

ONE-639: the charged half of the up's Higgs joins the left-handed down to the right-handed up, at the up's phase 2/9.
Down to up changes the charge, so a mass of the down needs the way back: a table of second order, D = C^dagger C with C
the charged join carrying the up's wheel. Targets: both down ratios with D at the strength E8 gives; the electron's
two ratios unchanged. Fact sought: what any strength of D can and cannot do.
"""
from __future__ import annotations

import importlib
import sys

from physics.tests.targets import expected_failure, run_module


def _m():
    return importlib.import_module("physics.observer.particles.round_trip")


def test_the_charged_partner_takes_the_left_down_to_the_right_up() -> None:
    m = _m()
    assert m.lands_on("Q_down") == {"u"}, m.lands_on("Q_down")
    assert m.is_unit() and m.charge_moved() == 1


def test_the_way_back_keeps_the_generation() -> None:
    """D is diagonal on the cycle's modes: one factor a mode"""
    assert _m().way_back_is_diagonal("Q_down")


def test_two_down_quarks_without_mass_have_no_ratio() -> None:
    """one minus D with no wheel takes two of the three to zero: no ratio between them, on any machine (rounding gave
    one until 24 Dec, and a division by zero where it rounded to zero)"""
    import math
    m = _m()
    first, second = m.ratios(-1, m.SENSES[2])
    assert math.isnan(first) and second == math.inf, (first, second)
    assert m._ratios([0.0, 0.0, 5.0])[1] == m._ratios([0.0, 1.0, 5.0])[0] == math.inf


@expected_failure(lambda: _m().report())
def test_target_the_down_quarks_with_the_round_trip() -> None:
    """either sign: one plus and one minus D, at E8's strength"""
    m = _m()
    assert any(m.hits(m.ratios(s)) for s in (1, -1)), m.report()


@expected_failure(lambda: _m().report_any())
def test_target_some_strength_meets_both_down_ratios() -> None:
    """is it the strength or the form? any strength and sign, the up's wheel in either sense or none, summed to all orders"""
    assert _m().nearest_any()[0] <= 1.0, _m().report_any()


@expected_failure(lambda: _m().report_leptons())
def test_target_the_electron_keeps_its_two_ratios() -> None:
    m = _m()
    assert m.lepton_change() < 1e-4, m.report_leptons()


def main() -> int:
    return run_module(globals())


if __name__ == "__main__":
    sys.exit(main())

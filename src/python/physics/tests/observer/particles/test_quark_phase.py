"""The quarks' phase, constructed (run 2888): the chapter, written first.

On the lifted wheel (ONE-623) the electron's phase 2/9 is the side product (1 - u^2)/4 of one object: a generation's
left and right, fused, where E8 joins them (L_g + e_g, sides 9 : 18; the Higgs root alone gives 6/25, the three
together 1/4). The rule, stated for every sector without a choice: the phase is the side product of a generation's
left and right roots that E8 joins, by their difference (a Higgs root) or by their sum. The electrons and the down
quarks join their own generation by the difference; the up quarks only by the sum, the two colours unlike (colour's
antisymmetric triple), since the like-coloured pair is not joined at all.

Facts: the rule gives one value per sector. Targets (PDG via quark_angle at one scale and quoted, windows of
phase_power): the leptons from the lifted wheel with the rule's phase (within 1e-4); the up quarks' m_t/m_c (their
lightest massless on the lifted wheel, ONE-623, so m_c/m_u is not tested here); the down quarks' two ratios.
Reading beside the targets: the phase each quark sector needs on the lifted wheel.
"""
from __future__ import annotations

import importlib
import sys
from fractions import Fraction

from physics.tests.targets import expected_failure, run_module


def _m():
    return importlib.import_module("physics.observer.particles.quark_phase")


def test_the_rule_gives_one_phase_per_sector() -> None:
    m = _m()
    assert m.rule_phases() == {"leptons": ("difference", Fraction(2, 9)), "down": ("difference", Fraction(650, 2601)),
                               "up": ("sum", Fraction(2, 9))}


def test_target_the_leptons_from_the_lifted_wheel_with_the_rules_phase() -> None:
    assert _m().lepton_ratio_miss() < 1e-4


def _r(sector: str):
    return lambda: _m().report(sector)


@expected_failure(_r("up"))
def test_target_the_top_over_the_charm_from_the_rules_phase() -> None:
    m = _m()
    assert m.up_hits(), m.report("up")


@expected_failure(_r("down"))
def test_target_the_down_quarks_from_the_rules_phase() -> None:
    m = _m()
    assert m.down_hits(), m.report("down")


def main() -> int:
    return run_module(globals())


if __name__ == "__main__":
    sys.exit(main())

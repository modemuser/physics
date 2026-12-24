"""Does the down quark get its phase from the up quarks (run 2903)? The chapter, written first.

The measured down ratios ask for a phase of 0.1551-0.1577; (2/9)/sqrt2 with f^2 = 2 is inside both windows (a guide).
f^2 = 2 is built from the second neutral join S, the up quarks' Higgs reversed (ONE-633), and the up's phase is 2/9.
Target: the pair S fuses for the down has the phase 2/9. Facts: what fixes a fused pair's phase; what S can do to the
two light generations; which join does bring 2/9 to the left-handed down.
"""
from __future__ import annotations

import importlib
import sys
from fractions import Fraction

from physics.tests.targets import expected_failure, run_module


def _m():
    return importlib.import_module("physics.observer.particles.borrowed_phase")


@expected_failure(lambda: _m().report())
def test_target_the_second_higgs_brings_two_ninths_to_the_down() -> None:
    m = _m()
    assert m.phases_through("second", "Q_down") == {Fraction(2, 9)}, m.report()


def test_a_neutral_join_gives_every_pair_of_a_charge_one_phase() -> None:
    """same electric charge on both halves, one step apart: Y, T3, colour and the length are fixed, so the phase is"""
    m = _m()
    for name, d in (("L", Fraction(2, 9)), ("Q_down", Fraction(650, 2601))):
        assert m.phases_through("higgs", name) == {d} and m.phases_through("second", name) == {d}, name


def test_the_second_higgs_leaves_the_light_ratio_alone() -> None:
    """on the wheel with the down's phase, m_2/m_1 is the same at every strength of S; m_3/m_2 is not"""
    m = _m()
    r = [m.down_ratios(b) for b in (0, 1, 3)]
    assert max(abs(x[0] / r[0][0] - 1) for x in r) < 1e-9 and r[1][1] > 1.5 * r[0][1]


def test_the_charged_join_brings_two_ninths_to_the_left_handed_down() -> None:
    """the up's Higgs has a charged partner: it joins the left-handed down with the right-handed up"""
    m = _m()
    assert m.up_pairs("Q_up") == {Fraction(2, 9)} and m.up_pairs("Q_down") == {Fraction(2, 9)}


def test_the_lepton_has_no_such_partner_at_two_ninths() -> None:
    """the left-handed electron with a right-handed neutrino, joined the same way"""
    m = _m()
    assert Fraction(2, 9) not in m.neutrino_pairs(), m.neutrino_pairs()


def main() -> int:
    return run_module(globals())


if __name__ == "__main__":
    sys.exit(main())

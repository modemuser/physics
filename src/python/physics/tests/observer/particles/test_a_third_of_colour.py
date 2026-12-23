"""Colour's ones at a third in the area, a switch beside the central equation (run 2951). A RATIO chapter, written first.

The third is PUT IN here, by the owner's word, after the measured angles were seen; it is no term of the equation. Asked:
what it mends, what it breaks, and whether the package has a reason for it.

Targets (PDG, by quark_angle and phase_power): the angle of each quark triple between its quoted and its one-scale value;
the mass ratios; the charged leptons' ratios untouched. And the reason: a rule for colour that gives the third and does not
hang on the way the ticks go through the colours (what_it_sees.py).
"""
from __future__ import annotations

import importlib
import sys
from fractions import Fraction

from physics.tests.targets import expected_failure, run_module

QUARKS = ("down", "up")


def _m():
    return importlib.import_module("physics.observer.particles.a_third_of_colour")


def _f():
    return importlib.import_module("physics.observer.particles.one_formula")


def test_the_ones_by_colour() -> None:
    """(even, odd) without colour, and what colour adds to each: nought on the electron, the same on both kinds of quark"""
    m, F = _m(), Fraction
    assert m.ones("leptons") == (18, 9, 0)
    assert m.ones("down") == (F(38, 3), F(35, 3), F(40, 3)) and m.ones("up") == (F(20, 3), F(5, 3), F(40, 3))


def test_switched_off_it_is_the_equation_at_the_bodys_own_angle() -> None:
    from physics.observer.particles import row_of_brackets as RB
    m, f = _m(), _f()
    for s in f.SECTORS:
        assert m.angle(s, Fraction(1)) == f.body_phase(s), s
        own = sorted(RB.masses(s, float(f.body_phase(s))))
        assert all(abs(a / b - 1) < 1e-7 for a, b in zip(sorted(m.masses(s, Fraction(1))), own)), s


def test_target_the_charged_leptons_are_untouched() -> None:
    """m_mu/m_e and m_tau/m_mu within 1e-4, at any share"""
    m = _m()
    assert all(m.angle("leptons", k) == Fraction(2, 9) for k in (Fraction(0), m.SHARE, Fraction(1)))
    assert m.miss("leptons") < 1e-4, m.report()


def test_target_the_down_quarks_angle() -> None:
    m = _m()
    assert m.angle_hits("down"), m.report()


def test_what_the_measured_masses_ask_of_the_equation() -> None:
    """(angle, staying over the equation's own), with its own mirrors, two for the top: they give the measured ratios back;
    the leptons ask for 2/9 and 1; the down quarks, one mirror each, for Brannen's reading of the triple"""
    from physics.observer.particles import quark_angle as QA
    m = _m()
    for s in _f().SECTORS:
        for scale in m.SCALES:
            got = m.ratios_with(s, *m.asked(s, scale))
            assert all(abs(a / b - 1) < 1e-6 for a, b in zip(got, m.measured_ratios(s, scale))), s
    d, staying = m.asked("leptons", "common")
    assert abs(d - 2 / 9) < 1e-4 and abs(staying - 1) < 1e-4
    for scale in m.SCALES:
        (d, staying), t = m.asked("down", scale), QA.triple("down", scale)
        assert abs(d - t.delta) < 1e-6 and abs(staying * t.r - 1) < 1e-6


@expected_failure(lambda: _m().report())
def test_target_the_up_quarks_angle() -> None:
    m = _m()
    assert m.angle_hits("up"), m.report()


@expected_failure(lambda: _m().report_share())
def test_target_one_share_for_both_kinds_of_quark() -> None:
    """colour's weight in the area that the measured masses ask for, down and up: the two windows meet"""
    m = _m()
    (a, b), (c, d) = (m.share_asked(s) for s in QUARKS)
    assert max(a, c) <= min(b, d), m.report_share()


@expected_failure(lambda: _m().report())
def test_target_the_quarks_ratios() -> None:
    m = _m()
    assert all(m.hits(s) for s in QUARKS), m.report()


def test_the_rules_for_colour() -> None:
    """what each lets count of the pairs with one tick of colour and of those with two"""
    F = Fraction
    assert _m().rules() == {"all alike": (F(1), F(1)), "the colours' mean first": (F(0), F(1, 2)),
                            "whole on one colour, half on two": (F(2, 3), F(3, 4)),
                            "ticks on the two other colours": (F(1, 3), F(1, 9))}


@expected_failure(lambda: _m().report_reason())
def test_target_a_reason_for_the_third() -> None:
    """a rule that gives it and stays the same when colour is turned back at every tick"""
    m = _m()
    assert m.reasons(), m.report_reason()


def main() -> int:
    return run_module(globals())


if __name__ == "__main__":
    sys.exit(main())

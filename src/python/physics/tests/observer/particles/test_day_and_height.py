"""The day gives a mass its angle, the second loop its height: two rules beside the central equation (run 2952). An EQUATION
chapter, written first; no mass ratio is asked here (test_day_and_height_ratios does).

Targets: Pati and Salam 1974, an electron and a down quark are two places of one four, so what does not see the carriers
between them may not tell them apart; the charges 1, 2/3, 1/3 (PDG); Koide 1982, 2/3 for the charged leptons.
"""
from __future__ import annotations

import importlib
import sys
from fractions import Fraction

from physics.tests.targets import run_module


def _m():
    return importlib.import_module("physics.observer.particles.day_and_height")


SECTORS = ("leptons", "down", "up")


def test_target_electron_and_down_quark_have_the_same_angles() -> None:
    """the day turned by the gluons and the X, which only delta notices: (even, odd) -> at how many places, for every body"""
    m = _m()
    corners = {(18, 9): 1, (26, 25): 3}
    assert m.counts_of_a_turned_day("leptons") == corners == m.counts_of_a_turned_day("down")
    assert m.counts_of_a_turned_day("up") == {(20, 15): 6}


def test_a_down_quark_can_stand_where_the_positron_stands() -> None:
    """once, and on its own generation's"""
    assert _m().down_meets_its_own_positron()


def test_the_angle_at_a_bodys_own_corner() -> None:
    m, F = _m(), Fraction
    assert {s: m.angle(s) for s in SECTORS} == {"leptons": F(2, 9), "down": F(2, 9), "up": F(12, 49)}


def test_target_the_heights_are_the_charges() -> None:
    """the second loop's ticks added up, against the electron's: 1, 1/3 and 2/3, for both halves"""
    F = Fraction
    assert {s: _m().height(s) for s in SECTORS} == {"leptons": F(1), "down": F(1, 3), "up": F(2, 3)}


def test_the_wheels_own_direction() -> None:
    """J is 0, 1, -1 on the heaviest, lightest and middle mode of every kind, and what the equation uses commutes with it"""
    m = _m()
    assert all(m.along_the_wheel(s) == (0, 1, -1) for s in SECTORS)
    assert m.wheel_is_unseen()


def test_the_height_is_balanced_and_the_electron_does_not_notice() -> None:
    """h to the power -J: its three factors multiply to one for every kind, and are one each for the electron"""
    m, F = _m(), Fraction
    assert m.factors("leptons") == (1, 1, 1)
    assert m.factors("down") == (1, 3, F(1, 3)) and m.factors("up") == (1, F(3, 2), F(2, 3))


def test_the_closed_formula_is_the_matrix() -> None:
    m = _m()
    for s in SECTORS:
        assert all(abs(a / b - 1) < 1e-7 for a, b in zip(sorted(m.masses(s)), m.masses_by_matrix(s))), s


def test_the_charged_leptons_are_the_equations() -> None:
    from physics.observer.particles import one_formula as F
    assert all(abs(a / b - 1) < 1e-9 for a, b in zip(sorted(_m().masses("leptons")), sorted(F.masses("leptons"))))


def test_target_koides_relation_and_its_extension() -> None:
    """Koide: masses over the squared sum of their roots is 2/3, on the leptons; one relation for all three kinds, the sum of
    (x/a - stay)^2 is 6, that is Koide's when every mass has one mirror and height one"""
    m = _m()
    e, mu, tau = m.masses("leptons")[1], m.masses("leptons")[2], m.masses("leptons")[0]
    assert abs((e + mu + tau) / (e ** 0.5 + mu ** 0.5 + tau ** 0.5) ** 2 - 2 / 3) < 1e-12
    assert all(abs(m.extended(s, m.masses(s)) - 6) < 1e-9 for s in SECTORS)


def main() -> int:
    return run_module(globals())


if __name__ == "__main__":
    sys.exit(main())

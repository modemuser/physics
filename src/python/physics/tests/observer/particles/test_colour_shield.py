"""Can colour make the generations' direction act on the down quarks alone (run 2906)? The chapter, written first.

ONE-641: Phi = -a + c J on the charged leptons, +a + c J on the down quarks gives 1, 3, 1/3 and spoils the leptons' own
ratios. Colour is what the down quark has and the electron has not. Facts: colour in a direction (first order), and
colour's own strength (the sum of its eight directions squared). Targets: the leptons' ratios with colour's strength
on J; the down ratios at the values of ONE-641, and at any strength.
"""
from __future__ import annotations

import importlib
import sys
from fractions import Fraction

from physics.tests.targets import expected_failure, run_module


def _m():
    return importlib.import_module("physics.observer.particles.colour_shield")


def test_what_the_leptons_do_not_feel_the_down_quarks_do_not_either() -> None:
    """every element of E8 that keeps the generation cycle, colour and charge and reads one number on the leptons' three
    modes reads one number on the down quarks' too"""
    m = _m()
    n, step = m.blind_directions()
    assert (m.kept_directions(), n) == (20, 18) and step < 1e-9


def test_the_wheels_own_direction_is_opposite_on_the_two_families() -> None:
    """beside J one direction tells the generations apart: P + P^-1 as an element of E8, 2, -1, -1 on the leptons and
    -2, 1, 1 on the down quarks; it does not tell the middle from the lightest"""
    w = _m().wheel_direction()
    assert w["L"] == w["e"] == w["u"] == (2, -1, -1) and w["Q_down"] == w["d"] == w["Q_up"] == (-2, 1, 1)


def test_colours_strength_is_four_thirds_or_nought_and_blind_to_generations() -> None:
    m = _m()
    assert {n: m.strength(n) for n in ("L", "e", "Q_down", "d")} == {
        "L": 0, "e": 0, "Q_down": Fraction(4, 3), "d": Fraction(4, 3)}


def test_target_the_leptons_keep_their_ratios() -> None:
    """J multiplied by colour's strength is nought on them; Koide's two ratios within 1e-4 of PDG"""
    m = _m()
    assert m.lepton_miss() < 1e-4


@expected_failure(lambda: _m().report())
def test_target_the_down_quarks_at_the_machines_values() -> None:
    """a + c (4/3) J with (a, c) = (2, 1) and (1, 2)"""
    m = _m()
    assert any(m.hits(m.down_ratios(y)) for y in m.machine_values()), m.report()


@expected_failure(lambda: _m().report_any())
def test_target_the_down_quarks_at_some_strength() -> None:
    """one plus y J on the mass, on each half, or summed to all orders exp(y J)"""
    m = _m()
    assert any(m.common(form) for form in m.FORMS), m.report_any()


def main() -> int:
    return run_module(globals())


if __name__ == "__main__":
    sys.exit(main())

"""Matter's mass is a row of brackets of one kind (run 2953). An EQUATION chapter, written first.

Targets: two cosines added are a product (Werner 1514), so the equation's C, a sum of four ways, is two brackets one after the
other; the equation's nine masses; Koide 1982, 2/3 for the charged leptons; the leptons' measured masses (PDG).
"""
from __future__ import annotations

import importlib
import math
import sys

from physics.math import alphabet
from physics.tests.targets import run_module

CHARGED = ("leptons", "down", "up")


def _m():
    return importlib.import_module("physics.observer.particles.row_of_brackets")


def _f():
    return importlib.import_module("physics.observer.particles.one_formula")


def test_a_bracket_is_a_turn_there_and_back() -> None:
    """each way one half: |(1 + e^(ix))/2|^2, one where nothing turns, nought at half a turn, never more than one"""
    m = _m()
    for i in range(50):
        x = i / 7
        assert abs(m.bracket(x) - (1 + math.cos(x)) / 2) < 1e-12 and 0 <= m.bracket(x) <= 1
    assert m.bracket(0) == 1 and m.bracket(alphabet.half_turn()) < 1e-12


def test_target_the_four_ways_are_two_brackets() -> None:
    """on E8's 248, for every turn and every two in one go that joins a charged particle's halves"""
    m = _m()
    for s in CHARGED:
        assert m.joining(s) and m.off_the_sum(s) < 1e-12, (s, m.off_the_sum(s))


def test_half_a_step_is_a_step_back() -> None:
    """three steps are none, so a step back, done twice, is a step on; with half of delta it is half of the equation's step"""
    assert _m().half_a_step_twice_is_a_step()


def test_target_the_nine_masses_are_the_row() -> None:
    """m = A n sqrt(b(mirror)) b(step + half mirror) b(step - half mirror), against the equation's matrices"""
    m, f = _m(), _f()
    for s in CHARGED:
        for a, b in zip(sorted(m.masses(s)), f.masses(s)):
            assert abs(a / b - 1) < 1e-9, s


def test_the_equation_is_computed_by_the_row() -> None:
    m = _m()
    for s in CHARGED:
        assert m.off_the_equation_of_before(s) < 1e-12
    # put in until run 2958; since then the nearest that reads the same both ways (test_nearest_point)
    assert not any("bracket" in p for p in _f().PUT_IN)


def test_target_koides_two_thirds_at_every_angle() -> None:
    """for one mirror each, whatever delta; and at the leptons' own the measured masses"""
    m = _m()
    for delta in (0.05, 0.1, 2 / 9, 0.25):
        x = m.masses("leptons", delta)
        assert abs(sum(x) / sum(map(math.sqrt, x)) ** 2 - 2 / 3) < 1e-12
    assert _f().miss("leptons") < 1e-4


def test_the_middle_mirror_is_a_scale_but_for_the_top() -> None:
    """one value on the three leptons, one on the three down quarks, two on the up quarks"""
    m = _m()
    assert [len(m.middle(s)) for s in CHARGED] == [1, 1, 2]


def test_the_half_mirrors_angles() -> None:
    """an eighth of a turn for one mirror; for two in one go a sixth, whose double cosine is the one they leave"""
    m = _m()
    assert [m.half_mirror_in_turns(n) for n in (1, 2)] == [m.Fraction(1, 8), m.Fraction(1, 6)]


def test_a_bracket_is_a_turn_done_or_not() -> None:
    """(R + R^-1)/2 is R^-1 (1 + R^2)/2, and R^2 is one whole step with half the mirror"""
    m = _m()
    assert all(m.off_done_or_not(s) < 1e-12 for s in CHARGED)


def test_target_two_ticks_are_no_step_one_or_two() -> None:
    """(1 + stay x + x^2)/4 with x the step and its turn, stay sqrt2 for one mirror and 1 for two: the equation's masses"""
    m, f = _m(), _f()
    for s in CHARGED:
        assert all(abs(a / b - 1) < 1e-9 for a, b in zip(sorted(m.masses_by_steps(s)), f.masses(s))), s


def main() -> int:
    return run_module(globals())


if __name__ == "__main__":
    sys.exit(main())

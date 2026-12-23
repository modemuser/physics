"""What stands between two halves is shared evenly, and a step's sides are shared over the ticks (run 2956). An EQUATION
chapter,
written first: the second and the fourth put-in dissolved.

Targets: the equation's nine masses and its angle delta; Dirac 1928, a mass is one matrix element between a left and a right half.
"""
from __future__ import annotations

import importlib
import sys
from fractions import Fraction

from physics.tests.targets import run_module

CHARGED = ("leptons", "down", "up")


def _m():
    return importlib.import_module("physics.observer.particles.shared_turns")


def _f():
    return importlib.import_module("physics.observer.particles.one_formula")


def test_target_a_mass_is_one_matrix_element_between_the_halves() -> None:
    """m = <C right| M |C left>, each half with C once: so nothing stands "before and after" the mirror"""
    m = _m()
    for s in CHARGED:
        assert all(abs(a / b - 1) < 1e-8 for a, b in zip(m.masses(s), _f().masses(s))), s


def test_half_of_a_step_is_a_step_with_half_the_turn() -> None:
    """the generations' step between the halves turns by 2 delta; its even share, twice, is that step"""
    assert all(_m().two_shares_are_the_whole(s) for s in CHARGED)


def test_target_the_shares_are_the_equations_c() -> None:
    """the mirror and the step, half of each, there and back, four ways alike: C on every half that a turn joins"""
    m = _m()
    assert all(m.shares_off_c(s) < 1e-12 for s in CHARGED)


def test_only_even_shares_leave_the_halves_alike() -> None:
    """with a share a on the left and 1 - a on the right the mirror leaves the two halves different parts, but for a = 1/2"""
    m = _m()
    alike = [a for a in (Fraction(k, 12) for k in range(13)) if m.halves_alike(a)]
    assert alike == [Fraction(1, 2)]


def test_target_delta_is_the_chance_of_an_even_and_then_an_odd_tick() -> None:
    """ticks drawn by their size; the first makes one side of the step on the coil, the second the other, each along
    itself"""
    m, f = _m(), _f()
    assert all(m.even_then_odd(s) == f.phase(s) for s in CHARGED)
    assert all(m.area_off_delta(s, k) < 1e-12 for s in CHARGED for k in range(12))


def test_two_delta_is_the_chance_of_a_right_angle() -> None:
    m, f = _m(), _f()
    assert all(m.chance_of_a_right_angle(s) == 2 * f.phase(s) for s in CHARGED)


def test_three_are_put_in() -> None:
    put_in = _f().PUT_IN
    assert len(put_in) == 3 and sum(len(p.split()) for p in put_in) < 130
    assert "halves" in put_in[0] and not any("before" in p or "unit square" in p for p in put_in)


def main() -> int:
    return run_module(globals())


if __name__ == "__main__":
    sys.exit(main())

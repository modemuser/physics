"""The least is moved: every piece of the equation is a nearest point in E9's own form (run 2958). An EQUATION chapter,
written first.

Targets: Gauss 1829, least constraint (the nearest by weighted squares); Fan, Hoffman 1955 (the nearest self-adjoint
matrix to A is (A + A*)/2); Jordan 1875 (the angles between two spaces); the equation's delta and its nine masses.
"""
from __future__ import annotations

import importlib
import sys
from fractions import Fraction

from physics.tests.targets import run_module

CHARGED = ("leptons", "down", "up")


def _m():
    return importlib.import_module("physics.observer.particles.nearest_point")


def _f():
    return importlib.import_module("physics.observer.particles.one_formula")


def test_the_ticks_mirrors_are_the_nine_nearest() -> None:
    """from the one point equally far from them, a thirtieth of a frame each; the next stand twice as far"""
    m = _m()
    near = m.mirrors_by_distance()
    assert near[0] == (Fraction(1, 30), 9) and near[1][0] == Fraction(2, 30)
    assert m.marks_add_to() == 30 and m.the_nine_are_the_ticks()


def test_each_once_in_any_order_is_one_kind_of_tick() -> None:
    """all nine are equally near, so each is used as often as the others, and the least is once; no order is told apart"""
    assert _m().ticks_over_all_orders() == {(30, -2, 1)}


def test_target_a_bracket_is_the_nearest_that_reads_the_same_both_ways() -> None:
    """Fan, Hoffman: what is left over is at right angles to all that reads the same both ways; mirror and step"""
    m = _m()
    assert all(m.left_over_is_across(s) < 1e-10 for s in CHARGED)


def test_target_c_is_the_nearest_to_mirror_and_step() -> None:
    m = _m()
    assert all(m.c_off_the_nearest(s) < 1e-10 for s in CHARGED)


def test_an_even_share_moves_least() -> None:
    assert _m().least_share() == Fraction(1, 2)


def test_the_fewest_turns_go_to_the_nearest() -> None:
    """a turn a unit of |x - x'|^2/2, on every left and right half of a kind"""
    m = _m()
    assert all(m.turns_are_half_the_distance(s) for s in CHARGED)


def test_the_extra_mirror_moves_the_day_least_at_every_angle() -> None:
    """what it moves by a turn t is 2 half (1 - cos t/2) + 2 along (1 - cos t); along is one and the same for the two"""
    m = _m()
    for ring in (False, True):
        colour, weak = (m.day_moved(k, ring) for k in (2, 3))
        assert colour[0] == weak[0] and weak[1] < colour[1]


def test_target_delta_is_the_way_there_and_back_between_two_spaces() -> None:
    """Gauss: the one side for all ticks nearest to what each can make; Jordan: delta is cos^2 cos^2 of the two angles"""
    m, f = _m(), _f()
    for s in CHARGED:
        assert m.off_the_least_constraint(s) < 1e-12
        one, other = m.squared_cosines(s)
        assert abs(one + other - 1) < 1e-12 and abs(one * other - float(f.phase(s))) < 1e-12, s


def test_target_the_nine_masses_from_nearest_points() -> None:
    m, f = _m(), _f()
    for s in CHARGED:
        assert all(abs(a / b - 1) < 1e-8 for a, b in zip(m.masses(s), f.masses(s))), s


def test_two_are_put_in() -> None:
    """two conditions stood beside them in this run; they went in run 2959 (test_two_halves, test_beside_the_mirror)"""
    put_in = _f().PUT_IN
    assert len(put_in) == 2 and "told" in put_in[0] and "least is moved" in put_in[1]


def main() -> int:
    return run_module(globals())


if __name__ == "__main__":
    sys.exit(main())

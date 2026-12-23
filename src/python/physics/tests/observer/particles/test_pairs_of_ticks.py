"""The generations' angle as a count over pairs of ticks (run 2949). An EQUATION chapter, written first.

Run 2930 had the angle from a path round the coil and gathered all ticks of one quarter before it went. Asked here: is there a
count that needs no gathering and no order?

Targets, established mathematics and physics: the determinant of a sum of squares of steps is the sum over all pairs of the area
two steps span, squared (Cauchy 1812, Binet 1812); E9 shifts a state by its own root (Frenkel and Kac 1980, Segal 1981), and
spin one half comes back after two turns.
"""
from __future__ import annotations

import importlib
import random
import sys
from fractions import Fraction

from physics.tests.targets import run_module

SECTORS = ("leptons", "down", "up")
TOL = 1e-7


def _m():
    return importlib.import_module("physics.observer.particles.pairs_of_ticks")


def _mod(name: str):
    return importlib.import_module("physics.observer.particles." + name)


def test_target_cauchy_and_binet() -> None:
    """tick by tick and pair by pair the body matrix's trace and determinant, on all roots and every body"""
    m, bm = _m(), _mod("body_matrix")
    for v in m.tried():
        M = bm.matrix(v)
        assert m.ones(v) == M[0][0] + M[1][1] and m.pairs(v) == M[0][0] * M[1][1], v


def test_no_order_no_start_and_a_frame_or_a_day() -> None:
    m, rng = _m(), random.Random(0)
    for s in SECTORS:
        for v in m.bodies(s):
            for ticks in (30, 60):
                steps = m.steps(v, ticks)
                rng.shuffle(steps)
                assert m.angle_of(steps) == _mod("one_formula").phase(s), (s, ticks)


def test_only_an_even_and_an_odd_tick_span_an_area() -> None:
    assert _m().pairs_that_count() == {(0, 1), (1, 0)}


def test_mass_is_the_pairs_energy_the_single_ticks() -> None:
    """E^2 - p^2 = 4 times the pairs, on every vector tried"""
    m, f = _m(), _mod("one_formula")
    for v in m.tried():
        assert m.ones(v) == f.energy(v) and 4 * m.pairs(v) == f.energy(v) ** 2 - f.momentum(v) ** 2, v


def test_one_polynomial_holds_both() -> None:
    """x^2 - E x + pairs, nought at the even and at the odd ticks' squares"""
    m = _m()
    assert {s: m.polynomial(s) for s in SECTORS} == {"leptons": (1, -27, 162), "down": (1, -51, 650), "up": (1, -35, 300)}
    assert {s: m.its_roots(s) for s in SECTORS} == {"leptons": {18, 9}, "down": {26, 25}, "up": {20, 15}}


def test_target_e9s_own_shifts_close_after_sixty_ticks() -> None:
    """each tick by its own value and nothing squared; one frame alone leaves the state shifted"""
    m = _m()
    for s in SECTORS:
        for v in m.bodies(s):
            assert m.left_over(v, 60) == (0, 0) != m.left_over(v, 30), s


def test_the_equation_uses_it_and_no_mass_moves() -> None:
    m, f, so = _m(), _mod("one_formula"), _mod("shift_order")
    for s in SECTORS:
        assert m.turn(s) == so.step_angle(s) == f.phase(s), s
        assert max(abs(x - y) for x, y in zip(_mod("nested_polynomial").masses(s), f.masses(s))) < TOL, s
    assert m.turn("leptons", length=6) == 3 * Fraction(2, 9)
    assert not any("together" in p for p in f.PUT_IN) and any("side" in p for p in f.PUT_IN)


def main() -> int:
    return run_module(globals())


if __name__ == "__main__":
    sys.exit(main())

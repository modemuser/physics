"""Matter's mass in ticks and clocks, one formula for the nine (run 2942). An EQUATION chapter, written first.

Run 2941 gave the carriers' masses by the clocks. Asked here: the same for matter. What is a mass step, on the clocks, and what
of the mirrors is left in the formula?

Targets, established physics: a mass joins a left state to a right one of the same electric charge and colour and to no other
(Glashow 1961, Weinberg 1967; the photon and the gluons stay massless); every charged fermion has a mass, no two of a kind
the same (Particle Data Group).
"""
from __future__ import annotations

import importlib
import math
import sys
from fractions import Fraction

from physics.tests.targets import run_module

SECTORS = ("leptons", "down", "up")
TOL = 1e-7


def _m():
    return importlib.import_module("physics.observer.particles.mass_in_ticks")


# ---- the step -----------------------------------------------------------------------------------------------------------

def test_target_a_mass_joins_equal_charge_and_colour_only() -> None:
    """by the clocks: d, left half less right half, lies wholly in what the mass count sees, N(d) = 8 |d|^2, for every colour
    and generation of the three kinds, just when charge and colour are the same"""
    seen = _m().whole_steps_and_same_charges()
    assert seen["both"] > 0 and seen["neither"] > 0 and seen["only whole"] == seen["only same charges"] == 0


def test_the_step_is_the_same_for_all_matter_but_for_the_ring() -> None:
    """(w^2, c^2, s^2) one half, nought, three tenths; r^2 six fifths for one step and sixteen fifths for two"""
    m = _m()
    for s in SECTORS:
        for same in (True, False):
            w2, c2, r2, s2 = m.step_by_clocks(s, same)
            assert (w2, c2, s2) == (Fraction(1, 2), 0, Fraction(3, 10))
            assert r2 == {1: Fraction(6, 5), 2: Fraction(16, 5)}[m.steps(s, same)]


def test_steps_between_the_halves() -> None:
    """one from an electron's or a down quark's left half to its own right one, two from an up quark's; to another
    generation's the other way about"""
    m = _m()
    assert [m.steps(s) for s in SECTORS] == [1, 1, 2]
    assert [m.steps(s, same=False) for s in SECTORS] == [2, 2, 1]


# ---- what a step leaves there and back ----------------------------------------------------------------------------------

def test_what_steps_leave_there_and_back() -> None:
    """n of them there and back leave |cos(n quarter + (n - 1/2) delta)|: sin(delta/2) for one, cos(3 delta/2) for two"""
    m = _m()
    for s in SECTORS:
        d = float(m.delta(s))
        assert abs(m.left_there_and_back(s, 1) - math.sin(d / 2)) < TOL
        assert abs(m.left_there_and_back(s, 2) - math.cos(3 * d / 2)) < TOL


def test_delta_is_the_two_kinds_of_tick() -> None:
    """the squares on even and on odd ticks, multiplied, over the square of their sum"""
    m = _m()
    assert [m.delta(s) for s in SECTORS] == [Fraction(2, 9), Fraction(650, 2601), Fraction(12, 49)]


# ---- the formula --------------------------------------------------------------------------------------------------------

def test_one_formula_gives_the_equations_nine_masses() -> None:
    from physics.observer.particles import one_formula as F
    m = _m()
    for s in SECTORS:
        assert max(abs(x - y) for x, y in zip(m.masses(s), F.masses(s))) < TOL, s


def test_target_every_charged_fermion_has_a_mass_and_no_two_of_a_kind_the_same() -> None:
    m = _m()
    for s in SECTORS:
        a, b, c = m.masses(s)
        assert 1e-9 < a < b < c


def test_nothing_else_is_in_it() -> None:
    """steps, delta and the place on the wheel: muon and charm quark have one mirror and one place, and differ by delta alone"""
    m = _m()
    (n, d, k), (n_up, d_up, k_up) = (m.what_a_mass_hangs_on(s, 1) for s in ("leptons", "up"))
    assert (n, k) == (n_up, k_up) and (d, d_up) == (Fraction(2, 9), Fraction(12, 49))


def main() -> int:
    return run_module(globals())


if __name__ == "__main__":
    sys.exit(main())

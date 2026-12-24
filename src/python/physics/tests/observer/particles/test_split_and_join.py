"""What one way weighs (run 2946). An EQUATION chapter, written first.

Run 2941 gave every way there or back one half, in C and in M, "so that a state keeps its size". That was looked at on states of
one generation. A particle of definite mass is spread over three. Asked here: which one rule holds for C and for M?

Targets, established physics: what is split and joined again is never more than it was (Born 1926); amplitudes multiply along a
way and add over the ways (Feynman 1948); photon and gluons, which nothing here turns, go through as they are.
"""
from __future__ import annotations

import importlib
import math
import sys
from fractions import Fraction

from physics.math import alphabet
from physics.tests.targets import run_module

SECTORS = ("leptons", "down", "up")
TOL = 1e-7


def _m():
    return importlib.import_module("physics.observer.particles.split_and_join")


# ---- the targets --------------------------------------------------------------------------------------------------------

def test_target_no_state_comes_out_bigger() -> None:
    """C and M on every state of a kind, the particles of definite mass among them"""
    m = _m()
    for s in SECTORS:
        assert m.biggest_through_c(s) <= 1 + TOL and m.biggest_through_m(s) <= 1 + TOL, s


def test_target_what_nothing_turns_goes_through_as_it_is() -> None:
    m = _m()
    assert m.untouched_through_c() == {"photon": {Fraction(1)}, "gluon": {Fraction(1)}}
    assert m.untouched_through_m() == {"photon": {Fraction(1)}, "gluon": {Fraction(1)}}


def test_target_ways_one_after_the_other_multiply() -> None:
    """so one rule serves C, M and C M C, whose ways are 4, 2 and 32"""
    m = _m()
    assert m.way(4) * m.way(2) * m.way(4) == m.way(4 * 2 * 4)


# ---- the rule -----------------------------------------------------------------------------------------------------------

def test_a_way_counts_one_over_the_number_of_ways() -> None:
    """a root of it for the splitting and a root for the joining; four ways in C, two in M"""
    m = _m()
    assert m.ways_in_c() == 4 and m.ways_in_m() == 2
    assert m.way(4) == Fraction(1, 4) and m.way(2) == Fraction(1, 2)
    assert all(m.split_turned_and_joined(n) < TOL for n in (2, 3, 4))


def test_one_half_a_way_in_c_was_the_splitting_alone() -> None:
    """it keeps the size of a state of one generation, and makes the tau longer"""
    from physics.observer.particles import each_way_half as EH
    m = _m()
    assert EH.weight_that_keeps_a_state() == Fraction(1, 2)
    assert m.biggest_through_c("leptons", Fraction(1, 2)) > 1.5


# ---- the equation -------------------------------------------------------------------------------------------------------

def test_c_is_the_mean_of_two_cosines() -> None:
    from physics.observer.particles import mass_in_ticks as MT
    from physics.observer.particles import one_formula as F
    for s in SECTORS:
        d, mine = float(MT.delta(s)), []
        for n, k in MT._ways(s):
            c = (math.cos(alphabet.half_turn() / 4) ** n + math.cos(d + alphabet.turn() * k / 3)) / 2
            mine.append(n * MT.left_there_and_back(s, n) * c * c)
        assert max(abs(x - y) for x, y in zip(sorted(mine), F.masses(s))) < TOL, s


def test_matter_is_a_quarter_as_heavy_and_no_ratio_among_it_moves() -> None:
    """against C with one half a way; the carriers have no C"""
    from physics.observer.particles import one_formula as F
    m = _m()
    for s in SECTORS:
        assert max(abs(4 * x - y) for x, y in zip(F.masses(s), m.masses_at(s, Fraction(1, 2)))) < TOL, s
    c = F.carrier_masses()
    assert c["photon"] == c["gluon"] == 0 and abs(c["W"] ** 2 - 3) < TOL   # W 3 since run 2948


def main() -> int:
    return run_module(globals())


if __name__ == "__main__":
    sys.exit(main())

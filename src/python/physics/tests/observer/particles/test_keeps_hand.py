"""C stands between two swaps and keeps the hand (run 2945). An EQUATION chapter, written first.

M is the swap from a particle's left half to its right one, C what goes on between two swaps. Between two swaps a body is light
(test_flight). Asked here: does C keep the hand, and what is it then?

Targets, established physics: light keeps its hand (Weyl 1929); a particle and its antiparticle have one mass (Lueders 1954,
Pauli 1955), so the whole operator C M C must leave no part that keeps the hand; the root of a mass is linear in the wheel
(Koide 1982).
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
    return importlib.import_module("physics.observer.particles.keeps_hand")


# ---- the targets --------------------------------------------------------------------------------------------------------

def test_target_light_keeps_its_hand() -> None:
    """no part of C, of any turn that joins the two halves, takes a left half to a right one or back"""
    m = _m()
    for s in SECTORS:
        assert m.swapped_by_c(s) < TOL, s


def test_target_particle_and_antiparticle_have_one_mass() -> None:
    """C M C on the two halves has its values in pairs, plus and minus"""
    m = _m()
    for s in SECTORS:
        assert m.split(s) < TOL, s


def test_target_left_and_right_half_have_one_mass() -> None:
    from physics.observer.particles import each_way_half as EH
    for s in SECTORS:
        assert max(abs(x - y) for x, y in zip(EH.masses_squared(s, 0), EH.masses_squared(s, 1))) < TOL, s


def test_target_the_root_of_every_mass_is_linear_in_the_wheel() -> None:
    """m = A |what the swap leaves| C^2, C = (h + T)/4, on the equation's own nine masses"""
    from physics.observer.particles import mass_in_ticks as MT
    from physics.observer.particles import one_formula as F
    m = _m()
    for s in SECTORS:
        d = float(MT.delta(s))
        mine = []
        for n, k in MT._ways(s):
            T = 2 * math.cos(d + alphabet.turn() * k / 3)
            mine.append(n * MT.left_there_and_back(s, n) * ((m.stays(n) + T) / 4) ** 2)
        assert max(abs(x - y) for x, y in zip(sorted(mine), F.masses(s))) < TOL, s


# ---- how it comes about -------------------------------------------------------------------------------------------------

def test_half_a_mirror_there_and_back_stays() -> None:
    """2 cos(half a quarter)^n: the root of two for one mirror, one for two"""
    m = _m()
    assert abs(m.stays(1) - math.sqrt(2)) < TOL and abs(m.stays(2) - 1) < TOL


def test_it_is_the_part_that_keeps_the_hand() -> None:
    """read off the whole half turn of k + k', on the up quarks' still mode"""
    assert _m().is_the_part_that_keeps_the_hand()


def test_the_whole_half_of_two_mirrors_would_swap() -> None:
    """S^1/2 + S^-1/2 of two in one go is 1 + k k': the k k' is a swap, and particle and antiparticle would part"""
    m = _m()
    assert abs(m.swapped_by_the_whole_half("up") - 1 / 12) < TOL            # a quarter a way, over three generations
    assert m.split("up", whole=True) > 0.1


def test_staying_has_no_turn() -> None:
    """the turn is the area of the step, and staying is no step; with a turn on half the mirror electron and positron would part"""
    m = _m()
    assert m.turn_of_staying() == Fraction(0)
    assert m.split_with_a_turn_on_the_half("leptons") > 1e-3


def test_one_mirror_is_as_before() -> None:
    m = _m()
    for s in ("leptons", "down"):
        assert m.swapped_by_the_whole_half(s) < TOL, s


def main() -> int:
    return run_module(globals())


if __name__ == "__main__":
    sys.exit(main())

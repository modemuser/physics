"""The mirror in the middle goes there and back, like every other part (run 2940). An EQUATION chapter, written first.

Half a mirror and one step of the generations stood in the central equation there and back; the mirror that joins the two
halves went one way. Asked here: what is left of a join there and back, and what tells there from back?

Targets, established physics: what is measured is its own conjugate (Dirac 1930); a particle's two halves have one mass
(Dirac 1928); every charged fermion has a mass, no two of a kind the same (Particle Data Group); photon and gluons have none
and the W's mass squared to the Z's is 5/8 where sin^2 is 3/8 (Georgi, Glashow 1974).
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
    return importlib.import_module("physics.observer.particles.mirror_both_ways")


def _f():
    from physics.observer.particles import one_formula as F
    return F


# ---- what tells there from back -----------------------------------------------------------------------------------------

def test_even_less_odd_ticks_do_not() -> None:
    """run backwards the day has the same even ticks: E and p of every root are the same both ways"""
    assert _m().day_backwards_has_the_same_ticks()


def test_the_turn_of_a_step_does() -> None:
    from physics.observer.particles import shift_order as SO
    for s in SECTORS:
        assert SO.step_angle(s, back=True) == -SO.step_angle(s) != 0


def test_turns_add_step_by_step() -> None:
    """a mirror's step turns by half of delta, its part on the clock of two being over half a frame on (test_flipping_step, run
    2944; delta when this was first written); two in one go by three halves whichever two they are, and once round the
    generations by three, though the state is back"""
    from physics.observer.particles import shift_order as SO
    m = _m()
    for s in SECTORS:
        delta = SO.step_angle(s)
        assert m.turns_of_a_mirrors_step(s) == {delta / 2} and m.turns_of_a_double_step(s) == {3 * delta / 2}
        assert SO.once_round(s)[1] == 3 * delta


# ---- what is left -------------------------------------------------------------------------------------------------------

def test_without_the_turn_only_the_double_step_is_left() -> None:
    """there and back in equal parts a single mirror's join is nought, a double step's is whole"""
    assert _m().left_without_the_turn() == {"leptons": (0, 0, 0), "down": (0, 0, 0), "up": (4, 0, 0)}   # two places, counted two each (run 2947)


def test_leptons_and_down_quarks_keep_one_sine_of_every_mass() -> None:
    """so the ratios inside a kind stay as they were"""
    from physics.observer.particles import two_in_one_go as TG
    m, f = _m(), _f()
    for s in ("leptons", "down"):
        sine = math.sin(float(f.phase(s)) / 2)
        assert max(abs(x - sine ** 2 * y) for x, y in zip(m.masses_squared(s), TG.masses_squared(s))) < TOL, s


def test_the_up_quarks_keep_sine_and_cosine() -> None:
    """what one mirror joins keeps sin(delta/2), what two in one go join cos(3 delta/2)"""
    from physics.observer.particles import two_in_one_go as TG
    m, f = _m(), _f()
    d = float(f.phase("up"))
    want = [x * y * y for x, y in zip(TG.masses_squared("up"), (math.sin(d / 2), math.sin(d / 2), math.cos(3 * d / 2)))]
    assert max(abs(x - y) for x, y in zip(m.masses_squared("up"), want)) < TOL


# ---- the equation -------------------------------------------------------------------------------------------------------

def test_target_the_mirror_is_its_own_conjugate() -> None:
    m = _m()
    assert all(m.own_conjugate(s) for s in SECTORS) and not m.one_way_is_its_own_conjugate()
    assert m.back_undoes_there()


def test_target_left_and_right_half_have_one_mass() -> None:
    m = _m()
    for s in SECTORS:
        a, b = m.masses_squared(s, 0), m.masses_squared(s, 1)
        assert max(abs(x - y) for x, y in zip(a, b)) < TOL, (s, a, b)


def test_target_every_charged_fermion_has_a_mass_and_no_two_of_a_kind_the_same() -> None:
    f = _f()
    for s in SECTORS:
        a, b, c = f.masses(s)
        assert 1e-9 < a < b < c, (s, a, b, c)


def test_target_the_carriers_stay_as_they_were() -> None:
    """a carrier's quarter turns squared are the same there and back"""
    c = _f().carrier_masses()
    assert _m().quarter_turns_squared_are_even()
    assert c["photon"] == c["gluon"] == 0 and abs(c["W"] ** 2 / c["Z"] ** 2 - Fraction(5, 8)) < TOL


def test_the_equation_uses_it() -> None:
    """with one quarter for each way in C (test_split_and_join, run 2946), so an eighth as heavy"""
    m, f = _m(), _f()
    for s in SECTORS:
        assert max(abs(64 * x * x - y) for x, y in zip(f.masses(s), m.masses_squared(s))) < TOL, s


def main() -> int:
    return run_module(globals())


if __name__ == "__main__":
    sys.exit(main())

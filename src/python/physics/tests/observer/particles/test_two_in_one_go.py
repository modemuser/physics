"""Two turns that commute act as one (run 2939). An EQUATION chapter, written first.

The up quarks' join was nought on the mode the generation step leaves still, so one up quark had no mass. Asked here: why, and
what of the eight turns does it when two act in one go? In one go: no order is needed, the two commute.

Targets, established physics: every charged fermion has a mass and three generations of each kind differ (Particle Data
Group); a Dirac particle's two halves have one mass (Dirac 1928); photon and gluons have none, and the W's mass squared to
the Z's is 5/8 where sin^2 is 3/8 (Georgi, Glashow 1974).
"""
from __future__ import annotations

import importlib
import sys

from physics.tests.targets import run_module

SECTORS = ("leptons", "down", "up")
TOL = 1e-7


def _m():
    return importlib.import_module("physics.observer.particles.two_in_one_go")


def _f():
    from physics.observer.particles import one_formula as F
    return F


# ---- why one turn cannot ------------------------------------------------------------------------------------------------

def test_one_turn_joins_up_quarks_as_a_cross_product() -> None:
    """M x = h x x on the three generations, h the direction the step leaves still: h x h is nought"""
    m = _m()
    assert m.up_join_is_a_cross_product() and m.lost_by_the_cross_product() == "the still mode"


# ---- which two act in one go --------------------------------------------------------------------------------------------

def test_of_the_pairs_that_commute_two_join_something_new() -> None:
    """28 pairs, 16 commute; the generation step's own turn stands in C and is not counted again. Of the others two join a
    left state to its own right half: a step to an empty place and the weak turn on the same places, for either of the two"""
    m = _m()
    assert (m.pairs(), len(m.commuting())) == (28, 16)
    assert m.joined_in_one_go() == {"leptons": 0, "down": 0, "up": 2} and m.both_on_the_same_places()


def test_electron_and_down_quark_would_need_an_order() -> None:
    """their pairs go out to one empty place and back from the other; they do not commute, and what the order leaves over is
    the one mirror the two have already"""
    m = _m()
    assert m.left_over_by_the_order() == {"leptons": "own mirror", "down": "own mirror"}


def test_the_two_empty_places_are_alike() -> None:
    """E8's mirror that exchanges them keeps the matter and the step, and takes one of the two pairs to the other"""
    m = _m()
    assert m.exchange_keeps_matter_and_step() and m.exchange_swaps_the_two_pairs()


# ---- the masses ---------------------------------------------------------------------------------------------------------

def test_target_every_charged_fermion_has_a_mass_and_no_two_of_a_kind_the_same() -> None:
    f = _f()
    for s in SECTORS:
        a, b, c = f.masses(s)
        assert 1e-9 < a < b < c, (s, a, b, c)


def test_target_left_and_right_half_have_one_mass() -> None:
    m = _m()
    for s in SECTORS:
        a, b = m.masses_squared(s, 0), m.masses_squared(s, 1)
        assert max(abs(x - y) for x, y in zip(a, b)) < TOL, (s, a, b)


def test_the_pairs_reach_the_still_mode_only() -> None:
    m = _m()
    assert {s: m.shares(s) for s in SECTORS} == {"leptons": (0, 0, 0), "down": (0, 0, 0), "up": (2, 0, 0)}


def test_leptons_and_down_quarks_keep_their_masses() -> None:
    from physics.observer.particles import still_turns as ST
    m = _m()
    for s in ("leptons", "down"):
        assert max(abs(x - y) for x, y in zip(m.masses_squared(s), ST.masses_squared(s))) < TOL, s


def test_target_the_carriers_stay_as_they_were() -> None:
    """photon and gluons nought, W to Z 5/8. The W alone is moved by both turns of some pairs, two weak ones, and there the
    quarter turns squared of the one turn are those of the two added: nothing the eight have not counted"""
    from fractions import Fraction
    from physics.observer.particles import still_turns as ST
    c = ST.carriers_squared()
    assert _m().carriers_moved_by_both() == {"W"} and _m().quarter_turns_squared_add()
    assert c["photon"] == c["gluon"] == 0 and c["W"] / c["Z"] == Fraction(5, 8)


def test_the_equation_uses_them() -> None:
    """there and back since run 2940 (test_mirror_both_ways): each mass is here times what the turn leaves, sin(delta/2) of a
    single mirror's, cos(3 delta/2) of the pairs', and one quarter for each way in C (test_split_and_join)"""
    import math
    m, f = _m(), _f()
    for s in SECTORS:
        d = float(f.phase(s))
        left = [math.sin(d / 2)] * 2 + [math.cos(3 * d / 2) if m.shares(s)[0] else math.sin(d / 2)]
        assert max(abs(64 * x * x - k * k * y) for x, k, y in zip(f.masses(s), left, m.masses_squared(s))) < TOL, s


def main() -> int:
    return run_module(globals())


if __name__ == "__main__":
    sys.exit(main())

"""A quark with its gluon, three of them a proton, and the down quark's angle as the proton's (run 2962). An EQUATION
chapter, written first; the owner's: the quark and its gluon belong together, and three such things become the proton.

Targets: gluons act on quarks alone and on every generation alike (QCD; PDG); colour is seen only as three quarks or as quark
and antiquark (Gell-Mann 1964; PDG); the proton's charge is the positron's (PDG).
"""
from __future__ import annotations

import importlib
import sys
from fractions import Fraction

from physics.tests.targets import run_module

F = Fraction


def _m():
    return importlib.import_module("physics.observer.particles.quark_and_its_gluon")


def test_target_gluons_act_on_quarks_alone_and_on_every_generation_alike() -> None:
    """how many of the three pairs of gluon roots move a half: two on every quark's, none on an electron's"""
    assert _m().gluons_that_move_a_half() == {"leptons": {0}, "down": {2}, "up": {2}}


def test_a_gluon_stands_at_right_angles_to_the_mirror_and_to_the_swaps() -> None:
    """so it changes no ratio of generations by itself"""
    assert _m().gluons_meet_mirror_and_swaps() == {0}


def test_every_quark_has_its_gluon_in_one_of_two_ways() -> None:
    """its colour handed to the one or to the other of the two left"""
    assert _m().gluons_in_a_body() == {"leptons": {0}, "down": {2}, "up": {2}}


def test_target_in_a_proton_the_gluons_close_a_ring() -> None:
    """for all 81: three gluons that add up to nothing, in two ways, once round each way"""
    m = _m()
    assert m.rings_of_gluons("proton") == {2: 81} and m.rings_of_gluons("neutron") == {2: 81}


def test_target_colour_is_gone_in_three_quarks_or_quark_and_antiquark() -> None:
    """of all sets of one, two or three quarks and antiquarks: the triangle's energy is nought for these and no others"""
    assert _m().colourless_sets() == {("quark", "antiquark"): 3, ("quark",) * 3: 1, ("antiquark",) * 3: 1}


def test_joined_a_proton_costs_less_than_its_quarks() -> None:
    """35 + 35 + 51 = 121 alone, 27 together"""
    assert _m().apart_and_together("proton") == {(121, 27)}


def test_target_a_down_quark_has_one_angle_for_its_generations_in_two_wholes_alone() -> None:
    """whole -> (E, delta), where the three generations of its down quark count alike: the proton, and the charged meson; the
    least is the proton, with the electron's 2/9"""
    m = _m()
    assert m.wholes_with_one_angle("down") == {"proton": (27, F(2, 9)), "down and anti-up": (48, F(15, 64))}
    assert m.angle_in_the_whole("down") == F(2, 9)


def test_no_whole_is_turned_by_an_up_quarks_generation() -> None:
    """its body is one vector for all three; so its angle is its own, 12/49"""
    m = _m()
    assert m.wholes_an_up_quarks_generation_changes() == ()
    assert m.angle_in_the_whole("up") == F(12, 49)


def test_the_whole_gives_the_corner_and_the_height_of_run_2952() -> None:
    """the day's own corner is the proton's angle; the height is the quark's share of the proton's second loop, its charge"""
    m, dh = _m(), importlib.import_module("physics.observer.particles.day_and_height")
    assert all(m.angle_in_the_whole(s) == dh.angle(s) for s in ("leptons", "down", "up"))
    assert m.shares_of_the_proton() == {"up": F(2, 3), "down": F(-1, 3)}
    assert {s: abs(x) for s, x in m.shares_of_the_proton().items()} == {s: dh.height(s) for s in ("up", "down")}


def test_the_equation_counts_the_whole() -> None:
    """the ticks of the body the day counts: the proton's for a down quark, a particle's own for the others"""
    m, f = _m(), importlib.import_module("physics.observer.particles.one_formula")
    ht = importlib.import_module("physics.observer.particles.hub_ticks")
    for s in ("leptons", "down", "up"):
        assert f.phase(s) == ht.delta(s) == m.angle_in_the_whole(s), s
    assert {s: sum(ht.counted(s)) for s in ("leptons", "down", "up")} == {"leptons": 27, "down": 27, "up": 35}


def main() -> int:
    return run_module(globals())


if __name__ == "__main__":
    sys.exit(main())

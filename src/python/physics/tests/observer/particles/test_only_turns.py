"""Only turns act (run 2921). An EQUATION chapter, written first.

In E8 with whole numbers, no i, a direction is a turn or a stretch. The equation's mirrors are not chosen: they are the
turns that leave photon and gluons alone. The whole turn by the charge is colour's own centre.

Targets, established physics: the split form of E8 has 120 turns and 128 stretches (Cartan 1914); the W's mass squared
to the Z's is 5/8 where sin^2 is 3/8; every free particle's charge is whole, thirds go with colour (Gell-Mann, Zweig
1964); leptons and down quarks are one kind of mass, up quarks another (Georgi, Glashow 1974).
"""
from __future__ import annotations

import importlib
import sys
from fractions import Fraction

from physics.tests.targets import run_module


def _m():
    return importlib.import_module("physics.observer.particles.only_turns")


def test_target_turns_and_stretches() -> None:
    m = _m()
    assert m.whole_numbers() and m.turns_and_stretches() == (120, 128) and m.turns_close()


def test_the_turns_that_spare_photon_and_gluons_are_the_twenty_mirrors() -> None:
    """no mirror is named: of all sums of the 120 turns, those that commute with charge and gluons"""
    m = _m()
    assert m.sparing_turns() == 20 and m.sparing_turns_are_the_mirrors()


def test_the_stretches_that_spare_them() -> None:
    """D5's other twenty-five, and the charge itself"""
    assert _m().sparing_stretches() == 26


def test_target_w_to_z() -> None:
    assert _m().w_to_z_of_the_sparing_turns() == Fraction(5, 8)


def test_target_thirds_go_with_colour() -> None:
    """charge up to whole numbers is colour's threefold count, on all 240 roots"""
    assert _m().charge_is_colours_count()


def test_the_turn_by_the_charge_is_the_order_of_two_colour_turns() -> None:
    """one turn takes the colours round, the other gives each its third; one before the other or after leaves T"""
    m = _m()
    assert m.order_of_two_colour_turns_error() < 1e-9 and m.spares_photon_and_gluons()


def test_it_is_not_among_the_real_turns() -> None:
    assert not _m().keeps_whole_numbers()


def test_the_table_is_counted_on_the_ring() -> None:
    """a left lepton or right down quark on a pair of places, the others on one: 3 = 5 - 2, 6 = pairs of 4, 4 = 5 - 1"""
    m = _m()
    assert m.on_the_ring() == {"leptons": ("pair", "place"), "down": ("place", "pair"), "up": ("place", "place")}
    assert m.strengths_from_the_ring() == m.strengths() == {"leptons": (3, 6), "down": (6, 3), "up": (4, 4)}


def test_target_leptons_and_down_quarks_are_one_kind() -> None:
    assert _m().joins() == {"leptons": 30, "down": 30, "up": 20}


def main() -> int:
    return run_module(globals())


if __name__ == "__main__":
    sys.exit(main())

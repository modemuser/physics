"""The day's four clocks, lepton number and baryon number (run 2934). An EQUATION chapter, written first.

Targets, established physics: hypercharge, weak isospin and colour of the standard model; one lepton number for the electron and
its neutrino, none on quarks, W and gluons (Konopinski and Mahmoud 1953); a third of a baryon number on each quark (Gell-Mann
1964); in a unified group baryon number is no charge, a proton may turn into a positron (Georgi and Glashow 1974).
"""
from __future__ import annotations

import importlib
import sys
from fractions import Fraction

from physics.tests.targets import expected_failure, run_module

THIRD = Fraction(1, 3)


def _m():
    return importlib.import_module("physics.observer.particles.four_clocks")


def test_four_clocks_read_all_of_e8() -> None:
    """periods 1, 2, 3 and 5 of the day's thirty ticks: 1 + 1 + 2 + 4 numbers, E8's rank"""
    m = _m()
    assert m.numbers_read() == {1: 1, 2: 1, 3: 2, 5: 4} and m.numbers_read_together() == 8


def test_target_every_third_tick_reads_colour() -> None:
    """on all 240 roots: a third of -6 Y and ten times colour's weight, a quark's 1/3, 1/3, -2/3 in some order"""
    m = _m()
    assert m.leftover_is_the_forces_own(3) and m.colour_of("Q_down") == {(THIRD, THIRD, -2 * THIRD)}
    assert m.colour_of("L") == m.colour_of("e") == {(0, 0, 0)}


def test_every_fifth_tick_reads_the_rings_place() -> None:
    """a fifth of -6 Y and six times a place on the ring; the generations hold three of the five places"""
    m = _m()
    assert m.leftover_is_the_forces_own(5) and len(m.places_held()) == 3 and len(m.places_free()) == 2


def test_target_the_equations_fourth_charge_is_lepton_number() -> None:
    """of E8's directions five are blind to colour and to the weak force, three of these have one value for the three
    generations, two are nought on the own mirror of electron and down quark; on matter they are one charge"""
    m = _m()
    assert m.directions_left() == (5, 3, 2) and m.charges_on_matter() == 1
    assert {n: m.lepton_number_of(n) for n in ("L", "e", "neutrino", "Q_down", "Q_up", "d", "W", "gluon", "own mirror")} == {
        "L": {1}, "e": {1}, "neutrino": {1}, "Q_down": {0}, "Q_up": {0}, "d": {0}, "W": {0}, "gluon": {0}, "own mirror": {0}}


def test_an_up_quarks_halves_are_joined_by_a_neutrino() -> None:
    """Q_i - u_j is the neutrino of the third generation, for all i, j; these are the up quarks' three mirrors"""
    m = _m()
    assert m.up_joins() == {(i, j): 3 - i - j for i in range(3) for j in range(3) if i != j}
    assert m.ups_mirrors_are_the_neutrinos()


def test_target_a_third_of_a_baryon_number_on_every_quark() -> None:
    """read by the colour clock, up to whole numbers"""
    assert _m().baryon_thirds() == {"Q_down": THIRD, "Q_up": THIRD, "d": THIRD, "u": THIRD, "L": 0, "e": 0, "W": 0, "gluon": 0}


def test_target_no_charge_counts_baryons() -> None:
    """no direction of E8 is a third on the quarks and nought on the leptons, and none could be: a proton's body is a
    positron's, a neutron's can be an antineutrino's"""
    m = _m()
    assert not m.baryon_number_is_a_charge() and m.a_baryon_and_an_antilepton_are_one_vector() == {"proton", "neutron"}


@expected_failure(lambda: _m().report())
def test_target_the_right_up_quark_has_no_lepton_number() -> None:
    m = _m()
    assert m.lepton_number_of("u") == {0}, m.report()


@expected_failure(lambda: _m().report())
def test_target_the_mirrors_keep_lepton_number() -> None:
    """no process that breaks it has been seen (PDG)"""
    m = _m()
    assert set(m.mirrors_by_lepton_number()) == {0}, m.report()


def main() -> int:
    return run_module(globals())


if __name__ == "__main__":
    sys.exit(main())

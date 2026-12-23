"""One dictionary: every quantity of a state said in ticks, in polygons and in charges, and what the table teaches (run
2961). An EQUATION chapter, written first; the owner's: what everything is in terms of each other.

Targets: hypercharge, weak and electric charge of one generation (PDG; Glashow 1961, Q = T3 + Y); E^2 - p^2 = m^2 and the
moving clock's rate m/E (Einstein 1905).
"""
from __future__ import annotations

import importlib
import sys
from fractions import Fraction

from physics.tests.targets import run_module

F = Fraction
SECTORS = ("leptons", "down", "up")


def _m():
    return importlib.import_module("physics.observer.particles.one_dictionary")


def test_target_every_quantity_in_three_languages() -> None:
    """nine quantities, exact in fractions, on all 240 roots and 21 bodies"""
    m = _m()
    assert set(m.QUANTITIES) == {"number", "two-gon", "triangle", "pentagon", "energy", "momentum squared", "mass squared",
                                 "speed squared", "delta"}
    assert set(m.LANGUAGES) == {"ticks", "polygons", "charges"} and m.tried() == 261
    assert m.disagreements() == {}


def test_the_table() -> None:
    """(n, two-gon, triangle, pentagon, E, |p|, m^2); nine kinds, 240 roots"""
    rows = _m().table()
    assert {name: (*row[:-1],) for name, row in rows.items()} == {
        "generation swap": (0, 0, 0, 2, 12, 0, 144), "gluon": (0, 0, 2, 0, 20, 0, 400), "W": (0, 2, 0, 0, 30, 0, 900),
        "quark doublet": (1, F(1, 2), F(2, 3), F(4, 5), 19, 1, 360),
        "right down quark": (2, 0, F(2, 3), F(6, 5), 14, 0, 196),
        "lepton doublet": (3, F(1, 2), 0, F(6, 5), 15, 3, 216), "right up quark": (4, 0, F(2, 3), F(4, 5), 12, 0, 144),
        "X": (5, F(1, 2), F(2, 3), 0, 15, 5, 200), "right electron": (6, 0, 0, F(4, 5), 6, 0, 36)}
    assert sum(row[-1] for row in rows.values()) == 240


def test_target_momentum_is_weak_charge_times_hypercharge() -> None:
    """a right half feels no weak force: no momentum, and its mass is its energy; a left half has p = n"""
    m = _m()
    assert m.speeds_of_halves() == {"right down quark": 0, "right up quark": 0, "right electron": 0,
                                    "quark doublet": F(1, 19), "lepton doublet": F(1, 5)}


def test_target_delta_is_a_quarter_of_the_moving_clocks_rate_squared() -> None:
    """delta = (1 - v^2)/4 with v = p/E"""
    m, f = _m(), importlib.import_module("physics.observer.particles.one_formula")
    assert [m.speed(s) for s in SECTORS] == [F(1, 3), F(1, 51), F(1, 7)]
    assert all((1 - m.speed(s) ** 2) / 4 == f.body_phase(s) for s in SECTORS)


def test_target_a_bodys_number_from_pdgs_charges() -> None:
    """n = 6 |Y_L + Y_R| = 6 |2 Q - T3|, from Q and T3 of the electron, the down and the up quark"""
    m, half = _m(), F(1, 2)
    pdg = {"leptons": (F(-1), -half), "down": (F(-1, 3), -half), "up": (F(2, 3), half)}
    assert {s: 6 * abs(2 * Q - T3) for s, (Q, T3) in pdg.items()} == {s: m.body_number(s) for s in SECTORS}


def test_a_body_is_the_least_state_of_its_number_and_the_days_own_roots() -> None:
    """at right angles, so the energies add: 27 = 15 + 12, 51 = 19 + 12 + 20, 35 = 15 + 20; for every body of a sector"""
    m = _m()
    assert {s: m.made_of(s) for s in SECTORS} == {
        "leptons": (15, ("generation swap",)), "down": (19, ("generation swap", "gluon")), "up": (15, ("gluon",))}


def test_energy_and_momentum_name_a_kind_but_for_one_pair() -> None:
    """a right up quark and a swap of generations have the same energy, momentum and mass; the number tells them apart"""
    assert _m().same_energy_and_momentum() == {(12, 0): ("generation swap", "right up quark")}


def main() -> int:
    return run_module(globals())


if __name__ == "__main__":
    sys.exit(main())

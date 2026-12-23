"""What tells a down quark from an electron: one tick of three (run 2966). An EQUATION chapter, written first; the owner's:
this is so simple, let's put it into code.

Targets: the electric charges of all of E8's particles (Gell-Mann 1964); a proton has the electron's charge turned over, to
the last digit measured; colours in a proton cancel.
"""
from __future__ import annotations

import importlib
import sys
from fractions import Fraction

from physics.tests.targets import run_module

F = Fraction
SECTORS = ("leptons", "down", "up")


def _m():
    return importlib.import_module("physics.observer.particles.steady_and_turning")


def test_three_parts_and_no_fourth() -> None:
    """steady; back after three ticks; turned over after four: for all 240"""
    assert _m().three_parts_are_all()


def test_each_part_is_somebodys() -> None:
    """a gluon has the part of three only, a generation swap the part of four only"""
    m = _m()
    assert m.parts_in_use("gluon") == {(False, True, False)}
    assert m.parts_in_use("generation swap") == {(False, False, True)}


def test_target_the_steady_part_is_the_electric_charge() -> None:
    """six times the charge squared, for all 240"""
    assert _m().steady_is_the_charge_squared()


def test_the_table() -> None:
    """a body's squares over the 24 ticks: (steady, colour, generations)"""
    m = _m()
    assert m.split("leptons") == m.split("proton") == (24, 0, 18)
    assert m.split("down") == (F(8, 3), F(64, 3), 18)
    assert m.split("up") == (F(32, 3), F(64, 3), 0)


def test_three_ticks_tell_them_apart() -> None:
    """without the generations' part a body repeats three numbers; a colour is the place of the odd one"""
    m = _m()
    assert m.beats("leptons") == {(1, 1, 1)}
    assert m.beats("down") == {(1, 1, -1), (1, -1, 1), (-1, 1, 1)}
    assert m.beats("up") == {(0, 0, -2), (0, -2, 0), (-2, 0, 0)}


def test_a_generation_is_the_place_of_the_odd_one_too() -> None:
    """four ticks and then the same turned over: three carry it and one is empty"""
    assert _m().generation_beats("leptons") == {(-1, -1, 1, 0), (-1, 1, -1, 0), (1, -1, -1, 0)}
    assert _m().generation_beats("up") == {(0, 0, 0, 0)}


def test_a_down_quarks_generation_is_the_protons_and_the_electrons_turned_over() -> None:
    """generation by generation, tick by tick; the up quarks bring none"""
    m = _m()
    assert m.generation_beats("down") == m.generation_beats("proton") == {(1, 1, -1, 0), (1, -1, 1, 0), (-1, 1, 1, 0)}
    assert m.down_turns_the_electrons_generation_over()


def test_target_three_quarks_add_up_to_a_proton() -> None:
    """tick by tick, in all 81: the electron's three numbers turned over"""
    assert _m().beats("proton") == {(-1, -1, -1)}
    assert _m().quarks_add_up_to_the_proton()


def test_the_boosts_size_is_the_steady_part() -> None:
    """a quark's steady amplitude over its whole's; an electron is its own whole"""
    boost = importlib.import_module("physics.observer.particles.boost_of_the_wheel")
    assert {s: _m().steady_over_the_wholes(s) for s in SECTORS} == {"leptons": 1, "down": F(1, 3), "up": F(2, 3)}
    assert all(_m().steady_over_the_wholes(s) == boost.share(s) for s in SECTORS)


def main() -> int:
    return run_module(globals())


if __name__ == "__main__":
    sys.exit(main())

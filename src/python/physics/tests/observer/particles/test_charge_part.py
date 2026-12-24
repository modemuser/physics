"""The boost without a loop: the part of a body along the charge's direction (run 2971). An EQUATION chapter, written
first; the owner's: compare with the electron, build it in.

Targets: the electric charges 1, 2/3, 1/3 (Gell-Mann 1964).
"""
from __future__ import annotations

import importlib
import sys
from fractions import Fraction as F

from physics.tests.targets import run_module

SECTORS = ("leptons", "down", "up")


def _m():
    return importlib.import_module("physics.observer.particles.charge_part")


def test_the_lengths_of_a_bodys_parts() -> None:
    """squared, in E8's own form: charge, colour, the others; four spaces at right angles are all eight directions"""
    m = _m()
    assert m.directions() == {"charge": 1, "colour": 2, "swaps": 4, "last": 1} and m.at_right_angles()
    assert m.lengths("leptons") == {(3, 0, 3)}
    assert m.lengths("down") == {(F(1, 3), F(8, 3), 3)}
    assert m.lengths("up") == {(F(4, 3), F(8, 3), 0)}


def test_what_tells_the_generation_is_not_along_the_swaps_only() -> None:
    m = _m()
    assert m.swaps_and_last("leptons") == m.swaps_and_last("down") == {(F(14, 5), F(1, 5))}
    assert m.swaps_and_last("up") == {(0, 0)}


def test_target_the_charge_parts_are_as_the_charges() -> None:
    assert {s: _m().over_the_electrons(s) for s in SECTORS} == {"leptons": 1, "down": F(1, 3), "up": F(2, 3)}


def test_it_is_the_second_loops_steady_part() -> None:
    """tick by tick"""
    assert all(_m().is_the_steady_part(s) for s in SECTORS)


def test_the_height_is_the_same_on_any_loop() -> None:
    """the electron's charge part over the quark's, in squares, in the form, on the day and on the second loop"""
    m = _m()
    for how in ("form", "day", "second loop"):
        assert m.electron_over(how, "down") == 9 and m.electron_over(how, "up") == F(9, 4)


def test_the_two_loops_have_no_common_unit() -> None:
    """squares per unit of length, part by part"""
    m = _m()
    assert m.units("day") == {"charge": F(25, 4), "colour": 10, "others": F(25, 4)}
    assert m.units("second loop") == {"charge": 8, "colour": 8, "others": 6}


def test_colour_alone_counts_alike_on_both_per_tick() -> None:
    m = _m()
    day, second = m.units("day"), m.units("second loop")
    assert [p for p in day if F(day[p], 30) == F(second[p], 24)] == ["colour"]


def test_the_boost_in_the_package_is_taken_from_here() -> None:
    loops = importlib.import_module("physics.observer.particles.one_rule_two_loops")
    assert [loops.counts("charge", s) for s in SECTORS] == [(3, 3), (3, F(1, 3)), (3, F(4, 3))]
    assert [loops.stretch(s) for s in SECTORS] == [1, 3, F(3, 2)]


def test_the_put_in_names_no_loop() -> None:
    put_in = importlib.import_module("physics.observer.particles.day_and_height").PUT_IN
    assert len(put_in) == 1 and "loop" not in put_in[0] and "with the electron" in put_in[0]


def main() -> int:
    return run_module(globals())


if __name__ == "__main__":
    sys.exit(main())

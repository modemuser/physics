"""The ticks in the central equation: 0, +-1 and +-2 (run 2927). An EQUATION chapter, written first.

A tick's value is the product of a state with the root that goes round in the day (tick_brackets), and it says what that
root's mirror does with the state. Energy, momentum and the two shares are counted from these values.

Targets, established physics: E^2 - p^2 = m^2 has one m for a body whichever of its two sides is counted first; the
charges of the left quark doublet, Y = 1/6 with colour; the equation's delta (run 2901, run 2919).
"""
from __future__ import annotations

import importlib
import sys
from fractions import Fraction

from physics.tests.targets import run_module


def _m():
    return importlib.import_module("physics.observer.particles.hub_ticks")


def test_they_are_the_packages_own_bits() -> None:
    """the reader of the bits, the highest root, is one of the thirty, up to its sign; the package's tick and the
    equation's day go through the ring's places in different orders, and with the places renamed, which leaves weak,
    colour and the charges alone, every bit of every root is the same, tick by tick"""
    m = _m()
    assert m.the_reader_is_in_the_round() and not m.same_day_without_renaming()
    assert m.renamings() == 5 and m.same_bits_tick_by_tick()


def test_the_values_of_a_tick() -> None:
    """at every tick one root has 2 and one -2, 56 each have 1 and -1, and 126 have nought"""
    assert _m().values_at_every_tick() == {-2: 1, -1: 56, 0: 126, 1: 56, 2: 1}


def test_what_the_mirror_does() -> None:
    """0: leaves the state; +-1: moves it by one step of the root that goes round, onto another root; +-2: the state is
    that root or its opposite, and is turned over"""
    assert _m().what_the_mirror_does() == {0: "leaves", 1: "moves by one", 2: "turns over"}


def test_target_who_has_a_two() -> None:
    """sixty roots, once a day each: the left quark doublets and their opposites, |Y| = 1/6 with colour"""
    m = _m()
    assert m.twos_a_day() == {0: 180, 1: 60} and m.charges_of_the_twos() == {(Fraction(1, 6), Fraction(1, 2), "colour")}


def test_energy_and_momentum_are_counted() -> None:
    """E = ones + 4 twos on a root; in general the squares over the day, half the squared way the mirrors move the state;
    p = even ticks minus odd ticks"""
    m = _m()
    assert m.energy_is_ones_and_four_twos() and m.energy_is_the_way_moved() and m.momentum_is_even_minus_odd()


def test_the_forces_weights_are_the_spans_of_their_brackets() -> None:
    m = _m()
    assert m.weights() == {"weak": 15, "colour": 10, "ring": 6} and m.energy_by_forces_error() < 1e-9


def test_target_the_shares_are_counted() -> None:
    """the electron's body: 27 in a day, 9 and 18 on the two kinds of tick; every sector's delta is the equation's"""
    m = _m()
    assert m.counted("leptons") == (9, 18)
    assert all(m.delta(s) == d for s, d in m.the_equations_deltas().items())
    assert m.delta("leptons") == Fraction(2, 9)


def test_the_two_kinds_of_tick_are_summed_first() -> None:
    """shifted by all of the one kind and then all of the other the turn is delta; shifted in the order of time, one tick
    after the other, it is never delta: the two kinds take turns"""
    m = _m()
    assert m.turn_kind_by_kind("leptons") == Fraction(2, 9)
    assert max(map(abs, m.turns_in_the_order_of_time("leptons"))) == Fraction(16, 243)


def main() -> int:
    return run_module(globals())


if __name__ == "__main__":
    sys.exit(main())

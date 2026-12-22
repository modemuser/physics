"""Counting over the day (run 2917). An EQUATION chapter, written first.

The X carriers and the neutrinos' partners come out no heavier than the rest (ONE-650, ONE-652). A day has thirty ticks.
Does counting over all of them make anything heavy? Three ways to count; targets as before: photon and gluons
massless, nothing else, m_W = m_Z cos(theta_W).
"""
from __future__ import annotations

import importlib
import sys
from fractions import Fraction

from physics.tests.targets import run_module


def _m():
    return importlib.import_module("physics.observer.particles.day_count")


def test_even_ticks_keep_the_twenty_mirrors_as_a_set() -> None:
    """the tick keeps Y and colour and flips T3"""
    m = _m()
    assert all(m.carried(k) == m.the_twenty() for k in range(0, 30, 2))


def test_odd_ticks_bring_charged_mirrors_and_move_the_photon() -> None:
    """the ring's ten stay, the ten with hypercharge get a charge of one"""
    m = _m()
    assert all(m.charges_carried(k) == {Fraction(0): 10, Fraction(1): 10} for k in range(1, 30, 2))


def test_tick_by_tick_the_day_changes_no_ratio() -> None:
    """thirty times the same mirrors and turn, or fifteen even ticks: every m^2 times one number"""
    m = _m()
    c = m.one_tick()
    assert m.summed(range(30), carry=False) == {n: 30 * v for n, v in c.items()}
    assert m.summed(range(0, 30, 2), carry=True) == {n: 15 * v for n, v in c.items()}


def test_read_at_the_days_end_x_is_massless_again() -> None:
    """X is back every third tick; and a mirror made thirty times is made twice: the Z has no mass either"""
    m = _m()
    assert [k for k in range(1, 31) if m.x_after(k) == 0] == list(range(3, 31, 3))
    c = m.at_the_end_of_the_day()
    assert c["X"] == c["Z"] == 0 and c["W"] != 0


def test_neutrinos_and_partners_stay_alike_on_every_tick() -> None:
    m = _m()
    assert m.neutral_alike(range(0, 30, 2))


def test_the_most_a_day_can_give() -> None:
    """thirty ticks of two quarter turns, all one way, against the W's mass of one tick: below twenty"""
    assert 18 < _m().most() < 20


def main() -> int:
    return run_module(globals())


if __name__ == "__main__":
    sys.exit(main())

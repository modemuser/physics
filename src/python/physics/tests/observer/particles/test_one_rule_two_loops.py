"""The angle and the boost by one rule (run 2967). An EQUATION chapter, written first; the owner's: build it in.

Targets: Mercator's map and Einstein's boost are one rule, tanh of the height is two counts' difference over their sum
(Mercator 1569; Einstein 1905, Robb 1911); the electric charge's share as the boost's size (ONE-708).
"""
from __future__ import annotations

import importlib
import math
import sys
from fractions import Fraction

from physics.tests.targets import run_module

F = Fraction
SECTORS = ("leptons", "down", "up")


def _m():
    return importlib.import_module("physics.observer.particles.one_rule_two_loops")


def _other(name: str):
    return importlib.import_module("physics.observer.particles." + name)


def test_the_days_two_counts() -> None:
    """its even and its odd ticks, by their squares"""
    assert {s: _m().counts("day", s) for s in SECTORS} == {"leptons": (18, 9), "down": (18, 9), "up": (20, 15)}


def test_the_second_loops_two_counts() -> None:
    """the whole's steady part and the body's own"""
    wanted = {"leptons": (24, 24), "down": (24, F(8, 3)), "up": (24, F(32, 3))}
    assert {s: _m().counts("second loop", s) for s in SECTORS} == wanted


def test_the_day_gives_the_equations_angle() -> None:
    m = _m()
    assert all(m.angle(s) == _other("one_formula").phase(s) for s in SECTORS)
    assert {s: m.angle(s) for s in SECTORS} == {"leptons": F(2, 9), "down": F(2, 9), "up": F(12, 49)}


def test_target_the_second_loop_gives_the_boost() -> None:
    """1, 3 and 3/2, the charge's shares under one: with the rule neither the logarithm nor the power is chosen"""
    m, shares = _m(), _other("quark_and_its_gluon").shares_of_the_proton()
    assert {s: m.stretch(s) for s in SECTORS} == {"leptons": 1, "down": 3, "up": F(3, 2)}
    assert all(m.stretch(q) == 1 / abs(shares[q]) for q in ("down", "up"))


def test_target_the_rule_is_mercators_and_einsteins() -> None:
    """tanh phi is the difference over the sum on both loops; the stretch is e to the phi, Doppler's factor of that speed"""
    m = _m()
    for loop in ("day", "second loop"):
        for s in SECTORS:
            a, b = m.counts(loop, s)
            assert m.speed(loop, s) == F(a - b) / F(a + b)
            assert abs(math.tanh(m.height(loop, s)) - float(m.speed(loop, s))) < 1e-12
    assert all(abs(math.exp(m.height("second loop", s)) - float(m.stretch(s))) < 1e-12 for s in SECTORS)


def test_only_the_steady_part_is_alike_tick_by_tick() -> None:
    """(steady, colour, generations) for a down quark: colour and generation are not told, the steady part is left"""
    assert _m().alike_tick_by_tick("down") == (True, False, False)


def test_the_boost_in_the_package_is_this() -> None:
    m, boost = _m(), _other("boost_of_the_wheel")
    assert all(boost.share(s) == 1 / m.stretch(s) and boost.speed(s) == m.speed("second loop", s) for s in SECTORS)


def main() -> int:
    return run_module(globals())


if __name__ == "__main__":
    sys.exit(main())

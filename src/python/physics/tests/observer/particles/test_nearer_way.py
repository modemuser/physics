"""Which way round the boost goes: the way that moves the three generations less (run 2972). An EQUATION chapter,
written first; the owner's: work it out, build it in.

Target: the least is moved, Gauss's least constraint (1829), as in the equation itself; and the sign it gives is one for all.
"""
from __future__ import annotations

import importlib
import sys

import sympy as sp

from physics.tests.targets import run_module

QUARKS = ("down", "up")
SIZES = (1.01, 1.5, 3.0, 10.0)


def _m():
    return importlib.import_module("physics.observer.particles.nearer_way")


def test_there_are_two_ways_and_no_symmetry_joins_them() -> None:
    """turned over with the angle the masses are the same; turned over alone they are not"""
    whole = importlib.import_module("physics.observer.particles.part_of_a_whole")
    assert all(whole.off_when_both_are_turned_over(s) < 1e-9 for s in QUARKS)
    assert all(_m().off_when_the_boost_alone_is_turned_over(s) > 1 for s in QUARKS)


def test_target_the_nearer_way_is_the_one_in_use() -> None:
    m = _m()
    assert all(m.moved(s, 1) < m.moved(s, -1) and m.way(s) == 1 for s in QUARKS)


def test_for_every_size_of_a_boost() -> None:
    """exact: with l and d the lighter and the middle amplitude and r the boost of an amplitude, the other way less this
    one, in squares, is (d^2 - l^2)(r - 1)^3 (r + 1)/r^2"""
    l, d, r = sp.symbols("l d r", positive=True)
    assert sp.simplify(_m().other_less_this(l, d, r) - (d ** 2 - l ** 2) * (r - 1) ** 3 * (r + 1) / r ** 2) == 0
    assert all(_m().way(s, k) == 1 for s in QUARKS for k in SIZES)


def test_whatever_of_a_mass_is_measured() -> None:
    """its root, itself, its square, one over its root; by the distance and by the sum"""
    m = _m()
    assert all(m.moved(s, 1, power=p) < m.moved(s, -1, power=p) and m.added(s, 1, power=p) < m.added(s, -1, power=p)
               for s in QUARKS for p in (0.5, 1, 2, -0.5))


def test_an_electron_is_not_moved() -> None:
    assert _m().moved("leptons", 1) == _m().moved("leptons", -1) == 0


def test_the_package_takes_the_way_from_here() -> None:
    boost, m = importlib.import_module("physics.observer.particles.boost_of_the_wheel"), _m()
    assert all(max(abs(a / b - 1) for a, b in zip(boost.masses(s), m.boosted(s, m.way(s)))) < 1e-12 for s in QUARKS)


def test_the_put_in_has_no_sign() -> None:
    put_in = importlib.import_module("physics.observer.particles.day_and_height").PUT_IN
    assert len(put_in) == 1 and "way round" not in put_in[0] and "less" not in put_in[0]


def main() -> int:
    return run_module(globals())


if __name__ == "__main__":
    sys.exit(main())

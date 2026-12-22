"""E8's days (run 2894): the chapter, written first.

A day of E8 here: an element of its Weyl group whose eight eigenvalues are all primitive d-th roots of one (a full
turn cut in d with nothing standing still), so its characteristic polynomial is the cyclotomic Phi_d of degree 8:
phi(d) = 8 and d a degree of E8 (2, 8, 12, 14, 18, 20, 24, 30). Facts: those d are exactly 20, 24 and 30; an element
of each is found (exact integer reflections); their powers: 30 holds a third (w^10, Phi_3^4) and a fifth (w^6,
Phi_5^2), 24 a third (w^8), a quarter turn (w^6, Phi_4^4) and an eighth turn (w^3, Phi_8^2), 20 a quarter turn (w^5)
and a fifth (w^4); half of each day is -1. The three days are the three pairings of triangle, square and pentagon.
"""
from __future__ import annotations

import importlib
import sys

from physics.tests.targets import run_module


def _m():
    return importlib.import_module("physics.math.e8.days")


def test_the_days_are_twenty_twentyfour_thirty() -> None:
    assert _m().day_lengths() == (20, 24, 30)


def test_each_day_is_found() -> None:
    m = _m()
    for d in (20, 24, 30):
        assert m.order(m.day(d)) == d


def test_the_powers_of_each_day() -> None:
    m = _m()
    assert m.powers(30) == {10: ((3, 4),), 6: ((5, 2),), 15: ((2, 8),)}
    assert m.powers(24) == {8: ((3, 4),), 6: ((4, 4),), 3: ((8, 2),), 12: ((2, 8),)}
    assert m.powers(20) == {5: ((4, 4),), 4: ((5, 2),), 10: ((2, 8),)}


def main() -> int:
    return run_module(globals())


if __name__ == "__main__":
    sys.exit(main())

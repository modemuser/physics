"""E8's days and the layers' (run 2894; corrected the same day): the chapter.

A day here: an element of the Weyl group whose characteristic polynomial is one cyclotomic Phi_d, so its eigenvalues
are all the primitive d-th roots of one, each once. This needs phi(d) = the rank and d a divisor of a degree. E8
(degrees 2, 8, 12, 14, 18, 20, 24, 30): d = 15, 20, 24, 30, an element of each found (exact integer reflections); 15 is
the square of the day of 30. Powers: 30 holds a third, a fifth and -1; 15 a third and a fifth; 24 a third, an eighth
turn (whose square is a quarter turn) and -1; 20 a quarter turn, a fifth and -1. The layers below: E6 has one, d = 9;
E7 has none (its rank is odd, phi is even above 2), its Coxeter element flips one direction and turns six by Phi_18.
"""
from __future__ import annotations

import importlib
import sys

from physics.tests.targets import run_module


def _m():
    return importlib.import_module("physics.math.e8.days")


def test_the_degrees_come_from_the_coxeter_element() -> None:
    m = _m()
    assert m.degrees(6) == (2, 5, 6, 8, 9, 12)
    assert m.degrees(7) == (2, 6, 8, 10, 12, 14, 18)
    assert m.degrees(8) == (2, 8, 12, 14, 18, 20, 24, 30)


def test_the_day_lengths_of_the_layers() -> None:
    m = _m()
    assert m.day_lengths(6) == (9,)
    assert m.day_lengths(7) == ()
    assert m.day_lengths(8) == (15, 20, 24, 30)


def test_each_day_is_found() -> None:
    m = _m()
    for d in (15, 20, 24, 30):
        assert m.order(m.day(d)) == d
    assert m.order(m.day(9, 6)) == 9


def test_the_square_of_thirty_is_fifteen() -> None:
    m = _m()
    w = m.day(30)
    assert m.factors(w @ w) == ((15, 1),)


def test_the_powers_of_each_day() -> None:
    m = _m()
    assert m.powers(30) == {10: ((3, 4),), 6: ((5, 2),), 15: ((2, 8),)}
    assert m.powers(24) == {8: ((3, 4),), 6: ((4, 4),), 3: ((8, 2),), 12: ((2, 8),)}
    assert m.powers(20) == {5: ((4, 4),), 4: ((5, 2),), 10: ((2, 8),)}
    assert m.powers(15) == {5: ((3, 4),), 3: ((5, 2),)}


def test_the_layers_coxeter_elements() -> None:
    m = _m()
    assert m.coxeter_factors(6) == ((3, 1), (12, 1))
    assert m.coxeter_factors(7) == ((2, 1), (18, 1))
    assert m.coxeter_factors(8) == ((30, 1),)


def main() -> int:
    return run_module(globals())


if __name__ == "__main__":
    sys.exit(main())

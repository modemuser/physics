"""The E series from E0 to E16 in one table (run 2521): the form, the roots, the Coxeter element and the numbers each
storey brings. Exact (integers, Fractions, sympy) except the stretch lambda_n, whose digits come from the exact
polynomial.

Since 18 Dec (math reads nothing of physics, tests/test_sides.py) the tests of this chapter that read the machine, the
modem or the observer stand in tests/machine/test_series_overview_machine.py, tests/modem/test_series_overview_modem.py
and tests/observer/test_series_overview_observer.py; here stays what is math alone.
"""
from __future__ import annotations

import sys

from physics.math import e8
from physics.math.e8 import series as S
from physics.tests.targets import run_module


def test_det_of_the_form_is_nine_minus_n_from_e3() -> None:
    """det Cartan(E_n) = 9 - n for n = 3..16, exact; the empty E0 has det 1, E1 = A1 det 2 and E2 = A1 x A1 det 4, so
    the line 9 - n starts at E3 = A2 x A1 (det 6), where the diagram becomes the T."""
    assert [S.det_exact(n) for n in range(0, 3)] == [1, 2, 4]
    assert [S.det_exact(n) for n in range(3, 17)] == [9 - n for n in range(3, 17)]


def test_roots_finite_to_e8_then_infinite_and_imaginary() -> None:
    """E0..E8 have 0, 2, 4, 8, 20, 40, 72, 126, 240 roots (e8.storey_roots) and a finite Weyl group; from E9 the Weyl
    group is infinite and the positive real roots of height at most 60 already outnumber E8's 120; delta = theta + a_9 is
    in Kac's fundamental set (support connected, <delta, a_i> <= 0) with norm 0 from E9 on, and 2 delta + a_10 with norm
    -2 from E10 on: imaginary roots of both kinds. For n <= 8 the form is positive, so the fundamental set is empty."""
    assert [len(e8.storey_roots(n)) for n in range(0, 9)] == [0, 2, 4, 8, 20, 40, 72, 126, 240]
    assert S.positive_real_roots(8, 60) == 120
    assert S.positive_real_roots(9, 60) > 120 and S.positive_real_roots(9, 60) < S.positive_real_roots(9, 90)
    assert all(S.group_order(n) is None for n in range(9, 17))
    for n in range(9, 17):
        d = S.delta(n)
        assert S.in_fundamental_set(n, d) and S.norm(n, d) == 0
    for n in range(10, 17):
        v = tuple(2 * x for x in S.delta(n))
        v = tuple(x + (1 if i == 9 else 0) for i, x in enumerate(v))
        assert S.in_fundamental_set(n, v) and S.norm(n, v) == -2
    assert not S.in_fundamental_set(8, (2, 3, 4, 6, 5, 4, 3, 2))


def test_the_clocks_bring_their_numbers() -> None:
    """The quadratic fields inside each storey's clocks (the cyclotomic fields Q(zeta_d) of its Coxeter polynomial, by
    Gauss periods reduced exactly mod Phi_d): E1, E2 whole numbers (the clock -1); E3 the first fraction and sqrt(-3)
    (cos 2pi/3 = -1/2); E4 sqrt5 (Phi_5: 2 cos 2pi/5 = phi - 1); E5 sqrt2; E6 sqrt3; E7 a cubic (Q(cos pi/9) of degree
    3, no new quadratic); E8 nothing new: Q(zeta_30) holds sqrt5, sqrt(-3), sqrt(-15) and not sqrt3; E9 its clocks 2, 3, 5:
    nothing new."""
    assert S.quadratic_subfields(30) == {5, -3, -15} and 3 not in S.quadratic_subfields(30)
    assert [S.quadratic_subfields(d) for d in (3, 5, 8, 12, 18)] == [{-3}, {5}, {-1, 2, -2}, {-1, 3, -3}, {-3}]
    real = {n: S.real_quadratics(n) for n in range(1, 10)}
    assert real == {1: set(), 2: set(), 3: set(), 4: {5}, 5: {2}, 6: {3}, 7: set(), 8: {5}, 9: {5}}
    assert [S.real_degree(n) for n in range(1, 10)] == [1, 1, 1, 2, 2, 2, 3, 4, 2]
    assert S.first_fraction() == 3                                 # cos(2 pi/3) = -1/2, the first non-whole clock value
    first = {}
    for n in range(1, 10):
        for q in real[n]:
            first.setdefault(q, n)
    assert first == {5: 4, 2: 5, 3: 6}


def test_the_one_gives_every_quantity_one() -> None:
    """E0, the storey with no node: det 1, Weyl group of order 1, no roots, no clock. The only number it holds is 1, so
    every quantity starts there as 1: a tick, a link, light's speed, a count of bits (the units page's first row)."""
    assert S.det_exact(0) == 1 and S.group_order(0) == 1
    assert S.positive_real_roots(0, 40) == 0 and S.clocks(0) == {}


def main() -> int:
    return run_module(globals())


if __name__ == "__main__":
    sys.exit(main())

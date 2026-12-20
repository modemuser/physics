"""The E series from E0 to E16 in one table (run 2521): the form, the roots, the Coxeter element and the numbers each
storey brings. Exact (integers, Fractions, sympy) except the stretch lambda_n, whose digits come from the exact
polynomial.

The modem's part of tests/math/e8/test_series_overview.py (18 Dec: math reads nothing of physics, and a test that reads
the modem stands under tests/modem); the math stays in tests/math/e8/test_series_overview.py."""
from __future__ import annotations

import sys
from fractions import Fraction

import sympy as sp

from physics.math import alphabet, e8
from physics.math.e8 import series as S
from physics.tests.targets import run_module


PLASTIC = max(r for r in sp.Poly(sp.Symbol("x") ** 3 - sp.Symbol("x") - 1).nroots() if r.is_real)


def test_the_coxeter_element_turns_then_shears_then_stretches() -> None:
    """The product of the n reflections (exact integers): order 2, 2, 6, 5, 8, 12, 18, 30 on E1..E8 (the clocks; E8's 30
    is the day); at E9 no finite order and the polynomial (x - 1)^2 Phi_2 Phi_3 Phi_5, a shear with the clocks 2, 3, 5,
    whose degrees are the ranks of the modem's carriers (modem.modulation.rank); from E10 a Salem factor: one root
    lambda_n > 1, reciprocal, every other root on or inside the unit circle. For n = 3..16 (not 1, 2)
    (x - 1) P_n(x) = x^(n-2) (x^3 - x - 1) + x^3 + x^2 - 1, so lambda_n rises toward the root of x^3 = x + 1."""
    from physics.modem import modulation
    x = sp.Symbol("x")
    assert [S.coxeter_order(n) for n in range(1, 9)] == [2, 2, 6, 5, 8, 12, 18, 30]
    assert S.coxeter_order(9) is None
    assert S.clocks(9) == {1: 2, 2: 1, 3: 1, 5: 1} and S.salem_factor(9) is None
    assert [modulation.rank(d) for d in (2, 3, 5)] == [sp.totient(d) for d in (2, 3, 5)]
    for n in range(1, 17):
        p = S.coxeter_polynomial(n).as_expr()
        assert (sp.expand((x - 1) * p - (x ** (n - 2) * (x ** 3 - x - 1) + x ** 3 + x ** 2 - 1)) == 0) == (n >= 3)
    lams = [S.stretch_exact(n) for n in range(10, 17)]
    assert all(1 < a < b < PLASTIC for a, b in zip(lams, lams[1:]))
    for n in range(10, 17):
        f = S.salem_factor(n)
        assert f is not None and S.is_salem(f)
    lehmer = x ** 10 + x ** 9 - x ** 7 - x ** 6 - x ** 5 - x ** 4 - x ** 3 + x + 1      # Lehmer, 1933
    assert sp.expand(S.salem_factor(10).as_expr() - lehmer) == 0
    assert [S.salem_factor(n).degree() for n in range(10, 17)] == [10, 10, 10, 8, 10, 12, 16]
    assert [S.salem_degree(n) for n in range(10, 17)] == [S.salem_factor(n).degree() for n in range(10, 17)]
    assert [round(a, 5) for a in lams] == [1.17628, 1.23039, 1.26123, 1.28064, 1.29349, 1.30227, 1.30841]
    assert all(abs(a - S.spectral(n)[0]) < 1e-9 for a, n in zip(lams, range(10, 17)))   # numpy, the other numbering
    assert round(float(PLASTIC), 5) == 1.32472
    assert abs(S.stretch_limit() - float(PLASTIC)) < 1e-12 and lams[-1] < S.stretch_limit()  # the package's limit
    assert [S.clocks(n) for n in range(10, 17)] == [{}, {2: 1}, {3: 1}, {2: 1, 8: 1}, {5: 1}, {2: 1, 3: 1}, {}]


def test_the_holon_counts_whole_numbers_and_fractions() -> None:
    """On all 240 roots the holon's two sides (E_e, E_o) are whole numbers and u = (E_o - E_e)/(E_e + E_o) a fraction,
    denominators 1, 3, 5, 19. Its clock, the tick's day of 30 (Phi_30), lies in Q(zeta_30), whose quadratic fields are
    Q(sqrt5), Q(sqrt-3), Q(sqrt-15): sqrt5 is there, sqrt3 is not. The empty E0 has det 1 and one Weyl element."""
    from physics.modem.screen import reflect
    from physics.modem import projection as P
    dens = set()
    for a in e8.ROOTS:
        ev, od = reflect.sides(a)
        assert isinstance(ev, int) and isinstance(od, int)
        u = P.from_counts(ev, od).u
        assert isinstance(u, Fraction)
        dens.add(u.denominator)
    assert dens == {1, 3, 5, 19}
    assert S.clocks(8) == {30: 1} and S.quadratic_subfields(30) == {5, -3, -15}
    assert e8.weyl_order(0) == 1 and S.det_exact(0) == 1


def test_the_projection_brings_pi_and_logarithms() -> None:
    """The projection reads u as an angle and a rapidity: light (u = 1) at theta = pi/2, the first number that is not
    algebraic; the proton's u = 1/5 at phi = ln(3/2)/2, a logarithm (not algebraic); u = 0 at 0."""
    from physics.modem import projection as P
    assert P.theta_exact(Fraction(1)) == alphabet.turn_exact() / 4 and alphabet.half_turn_exact().is_algebraic is False
    phi = P.phi_exact(Fraction(1, 5))
    assert sp.simplify(phi - sp.log(sp.Rational(3, 2)) / 2) == 0 and phi.is_algebraic is False
    assert P.theta_exact(Fraction(0)) == 0 and P.phi_exact(Fraction(0)) == 0


def main() -> int:
    return run_module(globals())


if __name__ == "__main__":
    sys.exit(main())

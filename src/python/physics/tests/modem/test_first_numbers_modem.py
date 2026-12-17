"""Where each number is first built, from the bottom: whole numbers and E8's reflections (run 2556).

The modem's part of tests/math/e8/test_first_numbers.py (18 Dec: math reads nothing of physics, and a test that reads
the modem stands under tests/modem); the math stays in tests/math/e8/test_first_numbers.py."""
from __future__ import annotations

import sys
from fractions import Fraction

import sympy as sp

from physics.math import alphabet
from physics.tests.targets import run_module


def test_the_transcendentals_enter_at_the_projection() -> None:
    """No storey builds pi, e or ln 2 (not algebraic). The projection does: theta(1) = pi/2; the holon's u = 1/3 has
    phi = (ln 2)/2; e^(2 phi) = (1 + u)/(1 - u) is a fraction for every fraction u, so e is the base, never a value."""
    from physics.math import e8
    from physics.modem.screen import reflect
    from physics.modem import projection as P
    us = {P.from_counts(*reflect.sides(a)).u for a in e8.ROOTS}
    assert Fraction(1, 3) in us
    assert P.theta_exact(Fraction(1)) == alphabet.turn_exact() / 4
    assert sp.simplify(2 * P.phi_exact(Fraction(1, 3)) - sp.log(2)) == 0
    for u in us:
        if abs(u) < 1:
            assert sp.simplify(sp.exp(2 * P.phi_exact(u))).is_rational
    assert alphabet.half_turn_exact().is_algebraic is False and sp.E.is_algebraic is False


def main() -> int:
    return run_module(globals())


if __name__ == "__main__":
    sys.exit(main())

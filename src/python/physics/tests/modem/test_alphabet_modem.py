"""The alphabet (physics.math.alphabet, 14 Dec): the four durations live in one place, and the package writes them by name.

The modem's part of tests/math/test_alphabet.py (18 Dec: math reads nothing of physics, and a test that reads the modem
stands under tests/modem); the math stays in tests/math/test_alphabet.py."""
from __future__ import annotations

import math
import sys
from fractions import Fraction

from physics.math import alphabet as A
from physics.tests.targets import run_module


def test_alpha_and_omega_are_the_tick_shares() -> None:
    """The owner's rule (15 Dec, CRY-NEW-433): alpha and omega are the TICK shares only. On every one of the 240 roots,
    of its day's E empty ticks and Q ticks with a bit (modem.demodulation.two_pairs.ticks), the alphabet's alpha = E/(E+Q),
    omega = Q/(E+Q); its side shares, of the squared bits E_e, E_o on even and odd ticks (modem.demodulation.two_pairs.sides),
    are sigma_e = E_e/B, sigma_o = E_o/B, B = E_e + E_o, under their own names; side_shares_from_u inverts the side u."""
    from physics.math.e8 import ROOTS
    from physics.modem.demodulation import two_pairs as TP
    assert not hasattr(A, "shares")                    # the old name that held the side shares under alpha, omega
    for r in ROOTS:
        E, Q = TP.ticks(r)
        assert (A.alpha(E, Q), A.omega(E, Q)) == A.tick_shares(E, Q) == (Fraction(E, E + Q), Fraction(Q, E + Q))
        assert A.tick_shares(E, Q) == TP.tick_shares(r)
        Ee, Eo = TP.sides(r)
        B = Ee + Eo
        assert (A.sigma_e(Ee, Eo), A.sigma_o(Ee, Eo)) == A.side_shares(Ee, Eo) == (Fraction(Ee, B), Fraction(Eo, B))
        assert A.side_shares(Ee, Eo) == TP.side_shares(r)
        assert A.side_shares_from_u(TP.side_u(r)) == A.side_shares(Ee, Eo)
        assert A.alpha_omega_from_u(TP.tick_u(r)) == A.tick_shares(E, Q)


def test_the_shares_of_a_chronon() -> None:
    """The shares' formulas, for any two shares of one whole (alpha, omega slots): u = omega - alpha,
    N = alpha/omega, 4 alpha omega = 1 - u^2 = N psi^2, psi = 2 omega. Read on the sides (10, 5) in the slots
    (sigma_o, sigma_e): sigma_e sigma_o = 2/9, u_s = 1/3; projection reads the same functions."""
    from physics.modem import projection as P
    se, so = A.side_shares(10, 5)
    assert (so, se) == (Fraction(1, 3), Fraction(2, 3)) and so * se == Fraction(2, 9)
    u = A.u_from_shares(so, se)
    assert u == Fraction(1, 3) and A.side_shares_from_u(u) == (se, so) and A.alpha_omega_from_u(u) == (so, se)
    assert A.clock(u) == so / se and A.psi(u) == 2 * se and A.ruler(u) == (2 * se) ** 2
    assert A.interval(u) == 4 * so * se == 1 - u * u
    assert A.inv_T(so, se) == math.log(so / se) == -math.log(2)
    assert (P.u_from_shares, P.clock, P.ruler, P.interval) == (A.u_from_shares, A.clock, A.ruler, A.interval)


def main() -> int:
    return run_module(globals())


if __name__ == "__main__":
    sys.exit(main())

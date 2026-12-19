"""The depth of the numbers (run 2555): continued fractions of phi, sqrt2, e, ln 2, pi, and Hurwitz's ladder."""
from __future__ import annotations

from math import e, log, sqrt

import sympy as sp

from physics.math import alphabet, depth as D


def test_phi_and_sqrt2_are_the_first_two_steps_of_the_markov_ladder() -> None:
    """phi = [1; 1, 1, ...] has Lagrange value sqrt5 (the most irrational number); sqrt2 = [1; 2, 2, ...] has sqrt8."""
    phi = (1 + sp.sqrt(5)) / 2
    assert D.plain(phi, 8) == [1] * 8 and D.plain(sp.sqrt(2), 8) == [1] + [2] * 7
    assert sp.simplify(D.lagrange_periodic([1]) - sp.sqrt(5)) == 0
    assert sp.simplify(D.lagrange_periodic([2]) - sp.sqrt(8)) == 0
    assert D.markov_ladder(3) == [sp.sqrt(5), sp.sqrt(8), sp.sqrt(221) / 5]
    assert sp.simplify(D.lagrange_periodic([2, 2, 1, 1]) - sp.sqrt(221) / 5) == 0   # the third step


def test_e_is_regular_and_infinitely_deep_from_below() -> None:
    """e = [2; 1, 2, 1, 1, 4, 1, 1, 6, ...]: the pattern 1, 2k, 1 holds; its terms grow without end, and L >= limsup a_n,
    so its Lagrange value is infinite: e is approximated better than any square-root number."""
    assert D.plain(sp.E, 40) == D.e_pattern(40)
    assert max(D.e_pattern(40)) < max(D.e_pattern(80)) < max(D.e_pattern(160))


def test_pi_and_ln2_are_irregular_plain_and_regular_with_squares() -> None:
    """pi = [3; 7, 15, 1, 292, ...] and ln 2 = [0; 1, 2, 3, 1, 6, ...] show no pattern; with whole-number squares as
    numerators both are regular: pi = 3 + 1^2/(6 + 3^2/(6 + 5^2/(6 + ...))), ln 2 = 1/(1 + 1^2/(1 + 2^2/(1 + ...)));
    and fast as ln 2 = 2 artanh(1/3), the Mercator at u = 1/3, by Gauss's continued fraction with squares."""
    assert D.plain(alphabet.half_turn_exact(), 5) == [3, 7, 15, 1, 292]           # pi, the half turn
    assert D.plain(sp.log(2), 10) == [0, 1, 2, 3, 1, 6, 3, 1, 1, 2]
    # tolerance: 1e-9 covers O(n^-3) truncation of Lange's odd-squares continued fraction at n=3000 (actual ~9.2e-12)
    assert abs(D.pi_odd_squares(3000) - alphabet.half_turn()) < 1e-9
    n = 3000
    # tolerance: 0.01 covers O(1/n) subleading correction to 1/(2n) at n=3000 (actual ~5e-4)
    assert abs((D.ln2_squares(n) - log(2)) * 2 * n - 1) < 0.01      # as slow as the series: error 1/2n
    # tolerance: 1e-15 allows IEEE-754 float64 rounding (20-level Gauss fraction at 1/3 converges far below float64)
    assert abs(2 * D.artanh_squares(1 / 3, 20) - log(2)) < 1e-15     # ln 2 = 2 artanh(1/3): the Mercator at the thirds
    # tolerance: 1e-12 allows continued-fraction truncation and float64 rounding at 30 terms (actual ~4.4e-16)
    assert abs(D.e_value(D.e_pattern(30)) - e) < 1e-12 and sqrt(5) < 3


def main() -> int:
    for name, fn in list(globals().items()):
        if name.startswith("test_") and callable(fn):
            fn()
            print("ok", name, flush=True)
    return 0


if __name__ == "__main__":
    raise SystemExit(main())

"""The E series from E0 to E16 in one table (run 2521): the form, the roots, the Coxeter element and the numbers each
storey brings. Exact (integers, Fractions, sympy) except the stretch lambda_n, whose digits come from the exact
polynomial.

The machine's part of tests/math/e8/test_series_overview.py (18 Dec: math reads nothing of physics, and a test that
reads the machine stands under tests/machine); the math stays in tests/math/e8/test_series_overview.py."""
from __future__ import annotations

import sys

from physics.math.e8 import series as S
from physics.tests.targets import run_module


def test_the_constants_are_born_below_the_holon() -> None:
    """Where the holon's constants first appear (the units columns E1..E7): the primes of the day are born one storey
    each, 2 at E1, 3 at E3, 5 at E4 (with phi = 2 cos pi/5), and E8 joins them into one clock 30 = 2.3.5; 120 is born as
    |W(E4)| = 5! and returns as E8's positive roots (1/alpha = 120); 1920, the universe's count N alpha_G^2, is |W(E5)|."""
    from math import lcm
    clocks = {n: S.clocks(n) for n in range(9)}
    born = {}
    for n in range(9):
        for p in (2, 3, 5):
            if p not in born and any(k % p == 0 for k in clocks[n]):
                born[p] = n
    assert born == {2: 1, 3: 3, 5: 4}
    assert S.clocks(8) == {30: 1} and lcm(2, 3, 5) == 30
    roots = [S.positive_real_roots(n, 40) for n in range(9)]
    assert roots == [0, 1, 2, 4, 10, 20, 36, 63, 120]
    assert [S.positive_roots(n) for n in range(9)] == roots and [S.root_count(n) for n in range(9)] == [2 * r for r in roots]
    assert [S.clock_orders(n) for n in range(1, 8)] == [[2], [2, 2], [2, 3], [5], [2, 8], [3, 12], [2, 18]]
    weyl = [S.group_order(n) for n in range(9)]
    assert weyl[:6] == [1, 2, 4, 12, 120, 1920] and weyl[4] == roots[8]
    from physics import config
    assert config.get("universe_combinations") == weyl[5]


def main() -> int:
    return run_module(globals())


if __name__ == "__main__":
    sys.exit(main())

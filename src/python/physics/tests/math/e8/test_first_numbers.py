"""Where each number is first built, from the bottom: whole numbers and E8's reflections (run 2556).

Since 18 Dec (math reads nothing of physics, tests/test_sides.py) the tests of this chapter that read the modem or the
observer stand in tests/modem/test_first_numbers_modem.py and tests/observer/test_first_numbers_observer.py; here stays
what is math alone.
"""
from __future__ import annotations

import sys

import sympy as sp

from physics.math import alphabet
from physics.math.e8 import first_numbers as F
from physics.tests.targets import run_module


def test_two_reflections_turn_by_halves_and_thirds_only() -> None:
    """Any two simple reflections of E8 make a turn of order 2 or 3: a pair brings whole numbers and -1/2, no phi."""
    assert F.pair_orders() == {2, 3}


def test_the_clocks_with_their_parts() -> None:
    """L(n), the clocks of E1..E_n together: 2, 2, 6, 30, 120, 120, 360, 360."""
    assert [F.clock_lcm(n) for n in range(1, 9)] == [2, 2, 6, 30, 120, 120, 360, 360]


def test_where_each_square_root_is_first_built() -> None:
    """Born, each storey alone (the rule: its own clocks, run 2521, and its own diagram): sqrt-3 at E3, sqrt5 at E4, i
    and sqrt2 at E5, sqrt3 (clock of twelve) and sqrt6 (diagram, 2 cos(pi/12)) at E6, sqrt15 at E8 (diagram,
    2 cos(pi/30)); sqrt10 and sqrt7 at no storey up to E16. With the parts (the count beside the rule, CRY-NEW-369):
    sqrt-3 at E3; sqrt5 (phi) at E4; i, sqrt2, sqrt3, sqrt6, sqrt10, sqrt15 at E5; sqrt7 never."""
    qs = (-3, 5, -1, 2, 3, 6, 10, 15, 7)
    assert {q: F.birth(q) for q in qs} == {-3: 3, 5: 4, -1: 5, 2: 5, 3: 6, 6: 6, 10: None, 15: 8, 7: None}
    assert {q: F.with_parts(q) for q in qs} == {-3: 3, 5: 4, -1: 5, 2: 5, 3: 5, 6: 5, 10: 5, 15: 5, 7: None}
    assert all(q in F.S.real_quadratics(n) for q, n in ((5, 4), (2, 5), (3, 6)))


def test_the_diagram_with_ones_on_its_links() -> None:
    """The largest eigenvalue of E_n's diagram: 0, 0, 1 at E1..E3; phi at E4 (the hub, A4); 2 cos(pi/8) at E5;
    (sqrt2 + sqrt6)/2 at E6; 2 cos(pi/18), 2 cos(pi/30) at E7, E8."""
    lam = [F.largest_eigenvalue(n) for n in range(1, 9)]
    assert [sp.simplify(v) for v in lam[:3]] == [0, 0, 1]
    assert sp.simplify(lam[3] - (1 + sp.sqrt(5)) / 2) == 0
    assert sp.simplify(lam[5] - (sp.sqrt(2) + sp.sqrt(6)) / 2) == 0
    for n, h in ((5, 8), (7, 18), (8, 30)):
        # tolerance: 1e-12 allows sympy-to-float64 numerical evaluation rounding
        assert abs(float(lam[n - 1]) - float(2 * sp.cos(alphabet.half_turn_exact() / h))) < 1e-12


def main() -> int:
    return run_module(globals())


if __name__ == "__main__":
    sys.exit(main())

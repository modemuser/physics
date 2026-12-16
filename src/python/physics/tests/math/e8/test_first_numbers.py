"""Where each number is first built, from the bottom: whole numbers and E8's reflections (run 2556)."""
from __future__ import annotations

from fractions import Fraction

import sympy as sp

from physics.math import alphabet
from physics.math.e8 import first_numbers as F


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


def test_sqrt3_is_born_at_e6_with_each_storey_alone() -> None:
    """The rule: a number is born at the storey that first builds it, each storey read alone (its own clocks and
    diagram). sqrt3 is born at E6, its clock of twelve, 2 cos(2 pi/12); E5's clock of eight and diagram (2 cos(pi/8))
    do not hold it. With the parts counted (the sub-storeys), E5 holds it already as i times E3's sqrt-3: that count
    is kept beside the rule, not as the birth (CRY-NEW-351, CRY-NEW-369). The cheat sheet's numbers row, the big sheet's births and its audit read the one rule."""
    from physics.observer.sheets import cheatsheet as C
    from physics.observer.sheets import machine_sheet as M
    from physics.observer.sheets import unskew as U
    assert F.birth(3) == 6 and F.with_parts(3) == 5 and F.own_conductor(5) % F.conductor(3) != 0
    assert all(3 not in F.S.real_quadratics(n) for n in range(1, 6)) and 3 in F.S.real_quadratics(6)
    assert F.NUMBERS["sqrt3"][0] == "E6"
    row = C.NUMBERS[r"$\sqrt3$"]
    assert next(k for k, (cell, _) in row.items() if cell != C.NA) == "E6"
    assert M.birth(r"\sqrt3") == 6 and U.first_storey(3) == 6


def test_the_diagram_with_ones_on_its_links() -> None:
    """The largest eigenvalue of E_n's diagram: 0, 0, 1 at E1..E3; phi at E4 (the hub, A4); 2 cos(pi/8) at E5;
    (sqrt2 + sqrt6)/2 at E6; 2 cos(pi/18), 2 cos(pi/30) at E7, E8."""
    lam = [F.largest_eigenvalue(n) for n in range(1, 9)]
    assert [sp.simplify(v) for v in lam[:3]] == [0, 0, 1]
    assert sp.simplify(lam[3] - (1 + sp.sqrt(5)) / 2) == 0
    assert sp.simplify(lam[5] - (sp.sqrt(2) + sp.sqrt(6)) / 2) == 0
    for n, h in ((5, 8), (7, 18), (8, 30)):
        assert abs(float(lam[n - 1]) - float(2 * sp.cos(alphabet.half_turn_exact() / h))) < 1e-12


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
    for name, fn in list(globals().items()):
        if name.startswith("test_") and callable(fn):
            fn()
            print("ok", name, flush=True)
    return 0


if __name__ == "__main__":
    raise SystemExit(main())

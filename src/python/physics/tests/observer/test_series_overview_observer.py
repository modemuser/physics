"""The E series from E0 to E16 in one table (run 2521): the form, the roots, the Coxeter element and the numbers each
storey brings. Exact (integers, Fractions, sympy) except the stretch lambda_n, whose digits come from the exact
polynomial.

The observer's part of tests/math/e8/test_series_overview.py (18 Dec: math reads nothing of physics, and a test that
reads the observer stands under tests/observer); the math stays in tests/math/e8/test_series_overview.py."""
from __future__ import annotations

import sys
from fractions import Fraction

import sympy as sp

from physics.math.e8 import series as S
from physics.modem.projection.reading_point import reading_point
from physics.tests.targets import run_module


def test_the_form_is_positive_then_degenerate_then_lorentzian() -> None:
    """The inertia (positive, negative, zero) of E_n's whole form, by exact congruence over Fractions: positive definite
    for n <= 8, (8, 0, 1) at E9 (one null direction, delta), (n - 1, 1, 0) from E10: one time. The complement of E8 has
    signature (n - 9, 1) (spacetime.signature). With the dets: 1 (E0), 2, 4, then 9 - n."""
    from physics.observer import spacetime
    assert [S.det_exact(n) for n in range(17)] == [1, 2, 4] + [9 - n for n in range(3, 17)]
    assert [S.inertia(n) for n in range(1, 9)] == [(n, 0, 0) for n in range(1, 9)]
    assert S.inertia(9) == (8, 0, 1)
    assert [S.inertia(n) for n in range(10, 17)] == [(n - 1, 1, 0) for n in range(10, 17)]
    assert [S.kind_of_form(n) for n in (8, 9, 10, 16)] == ["positive", "degenerate", "Lorentzian", "Lorentzian"]
    assert all(spacetime.signature(n) == (n - 9, 1) for n in range(10, 17))


def test_what_lives_at_e12() -> None:
    """E12: the screen, four null links spanning the complement of E8 with signature (3, 1); the lens, the observer's
    depth y = k ln lambda_12 after k turns of E12's Coxeter element."""
    import math
    from physics import observer
    from physics.observer import spacetime
    assert len(spacetime.null_links(12)) == 4 and spacetime.signature(12) == (3, 1)
    lam = S.stretch_exact(12)
    assert abs(observer.after_turns(7, 12).y - 7 * math.log(lam)) < 1e-9


def test_the_alphabet_is_born_on_the_storeys() -> None:
    """The four durations and their letters on the storeys: the tick aleph = 1 is E0's one number (alpha + omega = 1),
    its chronon chi E1's one root with its opposite; the hour gimel = 10 = daleth/3 first counts E4's positive roots;
    the day daleth = 30 is E8's one clock; E9's null root delta holds the day and the year at once:
    sum delta_i = 30 = daleth and sum delta_i^2 = 120 = beth = 4 daleth; and 120 was born as |W(E4)| and is E8's
    positive roots."""
    from physics.observer import dictionary
    u = {x.hebrew: x.ticks for x in dictionary.UNITS}
    assert u == {"ℵ": 1, "ℷ": 10, "ℸ": 30, "ℶ": 120}
    assert S.det_exact(0) == S.group_order(0) == u["ℵ"]
    assert S.positive_real_roots(1, 40) == 1
    assert S.positive_real_roots(4, 40) == u["ℷ"] == u["ℸ"] // 3
    assert S.clocks(8) == {u["ℸ"]: 1}
    d = S.delta(9)
    assert sum(d) == u["ℸ"] and sum(x * x for x in d) == u["ℶ"] == 4 * u["ℸ"]
    assert S.group_order(4) == u["ℶ"] == S.positive_real_roots(8, 40)


def test_the_shares_build_up_to_the_chronon() -> None:
    """The shares live from E1 on: E0, the One, has no root and nothing to share; E1, one root and its opposite, is the
    first two, and its chronon has equal sides (7, 7), so alpha = omega = 1/2. From alpha + omega = 1 alone:
    u = omega - alpha, N = alpha/omega, 4 alpha omega = 1 - u^2, psi = 2 omega; at E1's alpha = omega: u = 0, N = 1,
    4 alpha omega = 1, psi = 1. The chronon makes them whole: its two sides give
    B = E_e + E_o, alpha = E_o/B, omega = E_e/B, so u = p/E, 4 alpha omega B^2 = m^2 = 4 E_e E_o, alpha/omega = E_o/E_e
    (1/T = ln(alpha/omega), the holon's temperature); over the 240 roots alpha omega takes 1/4, 6/25, 90/361 and 2/9,
    the last at the sides (10, 5), alpha = 1/3 and omega = 2/3."""
    from physics.modem.screen import reflect as F
    from physics.modem import projection as P
    from physics.tests.modem.test_light import ROOTS
    a = sp.symbols("alpha", positive=True)
    w = 1 - a
    u = w - a
    assert sp.simplify(4 * a * w - (1 - u ** 2)) == 0
    half = {a: sp.Rational(1, 2)}
    assert (u.subs(half), (a / w).subs(half), (4 * a * w).subs(half), (2 * w).subs(half)) == (0, 1, 1, 1)
    products = set()
    for root in ROOTS:
        e, o = F.sides(root)
        B = e + o
        so, se = Fraction(o, B), Fraction(e, B)             # the side shares sigma_o, sigma_e
        assert so + se == 1 and P.u_from_shares(so, se) == Fraction(e - o, e + o)
        assert 4 * so * se * B * B == 4 * e * o and so / se == Fraction(o, e)
        products.add(so * se)
    assert products == {Fraction(1, 4), Fraction(6, 25), Fraction(90, 361), Fraction(2, 9)}
    assert P.alpha_omega_from_u(Fraction(-1, 3)) == (Fraction(2, 3), Fraction(1, 3))
    e1 = {tuple(F.sides(r)) for r in ROOTS if all(x == 0 for x in tuple(r)[1:])}
    assert e1 == {(7, 7)}                       # E1's chronon: alpha = omega = 1/2, so u = 0, N = 1, 1/T = 0, psi = 1
    assert S.positive_real_roots(0, 40) == 0    # E0, the One: no root, nothing to share


def test_the_laws_carry_the_ticks() -> None:
    """The familiar laws with the ticks written in (aleph 1, gimel 10, daleth 30, beth 120): a window of k ticks reads
    E_k = m c^2 daleth/k (the day m c^2, the hour 3 m c^2, the tick daleth m c^2, the year m c^2/4); the walk's scale
    kappa = m c^2/daleth with the raster's unit sqrt(3 daleth/2) = 3 sqrt5 (hbar/mc); alpha_em = (1 - u^2)/beth =
    4 alpha omega/beth = alpha omega/daleth (1/beth at u = 0, 1/128 at the hinge u = -1/4); alpha_W = 1/daleth,
    alpha_s = 3/daleth = 1/gimel; alpha_G = alpha_em 2^-beth (put in); N alpha_G^2 = 16 beth = |W(E5)|."""
    import math
    from physics import config
    from physics.machine import tick
    from physics.math import counts
    from physics.modem import projection as P
    from physics.modem.modulation import windows
    from physics.observer.nuclei import few_body
    aleph, gimel, daleth, beth = 1, counts.HOUR, tick.DAY, counts.YEAR
    assert (gimel, daleth, beth) == (10, 30, 120)
    assert [windows.energy_gev(k, 1.0) for k in (daleth, gimel, aleph, beth)] == [1.0, 3.0, 30.0, 0.25]
    kappa, unit = few_body.walk_scale(1.0)
    assert kappa == 1.0 / daleth and math.isclose(unit, math.sqrt(3 * daleth / 2)) and math.isclose(unit, 3 * math.sqrt(5))
    for u in (Fraction(0), reading_point()):
        al, om = P.alpha_omega_from_u(u)
        assert P.fine_structure(u) == (1 - u * u) / beth == 4 * al * om / beth == al * om / daleth
    assert P.fine_structure(Fraction(0)) == Fraction(1, beth) and P.fine_structure(reading_point()) == Fraction(1, 128)
    assert P.weak_coupling() == Fraction(1, daleth) and P.strong_coupling() == Fraction(3, daleth) == Fraction(1, gimel)
    assert config.get("gravity_halvings") == beth
    assert P.gravitational_coupling(Fraction(0)) == P.fine_structure(Fraction(0)) / 2 ** beth
    assert config.get("universe_combinations") == 16 * beth == S.group_order(5)


def _born(read):
    """for each storey n = 1..8, the values of read(E_e, E_o) over E_n's roots (E8's roots with support in the first
    n simple roots) that no lower storey had"""
    from physics.modem.screen import reflect as F
    from physics.tests.modem.test_light import ROOTS
    seen, born = set(), {}
    for n in range(1, 9):
        sub = [r for r in ROOTS if all(x == 0 for x in tuple(r)[n:])]
        assert len(sub) == 2 * S.positive_real_roots(n, 40)          # E_n's roots are the first n coordinates
        vals = {read(*F.sides(r)) for r in sub}
        born[n] = vals - seen
        seen |= vals
    return born


def test_the_sides_are_born_storey_by_storey() -> None:
    """The holon's energies, speeds and masses, storey by storey (E_n's roots inside E8's): each value is born at one
    storey and carried up. E1, the chronon: E = 14 at rest (u = 0, m = 14); E2: E = 15, u = 1/5, m = 6 sqrt6; E3: 12;
    E4: E = 6 and 19, u = 1/19, m = 6 and 6 sqrt10; E5: u = 1/3, so alpha omega = 2/9, m = 10 sqrt2; E6 adds none;
    E7: 20; E8: 30. |u| = 1 is born nowhere. Momentum comes with a hand: E2 brings -3 only, E4 -1, +1, +3, E5 -5
    and E6 its mirror +5; so 1/T = ln(E_o/E_e): E2 ln 3/2, E4 ln 2/3, ln 9/10, ln 10/9, E5 ln 2, E6 ln 1/2."""
    E = _born(lambda e, o: e + o)
    assert E == {1: {14}, 2: {15}, 3: {12}, 4: {6, 19}, 5: set(), 6: set(), 7: {20}, 8: {30}}
    u = _born(lambda e, o: abs(Fraction(e - o, e + o)))
    assert u == {1: {0}, 2: {Fraction(1, 5)}, 3: set(), 4: {Fraction(1, 19)}, 5: {Fraction(1, 3)}, 6: set(), 7: set(), 8: set()}
    m2 = _born(lambda e, o: 4 * e * o)
    assert m2 == {1: {196}, 2: {216}, 3: {144}, 4: {36, 360}, 5: {200}, 6: set(), 7: {400}, 8: {900}}
    shares = _born(lambda e, o: Fraction(o, e + o) * Fraction(e, e + o))
    assert Fraction(2, 9) in shares[5]
    p = _born(lambda e, o: e - o)
    assert p == {1: {0}, 2: {-3}, 3: set(), 4: {-1, 1, 3}, 5: {-5}, 6: {5}, 7: set(), 8: set()}    # E6 mirrors E5
    t = _born(lambda e, o: Fraction(o, e))                                                          # 1/T = ln(E_o/E_e)
    assert t == {1: {1}, 2: {Fraction(3, 2)}, 3: set(), 4: {Fraction(2, 3), Fraction(9, 10), Fraction(10, 9)},
                 5: {Fraction(2)}, 6: {Fraction(1, 2)}, 7: set(), 8: set()}
    from physics.observer.sheets import storeys                                    # the package gives the same, for the sheets
    for q, born in (("B", E), ("abs_u", u), ("m2", m2), ("p", p), ("N", t)):
        assert {n: set(storeys.born(q, n)) for n in range(1, 9)} == born, q


def test_the_holon_gives_each_quantity_its_numbers() -> None:
    """E8 over its 240 roots (the sides E_e, E_o of a day): time 1 tick, a day 30 (the clock Phi_30); energy
    E = E_e + E_o whole, 6 to 30; momentum p = E_e - E_o whole, 0, +-1, +-3, +-5; velocity u = p/E a fraction, 0,
    1/19, 1/5, 1/3 (never 1: light is not one holon's); mass m = 2 sqrt(E_e E_o): whole where the sides are equal
    (6, 12, 14, 20, 30), a surd where they are not (6 sqrt10, 6 sqrt6, 10 sqrt2: the moving ones)."""
    import math
    from physics.modem.screen import reflect as F
    from physics.tests.modem.test_light import ROOTS
    assert S.clocks(8) == {30: 1}
    sides = {tuple(F.sides(a)) for a in ROOTS}
    E = {e + o for e, o in sides}
    p = {e - o for e, o in sides}
    u = {abs(Fraction(e - o, e + o)) for e, o in sides}
    assert E == {6, 12, 14, 15, 19, 20, 30}
    assert {abs(x) for x in p} == {0, 1, 3, 5}
    assert u == {0, Fraction(1, 19), Fraction(1, 5), Fraction(1, 3)}
    m2 = {4 * e * o for e, o in sides}
    assert m2 == {36, 144, 196, 200, 216, 360, 400, 900}
    whole = {round(math.sqrt(x)) for x in m2 if math.isqrt(x) ** 2 == x}
    surds = {x for x in m2 if math.isqrt(x) ** 2 != x}
    assert whole == {6, 12, 14, 20, 30} and surds == {200, 216, 360}   # 10 sqrt2, 6 sqrt6, 6 sqrt10
    from physics.observer.sheets import storeys                                    # the package gives the same, for the sheets
    assert storeys.holon("B") == sorted(E) and storeys.holon("abs_u") == sorted(u) and storeys.holon("m2") == sorted(m2)
    assert storeys.holon("p") == sorted(p)
    assert storeys.holon("sigma_e_sigma_o") == sorted({Fraction(e * o, (e + o) ** 2) for e, o in sides})   # the side shares' product
    from collections import Counter
    at = Counter(abs(Fraction(e - o, e + o)) for e, o in (F.sides(a) for a in ROOTS))      # roots at each |u|
    assert storeys.holon_counts("abs_u") == [at[x] for x in sorted(at)] and storeys.holon_count("abs_u", 0) == at[0]


def main() -> int:
    return run_module(globals())


if __name__ == "__main__":
    sys.exit(main())

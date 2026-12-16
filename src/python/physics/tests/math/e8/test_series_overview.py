"""The E series from E0 to E16 in one table (run 2521): the form, the roots, the Coxeter element and the numbers each
storey brings. Exact (integers, Fractions, sympy) except the stretch lambda_n, whose digits come from the exact
polynomial."""
from __future__ import annotations

import sys
from fractions import Fraction

import sympy as sp

from physics.math import alphabet, e8
from physics.math.e8 import series as S
from physics.modem.projection.reading_point import reading_point

PLASTIC = max(r for r in sp.Poly(sp.Symbol("x") ** 3 - sp.Symbol("x") - 1).nroots() if r.is_real)


def test_det_of_the_form_is_nine_minus_n_from_e3() -> None:
    """det Cartan(E_n) = 9 - n for n = 3..16, exact; the empty E0 has det 1, E1 = A1 det 2 and E2 = A1 x A1 det 4, so
    the line 9 - n starts at E3 = A2 x A1 (det 6), where the diagram becomes the T."""
    assert [S.det_exact(n) for n in range(0, 3)] == [1, 2, 4]
    assert [S.det_exact(n) for n in range(3, 17)] == [9 - n for n in range(3, 17)]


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


def test_what_lives_at_e12() -> None:
    """E12: the screen, four null links spanning the complement of E8 with signature (3, 1); the lens, the observer's
    depth y = k ln lambda_12 after k turns of E12's Coxeter element."""
    import math
    from physics import observer
    from physics.observer import spacetime
    assert len(spacetime.null_links(12)) == 4 and spacetime.signature(12) == (3, 1)
    lam = S.stretch_exact(12)
    assert abs(observer.after_turns(7, 12).y - 7 * math.log(lam)) < 1e-9


def test_the_one_gives_every_quantity_one() -> None:
    """E0, the storey with no node: det 1, Weyl group of order 1, no roots, no clock. The only number it holds is 1, so
    every quantity starts there as 1: a tick, a link, light's speed, a count of bits (the units page's first row)."""
    assert S.det_exact(0) == 1 and S.group_order(0) == 1
    assert S.positive_real_roots(0, 40) == 0 and S.clocks(0) == {}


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
    for k, t in list(globals().items()):
        if k.startswith("test_"):
            t()
            print("ok", k, flush=True)
    return 0


if __name__ == "__main__":
    sys.exit(main())

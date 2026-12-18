"""Energy, momentum and mass in one place (run 2449): a chronon's day of squared bits split by the tick's parity into
two sides, read through the modem's projection; recoil and inertia as the seesaw. Experiments."""
from __future__ import annotations

import math
import sys
from collections import Counter
from fractions import Fraction

import numpy as np

from physics.math import alphabet
from physics.observer import si
from physics.modem.screen import reflect as F
from physics.modem.screen.chronons import Chronons
from physics.modem.translation import momentum as Mm
from physics.modem.screen.places import Places
from physics.tests.modem.test_light import ROOTS, _ROW, _W, energy
from physics.tests.targets import expected_failure, run_module
from physics.modem.projection.reading_point import reading_point
from physics.observer import dictionary


def _bits(a, n):
    v, g = np.array(a, dtype=np.int64), []
    for _ in range(n):
        v = _W @ v
        g.append(int(_ROW @ v))
    return g


def test_the_two_sides_are_energy_and_their_difference_the_momentum_form() -> None:
    """Holds. E_even + E_odd = E (the day's squared bits), and E_even - E_odd = 2 f s2 / 30, f = sum_day g_t,
    s2 = sum_day (-1)^t g_t: the one form the tick negates (test_recoil), up to its sign, for every root."""
    from physics.modem.translation import momentum
    import sympy as sp
    A = momentum.tick_forms(-1)[0]
    signs = set()
    for a in ROOTS:
        ev, od = F.sides(a)
        g = _bits(a, 30)
        f, s2 = sum(g), sum((-1) ** (t + 1) * g[t] for t in range(30))
        assert ev + od == energy(a) and 30 * (ev - od) == 2 * f * s2
        q = (sp.Matrix(list(a)).T * A * sp.Matrix(list(a)))[0]
        if ev != od:
            signs.add(sp.sign(q) * (1 if ev > od else -1) * sp.Abs(q) / abs(ev - od))
        else:
            assert q == 0
    assert len(signs) == 1


def test_energy_momentum_and_mass_in_one_place_the_modems_projection() -> None:
    """Holds. The two sides are the projection's two counts: from_counts(E_odd, E_even) gives B = E, B u = p,
    B^2 (1 - u^2) = m^2 = 4 E_even E_odd, so E^2 - p^2 = m^2 for every chronon; u = v = tanh(phi) is its velocity. At
    rest (u = 0, m = E): E = 6, 12, 14, 20, 30. Moving: E = 15 at v = +-1/3 (m^2 = 200) or +-1/5 (m^2 = 216); E = 19 at
    v = +-1/19 (m^2 = 360)."""
    seen = Counter()
    for a in ROOTS:
        h = Mm.seesaw(a)
        ev, od = F.sides(a)
        p, m2 = h.B * h.u, h.B * h.B * h.interval
        assert h.B == energy(a) and p == ev - od and m2 == 4 * ev * od and h.B ** 2 - p * p == m2
        seen[(h.B, h.u, m2)] += 1
    assert seen == Counter({(6, 0, 36): 10, (12, 0, 144): 50, (14, 0, 196): 60, (20, 0, 400): 6, (30, 0, 900): 2,
                            (15, Fraction(1, 3), 200): 6, (15, Fraction(-1, 3), 200): 6,
                            (15, Fraction(1, 5), 216): 20, (15, Fraction(-1, 5), 216): 20,
                            (19, Fraction(1, 19), 360): 30, (19, Fraction(-1, 19), 360): 30})


def test_one_tick_turns_the_seesaw_over() -> None:
    """Holds. One tick later a chronon's even ticks are its odd ones: the sides swap, so its momentum flips and its
    energy and mass are kept: the tick is parity on the seesaw."""
    for a in ROOTS:
        v = _W @ np.array(a, dtype=np.int64)
        b = type(a)(int(x) for x in v)
        assert F.sides(b) == tuple(reversed(F.sides(a)))


def test_a_boost_rocks_the_seesaw_and_keeps_the_mass() -> None:
    """Holds. A boost moves energy from one side to the other, E_even -> l E_even, E_odd -> E_odd / l: the product,
    the mass, is kept, and the velocity adds as rapidities (u = tanh phi, phi + ln l). Shown on every chronon for
    l = 2, 3, 1/2 (exact; the sides become fractions)."""
    from physics.modem import projection
    import math
    for a in ROOTS[::5]:
        ev, od = F.sides(a)
        for l in (Fraction(2), Fraction(3), Fraction(1, 2)):
            e2, o2 = ev * l, od / l
            assert 4 * e2 * o2 == 4 * ev * od
            u0, u1 = Fraction(ev - od, ev + od), (e2 - o2) / (e2 + o2)
            assert math.isclose(projection.phi_of_u(float(u1)), projection.phi_of_u(float(u0)) + math.log(l))


def test_recoil_the_meeting_that_keeps_both_sides() -> None:
    """Holds: recoil. Of the ordered pairs of distinct, non-opposite roots of ROOTS[::2], the hand-overs that keep both
    sides of the pair (energy and momentum) are exactly one for 2 846 pairs, and it moves energy between the two (a
    recoil, no choice to make), and exactly one that moves nothing for 876 (a reflection); 1 902 have none. What the
    light gives, the body takes, side by side, so the moves are symmetric."""
    S = ROOTS[::2]
    per, moved = Counter(), Counter()
    for a in S:
        for b in S:
            if b in (a, -a):
                continue
            k, r = F.seesaw_kept(a, b), F.recoils(a, b)
            per[(len(k), len(r))] += 1
            for _, a2, b2 in r:
                (e0, o0), (e1, o1) = F.sides(a), F.sides(a2)
                assert [x + y for x, y in zip(F.sides(a2), F.sides(b2))] == [x + y for x, y in zip(F.sides(a), F.sides(b))]
                moved[(e1 - e0, o1 - o0)] += 1
    assert all(moved[(x, y)] == moved[(-x, -y)] for x, y in moved)
    assert (per[(1, 1)], per[(1, 0)], per[(0, 0)]) == (2846, 876, 1902)


def test_inertia_a_push_changes_the_lighter_ones_velocity_more() -> None:
    """Holds: inertia. In every recoil that keeps both energies (a pure push, momentum moved, energy not), the momenta
    change by equal and opposite amounts, so E_a du_a = -E_b du_b: the one with more energy changes its velocity less,
    by the ratio of the energies."""
    pushes = 0
    for a in ROOTS[::2]:
        for b in ROOTS[::2]:
            if b in (a, -a):
                continue
            for _, a2, b2 in F.recoils(a, b):
                if sum(F.sides(a2)) != sum(F.sides(a)):
                    continue
                pushes += 1
                ua, ua2 = Mm.seesaw(a).u, Mm.seesaw(a2).u
                ub, ub2 = Mm.seesaw(b).u, Mm.seesaw(b2).u
                assert energy(a) * (ua2 - ua) == -energy(b) * (ub2 - ub) != 0
    assert pushes > 0


def test_the_recoil_meeting_keeps_energy_and_momentum_in_the_chronons() -> None:
    """Holds. Under the chronons' 'recoil' meeting, pairs of chronons added at one point, 30 ticks: each meeting applied
    is the one hand-over that keeps both sides of the pair it met; 355 recoils and 79 reflections in this sample."""
    kinds = Counter()
    for a in ROOTS[::6]:
        for b in ROOTS[::7]:
            if b in (a, -a):
                continue
            m = Places(chronons=Chronons(meeting="recoil"))
            m.add([a]); m.add([b])
            m.step(30)
            for t, kind, ids, before in m.chronons.events:
                kinds[kind] += 1
                if kind in ("recoil", "reflect"):
                    assert len(F.seesaw_kept(*before)) == 1
                    assert (kind == "recoil") == bool(F.recoils(*before))
    assert kinds == Counter({"recoil": 355, "reflect": 79})


def test_the_seesaw_is_an_edge_of_the_links_tetrahedron() -> None:
    """Holds. The four links' space parts (e_j - (1/4)(1,1,1,1)) are the corners of a regular tetrahedron; a light on one
    link sits at a corner (null, v = 1). A chronon whose even ticks go to link j and odd ticks to link k moves its day's
    energy E_even e_j + E_odd e_k: m2 = 2 E_even E_odd (the seesaw's mass, 4 E_even E_odd, in the link form's units);
    its space part lies on the edge from corner j to corner k, at the corner itself only when one side is empty (light).
    Its place along the edge is the seesaw's u; the chronons' u = 0, +-1/5, +-1/3, +-1/19 are points in between. The
    centre, (1,1,1,1), is rest: only a chronon spread over all four corners is at rest in space."""
    from physics.modem.stack import links as L
    from physics.tests.modem.test_light import m2
    corners = [tuple(Fraction(x) - Fraction(1, 4) for x in L.heading(j)) for j in range(4)]
    d2 = {sum((x - y) ** 2 for x, y in zip(corners[i], corners[k])) for i in range(4) for k in range(i + 1, 4)}
    assert len(d2) == 1 and all(m2(L.heading(j)) == 0 for j in range(4))
    for a in ROOTS:
        ev, od = F.sides(a)
        for j, k in ((0, 1), (0, 2), (2, 3)):
            c = [ev * (i == j) + od * (i == k) for i in range(4)]
            assert m2(c) == 2 * ev * od == Mm.seesaw(a).B ** 2 * Mm.seesaw(a).interval / 2
            E = sum(c)
            point = tuple(Fraction(x, E) - Fraction(1, 4) for x in c)        # the space part per unit energy
            w = Fraction(ev, E)
            assert point == tuple(w * x + (1 - w) * y for x, y in zip(corners[j], corners[k]))
            assert 2 * w - 1 == Mm.seesaw(a).u
    assert m2([1, 1, 1, 1]) == 12


def test_a_meeting_is_a_point_in_a_tetrahedron_of_four_corners() -> None:
    """Holds. Two chronons that meet have four sides: a table of two bodies by two parities, (E_e^a, E_o^a, E_e^b,
    E_o^b). These four are the corners; divided by the total energy they are barycentric coordinates, a point in a
    tetrahedron. Everything else is a combination: each one's energy (row sum), momentum (row difference), rest mass
    (4 x row product); the pair's momentum (column difference) and its mass (4 x column product), which is
        m_pair^2 = m_a^2 + m_b^2 + 4 (E_e^a E_o^b + E_o^a E_e^b),
    the cross term the mass of their relative motion (Einstein's box). A recoil keeps both column sums: the point moves
    on a line, the pair's mass kept in all 18 512 recoils of the sample; the two rest masses together are kept in
    17 008 and in the rest change by +-16, +-32 or +-96, the cross term taking up exactly the difference: rest mass
    turning into motion and back."""
    from collections import Counter
    own = Counter()
    n = 0
    for a in ROOTS[::2]:
        for b in ROOTS[::2]:
            if b in (a, -a):
                continue
            for _, a2, b2 in F.recoils(a, b):
                n += 1
                (ea, oa), (eb, ob) = F.sides(a), F.sides(b)
                (ea2, oa2), (eb2, ob2) = F.sides(a2), F.sides(b2)
                assert (ea + eb, oa + ob) == (ea2 + eb2, oa2 + ob2)
                pair = 4 * (ea + eb) * (oa + ob)
                assert pair == 4 * ea * oa + 4 * eb * ob + 4 * (ea * ob + oa * eb)
                assert pair == 4 * (ea2 + eb2) * (oa2 + ob2)
                own[4 * ea2 * oa2 + 4 * eb2 * ob2 - 4 * ea * oa - 4 * eb * ob] += 1
    assert n == 18512
    assert own == Counter({0: 17008, -16: 496, 16: 448, 96: 264, -96: 240, -32: 36, 32: 20})


def test_a_body_is_two_lights_back_to_back() -> None:
    """Holds, proven symbolically. Let a chronon's even side go along x and its odd side along y (directions on the
    links, sum x = sum y = 1). Its mass is m2(E_e x + E_o y) = E_e^2 m2(x) + E_o^2 m2(y) + 2 E_e E_o B(x, y). For the
    mass to be the seesaw's, a multiple of E_e E_o whatever the sides, x and y must be null (lights); for the body to be
    at rest when its sides are equal, x + y = (1/2)(1, 1, 1, 1), that is y = P x. Then m2 = 3 E_e E_o. A body is two
    lights back to back on an axis x; the corners e_j and the opposite corners P e_j are such axes."""
    import sympy as sp
    from physics.modem.stack import links as L
    Ee, Eo = sp.symbols("E_e E_o")
    x, y = sp.symbols("x0:4"), sp.symbols("y0:4")

    def B(u, v):
        return sum(u) * sum(v) - sum(a * b for a, b in zip(u, v))
    c = [Ee * a + Eo * b for a, b in zip(x, y)]
    poly = sp.Poly(sp.expand(B(c, c)), Ee, Eo)
    assert sp.expand(poly.coeff_monomial(Ee ** 2) - B(x, x)) == 0
    assert sp.expand(poly.coeff_monomial(Eo ** 2) - B(y, y)) == 0
    assert sp.expand(poly.coeff_monomial(Ee * Eo) - 2 * B(x, y)) == 0
    Px = [sp.Rational(1, 2) * sum(x) - xi for xi in x]                    # si.parity, symbolically
    rest = [sp.Rational(1, 2) - xi for xi in x]                           # x + y = (1/2)(1,1,1,1) with sum x = 1
    on_unit = {x[3]: 1 - x[0] - x[1] - x[2]}
    assert all(sp.simplify((r - q).subs(on_unit)) == 0 for r, q in zip(rest, Px))
    cross = sp.expand((2 * B(x, rest)).subs(on_unit))
    assert sp.simplify(cross - (3 - 2 * B(x, x).subs(on_unit))) == 0      # = 3 for a null x
    for j in range(4):
        d = L.heading(j)
        assert B(d, d) == 0 and 2 * B(d, L.parity(d)) == 3


def test_the_seesaw_is_the_particles_quantum_numbers() -> None:
    """Holds, for every root. A chronon's seesaw depends only on its name: momentum p = E_even - E_odd = -12 Y T3
    (hypercharge times weak isospin; only the doublets Q, L, X move), and energy, for every particle in a fundamental
    of colour and weak isospin or a singlet, E = 12 - 6 Y^2 + 2 C2(SU3) + 6 C2(SU2) (C2 = 4/3 for a colour triplet,
    3/4 for a weak doublet): e 6, u 12, ring 12, d 14, L 15, X 15, Q 19. The gauge bosons lie above it: the gluon has
    E = 20 (the formula 18), the W 30 (the formula 24). Mass m^2 = E^2 - p^2: e 36, u 144, d 196, L 216, X 200, Q 360,
    gluon 400, W 900."""
    from physics.math import kind as P
    colour = {"u": 4, "u^c": 4, "d": 4, "d^c": 4, "Q": 4, "Qbar": 4, "X": 4, "gluon": 9}      # 3 C2(SU3)
    weak = {"Q": 3, "Qbar": 3, "L": 3, "Lbar": 3, "X": 3, "W": 8}                            # 4 C2(SU2)
    above = Counter()
    for a in ROOTS:
        p = P.particle(a)
        ev, od = F.sides(a)
        assert ev - od == -12 * p.Y * p.T3
        formula = 12 - 6 * p.Y ** 2 + Fraction(2 * colour.get(dictionary.name(p), 0), 3) + Fraction(6 * weak.get(dictionary.name(p), 0), 4)
        if dictionary.name(p) in ("gluon", "W"):
            above[(dictionary.name(p), ev + od, formula)] += 1
        else:
            assert ev + od == formula
    assert above == Counter({("gluon", 20, 18): 6, ("W", 30, 24): 2})


def test_the_charges_are_the_day_sums_and_momentum_their_cross_term() -> None:
    """Holds, for all 240 roots (run 2452). The day's bits g_t (t = 0..29, modem.readout.bits) have two sums: their sum
    f = -6 Y (hypercharge is the steady wave) and their alternating sum s2 = 30 T3 (weak isospin is the wave of period
    two). The seesaw's momentum is their product, p = E_even - E_odd = f s2 / 15 = -12 Y T3, and the mass follows from
    the waves alone: E^2 - p^2 = 4 E_even E_odd with E = b_1 + 15 b_2 + 10 b_3 + 6 b_5 (b_d = |P_d a|^2)."""
    from physics.math import kind as P
    from physics.machine import tick
    from physics.modem import day_sums
    from physics.modem import modulation as Mo
    for a in ROOTS:
        p = P.particle(a)
        f, s2 = day_sums.day_sum(a), day_sums.alternating_sum(a)
        assert f == -6 * p.Y and s2 == 30 * p.T3
        ev, od = F.sides(a)
        assert ev - od == Fraction(f * s2, 15)
        b = Mo.brightness(a)
        E = b[1] + 15 * b[2] + 10 * b[3] + 6 * b[5]
        assert E == ev + od and E * E - Fraction(f * s2, 15) ** 2 == 4 * ev * od


def test_no_single_chronon_hand_over_mirrors_light_in_space() -> None:
    """Result (CRY-NEW-248, CRY-NEW-249): Over all 240 x 238 = 57 120 ordered pairs (a, b) of E8 roots with b != +-a,
    0 hand-overs mirror a light in space keeping the energy totals on x and P x (while 99 688 pass-through hand-overs
    keep them). A body is two lights back to back on (x, P x), a light on x: a mirror in space needs a body of many
    chronons."""
    E = {a: sum(F.sides(a)) for a in ROOTS}
    S = {a: F.sides(a) for a in ROOTS}
    backs = throughs = 0
    for a in ROOTS:
        Ea = E[a]
        for b in ROOTS:
            if b == a or b == -a:
                continue
            eb, ob = S[b]
            X, Y = Ea + eb, ob
            for _, a2, b2 in F.hand_overs(a, b):
                e2, o2 = S[b2]
                backs += e2 == X and E[a2] + o2 == Y
                throughs += E[a2] + e2 == X and o2 == Y
    assert backs == 0 and throughs == 99688


@expected_failure("meet_two acts only on two chronons at one place (len(cs) == 2); a many-chronon body meeting a light "
                  "passes through without turning the light (heading stays e_0)")
def test_a_many_chronon_body_mirrors_light_in_space() -> None:
    """Target (Einstein's box in space, CRY-NEW-249): a body of many chronons mirrors a light in space (heading
    e_0 -> P e_0) when they meet at one point under Chronons(meeting='recoil')."""
    from physics.modem.stack import links as L
    b1, b2 = next((x, y) for x in ROOTS for y in ROOTS if x @ y == -1)
    a = b1 + b2
    m = Places(chronons=Chronons(meeting="recoil"))
    m.add([b1, b2])
    pl = m.add([a], heading=0)
    m.step(1)
    assert m.places[pl].heading == L.parity(L.heading(0))


def test_a_holons_distance_is_its_velocity_over_the_ticks() -> None:
    """The holon has a time (the tick) and a velocity (u = (E_e - E_o)/(E_e + E_o)), so it has a distance: u per tick,
    a fraction of whole counts. One tick swaps the sides, so the next tick moves -u: over a year the holon is back
    (the swing; at rest on the screen, run 2456). Over the 240: 128 do not swing (equal sides), 60 swing 1/19 a tick
    (sides 9, 10), 40 swing 1/5 (6, 9: the proton, the electron), 12 swing 1/3 (5, 10). None goes 1 a tick, light's
    distance: a whole link a tick is not one holon's."""
    swings = Counter()
    for a in ROOTS:
        b = type(a)(int(x) for x in _W @ np.array(a, dtype=np.int64))
        (e0, o0), (e1, o1) = F.sides(a), F.sides(b)
        d0, d1 = Fraction(e0 - o0, e0 + o0), Fraction(e1 - o1, e1 + o1)
        assert d0 + d1 == 0
        swings[(abs(d0), tuple(sorted((e0, o0))))] += 1
    F_ = Fraction
    assert swings == {(F_(0), (3, 3)): 10, (F_(0), (6, 6)): 50, (F_(0), (7, 7)): 60, (F_(0), (10, 10)): 6,
                      (F_(0), (15, 15)): 2, (F_(1, 19), (9, 10)): 60, (F_(1, 5), (6, 9)): 40, (F_(1, 3), (5, 10)): 12}
    # no single holon goes a whole link a tick: light's distance 1 a tick is not one holon's (max |u| = 1/3)
    assert max(abs(k[0]) for k in swings) == F_(1, 3)


def test_G_equal_one_in_the_holons_counts() -> None:
    """Run 2468 (CRY-NEW-343, CRY-NEW-344). With c = hbar = G = 1 in the holon's counts (the link, the tick, a day's
    squared bits), every root has mass m^2 = 4 E_e E_o (no side is 0) and horizon r_s = 2 G m. The proton (sides
    6, 9): m = 6 sqrt 6 = 14.7, r_s = 12 sqrt 6 = 29.4 links (2 sqrt 6 / 5 = 0.98 per tick). Two protons pull by
    G m^2 = 216 against alpha = 1/128 (ratio 27648); in CODATA 2022, alpha_G = 5.906e-39 and alpha_G / alpha_0 =
    8.09e-37 with 1/alpha_G = 2^126.993 (see test_target_gravity_over_charge_in_the_counts_is_the_chronons below)."""
    from physics.modem import projection
    alpha = projection.fine_structure(reading_point())
    m2 = {}
    for a in ROOTS:
        ev, od = F.sides(a)
        assert ev > 0 and od > 0
        m2[tuple(sorted((ev, od)))] = 4 * ev * od
    assert sorted(m2.items()) == [((3, 3), 36), ((5, 10), 200), ((6, 6), 144), ((6, 9), 216), ((7, 7), 196),
                                  ((9, 10), 360), ((10, 10), 400), ((15, 15), 900)]
    mp2 = m2[(6, 9)]
    assert (2 * 1) ** 2 * mp2 == 864 and abs(2 * mp2 ** 0.5 - 29.394) < 1e-3          # r_s^2 = 4 G^2 m^2
    assert abs(2 * (mp2 / 900) ** 0.5 - 0.9798) < 1e-4                                  # per tick
    assert Fraction(mp2) / alpha == 27648
    # CODATA 2022: alpha_G = G m_p^2 / (hbar c) = 5.906e-39, alpha_G / alpha_0 = 8.09e-37, 1/alpha_G = 2^126.993
    from physics.data import codata
    G_over, _, _ = codata.value("Newtonian constant of gravitation over h-bar c")              # (GeV/c^2)^-2
    m_p = si.convert(codata.value("proton mass energy equivalent in MeV")[0], "MeV", "GeV")
    alpha_G = G_over * m_p ** 2
    alpha_0 = codata.value("fine-structure constant")[0]
    chronons = alpha_G / alpha_0
    assert abs(alpha_G / 5.9062e-39 - 1) < 1e-4 and abs(chronons / 8.0935e-37 - 1) < 1e-3
    assert abs(math.log2(1 / alpha_G) - 126.993) < 1e-3


def test_G_looking_down_the_pi_free_coupling_is_a_power_of_two() -> None:
    """Run 2469 (CRY-NEW-345). G looking down: the observer's G has units; its unit-free number is
    alpha_G = G m_p^2/(hbar c) (CODATA). Taking off pi (Gauss's 4 pi, Einstein's 8 pi), only the pi-free alpha_G sits
    near a whole power of two (within 0.01 of 2^-127), while pi, 2 pi, 4 pi, 8 pi, 1/pi times it sit > 0.33 binary
    steps away. 127 = 7 + 120: the holon's 1/alpha_em = 2^7 at the hinge and the year 120 = 4 x 30 (targets in
    test_reading_point, test_layers_sheet, and test_modem::test_gravity_halvings_are_derived_from_the_structure)."""
    import math
    from physics.data import codata
    from physics.modem import projection
    alpha_G = (codata.value("Newtonian constant of gravitation over h-bar c")[0]
               * si.convert(codata.value("proton mass energy equivalent in MeV")[0], "MeV", "GeV") ** 2)
    off = lambda x: abs(math.log2(1 / x) - round(math.log2(1 / x)))
    T = alphabet.turn()                                  # pi a half turn, 2 pi one turn, 4 pi two, 8 pi four
    forms = {"1": 1.0, "pi": T / 2, "2pi": T, "4pi": 2 * T, "8pi": 4 * T, "1/pi": 2 / T}
    steps = {k: off(f * alpha_G) for k, f in forms.items()}
    assert steps["1"] < 0.01 and all(s > 0.33 for k, s in steps.items() if k != "1"), steps
    assert round(math.log2(1 / alpha_G)) == 127
    a_holon = projection.fine_structure(reading_point())
    assert a_holon == Fraction(1, 2 ** 7) and 127 == 7 + 4 * 30


# ---------------------------------------------------------------------------------------------------- the targets

def _gravity_over_charge() -> tuple[float, float, float]:
    """(the holon's counts with G = 1: two protons' pull over the charge's alpha; CODATA's alpha_G/alpha; its
    standard uncertainty, from G's)"""
    from physics.data import codata
    from physics.modem import projection
    G_over, s_over, _ = codata.value("Newtonian constant of gravitation over h-bar c")
    m_p = si.convert(codata.value("proton mass energy equivalent in MeV")[0], "MeV", "GeV")
    chronons = G_over * m_p ** 2 / codata.value("fine-structure constant")[0]
    from physics.observer.nuclei import seesaws
    ev, od = F.sides(seesaws.proton(frozenset({0, 1})))                              # the proton's sides
    counts = float(Fraction(4 * ev * od) / projection.fine_structure(reading_point()))
    return counts, chronons, chronons * s_over / G_over


@expected_failure(f"with G = 1 in the holon's counts two protons pull {_gravity_over_charge()[0]:.0f} times their "
                  f"charge, the chronons {_gravity_over_charge()[1]:.3e}: 10^"
                  f"{math.log10(_gravity_over_charge()[0] / _gravity_over_charge()[1]):.1f} too strong; the counts "
                  f"are not the chronons' scales")
def test_target_gravity_over_charge_in_the_counts_is_the_chronons() -> None:
    """Target (CODATA 2022): two protons' gravitational pull over their electric one from the package's counts is
    CODATA's G m_p^2/(hbar c alpha) within its standard uncertainty."""
    counts, chronons, s = _gravity_over_charge()
    assert abs(counts - chronons) <= s, (counts, chronons)


def main() -> int:
    return run_module(globals())


if __name__ == "__main__":
    sys.exit(main())

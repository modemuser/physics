"""Every number the article quotes, as a test.  Run:  .venv/bin/python -m physics.tests.test_paper
(pytest-compatible names).  Each test names what the paper says and carries the record id."""
from __future__ import annotations

import math
import sys
from collections import Counter
from fractions import Fraction as F
from typing import Any

import numpy as np

from physics.math import alphabet
from physics.modem import translation
from physics.math import e8
from physics.modem.stack import frame
from physics.observer.spacetime import gravity
from physics.modem import projection
from physics.observer import spacetime
from physics.machine import tick
from physics.math.e8 import orbits
from physics.math.e8 import turns
from physics.modem import readout
from physics.modem.stack import levels
from physics.modem import day_sums
from physics.math.e8 import coxeter
from physics.math.kind import all_particles, particle
from physics.observer.blanks import list_blanks
from physics.tests.targets import expected_failure
from physics.observer import dictionary

ROOTS = e8.ROOTS


# ---------------------------------------------------------------- Part I: what is counted
def test_storeys_roots_and_weyl_orders_CRY_1471():
    """Storey Weyl orders and orbit sizes (storey root counts are tested in math/e8/test_series_overview.py::test_roots_finite_to_e8_then_infinite_and_imaginary)."""
    assert [e8.weyl_order(n) for n in range(1, 9)] == [2, 4, 12, 120, 1920, 51840, 2903040, 696729600]
    assert [e8.storey_orbit_sizes()[n] for n in (5, 6, 7, 8)] == [16, 27, 56, 240]


def test_W_has_order_30_in_all_256_orders_CRY_246():
    orders = coxeter.all_orders()
    assert len(orders) == 256
    assert {tick.tick_order(o) for o in orders} == {30}
    assert tick.tick_order(tick.LITERAL_ORDER) == 30


def test_day_vector_and_norm_CRY_056():
    b = day_sums.day_vector()
    assert b == (3, 6, 8, 15, 10, 6, 3, 1)
    assert e8.inner(b, b) == 30
    assert (tick.tick_matrix() @ np.array(b) == np.array(b)).all()
    assert all(day_sums.day_sum(r) == e8.inner(r, b) for r in ROOTS)


def test_W_is_identity_on_E8_and_shifts_the_level_by_f_CRY_053_056():
    W30 = np.linalg.matrix_power(tick.tick_matrix(), 30)
    assert (W30 == e8.I8).all()
    for r in ROOTS:
        assert levels.stack_level_after(r, 30) == -day_sums.day_sum(r)
        assert levels.level_after(r, 30) == -day_sums.day_sum(r)


def test_bits_shift_by_one_under_W_CRY_1480():
    w = tick.tick_matrix()
    for r in ROOTS:
        g, g1 = readout.bits(r), readout.bits(e8.act(w, r))
        assert g1 == g[1:] + g[:1]
    assert len({readout.bits(r) for r in ROOTS}) == 240          # the 30 bits differ for all 240 roots
    assert all(sum(readout.bits(r)) == day_sums.day_sum(r) for r in ROOTS)     # over a day the signed bits add to f [C CRY-1508]


def test_mean_square_of_the_bit_is_one_half_CRY_1208():
    assert readout.mean_square_bit() == F(1, 2)


def test_classes_of_counts_2_6_60_52_60_50_10_CRY_1509():
    c = Counter(readout.counts(r) for r in ROOTS)
    assert dict(c) == {(0, 30): 2, (10, 20): 6, (14, 16): 60, (15, 15): 52, (16, 14): 60, (18, 12): 50, (24, 6): 10}
    assert all(sum(readout.counts(r)) == 30 for r in ROOTS)


def test_126_empty_to_114_carrying_over_all_roots_and_ticks_CRY_1106():
    E = sum(readout.counts(r)[0] for r in ROOTS)
    assert F(E, 240 * 30 - E) == F(126, 114)


def test_counts_constant_on_the_23_rings_CRY_1508():
    rings = orbits(tick.tick_matrix())
    assert len(rings) == 23
    assert all(len({readout.counts(r) for r in ring}) == 1 for ring in rings)


def test_counts_are_a_function_of_the_day_sum_for_f_nonzero_and_three_classes_at_f_zero_CRY_1509():
    by_f: dict[int, set[tuple[int, int]]] = {}
    for r in ROOTS:
        by_f.setdefault(day_sums.day_sum(r), set()).add(readout.counts(r))
    assert all(len(v) == 1 for f, v in by_f.items() if f != 0)
    assert by_f[0] == {(0, 30), (10, 20), (18, 12)}


def test_28_roots_close_212_do_not_CRY_080():
    assert sum(1 for r in ROOTS if day_sums.day_sum(r) == 0) == 28


def test_who_sits_in_each_class_particles_CRY_1509():
    t: dict[tuple[int, int], Counter[str]] = {}
    for r in ROOTS:
        t.setdefault(readout.counts(r), Counter())[dictionary.name(particle(r))] += 1
    assert t[(0, 30)] == {"W": 2}
    assert t[(10, 20)] == {"gluon": 6}
    assert t[(14, 16)] == {"Q": 30, "Qbar": 30}
    assert t[(15, 15)] == {"L": 20, "Lbar": 20, "X": 12}
    assert t[(16, 14)] == {"d^c": 30, "d": 30}
    assert t[(18, 12)] == {"u^c": 15, "u": 15, "ring": 20}
    assert t[(24, 6)] == {"e^c": 5, "e": 5}


def test_ring_of_nine_and_tick_is_ring_times_flip_CRY_1506_1507():
    R9 = coxeter.ring_of_nine()
    assert e8.matrix_order(R9) == 9
    assert e8.matrix_order(coxeter.tick_from_ring()) == 30
    assert coxeter.ring_lengths_of_nine() == {9: 26, 3: 2}
    # (turn of the rest) . s_k has order 30 for each k = 0..8 [C CRY-1507]
    for k in range(9):
        # the rest of the nine in the standard order, then s_k
        rest = [x for x in tick.order_in_use() if x != k]
        assert e8.matrix_order(e8.word(rest + [k])) == 30


def test_latch_frame_is_A_plus_x_A_plus_y_A_minus_x_A_minus_y_CRY_1472_1435():
    assert e8.matrix_order(e8.S[1] @ e8.S[2]) == 2            # s_1 and s_2 commute: the product has order 2 ...
    group = {e8.S[1].tobytes(), e8.S[2].tobytes(), (e8.S[1] @ e8.S[2]).tobytes(), e8.I8.tobytes()}
    assert len(group) == 4                                    # ... the group they generate has order 4 (the latch)
    for r in ROOTS:
        f0, f1, f2, f3 = day_sums.latch_frame(r)
        A, x, y = day_sums.latch_parts(r)
        assert (f0, f1, f2, f3) == (A + x, A + y, A - x, A - y)
        assert f0 + f2 == f1 + f3 == 2 * A
        assert f0 == day_sums.day_sum(r)


def test_turn_of_three_and_of_four_CRY_809_1468_1470():
    assert e8.matrix_order(turns.turn_of_three()) == 3
    assert e8.matrix_order(turns.turn_of_four()) == 4


def test_frame_is_four_days_120_is_four_times_30_CRY_1475():
    C4i = np.rint(np.linalg.inv(turns.turn_of_four())).astype(np.int64)
    b = np.array(day_sums.day_vector())
    assert sum(e8.inner(np.linalg.matrix_power(C4i, i) @ b, np.linalg.matrix_power(C4i, i) @ b) for i in range(4)) == 120


def test_charges_anomalies_and_weak_mixing_on_a_family_CRY_012_109_010():
    """(SU(5) family in particles) the 10 at a ring place a with the 5b on a pair, every choice."""
    ps = all_particles()
    pairs = [(b, c) for b in range(5) for c in range(b + 1, 5)]
    for a in range(5):
        for pr in pairs:
            s15 = ([p for p in ps if dictionary.name(p) in ("Q", "u^c", "e^c") and p.places == (a,)]
                   + [p for p in ps if dictionary.name(p) in ("d^c", "L") and p.places == pr])
            assert len(s15) == 15
            assert {l.charge for l in s15} == {F(0), F(1, 3), F(-1, 3), F(2, 3), F(-2, 3), F(1), F(-1)}
            assert sum(l.charge for l in s15) == 0 and sum(l.charge ** 3 for l in s15) == 0
            assert sum(l.Y for l in s15) == 0 and sum(l.Y ** 3 for l in s15) == 0      # four of the anomaly sums (not all 24)
            assert sum(l.T3 ** 2 for l in s15) / sum(l.charge ** 2 for l in s15) == F(3, 8)


def test_E8_mass_ratios_CRY_563():
    """Zamolodchikov (1989) E8 mass ratios: delegates to canonical laws/test_established.py::test_H_042_zamolodchikov_eight_E8_masses."""
    from physics.tests.laws import test_established
    test_established.test_H_042_zamolodchikov_eight_E8_masses()


def test_koide_two_thirds_for_every_phase_CRY_664():
    """Koide Q = 2/3 for every phase: delegates to canonical laws/test_established.py::test_H_089_koide_Q_two_thirds_alone."""
    from physics.tests.laws import test_established
    test_established.test_H_089_koide_Q_two_thirds_alone()


# ---------------------------------------------------------------- Part II: the map
def test_det_of_En_is_9_minus_n_CRY_1346_1437():
    assert [spacetime.det_En(n) for n in range(6, 15)] == [9 - n for n in range(6, 15)]


def test_coxeter_polynomial_and_the_one_function_through_nine_CRY_1508():
    # charpoly of w on E8 = (x^6 (x^3 - x - 1) + x^3 + x^2 - 1)/(x - 1) = x^8 + x^7 - x^5 - x^4 - x^3 + x + 1
    cox8 = e8.word(tick.order_in_use()[:-1])      # the eight reflections of E8 (w without s_0)
    poly_fn: Any = getattr(np, "poly")
    assert list(np.rint(poly_fn(cox8.astype(float))).astype(int)) == [1, 1, 0, -1, -1, -1, 0, 1, 1]
    import sympy as sp
    sp_mod: Any = sp
    s = sp_mod.symbols("s")
    x = sp_mod.exp(s)
    R = -(x ** 3 + x ** 2 - 1) / (x ** 3 - x - 1)
    ser = sp_mod.series(sp_mod.log(R) / s, s, 0, 6).removeO()
    assert sp_mod.expand(ser) == 7 + 30 * s ** 2 + sp_mod.Rational(455, 2) * s ** 4
    assert abs(projection.n_of_s(1e-3 + 0j) - 9) < 1e-4


def test_hinge_identities_CRY_1508():
    for E, Q in [(10, 20), (14, 16), (15, 15), (16, 14), (18, 12), (24, 6)]:
        h = projection.from_counts(E, Q)
        assert h.N is not None and h.psi2 is not None and h.phi is not None and h.theta is not None
        assert h.alpha + h.omega == 1 and h.u == h.omega - h.alpha == F(Q - E, E + Q)
        assert h.N * h.psi2 == 4 * h.alpha * h.omega == 1 - h.u ** 2 == h.interval
        assert abs(math.sin(h.theta) - math.tanh(h.phi)) < 1e-12                      # sin theta = tanh phi
        assert abs(math.cos(h.theta) * math.cosh(h.phi) - 1) < 1e-12                  # cos theta cosh phi = 1
        assert abs(h.N - F(math.exp(-2 * h.phi)).limit_denominator(10 ** 9)) < F(1, 10 ** 9)   # N = e^(-2 phi)
        assert projection.alpha_omega_from_u(h.u) == (h.alpha, h.omega) and projection.omega_from_N(h.N) == h.omega
        assert abs(projection.omega_from_theta(h.theta) - float(h.omega)) < 1e-12
        a, _w, lam = projection.amplitudes(float(h.u))
        assert abs(a ** 2 - float(h.alpha)) < 1e-12 and abs(math.tan(lam) - math.exp(h.phi)) < 1e-9
        assert abs(h.theta - (2 * lam - alphabet.turn() / 4)) < 1e-12                 # theta = 2 lam - pi/2, a quarter turn


def test_class_24_6_has_u_minus_3_5_and_clock_4_CRY_1508():
    h = projection.from_counts(24, 6)
    assert h.u == F(-3, 5) and h.N == 4
    assert projection.from_counts(0, 30).N == 0 and projection.from_counts(10, 20).N == F(1, 2)
    assert projection.from_counts(15, 15).N == 1 and projection.from_counts(14, 16).N == F(7, 8)


def test_share_product_two_ninths_iff_u_is_one_third_CRY_1288_1508():
    assert F(1, 3) * F(2, 3) == F(2, 9)
    for u in (F(1, 3), F(-1, 3)):
        a, w = projection.alpha_omega_from_u(u)
        assert a * w == F(2, 9)
    assert sum(1 for r in ROOTS if F(readout.counts(r)[0] * readout.counts(r)[1], 900) == F(2, 9)) == 6


# ---------------------------------------------------------------- Part III: what is measured
def test_complement_is_U_plus_A_signature_n_minus_9_1_CRY_1511():
    """Complement U + A_{n-9} across n = 10..14 (E12/E13 pins also in test_established::test_H_067, test_H_086)."""
    for n in range(10, 15):
        assert spacetime.is_U_plus_A(n)
        assert spacetime.signature(n) == (n - 9, 1)
    assert spacetime.det(spacetime.complement_gram(12)) == spacetime.det(spacetime.complement_gram_UA(12)) == -3   # det E12 = 9 - 12, E8 is unimodular


def test_n_minus_8_null_links_with_mutual_product_minus_1_CRY_1512():
    """n - 8 null links across n = 9..14 (E12/E13 pins also in test_established::test_H_067, test_H_086)."""
    for n in range(9, 15):
        L = spacetime.null_links(n)
        assert len(L) == n - 8
        G = spacetime.link_gram(n)
        assert all(G[i][j] == (0 if i == j else -1) for i in range(len(L)) for j in range(len(L)))
        assert all(spacetime.form(n, v, [int(i == k) for i in range(n)]) == 0 for v in L for k in range(8))   # orthogonal to E8


def test_observer_time_squared_minus_12_at_E12_CRY_1512():
    _w, nn = spacetime.observer_time(12)
    assert nn == -12
    assert all(spacetime.observer_time(n)[1] == -(n - 8) * (n - 9) for n in range(9, 15))


def test_fourth_generation_is_the_link_along_the_level_CRY_867_868_1512():
    e = spacetime.weights_e()
    assert all(spacetime.form(12, e[a], e[b]) == (1 if a == b else 0) - F(1, 7) for a in e for b in e)
    L, kap = spacetime.null_links(12), spacetime.kappa()
    assert all(tuple(F(L[j][i]) for i in range(12)) == tuple(e[4 + j][i] + kap[i] for i in range(12)) for j in range(4))
    assert L[0] == tuple(-x for x in spacetime.delta(12))      # link 1 = minus the level delta = e_4 + kappa


def test_turning_the_generations_turns_the_links_CRY_1512():
    assert frame.link_turn_order() == 4
    assert all(frame.turn_intertwines(r) for r in ROOTS)


def test_two_ninths_is_a_squared_length_CRY_1513():
    _v, n = spacetime.two_ninths_vector(12)
    assert n == F(2, 9) == F(30 - 12, 81)
    assert all(spacetime.two_ninths_vector(n_)[1] == F(14 - n_, n_ - 3) for n_ in range(9, 15))


def test_light_is_one_link_212_of_the_roots_CRY_1520():
    kinds = Counter(frame.kind_of_vector(frame.light(r)) for r in ROOTS)
    assert kinds == {"null": 212, "zero": 28}
    assert frame.kind_of_frame(frame.frame(ROOTS[0])) in ("time-like", "space-like", "zero")
    assert not any(frame.kind_of_frame(frame.frame(r)) == "null" for r in ROOTS)      # no root's frame is light


def test_a_ladder_frame_and_frames_added_have_interval_minus_three_quarters_t_squared_CRY_1515_1520():
    """The 128 matter roots are ladders, frames f = (F, F+1, F+2, F+3) up to order: <v, v> = -(3/4) T^2 + 5 with T
    the frame's own time [C CRY-1515]; m ladder frames added, averaged over their relative cyclic alignments, give
    -(3/4) T^2 + 5 m with T the total [C CRY-1520] (checked for m = 2..5 and all pairs with lad[0])."""
    lad = [frame.frame(r) for r in ROOTS if sorted(frame.frame(r)) == list(range(min(frame.frame(r)), min(frame.frame(r)) + 4))]
    assert len(lad) == 128
    assert all(frame.interval(f) == F(-3, 4) * frame.own_time(f) ** 2 + 5 for f in lad)
    for m in (2, 3, 4, 5):
        T = sum(frame.own_time(f) for f in lad[:m])
        assert frame.averaged(lad[:m]) == F(-3, 4) * T * T + 5 * m
    t0 = frame.own_time(lad[0])
    for f in lad:
        T = t0 + frame.own_time(f)
        assert frame.averaged([lad[0], f]) == F(-3, 4) * T * T + 10


def _electron_pairs() -> list[tuple]:
    from physics.modem.screen import chain
    return [(eL, ec) for _, eL, ec in chain.electrons()]


def test_meetings_of_the_electrons_left_and_right_over_frames_ONE_060_61():
    """Run 2274 (ONE-060, ONE-061), exact integers over the 50 left-right electron pairs of one label set. A
    meeting on tick t: <w^t e_L, e^c> = -1; the left meets the right 18 ticks a day (D1, c_1 = 18 for every pair).
    D2, the right on the neighbouring holon across one of the ten ring links: with the link fixed a link carries 0, 6
    or 12 meetings; with the link turning each pair meets across exactly two links, 18 ticks each. D3, frames as the
    levels of E9's stack: the left drifts, and every frame holds m / |f| = 6 meetings, so k frames hold 6 k."""
    from physics.modem.stack import bodies as B
    pairs = _electron_pairs()
    assert len(pairs) == 50
    assert all(B.m(a, c) == 18 and B.d1_counts(a, c, "both")[0] == 18 for a, c in pairs)
    assert all(B.d1_counts(a, c, mode, True)[0] == 18 for a, c in pairs for mode in ("both", "left", "right"))
    links = B.ring_links()
    fixed = Counter(B.d2_count(a, c, h, False) for a, c in pairs for h in links)
    assert set(fixed) == {0, 6, 12}
    assert all(sorted(B.d2_count(a, c, h, True) for h in links) == [0] * 8 + [18, 18] for a, c in pairs)
    for a, c in pairs:
        lv = B.d3_levels(a, c)
        assert lv is not None and all(lv[n] == 6 for n in range(-6, 7))
        assert B.d3_counts(a, c) == [6, 12, 18, 24]


@expected_failure("run 2274 (ONE-060, ONE-101): no pair and no definition (D1, D2, D3) gives the gaps; the "
                  "additive counts need c = 18, 41, 53 and 41 occurs only at k = 4")
def test_the_lepton_mass_gaps_come_from_meetings_over_frames_ONE_060():
    """Target (PDG): the muon sits ln(m_mu/m_e)/ln lambda_12 = 22.97 ticks of E12's stretch above the electron and the
    tau ln(m_tau/m_mu)/ln lambda_12 = 12.16 above the muon. Read N = 240 - c_k (additive) or N = 240 - c_k - ln k /
    ln lambda_12 (multiplicative) for k = 1, 2, 3 frames: some left-right pair under some definition of a body over
    frames gives both gaps within half a tick."""
    from physics.data import pdg
    from physics.modem.stack import bodies as B
    m_e, m_mu, m_tau = (pdg.mass(i).value for i in ("S003", "S004", "S035"))
    gaps = (math.log(m_mu / m_e) / math.log(B.LAMBDA12), math.log(m_tau / m_mu) / math.log(B.LAMBDA12))
    rows = []
    for a, c in _electron_pairs():
        rows += [B.d1_counts(a, c, mode, d) for mode in ("both", "left", "right") for d in (False, True)]
        rows.append(B.d3_counts(a, c) or [0] * 4)
    hits = []
    for r in rows:
        for n in (lambda c, k: B.n_add(c), B.n_mult):
            N = [n(r[k], k + 1) for k in range(3)]
            if abs(N[0] - N[1] - gaps[0]) < 0.5 and abs(N[1] - N[2] - gaps[1]) < 0.5:
                hits.append(r)
    assert hits, gaps


def test_six_orders_of_the_four_renderings_CRY_1470_1512():
    assert frame.renderings_gram()[0] == [30, 24, 22, 24]
    rows = Counter(frame.gram_for_cycles())
    assert {tuple(int(x) for x in k): v for k, v in rows.items()} == {(30, 24, 22, 24): 2, (30, 21, 28, 21): 2, (30, 25, 20, 25): 2}
    mean = [sum(r[k] for r in frame.gram_for_cycles()) / 6 for k in range(4)]
    assert mean == [30, F(70, 3), F(70, 3), F(70, 3)]           # regular tetrahedron, c = 20/3


def test_turns_available_0_1_0_3_0_1_0_7_CRY_1516_908():
    assert [spacetime.turns_available(k) for k in range(1, 9)] == [0, 1, 0, 3, 0, 1, 0, 7]
    assert [n["n"] for n in spacetime.stage_table(17) if n["step"]] == [9, 10, 12, 16]
    assert spacetime.stages_of_our_kind() == 70


def test_gravity_clock_ruler_and_schwarzschild_CRY_188():
    f = gravity.circular_angular_momentum_sq
    for M in (F(1), F(3), F(5)):
        for rho in (3 * M, 10 * M, 100 * M):
            N, R = gravity.clock(M, rho), gravity.areal_radius(M, rho)
            assert N ** 2 == 1 - 2 * M / R
            a, w = gravity.shares(M, rho)
            assert a / w == N and gravity.ruler(M, rho) == (2 * w) ** 2
            assert gravity.light_speed(M, rho) == N / gravity.ruler(M, rho)
        # tolerance: 2*M/rho = 2e-6 bounds O(M/rho) asymptotic remainder = 1e-6 at rho = 10^6 M (Newton M/rho^2, CRY-083)
        assert abs(float(gravity.static_acceleration(M, M * F(10 ** 6))) * 10 ** 12 * float(M) - 1) < 2e-6
        assert gravity.circular_light_radius(M) == 3 * M and gravity.last_stable_radius(M) == 6 * M  # CRY-789, CRY-823
        # dL^2/dR vanishes at 6M (exact, by finite difference of a rational function)
        # tolerance: O(h^3/M^2) symmetric difference remainder (~2.2e-19 at h = 1e-6) around dL^2/dR|_{6M} = 0
        assert abs(f(M, 6 * M + F(1, 10 ** 6)) - f(M, 6 * M - F(1, 10 ** 6))) < F(1, 10 ** 12)


def test_numeric_check_light_bending_4M_over_b_CRY_086_815():
    """Light bending 4M/b: delegates to canonical laws/test_laws.py::test_CRY_086_light_bending (O(M/b) bound)."""
    from physics.tests.laws import test_laws
    test_laws.test_CRY_086_light_bending()


def test_numeric_check_perihelion_6_pi_M_over_p_CRY_144():
    """Perihelion advance 6 pi M/p: delegates to canonical laws/test_laws.py::test_CRY_144_perihelion_advance."""
    from physics.tests.laws import test_laws
    test_laws.test_CRY_144_perihelion_advance()


def test_dictionary_redshift_velocity_heat_walk_bell():
    # velocities add as heights, clock rates multiply [L CRY-1352, CRY-1356]
    def n_clock(v: F) -> F:
        return projection.clock(v)
    for v1, v2 in ((F(1, 2), F(2, 5)), (F(-1, 3), F(3, 4)), (F(0), F(1, 2))):
        assert n_clock(translation.add_velocities(v1, v2)) == n_clock(v1) * n_clock(v2)
    for n1, n2 in ((F(1, 2), F(1)), (F(2, 3), F(5, 4))):
        assert translation.redshift(n1, n2) == n2 / n1
    # heat: omega = Fermi form of 1/T = ln(alpha/omega); W largest at alpha = omega [L CRY-870; C CRY-858]
    for a, w in ((F(2, 5), F(3, 5)), (F(1, 4), F(3, 4)), (F(7, 10), F(3, 10))):
        assert abs(translation.fermi_share(translation.inverse_temperature(a, w)) - float(w)) < 1e-12
    for B in (10, 20, 30):
        assert max(range(B + 1), key=lambda q: translation.ways(B, q)) == B // 2
    # horizon: kappa = 1/(4M), temperature 1/(8 pi M), area 16 pi M^2 [L CRY-791, CRY-1259]
    for M in (F(1), F(2), F(3)):
        assert translation.surface_gravity(M) == 1 / (4 * M) and translation.temperature(M) == 1 / (8 * M)
        assert translation.limit_sphere_area_over_pi(M) == 16 * M * M
    for c, t in ((0.3, 2.0), (0.5, 1.5)):
        assert abs(translation.cold_start_clock(c, t) - math.exp(-c * t)) < 1e-15
    # walk: at rest w = m [L CRY-088]; light covers half a cube side a step: w ~ |k|/2 [L CRY-065]
    for m in (0.1, 0.4, 0.9):
        assert abs(translation.walk_omega(m, 0, 0, 0) - m) < 1e-12
    k = 1e-3
    for vec in ((k, 0, 0), (0, k, 0), (0, 0, k)):
        assert abs(translation.walk_omega(0.0, *vec) / k - 0.5) < 1e-5
    # Bell: CHSH reaches 2 sqrt 2 on translation.chsh [L CRY-097; rebit pair state also in test_established::test_H_079]
    eighth = alphabet.turn() / 8                         # Tsirelson's settings in eighths of the turn
    for phi0 in (0.0, 0.3, 1.1):
        assert abs(translation.chsh(phi0, phi0 + eighth, phi0 + eighth / 2, phi0 + 3 * eighth / 2) - 2 * math.sqrt(2)) < 1e-12


def test_paper_level_is_one_tick_off_the_stack_action_inside_a_day():
    """Paper: level_(t+1) = level_t - g_t with g_t = <w^t a, theta>.  The E9 action (s_0 last) moves the level by -g_(t+1) at tick t,
    so the two differ by g_0 - g_t inside a day and agree at 0 and 30.  Recorded as a convention note, not a failure."""
    for r in ROOTS:
        g = readout.bits(r)
        for t in range(0, 31):
            assert levels.stack_level_after(r, t) - levels.level_after(r, t) == g[0] - g[t % 30]


def test_blanks_are_all_functions_that_raise():
    bl = list_blanks()
    assert len(bl) >= 61
    from physics.observer import blanks
    for k, _t in bl:
        try:
            getattr(blanks, "blank_" + k.replace(".", "_"))()
        except NotImplementedError as e:
            assert str(e).startswith(k + ":")
        else:
            raise AssertionError(k)


# ---------------------------------------------------------------- the letter's count of what is not reached
# The letter's section 6 gives the number of expected failures and, group by group, how many each subject holds. Every
# test module with an expected failure sits in exactly one group (its module name, test_ left off); test_one_text's is
# not a target of physics and is left out; the data sets are test_scoreboard's.
LETTER_GROUPS: dict[str, tuple[str, ...]] = {
    "The quark and family masses": ("colour_table", "koide_table", "family_ladder", "quark_angle",
                                   "families_from_the_side", "family_wheel", "rolling_triangle", "pdg_views",
                                   "neutrino_table", "hand_pairing", "quark_colour", "composites", "neutral_partner",
                                   "mass_law_guesses", "particles_observer", "paper", "neutron_proton_step",
                                   "angle_guesses", "arc", "all_parts", "arrow_on_the_switch", "axes_and_clocks",
                                   "both_hands", "chord", "day_start_arrow", "e5_families", "family_d5",
                                   "fifth_rung", "forward_turn", "four_classes", "fusion_at_the_switch",
                                   "quark_switches", "switch_hand", "time_direction", "bit_polynomial",
                                   "a_third_of_colour", "boost_of_the_wheel_ratios", "borrowed_phase",
                                   "charge_on_the_wheel", "colour_cube", "colour_shield", "compound_masses",
                                   "day_and_height_ratios", "day_of_sixty", "down_joins", "extended_koide",
                                   "family_selector", "forward_masses", "four_clocks", "group_lift", "half_by_ticks",
                                   "heavy_fourth", "lifted_wheel", "mass_from_charges", "massless", "mode_apart",
                                   "neutral_directions", "one_formula_ratios", "one_vacuum", "phase_power",
                                   "polynomial_phase", "quark_phase", "quark_wheel", "round_trip", "second_join",
                                   "singlet_phase", "square_and_cube", "switch_wheel", "three_on_the_middle",
                                   "two_phases", "up_construction", "whole_body", "family_links", "generations"),
    "The mixing": ("angular_momentum", "pmns_guesses", "mixing", "mixing_broken", "pmns_tick", "est_generations"),
    "The couplings": ("two_ticks", "layers_sheet", "seesaw", "atoms/hydrogen", "modem", "alpha_from_the_hinge",
                     "screening_targets", "reading_point", "unification"),
    "The gauge fields": ("est_gauge", "condensate", "ring_heavy", "ring_scale", "x_spin"),
    "The magnetic anomalies": ("anomalous_moment",),
    "The strong force and collisions": ("collision_labels", "collision_targets", "est_particles", "particle_bounds",
                                       "moves", "still_five"),
    "Quantum mechanics on the walk": ("est_quantum", "foundation_bounds", "switch_spin", "spin_modes", "kramers"),
    "Electromagnetism and light": ("est_electromagnetism", "interaction", "light", "day_address", "halves_apart",
                                  "halves_charge", "passing", "two_fives"),
    "Phases and the clock": ("phase_reach_modem",),
    "Units: the tick, the bit and the mass scale": ("tick_and_bit", "tick_and_bit_observer", "tree", "mass_scale",
                                                   "one_seesaw", "twos"),
    "Lorentz invariance and its theorems": ("est_spacetime", "est_matter", "relativity_bounds", "size_two",
                                           "bit_readings", "body", "boosts", "recoil", "momentum"),
    "Mirrors and the arrow of time": ("cpt", "arrow", "cpt_sweep", "one_arrow", "cpt_findings"),
    "Time translation, state and hidden choices": ("stateless", "hidden_choices", "orders_machine", "orders_observer",
                                                  "order_tick"),
    "The three sides: machine, modem and observer": ("sides", "labels", "order_in_use", "order_sweep"),
    "Meetings: annihilation, pair creation and binding": ("meetings", "found_meetings", "light_lead", "photon",
                                                         "meeting_by_demodulation", "meeting_weights",
                                                         "meeting_headings", "bracket", "coincidence", "chronon",
                                                         "places", "loop"),
    "Thermodynamics": ("surface_bits", "est_thermodynamics"),
    "Gravity beyond the vacuum, the greybody factors and the echoes": ("jacobson", "evaporation", "echoes",
                                                                      "spinning", "gravity", "est_gravitation"),
    "The screen, the bulk and the fluid": ("bulk_boundary", "bulk_boundary_observer", "honeycomb_in_e10_modem",
                                          "fluid", "meeting_fluid", "tick_screen", "tick_sides", "walkers_fluid",
                                          "three_sides", "screen_depth", "screen_algebra"),
    "The expanding universe": ("est_cosmology", "dark_energy", "cosmology_bounds", "universe_count_observer"),
    "The early universe": ("first_cascade", "freeze_out", "bbn_targets", "cold_start", "reheating"),
    "Dark matter": ("higher",),
    "The nuclei": ("force", "few_body", "deformation", "chart", "decays", "established_nuclei", "rotor",
                  "end_of_table", "nucleus_views", "est_atomic_nuclear"),
    "Compact stars": ("star", "crust", "white_dwarf", "white_dwarf_cooling"),
    "The atoms": ("valence", "field", "binding", "atom", "manybody", "feynman_kac", "transitions", "many_electron",
                 "spin_orbit", "breit", "nist_levels", "water", "water_views", "molecules/hydrogen",
                 "molecule_views", "atom_in_levels", "electron_halves", "jumping_electron", "on_the_stack",
                 "photon_passed", "placement", "second_copy", "seesaw_on_walk"),
    "Solids and superconductivity": ("superconductivity", "ions_and_phonons"),
    "The dictionary": ("dictionary", "one_dictionary"),
    "The data sets": ("scoreboard", "established_reached"),
}
NOT_PHYSICS = ("one_text", "marks", "se_dsm", "se_mutation", "se_covering_array")
LETTER_SECTION = "paper/letter/7-put-in-and-not-reached.tex"
WORDS = {"one": 1, "two": 2, "three": 3, "four": 4, "five": 5, "six": 6, "seven": 7, "eight": 8, "nine": 9, "ten": 10}


def _pins_of(tree: Any) -> str | None:
    """A pin module's PINS_OF: the whole table whose targets its pins are (counted there, not again)."""
    import ast
    for node in tree.body:
        if (isinstance(node, ast.Assign) and len(node.targets) == 1 and isinstance(node.targets[0], ast.Name)
                and node.targets[0].id == "PINS_OF" and isinstance(node.value, ast.Constant)):
            return str(node.value.value)
    return None


def test_pins_are_counted_with_their_table():
    """A pin module (PINS_OF = <the whole table's module>) states a few fixed points of a table whose targets are the
    whole table's: the papers count them there once, never again as new targets; its table exists."""
    import ast
    import pathlib
    import re
    here = pathlib.Path(__file__).resolve().parent
    stems = {f.stem for f in here.rglob("test_*.py")}
    pins = {f.stem: _pins_of(ast.parse(f.read_text())) for f in here.rglob("test_*.py")}
    pins = {k: v for k, v in pins.items() if v}
    assert "test_nist_pins" in pins, "the NIST pins say whose pins they are"
    assert all(v in stems for v in pins.values()), pins
    counted = expected_failures_by_module()
    assert not any(k[len("test_"):] in counted for k in pins), "a pin module counted as new targets"


def expected_failures_by_module() -> Counter:
    """{module name without test_: its expected failures}, read by ast as tests/test_targets.py reads the tests: every
    test_ function under physics/tests whose decorator is expected_failure"""
    import ast
    import pathlib
    import re
    here = pathlib.Path(__file__).resolve().parent
    out: Counter = Counter()
    names: dict[str, pathlib.Path] = {}
    found: list[tuple[pathlib.Path, int]] = []
    for f in sorted(here.rglob("test_*.py")):
        if f.name == "test_targets.py":
            continue
        if _pins_of(ast.parse(f.read_text())):
            continue
        n = sum(1 for x in ast.walk(ast.parse(f.read_text())) if isinstance(x, ast.FunctionDef)
                and x.name.startswith("test_") and any("expected_failure" in ast.unparse(d) for d in x.decorator_list))
        if n:
            found.append((f, n))
    stem_counts = Counter(f.stem[len("test_"):] for f, _ in found)
    for f, n in found:
        stem = f.stem[len("test_"):]
        key = f"{f.parent.name}/{stem}" if stem_counts[stem] > 1 else stem
        assert key not in names, (key, names.get(key), f)          # one module a name
        names[key] = f
        out[key] = n
    return out


def _counts_macros(root: Any = None) -> dict[str, str]:
    import pathlib
    import re
    import re
    base = pathlib.Path(__file__).resolve().parents[4] if root is None else pathlib.Path(root)
    counts_path = base / "paper" / "counts.tex"
    assert counts_path.is_file(), f"missing {counts_path}"
    out: dict[str, str] = {}
    for line in counts_path.read_text(encoding="utf-8").splitlines():
        s = line.strip()
        if not s or s.startswith("%"):
            continue
        m = re.fullmatch(r"\\newcommand\{\\([A-Za-z]+)\}\{([^{}]*)\}", s)
        assert m, f"unexpected line in paper/counts.tex: {line!r}"
        name, val = m.group(1), m.group(2)
        assert name not in out, f"duplicate macro in paper/counts.tex: \\{name}"
        out[name] = val
    return out


def _expand_counts(text: str, macros: dict[str, str]) -> str:
    import re
    return re.sub(
        r"\\([A-Za-z]+)(?:\{\}|(?![A-Za-z]))",
        lambda m: macros[m.group(1)] if m.group(1) in macros else m.group(0),
        text,
    )


def _paper_counts_tool(root: Any = None) -> Any:
    import importlib.util
    import pathlib
    import re
    base = pathlib.Path(__file__).resolve().parents[4] if root is None else pathlib.Path(root)
    tool_path = base / "tools" / "paper_counts.py"
    assert tool_path.is_file(), f"missing {tool_path}"
    spec = importlib.util.spec_from_file_location("paper_counts", tool_path)
    assert spec is not None and spec.loader is not None, f"cannot load {tool_path}"
    mod = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(mod)
    return mod


def test_the_letter_and_appendix_b_type_no_count() -> None:
    """The letter and appendix B type no count: every count is a macro of paper/counts.tex, and paper/counts.tex is
    what tools/paper_counts.py writes now."""
    import pathlib
    import re
    import re
    import pathlib
    import re
    root = pathlib.Path(__file__).resolve().parents[4]
    tool = _paper_counts_tool(root)
    counts_text = (root / "paper" / "counts.tex").read_text(encoding="utf-8")
    assert counts_text == tool.render_counts(), "paper/counts.tex is out of date (run python3 tools/paper_counts.py)"
    macros = _counts_macros(root)

    for tex_rel in ("paper/letter.tex", "paper/article.tex", "paper/book.tex"):
        pre = (root / tex_rel).read_text(encoding="utf-8").split(r"\begin{document}", 1)[0]
        assert r"\input{counts}" in pre, f"{tex_rel} preamble must \\input{{counts}}"

    letter_raw = (root / LETTER_SECTION).read_text(encoding="utf-8")
    letter_norm = " ".join(letter_raw.split())
    ledger_m = re.search(
        r"The settings file holds (\\n[A-Za-z]+(?:\{\})?) entries: "
        r"(\\n[A-Za-z]+(?:\{\})?) put in, "
        r"(\\n[A-Za-z]+(?:\{\})?) interpretations of mathematical objects as physics, "
        r"(\\n[A-Za-z]+(?:\{\})?) borrowed laws, "
        r"(\\n[A-Za-z]+(?:\{\})?) found laws, "
        r"(\\n[A-Za-z]+(?:\{\})?) numerical parameters, "
        r"(\\n[A-Za-z]+(?:\{\})?) given and "
        r"(\\n[A-Za-z]+(?:\{\})?) (?:ansatz|ansatze|ans\\\x22atze|\\nSettingsAnsatzWord(?:\{\})?)\. "
        r"Of the numbers put in, given or assumed, "
        r"(\\n[A-Za-z]+(?:\{\})?) are whole, "
        r"(\\n[A-Za-z]+(?:\{\})?) rational, "
        r"(\\n[A-Za-z]+(?:\{\})?) algebraic, "
        r"(\\n[A-Za-z]+(?:\{\})?) read at the modem, "
        r"(\\n[A-Za-z]+(?:\{\})?) switches, and "
        r"(\\n[A-Za-z]+(?:\{\})?) are measured reals",
        letter_norm,
    )
    assert ledger_m, "letter ledger sentence must use counts.tex macros, not typed counts"
    for g in ledger_m.groups():
        name = g.lstrip("\\").removesuffix("{}")
        assert name in macros, f"undefined macro in letter ledger: \\{name}"

    totals_m = re.search(
        r"The package's (\\n[A-Za-z]+(?:\{\})?) targets of physics that are not reached are expected failures: "
        r"(\\n[A-Za-z]+(?:\{\})?) single targets and "
        r"(\\n[A-Za-z]+(?:\{\})?) that ask a whole data set",
        letter_norm,
    )
    assert totals_m, "letter What-is-not-reached totals sentence must use counts.tex macros, not typed counts"
    for g in totals_m.groups():
        name = g.lstrip("\\").removesuffix("{}")
        assert name in macros, f"undefined macro in letter totals: \\{name}"

    letter_items = re.findall(r"\\item \\emph\{([^}]*)\} \(([^)]+)\)", letter_raw)
    assert {g for g, _ in letter_items} == set(LETTER_GROUPS), (
        sorted(g for g, _ in letter_items),
        sorted(LETTER_GROUPS),
    )
    for group, inner in letter_items:
        gm = re.fullmatch(r"\\(n[A-Za-z]+)(?:\{\})?(?: tests?)?", inner)
        assert gm, f"letter group {group!r} must use a counts.tex macro, got ({inner})"
        assert gm.group(1) in macros, f"undefined macro in letter group {group!r}: \\{gm.group(1)}"

    b_raw = (root / "paper" / "article" / "B-not-reached.tex").read_text(encoding="utf-8")
    b_norm = " ".join(b_raw.split())
    b_totals_m = re.search(
        r"The package has (\\n[A-Za-z]+(?:\{\})?) of them: "
        r"(\\n[A-Za-z]+(?:\{\})?) single targets and "
        r"(\\n[A-Za-z]+(?:\{\})?) that ask a whole data set",
        b_norm,
    )
    assert b_totals_m, "appendix B intro totals sentence must use counts.tex macros, not typed counts"
    for g in b_totals_m.groups():
        name = g.lstrip("\\").removesuffix("{}")
        assert name in macros, f"undefined macro in appendix B totals: \\{name}"

    b_subs = re.findall(r"\\subsection\*\{([^}]+?) \(([^)]+)\)\}", b_raw)
    b_groups = {g: inner for g, inner in b_subs if g != "The text's own targets"}
    assert set(b_groups) == set(LETTER_GROUPS), (sorted(b_groups), sorted(LETTER_GROUPS))
    for group, inner in b_groups.items():
        bm = re.fullmatch(r"\\(n[A-Za-z]+)(?:\{\})?", inner)
        assert bm, f"appendix B group {group!r} must use a counts.tex macro, got ({inner})"
        assert bm.group(1) in macros, f"undefined macro in appendix B group {group!r}: \\{bm.group(1)}"

    for rel, txt in ((LETTER_SECTION, letter_raw), ("paper/article/B-not-reached.tex", b_raw)):
        used = set(re.findall(r"\\(n[A-Z][A-Za-z]*)", txt))
        missing = sorted(used - set(macros))
        assert not missing, f"{rel} uses macros not in paper/counts.tex: {missing}"


BOOK_COUNT_SENTENCES = (
    ("paper/book/how-it-is-built.tex",
     r"At the time of writing (\S+) of the package's tests, in (\S+) modules, are targets not yet reached"),
    ("paper/book/negative-results/negative-results.tex",
     r"The package has (\S+) of them: (\S+) single targets and (\S+) that ask a whole data set"),
    ("paper/book/what-is-put-in/put-ins.tex", r"(\S+) read at the modem, (\S+) switches, and (\S+) measured reals"),
    ("paper/book/what-is-put-in/put-ins.tex", r"\\paragraph\{The (\S+) measured reals\.\}"),
    ("paper/book/what-is-put-in/put-ins.tex", r"(\S+) switches with those above"),
    ("paper/book/what-is-put-in/put-ins.tex", r"and the (\S+) measured reals first"),
    ("paper/book/what-is-put-in/put-ins.tex", r"One of the ledger's (\S+) (\S+) is on gravity"),
    ("paper/book/negative-results/negative-results.tex", r"The (\S+) tests read the scoreboard"),
)


def test_the_books_files_type_no_count() -> None:
    """The book (paper/book/**) types no count the package owns: the totals of tests and of expected failures, the
    groups' counts in the negative results and the ledger's counts by price are macros of paper/counts.tex, each
    group's paragraph its own group's macro; every count macro the book uses is defined there."""
    import pathlib
    import re
    import re
    import pathlib
    import re
    root = pathlib.Path(__file__).resolve().parents[4]
    macros = _counts_macros(root)
    tool = _paper_counts_tool(root)
    typed: list[str] = []
    macro = re.compile(r"\\(n[A-Z][A-Za-z]*)(?:\{\})?")
    for rel, pattern in BOOK_COUNT_SENTENCES:
        text = " ".join((root / rel).read_text(encoding="utf-8").split())
        found = re.findall(pattern, text)
        assert found, f"{rel}: the sentence {pattern!r} is not in the book"
        for groups in found:
            for g in (groups if isinstance(groups, tuple) else (groups,)):
                m = macro.fullmatch(g.rstrip(".,;:"))
                if not m or m.group(1) not in macros:
                    typed.append(f"{rel}: {g!r} in {pattern!r}")
    neg = (root / "paper/book/negative-results/negative-results.tex").read_text(encoding="utf-8")
    for group, inner in re.findall(r"\\paragraph\{([^{}]+?) \(([^()]+)\)\.\}", neg):
        if group in LETTER_GROUPS and inner.removesuffix("{}") != "\\" + tool.group_macro_name(group):
            typed.append(f"negative-results.tex: group {group!r} types ({inner})")
    for f in sorted((root / "paper" / "book").rglob("*.tex")):
        missing = sorted(set(re.findall(r"\\(n(?:Targets|Group|Settings|Price|Tests)[A-Za-z]*)", f.read_text())) - set(macros))
        assert not missing, f"{f.relative_to(root)} uses macros not in paper/counts.tex: {missing}"
    assert not typed, "typed counts in the book:\n" + "\n".join(typed)


# A work the papers name in their text, with the key of its entry in paper/refs.bib: a file that names it cites it.
NAMED_WORKS = {
    r"Kittel": "kittel2005",
    r"OPAL": "iglesias1996",
    r"Kovtun, Son and Starinets": "kovtun2005",
    r"J(?:\\\"u|\\\"\{u\}|ü)ttner": "juttner1911",
    r"Synge": "synge1957",
    r"Foldy and Wouthuysen": "foldy1950",
    r"Bethe and Salpeter": "bethe1957",
    r"Aznabaev": "aznabaev2018",
    r"Cassisi": "cassisi2007",
    r"Landau and Lifshitz's fluid": "landau1987",
}


def _paper_tex_files(root: Any) -> list[Any]:
    return sorted((root / "paper").rglob("*.tex"))


def _bib_keys(root: Any) -> set[str]:
    import re
    return set(re.findall(r"@\w+\s*\{\s*([^,\s]+)\s*,", (root / "paper" / "refs.bib").read_text(encoding="utf-8")))


def _uncommented(text: str) -> str:
    import re
    return "\n".join(re.sub(r"(?<!\\)%.*", "", line) for line in text.splitlines())


def _cite_keys(text: str) -> set[str]:
    import re
    return {k.strip() for m in re.finditer(r"\\(?:no)?cite[a-zA-Z]*\*?(?:\[[^\]]*\])*\{([^}]*)\}", text)
            for k in m.group(1).split(",") if k.strip()}


def test_every_cite_key_of_the_papers_has_a_bib_entry() -> None:
    """Every \\cite key in paper/*.tex, paper/book/** and every other file the papers \\input has an entry in
    paper/refs.bib, the one bibliography they use; the failure lists the missing keys with their files."""
    import pathlib
    import re
    import pathlib
    import re
    root = pathlib.Path(__file__).resolve().parents[4]
    for f in ("letter.tex", "article.tex", "book.tex", "note.tex"):
        if (root / "paper" / f).is_file():
            text = (root / "paper" / f).read_text(encoding="utf-8")
            assert "\\bibliography{refs}" in text or "\\cite" not in text, f"paper/{f} uses a bibliography other than refs"
    bib = _bib_keys(root)
    missing: dict[str, list[str]] = {}
    for f in _paper_tex_files(root):
        for k in _cite_keys(_uncommented(f.read_text(encoding="utf-8"))) - bib:
            missing.setdefault(k, []).append(str(f.relative_to(root)))
    assert not missing, "cite keys with no entry in paper/refs.bib: " + "; ".join(
        f"{k} ({', '.join(v)})" for k, v in sorted(missing.items()))


def test_every_work_the_papers_name_is_cited() -> None:
    """A work the book, the article or the letter names in its text (Kittel's tables, OPAL's opacities, Kovtun, Son
    and Starinets' bound, Juttner's gas, Synge's, Foldy and Wouthuysen's reduction, Bethe and Salpeter's book,
    Aznabaev et al.'s helium, Cassisi et al.'s conduction, Landau and Lifshitz's fluid mechanics) has its entry in
    paper/refs.bib, and every file that names it cites it."""
    import pathlib
    import re
    import re
    import pathlib
    import re
    root = pathlib.Path(__file__).resolve().parents[4]
    bib = _bib_keys(root)
    missing_entries = sorted(k for k in NAMED_WORKS.values() if k not in bib)
    uncited: list[str] = []
    for f in _paper_tex_files(root):
        text = _uncommented(f.read_text(encoding="utf-8"))
        cites = _cite_keys(text)
        for name, key in NAMED_WORKS.items():
            if re.search(name, text) and key not in cites:
                uncited.append(f"{f.relative_to(root)} names {name!r} without \\cite{{{key}}}")
    assert not missing_entries and not uncited, (
        f"no entry in paper/refs.bib: {missing_entries}\n" + "\n".join(uncited))


# Hedges on a reading, which the papers never write (procedure rule 10). Readings and labels are stated flatly; a
# reading is not a put-in (the owner, 7 Dec: "Readings are not put in ... If you say that a reading is put in, everything in
# the core is put in"; 14 Dec, hard: "we don't say it's a reading, not proven"). What is put in is shown only by the
# ledger (physics.config) and the claim's mark, a status only by its linked mark.
HEDGED_READING = (
    r"\bis\s+a\s+reading\b",                                 # "... is a reading"
    r"\bare\s+(?:a\s+)?readings?\b",                         # "... are readings", "these names are a reading"
    r"\b(?:only|just|merely|remains|stays)\s+a\s+reading\b",  # "only a reading"
    r"\b(?:a|the|are)\s+readings?,\s+(?:not|put\s+in|adopted)\b",  # "a reading, not proven", "the reading, adopted"
    r"\bnot\s+adopted\b",                                    # "not adopted", "a lead, not adopted"
    r"\breadings?\s+(?:is|are)\s+(?:adopted|put\s+in)\b",    # "this reading is adopted: it is put in"
    r"\bput\s+in\s+as\s+(?:a\s+)?readings?\b",               # "put in as a reading"
    r"\breading\s+(?:of|as)\b[^.]{0,120}?\b(?:is|are)\s+put\s+in\b",  # "the reading of the two times ... is put in"
    r"\bput\s+in\s+\\mk\{R[\s}]",                            # words "put in" beside a reading's mark R
    r"\\mk\{R[^}]*\}[.;,]?\s*(?:This|It)\s+is\s+put\s+in\b",  # "... \mk{R ...}. This is put in."
)

HEDGE_SCAN_EXCLUDED: tuple[str, ...] = ()   # the note and the letter were rewritten in cadence on 18 Dec


def test_no_hedged_reading_in_the_papers() -> None:
    """No .tex file under paper/ (the four levels, the book's chapter files, the appendices; comments stripped) hedges
    a reading: never "is a reading", "a reading, not proven", "not adopted", "a lead, not adopted", "this reading is
    adopted: it is put in" (procedure rule 10). The failure lists file:line and the phrase."""
    import pathlib
    import re
    root = pathlib.Path(__file__).resolve().parents[4]
    pattern = re.compile("|".join(f"(?:{p})" for p in HEDGED_READING), re.I)
    hits: list[str] = []
    for f in _paper_tex_files(root):
        rel = str(f.relative_to(root))
        if any(rel == x or (x.endswith("/") and rel.startswith(x)) for x in HEDGE_SCAN_EXCLUDED):
            continue
        text = _uncommented(f.read_text(encoding="utf-8"))
        for m in pattern.finditer(text):
            hits.append(f"{rel}:{text.count(chr(10), 0, m.start()) + 1}: {' '.join(m.group(0).split())!r}")
    assert not hits, f"{len(hits)} hedged readings in the papers:\n" + "\n".join(hits)


def test_the_letters_count_of_what_is_not_reached_is_the_packages():
    """The letter (section 6) counts the package's expected failures, N in all, M single ones and five that ask a whole
    data set, and gives each group its count in brackets. N is every expected failure but test_one_text's, the five
    are test_scoreboard's, M the rest; each group's count is the sum over its modules, and every module with an
    expected failure is in exactly one group."""
    import pathlib
    import re
    import re
    import pathlib
    import re
    root = pathlib.Path(__file__).resolve().parents[4]
    macros = _counts_macros(root)
    text = _expand_counts((root / LETTER_SECTION).read_text(), macros)
    by = expected_failures_by_module()
    physics = {k: v for k, v in by.items() if k not in NOT_PHYSICS}
    grouped = [m for ms in LETTER_GROUPS.values() for m in ms]
    assert len(grouped) == len(set(grouped)), "a module in two groups"
    assert set(grouped) == set(physics), (sorted(set(physics) - set(grouped)), sorted(set(grouped) - set(physics)))
    m = re.search(r"The package's (\d+) targets of physics that are not reached are expected failures: (\d+) single "
                  r"targets and (\w+) that ask a whole data set", text)
    assert m, "the sentence of the count is not in the letter"
    total, single, data = int(m.group(1)), int(m.group(2)), WORDS.get(m.group(3), -1)
    sets = sum(physics[k] for k in LETTER_GROUPS["The data sets"])
    assert (total, single, data) == (sum(physics.values()), sum(physics.values()) - sets, sets), \
        ((total, single, data), (sum(physics.values()), sum(physics.values()) - sets, sets))
    said = {g: int(k) for g, k in re.findall(r"\\item \\emph\{([^}]*)\} \((\d+)(?: tests?)?\)", text)}
    assert set(said) == set(LETTER_GROUPS), (sorted(said), sorted(LETTER_GROUPS))
    for group, modules in LETTER_GROUPS.items():
        assert said[group] == sum(physics[k] for k in modules), (group, said[group], {k: physics[k] for k in modules})


def test_the_letters_ledger_is_the_packages():
    """The letter (section 6) counts the settings file by kind and the put-in numbers by price; the counts are the
    package's (physics.config), so the letter cannot fall behind the ledger."""
    import pathlib
    import re
    import re
    from physics import config
    import pathlib
    import re
    root = pathlib.Path(__file__).resolve().parents[4]
    macros = _counts_macros(root)
    text = " ".join(_expand_counts((root / LETTER_SECTION).read_text(), macros).split())
    m = re.search(r"The settings file holds (\d+) entries: (\d+) put in, (\d+) interpretations of mathematical objects "
                  r"as physics, (\d+) borrowed laws, (\d+) found laws, (\d+) numerical parameters, (\d+) given and (\d+) "
                  r"(?:ansatz|ansatze|ans\\\x22atze)\. Of the numbers put in, given or assumed, (\d+) are whole, (\d+) rational, (\w+) algebraic, (\d+) read at the modem, "
                  r"(\d+) switches, and (\d+) are measured reals", text)
    assert m, "the ledger sentence is not in the letter"
    said = [0 if g == "none" else int(g) for g in m.groups()]
    k = config.counts_by_kind()
    price = {c: sum(1 for p in config.PRICES.values() if p.number == c) for c in config.NUMBER_CLASSES}
    have = [sum(k.values()), k["put in"], k["interpretation"], k["borrowed"], k["found"], k["numerics"], k["given"],
            k["ansatz"], price["whole"], price["rational"], price["algebraic"], price["modem"], price["switch"], price["measured"]]
    assert said == have, (said, have)


def test_the_articles_appendices_cover_the_package():
    """Appendix A of the article lists every setting of the settings file, and appendix B every expected failure of
    physics (all but test_one_text's), named by its test function: neither appendix can lose an entry or keep one the
    package dropped."""
    import ast
    import pathlib
    import re
    import re
    from physics import config
    import pathlib
    import re
    root = pathlib.Path(__file__).resolve().parents[4]
    plain = lambda f: re.sub(r"\\allowbreak\{\}|\\_", lambda m: "" if "allow" in m.group(0) else "_",
                             (root / f).read_text())
    a, b = plain("paper/article/A-the-ledger.tex"), plain("paper/article/B-not-reached.tex")
    in_a = set(re.findall(r"^\\texttt\{([A-Za-z0-9_]+)\} &", a, re.M))
    assert in_a == set(config.SETTINGS), (sorted(set(config.SETTINGS) - in_a), sorted(in_a - set(config.SETTINGS)))
    here = pathlib.Path(__file__).resolve().parent
    want = set()
    for f in here.rglob("test_*.py"):
        if f.name in ("test_targets.py", "test_one_text.py", "test_se_dsm.py", "test_se_mutation.py",
                      "test_se_covering_array.py") or _pins_of(ast.parse(f.read_text())):
            continue
        want |= {x.name for x in ast.walk(ast.parse(f.read_text())) if isinstance(x, ast.FunctionDef)
                 and x.name.startswith("test_") and any("expected_failure" in ast.unparse(d) for d in x.decorator_list)}
    modules = {f.stem for f in here.rglob("test_*.py")}
    in_b = set(re.findall(r"\\texttt\{(test_[A-Za-z0-9_]+)\}", b)) - modules
    assert want <= in_b, sorted(want - in_b)
    assert in_b <= want, sorted(in_b - want)


def main() -> int:
    tests = [(n, f) for n, f in sorted(globals().items()) if n.startswith("test_") and callable(f)]
    failed = 0
    for n, f in tests:
        try:
            f()
            print("ok    ", n)
        except Exception as e:      # noqa: BLE001
            failed += 1
            print("FAILED", n, "->", type(e).__name__, e)
    print(f"{len(tests) - failed} passed, {failed} failed")
    return 1 if failed else 0



def test_one_e8_and_four_light_and_body():
    """Run 2321: each of E12's four null links carries its own stack over the one E8 (delta_j = -n_j, a_0 = delta_j -
    theta: the Cartan matrix of affine E8 = E9 for every link); a thing using the links with counts a_j >= 0 reads
    <v, v> = -2 sum_(i<j) a_i a_j: light exactly when one link is used (one E8 at the place), a body when two or more,
    and all four alike is the observer's time, -12 (four E8s at the place). Two readings of one complement."""
    from itertools import product
    from fractions import Fraction
    from physics.observer import spacetime as S
    E9 = [[Fraction(x) for x in row] for row in S.cartan(9)]
    for m in S.link_stacks(12):
        order = list(range(1, 9)) + [0]
        assert [[m[i][j] for j in order] for i in order] == E9
    for a in product(range(3), repeat=4):
        kind, q = S.link_reading(a)
        assert q == -2 * sum(a[i] * a[j] for i in range(4) for j in range(i + 1, 4))
        used = sum(1 for x in a if x)
        assert kind == ("light" if used == 1 else "body" if used >= 2 else "light")
    assert S.link_reading((1, 1, 1, 1)) == ("body", -12) and S.observer_time(12)[1] == -12


PAPER_FILES = ("note", "letter", "article", "book", "questions", "answers")


def test_the_author_block_is_two_lines_and_one_in_every_paper() -> None:
    """The author block under each paper's title is two lines (the owner, 16 Dec: four "seems excessive"): the name with the
    affiliation, then the address and the site; the same block in all six papers."""
    import pathlib
    import re
    root = pathlib.Path(__file__).resolve().parents[4]
    blocks = {}
    for f in PAPER_FILES:
        txt = (root / "paper" / f"{f}.tex").read_text(encoding="utf-8")
        m = re.search(r"\\author\{((?:[^{}]|\{(?:[^{}]|\{[^{}]*\})*\})*)\}", txt)
        assert m, f"paper/{f}.tex has no \\author"
        blocks[f] = m.group(1).strip()
    assert len(set(blocks.values())) == 1, {f: b[:60] for f, b in blocks.items()}
    lines = re.split(r"\\\\(?:\[[^\]]*\])?", next(iter(blocks.values())))
    assert len(lines) == 2, f"the author block has {len(lines)} lines: {lines}"



# ---------------------------------------------------------------- the questions page: sorted by state, short by linking
# The owner's plan for paper/questions.tex: each answer a few sentences with its verdict, number and marks, and a link
# to the observation that carries the detail (\obs{H-nnn}: status/observations.html#H-nnn, one entry for every result of
# registry/established.json). The page's sections follow the states there, and its opening counts its own sections.
QUESTIONS_SECTIONS = ("The objections that stand", "The objections not yet decided",
                      "The objections that dissolve, and the failures we already state", "Is this not already known?",
                      "What is put in?")
# the state an answer's first observation must have, by section (None: any state but not_evaded)
QUESTIONS_STATE = {QUESTIONS_SECTIONS[0]: "not_evaded", QUESTIONS_SECTIONS[1]: "undecided", QUESTIONS_SECTIONS[2]: None}
_NUMBER_WORDS = ("zero one two three four five six seven eight nine ten eleven twelve thirteen fourteen fifteen sixteen "
                 "seventeen eighteen nineteen twenty").split()


def _number_word(n: int) -> str:
    return _NUMBER_WORDS[n] if n <= 20 else "twenty-" + _NUMBER_WORDS[n - 20]


def questions_page() -> dict[str, list[tuple[str, str]]]:
    """paper/questions.tex by section: {section title: [(question, answer text)]}, comments stripped."""
    import pathlib
    import re
    root = pathlib.Path(__file__).resolve().parents[4]
    text = _uncommented((root / "paper" / "questions.tex").read_text(encoding="utf-8"))
    out: dict[str, list[tuple[str, str]]] = {}
    for part in re.split(r"\\section\*\{", text)[1:]:
        title, body = part.split("}", 1)
        out[title] = [(q, a) for q, a in re.findall(r"\\paragraph\{((?:[^{}]|\{[^{}]*\})*)\}(.*?)(?=\\paragraph\{|\\bibliographystyle|\Z)", body, re.S)]
    return out


def test_the_questions_page_links_observations_that_exist_and_sorts_by_their_state() -> None:
    """Every observation the questions page links (\\obs{H-nnn}) is a result of registry/established.json, so it has
    its entry on the Observations page; every answer of the first two sections links at least one; and the first one an
    answer links has the state of its section: not_evaded under the objections that stand, undecided under those not
    yet decided, and no not_evaded one under those that dissolve."""
    import json
    import pathlib
    import re
    root = pathlib.Path(__file__).resolve().parents[4]
    state = {r["id"]: r["state"] for r in json.loads((root / "registry" / "established.json").read_text(encoding="utf-8"))}
    page = questions_page()
    assert tuple(page) == QUESTIONS_SECTIONS, list(page)
    bad = []
    for title, answers in page.items():
        for q, a in answers:
            ids = re.findall(r"\\obs\{([^}]*)\}", a)
            bad += [f"{q}: {i} is not in registry/established.json" for i in ids if i not in state]
            if title not in QUESTIONS_STATE:
                continue
            want = QUESTIONS_STATE[title]
            if want and not ids:
                bad.append(f"{title}: {q}: links no observation")
            elif ids and ids[0] in state and (state[ids[0]] != want if want else state[ids[0]] == "not_evaded"):
                bad.append(f"{title}: {q}: {ids[0]} is {state[ids[0]]}")
    assert not bad, "\n".join(bad)


def test_the_questions_opening_counts_its_own_sections() -> None:
    """The opening of the questions page says how many objections stand, are not decided and dissolve: each count, as
    a word, is the number of answers in its section."""
    import pathlib
    import re
    root = pathlib.Path(__file__).resolve().parents[4]
    text = _uncommented((root / "paper" / "questions.tex").read_text(encoding="utf-8"))
    opening = " ".join(re.search(r"\\begin\{quote\}(.*?)\\end\{quote\}", text, re.S).group(1).split())
    page = questions_page()
    n = [len(page[s]) for s in QUESTIONS_SECTIONS[:3]]
    for count, words in zip(n, (r"stand\b", r"(?:are )?not (?:yet )?decided", r"dissolve")):
        assert re.search(rf"\b{_number_word(count)} {words}", opening), (
            f"the opening does not say '{_number_word(count)} ...' for {count} answers ({words}): {opening[:400]}")


def test_every_test_the_questions_page_cites_is_in_the_package() -> None:
    """Every test the questions page cites (\\tst{module}{function}, drawn [T]) is a test function of the package."""
    import pathlib
    import re
    root = pathlib.Path(__file__).resolve().parents[4]
    text = _uncommented((root / "paper" / "questions.tex").read_text(encoding="utf-8"))
    cited = [(m, f) for m, f in re.findall(r"\\tst\{([^{}]*)\}\{([^{}]*)\}", text) if "#" not in m]
    missing = []
    for mod, fn in cited:
        f = root / "src" / "python" / "physics" / "tests" / f"{mod}.py"
        if not f.is_file() or not re.search(rf"^def {re.escape(fn)}\(", f.read_text(encoding="utf-8"), re.M):
            missing.append(f"{mod}: {fn}")
    assert cited and not missing, f"tests cited and not found: {missing}" if cited else "the questions page cites no test"


# ---------------------------------------------------------------- the cadence of the note and the letter
# Procedure rule 10 (the owner, 10 Dec: "I like the pacing of the hook with short prose and simple mathematics in between";
# 18 Dec: "they used to be far more beautiful ... it looks like symbol soup"): short paragraphs of plain prose under bold
# run-in heads, at most one simple displayed equation each; detail goes to the article and the book. The bounds are
# read off the note and the letter of 11 Dec, the pacing the owner liked.
# The note of 11 Dec had 4.6 inline formulas per 100 words of prose (the coordinator's count; 5.0 by this test's count,
# which leaves marks and citations out of the words); the letter of 11 Dec 6.4. Both levels now keep to 5.
CADENCE_INLINE_PER_100_WORDS = 5
# The note of 11 Dec had at most 13 inline formulas in a paragraph, and most had fewer than 6: a paragraph with more
# is a string of symbols, not prose.
CADENCE_INLINE_PER_PARAGRAPH = 6
# The note of 11 Dec displayed one line of equations at a time (no align with many rows).
CADENCE_NOTE_DISPLAY_LINES = 1
# No word cap on any level (the owner, 18 Dec: "There is no cap on the papers. No hard cap anyway. We do have some
# guidelines ... but we have lots of stuff to cover. So we are kind of forced to go over length"). The cadence below
# governs how the prose reads, never how long it is.

_CADENCE_SKIP = ("sheets/", "title", "levels", "version.tex", "abstract")
_BRACE = r"\{(?:[^{}]|\{(?:[^{}]|\{[^{}]*\})*\})*\}"
_DISPLAY = __import__("re").compile(
    r"\\\[(.*?)\\\]|\$\$(.*?)\$\$|\\begin\{(equation|align|gather|multline|eqnarray)(\*?)\}(.*?)\\end\{\3\4\}", 16)
_INLINE = __import__("re").compile(r"(?<!\\)\$(?!\$)(.+?)(?<!\\)\$|\\\((.+?)\\\)", 16)
_FLOATS = __import__("re").compile(
    r"\\begin\{(table|figure|longtable|tikzpicture)\*?\}.*?\\end\{\1\*?\}|\\begin\{tabular\*?\}.*?\\end\{tabular\*?\}", 16)


def _expanded_paper(name: str) -> str:
    """a paper as a reader meets it: every \\input followed in order, comments dropped, from \\begin{document} to the
    bibliography; the shared abstract (one text for all four levels, guarded by test_abstract), the title, the levels
    line and the generated sheets are left out"""
    import pathlib
    import re
    paper = pathlib.Path(__file__).resolve().parents[4] / "paper"

    def read(n: str) -> str:
        path = paper / (n if n.endswith(".tex") else n + ".tex")
        if not path.is_file():
            return ""
        text = re.sub(r"(?<!\\)%.*", "", path.read_text(encoding="utf-8"))
        return re.sub(r"\\input\{([^}]+)\}",
                      lambda m: "" if m.group(1).startswith(_CADENCE_SKIP) else read(m.group(1)), text)

    text = read(name)
    start = text.find("\\begin{document}")
    text = text[start:] if start >= 0 else text     # a section file (no \\begin{document}) is read whole
    return re.split(r"\\bibliography(?:style)?\{", text, maxsplit=1)[0]


def cadence(name: str) -> dict[str, Any]:
    """the cadence of a paper's prose: words, inline formulas, displayed equations and the paragraphs. Tables are not
    prose: their cells are left out, their captions kept as paragraphs. A paragraph runs between blank lines and
    headings; a word is a token of the prose with a letter or a digit, once formulas, marks, citations and command
    names are taken out."""
    import re
    text = _expanded_paper(name)
    captions: list[str] = []

    def drop_float(m: Any) -> str:
        captions.extend(c[1:-1] for c in re.findall(r"\\caption(" + _BRACE + ")", m.group(0)))
        return "\n\n"

    text = _FLOATS.sub(drop_float, text) + "\n\n" + "\n\n".join(captions)
    displays = [m.group(0) for m in _DISPLAY.finditer(text)]
    paragraphs = []
    for p in re.split(r"\n\s*\n|\\paragraph\*?|\\(?:sub)*section\*?", _DISPLAY.sub(r" \\displayed ", text)):
        prose = _INLINE.sub(" ", p)
        prose = re.sub(r"\\(?:mk|cite[a-z]*|ref|eqref|label|url|href)\*?(?:\[[^\]]*\])*" + _BRACE, " ", prose)
        prose = re.sub(r"[{}~]", " ", re.sub(r"\\[A-Za-z]+\*?", " ", prose))
        words = sum(1 for w in prose.split() if re.search(r"[A-Za-z0-9]", w))
        if words or _INLINE.search(p):
            paragraphs.append((len(_INLINE.findall(p)), words, " ".join(p.split())[:100]))

    def lines(d: str) -> int:
        inner = re.sub(r"\\begin\{(\w+\*?)\}.*?\\end\{\1\}", "", d[2:-2] if d.startswith("\\[") else d, flags=re.S)
        return len(re.findall(r"\\\\", inner)) + 1

    words = sum(w for _, w, _ in paragraphs)
    inline = sum(n for n, _, _ in paragraphs)
    return {"words": words, "inline": inline, "per_100_words": 100 * inline / max(words, 1),
            "displays": len(displays), "display_lines": [lines(d) for d in displays], "paragraphs": paragraphs}


def test_no_level_has_a_word_cap() -> None:
    """The owner, 18 Dec: "There is no cap on the papers. No hard cap anyway. We do have some guidelines of how long a
    note or a letter or an article should be, but we have lots of stuff to cover. So we are kind of forced to go over
    length." No test of this module fails a level for its length."""
    caps = [n for n in globals() if __import__("re").fullmatch(r"CADENCE_(NOTE|LETTER|ARTICLE|BOOK)_WORDS", n)]
    assert not caps, f"a word cap on a level: {caps}"


def test_the_note_and_the_letter_keep_their_cadence() -> None:
    """The note and the letter read as short prose with simple mathematics in between (procedure rule 10): at most
    five inline formulas per 100 words of prose, at most six in any paragraph, every displayed equation of the note one
    line. No level has a word cap (the owner, 18 Dec): length is never a failure."""
    problems = []
    for name in ("note", "letter"):
        c = cadence(name)
        if c["per_100_words"] > CADENCE_INLINE_PER_100_WORDS:
            problems.append(f"{name}: {c['inline']} inline formulas in {c['words']} words, "
                            f"{c['per_100_words']:.1f} per 100 words (at most {CADENCE_INLINE_PER_100_WORDS})")
        for n, _, start in c["paragraphs"]:
            if n > CADENCE_INLINE_PER_PARAGRAPH:
                problems.append(f"{name}: a paragraph with {n} inline formulas "
                                f"(at most {CADENCE_INLINE_PER_PARAGRAPH}): {start}")
        if name == "note" and max(c["display_lines"], default=0) > CADENCE_NOTE_DISPLAY_LINES:
            problems.append(f"note: a displayed equation of {max(c['display_lines'])} lines")
    assert not problems, "\n".join(problems)

if __name__ == "__main__":
    sys.exit(main())

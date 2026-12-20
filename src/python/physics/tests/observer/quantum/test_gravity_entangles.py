"""Gravity entangles two bodies: the chapter (run 2594). A body is at one place; the observer's grid of joint
possibilities holds two possibilities for A's place, a_0 and a_1, and two for B's, b_0 and b_1 (observers may not agree
on which place a body is at). The grid is the table of the four joint possibilities (i, j), "A at a_i, B at b_j".
No textbook law covers this corner, so these tests are the textbook. Each states either a published target or a
statement the old map proved in Lean (its files EntanglementYardstick, QUA-033; HorizonShows and ReadOrGrid,
QUA-038's consequences; GridAtRest, QUA-042; GridInTime, GridStep, GridPaths), and checks it against the package's
own objects: the clock N and its slope from physics.observer.spacetime.gravity, the counts' average and harmonic excess on the
net (observer.spacetime.net, gravity.net_green_box), and the walk (one link a step, the coin turning by m N). The old proofs do
not bind the package: whether they hold here is the experiment.

Contents
  1  QUA-033 (old map): the yardstick on the walked table                                            holds
  2  QUA-038's consequence (old map): the modem showing one amount for all keeps a product           holds
     TARGET HIT: Marletto and Vedral 2017 (a classical mediator cannot raise entanglement)
  3  QUA-038's consequence (old map): one amount for each possibility shares; one body's tie |cos(Delta/2)|/2   holds
  4  ReadOrGrid (old map): the turn as read keeps momentum only on the average                       holds
  5  QUA-042 (old map): own parts drop out, the rest is m_a m_b t Sum+- 1/d                 holds at first order
  6  QUA-042 (old map): the pair counted once is Newton's pull; both in full twice           holds at first order
  7  TARGET HIT: Bose et al. 2017's Newtonian phase from two walkers                                 holds
  8  GridInTime (old map): the one count on the package's net: half of what is read, readings agree  holds
  9  GridInTime (old map): no sharing before the first amount arrives, one link a step               holds
  10 GridStep (old map): counted tick by tick on the package's net, the end piece                    holds
  11 GridPaths (old map): the walk in a given clock is a sum over its own paths      holds, with the label's sign
  12 the line walk is the package's walk
  13 beyond the rest rate: the next orders as formulas
  14 the rule lives in config

Run directly: python -m physics.tests.observer.quantum.test_gravity_entangles
"""
from __future__ import annotations

import math
import random
import sys
import time
from fractions import Fraction as Fr

import numpy as np
import sympy as sp

from physics.math import alphabet
from physics import config
from physics.observer.quantum import gravity_entangles as G
from physics.observer.quantum import walk
from physics.observer.spacetime import gravity, net

# Two walkers on one line: A at a0 < a1, B at b0 < b1, D the nearest distance, DELTA between the two possibilities of a body's place (the
# far places outside the near ones). Source M = LAM m; LAM = 1: G = hbar = c = 1, a link the Planck length.
M_ANGLE, LAM, D, DELTA, HALF_WIDTH, TICKS, L_BOX = 1.0, 1.0, 100, 100, 24, 300, 2048
PLACES_A = (-D // 2 - DELTA, -D // 2)
PLACES_B = (D // 2, D // 2 + DELTA)
_RUNS: dict = {}


def _walk(**kw) -> G.PairRun:
    args = dict(m_a=M_ANGLE, m_b=M_ANGLE, lam=LAM, places_a=PLACES_A, places_b=PLACES_B, half_width=HALF_WIDTH,
                ticks=TICKS, l_box=L_BOX)
    args.update(kw)
    key = tuple(sorted(args.items()))
    if key not in _RUNS:
        _RUNS[key] = G.walk_pair(**args)
    return _RUNS[key]


def _newton(lam: float = LAM, ticks: int = TICKS) -> float:
    return float(G.newton_yardstick(lam * M_ANGLE * M_ANGLE, ticks, G.distances(PLACES_A, PLACES_B)))


def test_01_QUA_033_the_yardstick_on_the_walked_table() -> None:
    """QUA-033 (old map, EntanglementYardstick): four amounts are a product iff M00 M11 = M01 M10; a product turned in
    each possibility stays one iff Delta = phi00 + phi11 - phi01 - phi10 is whole turns; the size of the sharing goes as
    |sin(Delta/2)|: concurrence |sin(Delta/2)|, purity of one side (3 + cos Delta)/4.
    Checked on the walk: Delta from the walked states (arg<A01|A00> + arg<A10|A11> and B's, half of each), the
    concurrence and purity from the walked states' Gram matrices. HOLDS, up to the mark the fall leaves: in each
    possibility the walker falls towards where the other is, so the possibilities' shapes differ a little and say a
    little about the other's place; that only adds sharing, C^2 = sin^2(Delta/2) + mark, mark >= 0 and of second order
    in the source (a quarter of the source leaves less than a quarter of it; 0.054 at LAM = 1, 0.005 at LAM/4)."""
    marks = []
    for lam in (LAM, LAM / 4):
        each = _walk(lam=lam)
        delta = each.yardstick[-1]
        mark = each.concurrence[-1] ** 2 - math.sin(delta / 2) ** 2
        assert mark > -1e-6, mark
        assert abs(each.purity[-1] - (3 + math.cos(delta)) / 4) < 0.03
        marks.append(mark)
    assert marks[1] < marks[0] / 4, marks
    ideal = abs(math.sin(delta / 2))
    m = np.exp(1j * np.array([[0.0, 0.0], [0.0, delta]])) / 2
    assert abs(G.concurrence_of_table(m) - ideal) < 1e-12


def test_02_QUA_038_one_amount_for_all_keeps_a_product() -> None:
    """QUA-038's consequence (old map, HorizonShows.turn_by_reading_keeps_product): if the modem shows one amount for
    all possibilities, the other's counts summed over its places and read once, each body turns by its own place only,
    phi_ij = phi^A_i + phi^B_j, and Delta = 0: a product stays a product.
    TARGET HIT (Marletto and Vedral 2017): a mediator acting by local operations and classical communication cannot
    raise entanglement; one amount for all is such a mediator.
    Checked exactly on gravity.u_of and the clock (any amounts p_j), and on the walk: the walked states bitwise a
    product at every tick. HOLDS."""
    for amounts in ((Fr(1, 2), Fr(1, 2)), (Fr(1, 3), Fr(2, 3))):
        phi = G.turns_at_rest(Fr(1), Fr(2), Fr(1), 7, (Fr(-9), Fr(-3)), (Fr(3), Fr(9)), rule="as read", amounts=amounts)
        assert G.yardstick(phi) == 0
    as_read = _walk(rule="as read")
    assert as_read.product_until == TICKS
    assert float(np.max(as_read.concurrence)) < 1e-6
    assert float(np.max(np.abs(as_read.yardstick))) == 0.0


def test_03_QUA_038_one_amount_for_each_possibility_shares() -> None:
    """QUA-038's consequence (old map, HorizonShows.tie_under_turn_in_grid): with the turn inside each possibility, from
    equal amounts, what ties the two possibilities of one body's place, read alone, is |cos(Delta/2)|/2: it falls
    from 1/2 to nothing and comes back, while the sharing goes as |sin(Delta/2)|.
    Checked exactly (Delta != 0 from gravity.clock) and on the walk (the block of A's reduced state between its two
    possible places). HOLDS."""
    phi = G.turns_at_rest(Fr(1), Fr(2), Fr(1), 7, (Fr(-9), Fr(-3)), (Fr(3), Fr(9)), rule="each possibility")
    assert G.yardstick(phi) != 0
    each = _walk()
    assert abs(each.tie[0] - 1 / 2) < 1e-12
    assert abs(each.tie[-1] - abs(math.cos(each.yardstick[-1] / 2)) / 2) < 0.03, (each.tie[-1], each.yardstick[-1])


def test_04_ReadOrGrid_the_turn_as_read_keeps_momentum_only_on_the_average() -> None:
    """ReadOrGrid (old map): a body with two possibilities for its place pulls a test body; found at the left it takes back F_L t. As read
    (the test body got the mean pull) a run is off by (F_R - F_L) t/2 and only the mean over runs is nothing; inside each
    possibility every run keeps momentum. Checked exactly with gravity.static_acceleration as the pull. HOLDS."""
    M, rl, rr, t = Fr(1), Fr(10), Fr(14), 9
    fl, fr = gravity.static_acceleration(M, rl), gravity.static_acceleration(M, rr)
    off_left = G.momentum_offset(M, rl, rr, t, "as read", 0)
    off_right = G.momentum_offset(M, rl, rr, t, "as read", 1)
    assert off_left == (fr - fl) * t / 2 != 0
    assert (off_left + off_right) / 2 == 0
    assert G.momentum_offset(M, rl, rr, t, "each possibility", 0) == 0 == G.momentum_offset(M, rl, rr, t, "each possibility", 1)


def test_05_QUA_042_own_parts_drop_and_the_rest_is_newtons_at_first_order() -> None:
    """QUA-042 (old map, GridAtRest.grid_delta): with the meeting's turn, own parts drop out of the yardstick and what is
    left is m_a m_b t (1/d00 + 1/d11 - 1/d01 - 1/d10) (the old map used the first-order clock 1 - m/d).
    Checked exactly on gravity.clock N = (2 rho - M)/(2 rho + M): the own parts -(m_a + m_b) t drop; Delta/Newton - 1 is
    of first order in M/d, -M/(2d) by the clock's second order: doubling every distance halves it. HOLDS AT FIRST
    ORDER: the package's clock reads 1 - N = (M/d)/(1 + M/(2d)), so the exact Delta is below the old map's by that
    factor."""
    ma, mb, lam, t = Fr(1), Fr(2), Fr(1), 5
    rests = []
    for scale in (1, 2, 4):
        pa, pb = (Fr(-12 * scale), Fr(-4 * scale)), (Fr(4 * scale), Fr(12 * scale))
        phi = G.turns_at_rest(ma, mb, lam, t, pa, pb, rule="each possibility")
        newton = G.newton_yardstick(ma * mb * lam, t, G.distances(pa, pb))
        rests.append(G.yardstick(phi) / newton - 1)
    assert all(r != 0 for r in rests)
    assert abs(rests[1] / rests[0] - Fr(1, 2)) < Fr(1, 20) and abs(rests[2] / rests[1] - Fr(1, 2)) < Fr(1, 40)


def test_06_QUA_042_the_pair_counted_once_is_newtons_pull() -> None:
    """QUA-042 (old map, GridAtRest.both_in_full_counts_twice, pull_once, pull_twice): each body turned by the other's
    clock in full counts the pair twice, twice Newton's; the meeting's turn, half of each reading, counts it once.
    Checked exactly: the 'twice' yardstick is twice the 'once' (gravity.clock); the slope of the once-counted turn in d is
    (m_a N'(M_b, d) + m_b N'(M_a, d))/2 with N' = gravity.static_acceleration, which tends to Newton's m_a m_b/d^2; and on
    the walk, both in full gives twice Newton's phase while the fall is the same walk. HOLDS AT FIRST ORDER."""
    ma, mb, lam, t = Fr(1), Fr(2), Fr(1), 5
    pa, pb = (Fr(-12), Fr(-4)), (Fr(4), Fr(12))
    once = G.yardstick(G.turns_at_rest(ma, mb, lam, t, pa, pb, "each possibility", pair="once"))
    twice = G.yardstick(G.turns_at_rest(ma, mb, lam, t, pa, pb, "each possibility", pair="twice"))
    assert twice == 2 * once
    for d in (Fr(10 ** 2), Fr(10 ** 4)):
        slope = (ma * gravity.static_acceleration(lam * mb, d) + mb * gravity.static_acceleration(lam * ma, d)) / 2
        assert abs(slope / (lam * ma * mb / d ** 2) - 1) < 4 * lam * max(ma, mb) / d
    w1, w2 = _walk(), _walk(pair_part="twice")
    assert abs(w2.yardstick[-1] / (2 * _newton()) - 1) < 0.05
    assert np.array_equal(w1.fall, w2.fall)


def test_07_target_Bose_et_al_the_walks_phase_is_the_newtonian_phase() -> None:
    """TARGET HIT (Bose et al. 2017, in its own words: "two masses, each in two places"): for a time T the four
    possibilities acquire the phase difference
    Delta = G m_a m_b T/hbar (1/d00 + 1/d11 - 1/d01 - 1/d10) (here G = hbar = c = 1, LAM = 1).
    Checked on the walk, the turn inside each possibility, the pair once: Delta_walk/Delta_N - 1 below 5 per cent (the
    packets' spread and fall); against the law m(1 - N) read by the walked states themselves below 2 per cent, and the
    rest of second order in the source (a quarter of the source leaves less than half of it). HOLDS: 2.9 per cent from
    Newton, 1.1 per cent from the walked law at LAM = 1, 0.3 per cent at LAM/4."""
    each = _walk()
    newton = _newton()
    assert abs(newton) > 1 / 2 and each.concurrence[-1] > 0.4
    assert abs(each.yardstick[-1] / newton - 1) < 0.05, (each.yardstick[-1], newton)
    rest = abs(each.yardstick[-1] / each.law_walked[-1] - 1)
    assert rest < 2e-2
    weak = _walk(lam=LAM / 4)
    assert abs(weak.yardstick[-1] / weak.law_walked[-1] - 1) < rest / 2


def _net_solve(lat: net.Net, s: np.ndarray) -> np.ndarray:
    """U with (1 - avg) U = (pi/2) s for a source of no total (the rest of the counts' rule, as in net_green_box)."""
    lam = 1.0 - lat.symbol()
    inv = np.zeros_like(lam)
    nz = lam > 1e-12
    inv[nz] = (alphabet.turn() / 4) / lam[nz]            # pi/2, the quarter turn
    return lat.apply(inv, s)


def test_08_GridInTime_the_one_count_on_the_package_net() -> None:
    """GridInTime (old map): the one count s.U + U.K.U/2 (K symmetric) has no first-order change where K U = -s, and
    there it is half of what is read, s.U/2; what A reads of B's is what B reads of A's, s_a.U_b = s_b.U_a; for two the
    count is s_a.U_a/2 + s_b.U_b/2 + (s_a.U_b + s_b.U_a)/2, the pair's part half of each reading.
    Checked on the package's net: K = -(1 - avg)/(pi/2) with avg the mean over the eight links, whose rest is
    gravity.net_green_box (checked too). HOLDS (to rounding)."""
    L = 8
    lat = net.box(L)
    src = np.full(lat.n, -1.0 / lat.n)
    src[lat.origin] += 1.0
    g_box = gravity.net_green_box(L)
    assert np.allclose(g_box - G.net_average(lat, g_box), (alphabet.turn() / 4) * src, atol=1e-10)
    rng = np.random.default_rng(8)
    sa, sb = rng.normal(size=lat.n), rng.normal(size=lat.n)
    sa -= sa.mean()
    sb -= sb.mean()
    ua, ub = _net_solve(lat, sa), _net_solve(lat, sb)
    assert abs(G.net_count(lat, sa, ua) - sa @ ua / 2) < 1e-9
    assert abs(sa @ ub - sb @ ua) < 1e-9
    both = G.net_count(lat, sa + sb, ua + ub)
    assert abs(both - (sa @ ua / 2 + sb @ ub / 2 + (sa @ ub + sb @ ua) / 2)) < 1e-9
    v = rng.normal(size=lat.n)
    assert abs(G.net_count(lat, sa, ua + 1e-3 * v) - G.net_count(lat, sa, ua)) < 1e-4


def test_09_GridInTime_no_sharing_before_the_first_amount_arrives() -> None:
    """GridInTime.no_sharing_before_arrival (old map): if up to tick T what each body reads does not depend on the
    other's place, Delta = 0. With counts one link a step (before the split each body sat at its centre), A at a_i reads
    b_j's clock from t = d_ij on: Delta(T) = 0 for T <= min d_ij, and then (first order)
        Delta(T) = (m_a m_b/2) Sum+- [min(T, d_ij)(1/d^A_ci + 1/d^B_cj) + 2 (T - d_ij)_+/d_ij],
    late Newton's plus a constant (Sum+- 1 = 0). Checked exactly with gravity.clock, and on the walk: the walked states
    bitwise a product until the front from the nearest far place meets the other's light cone (both one link a step),
    then the law above to 11 per cent at T = 600 (the packets spread and fall); against the law read by the walked
    states themselves 3.8 per cent, of second order in the source (1.2 per cent at a quarter of it). HOLDS."""
    pa, pb = (Fr(-7), Fr(-2)), (Fr(2), Fr(7))
    d_min = min(G.distances(pa, pb).values())
    for ticks in range(0, 25):
        delta = G.yardstick(G.arrived_turns(Fr(1), Fr(1), Fr(1, 10 ** 3), pa, pb, ticks))
        assert (delta == 0) == (ticks <= d_min), ticks
    late = 10 ** 6
    first = G.retarded_yardstick(late, Fr(1), pa, pb)
    assert first - G.newton_yardstick(Fr(1), late, G.distances(pa, pb)) == G.retardation_offset(Fr(1), pa, pb)
    lam, ticks = LAM / 4, 2 * TICKS
    run = _walk(lam=lam, ticks=ticks, arrival="one link a step")
    t1 = G.first_tick_apart(PLACES_A, PLACES_B, HALF_WIDTH)
    assert run.product_until == t1, (run.product_until, t1)
    assert float(np.max(run.concurrence[: t1 + 1])) < 1e-6
    law = float(G.retarded_yardstick(ticks, Fr(lam) * M_ANGLE * M_ANGLE, PLACES_A, PLACES_B))
    assert abs(run.yardstick[-1] / law - 1) < 0.15, (run.yardstick[-1], law)
    rest = abs(run.yardstick[-1] / run.law_walked[-1] - 1)
    weak = _walk(lam=lam / 4, ticks=ticks, arrival="one link a step")
    assert rest < 0.05 and abs(weak.yardstick[-1] / weak.law_walked[-1] - 1) < rest / 2
    assert abs(run.yardstick[-1]) < abs(_walk(lam=lam, ticks=ticks).yardstick[-1])


def test_10_GridStep_the_end_piece_on_the_package_net() -> None:
    """GridStep (old map): counts in time U(t+2) + U(t) = 2 avg U(t+1) + 2g s(t+1). A tick's piece
    I(s U1) + (I(U1 avg U1) - I(U1 U2))/(2g) is I(s U1)/2 + (I(U0 U1) - I(U1 U2))/(4g); over T ticks half of what is read
    plus the end piece (I(U0 U1) - I(U_T U_T+1))/(4g); shared half and half between its two ticks a tick's piece is
    exactly half of what is read; with U0 = 0 the end piece is half of the one step past the reading. These need avg to
    be symmetric. Checked on the package's net average (the eight links). HOLDS (to rounding)."""
    L, g, ticks = 6, 0.7, 8
    lat = net.box(L)
    rng = np.random.default_rng(10)
    s = [rng.normal(size=lat.n) for _ in range(ticks + 2)]
    u = G.counts_in_time(lat, np.zeros(lat.n), rng.normal(size=lat.n), s, g, ticks + 2)
    for t in range(ticks):
        u0, u1, u2 = u[t], u[t + 1], u[t + 2]
        assert abs(G.tick_piece(lat, u1, u2, s[t + 1], g) - (s[t + 1] @ u1 / 2 + (u0 @ u1 - u1 @ u2) / (4 * g))) < 1e-9
        assert abs(G.whole_tick_piece(lat, u0, u1, u2, s[t + 1], g) - s[t + 1] @ u1 / 2) < 1e-9
    total = sum(G.tick_piece(lat, u[t + 1], u[t + 2], s[t + 1], g) for t in range(ticks))
    read = sum(s[t + 1] @ u[t + 1] for t in range(ticks))
    end = (u[0] @ u[1] - u[ticks] @ u[ticks + 1]) / (4 * g)
    assert abs(total - (read / 2 + end)) < 1e-8
    assert abs(end - (-(u[ticks] @ u[ticks + 1]) / (4 * g))) < 1e-12


def test_11_GridPaths_the_walk_in_a_given_clock_is_a_sum_over_its_own_paths() -> None:
    """GridPaths (old map): steps taken in turn are a sum over paths of the product of the steps' weights; a step S after
    a turn where the body is weighs a path as under S times the turns it met; with turns exp(-i m u) that is
    exp(-i sum of m u along the path), the reading in full.
    Checked on the walk with a clock N_t(x) that changes from tick to tick: run = sum over paths (exactly); in the coin's
    own labels, (1, 1) turned by exp(-i theta) and (1, -1) by exp(+i theta), a path's weight is its weight in no clock times
    exp(-i sum_t s_t m (N_t - 1)), s_t = +-1 the label it is on. HOLDS, with the label's sign: a path on the mirror label
    reads the clock with the opposite sign."""
    n, steps = 3, 3
    rng = np.random.default_rng(11)
    clocks = [1 - 0.1 * rng.random(n) for _ in range(steps)]
    mats = [G.step_matrix(G.turn_in_clock(M_ANGLE, c)) for c in clocks]
    free = G.step_matrix(np.full(n, M_ANGLE))
    run = mats[2] @ mats[1] @ mats[0]
    for i in range(2 * n):
        for j in range(2 * n):
            assert abs(run[j, i] - G.path_sum(mats, i, j)) < 1e-12
    b = G.sigma_x_basis(n)
    mb = [b.conj().T @ m @ b for m in mats]
    fb = b.conj().T @ free @ b
    label = np.array([1 if k % 2 == 0 else -1 for k in range(2 * n)])
    for i in range(2 * n):
        for p1 in range(2 * n):
            for p2 in range(2 * n):
                for j in range(2 * n):
                    path = (i, p1, p2, j)
                    w = np.prod([mb[t][path[t + 1], path[t]] for t in range(steps)])
                    w0 = np.prod([fb[path[t + 1], path[t]] for t in range(steps)])
                    read = sum(label[path[t]] * M_ANGLE * (clocks[t][path[t] // 2] - 1) for t in range(steps))
                    assert abs(w - w0 * np.exp(-1j * read)) < 1e-12


def test_12_the_line_walk_is_the_package_walk() -> None:
    """The walk on the line is the package's 1D walk: on a ring of n places its phases are +-arccos(cos theta cos k)
    (walk.dirac1d_omega at sin theta), and in a clock N the state of momentum nought turns by exp(-i m N) a tick exactly
    (config walk_turn_in_clock); a packet reads a change of the turn by <sin m cos k / sin w>, 1 at rest."""
    n = 12
    theta = 0.7
    ph = np.sort(np.abs(np.angle(np.linalg.eigvals(G.step_matrix(np.full(n, theta))))))
    T = alphabet.turn()
    want = np.sort([walk.dirac1d_omega(T * q / n, math.sin(theta)) for q in range(n)] * 2)
    assert np.allclose(ph, want, atol=1e-12)
    psi0 = np.ones((2, n), dtype=np.complex128) / math.sqrt(2 * n)
    for n_flat in (1.0, 0.9):
        psi = psi0.copy()
        for _ in range(50):
            psi = G.step(psi[None], np.full((1, n), G.turn_in_clock(M_ANGLE, n_flat)))[0]
        assert np.allclose(psi, np.exp(-1j * M_ANGLE * n_flat * 50) * psi0, atol=1e-12)
    x = np.arange(L_BOX, dtype=np.float64) - L_BOX // 2
    assert abs(G.motion_factor(M_ANGLE, 0.0) - 1.0) < 1e-15
    assert 0.99 < G.packet_motion_factor(G.packet(x, 0.0, HALF_WIDTH), M_ANGLE) < 1.0
    for xi, ni in zip(x[1000:1050], G.clock_on_line(x[1000:1050], 3.0, 0.5)):
        assert abs(ni - float(gravity.clock(Fr(1, 2), Fr(max(abs(xi - 3.0), 1.0))))) < 1e-15


def test_13_beyond_the_rest_rate() -> None:
    """The next orders, each a factor on the rest rate (sympy): a moving body reads its clock by m/gamma, 1 - v^2/2 with
    v = k/m (the walk's cos w = cos m cos k in the far view: the clock on the mass only); the package's isotropic form
    with its ruler, H = N sqrt(m^2 + p^2/psi^4), gives 1 + 3 v^2/2; the clock's second order (1 - N)/(2u) at u = M/(2d):
    1 - M/(2d); both in full: 2."""
    c = G.corrections()
    k, m, M, d = sp.symbols("k m M d", positive=True)
    assert sp.simplify(c["motion"] - (1 - (k / m) ** 2 / 2)) == 0
    assert sp.simplify(c["isotropic_motion"] - (1 + sp.Rational(3, 2) * (k / m) ** 2)) == 0
    assert sp.simplify(c["clock"] - (1 - M / (2 * d))) == 0
    assert c["both_in_full"] == 2


def test_14_the_rule_lives_in_config() -> None:
    """QUA-038 (old map), each possibility carries its own counts, is the Setting turn_inside_each_possibility of kind
    interpretation with its price; the turn m N is the ansatz walk_turn_in_clock (a put-in until 16 Dec: it reaches
    Bose et al.'s Newtonian phase)."""
    s = config.setting("turn_inside_each_possibility")
    assert s.kind == "interpretation" and s.value == "each possibility" and "QUA-038" in s.meaning
    t = config.setting("walk_turn_in_clock")
    assert t.kind == "ansatz" and t.value == "m N"
    for name in ("turn_inside_each_possibility", "walk_turn_in_clock"):
        assert config.PRICES[name].number == "switch"
    with config.override(turn_inside_each_possibility="as read"):
        r = G.walk_pair(M_ANGLE, M_ANGLE, LAM, PLACES_A, PLACES_B, HALF_WIDTH, D // 4, L_BOX)
        assert r.product_until == D // 4


def main() -> int:
    for name, fn in sorted((n, f) for n, f in globals().items() if n.startswith("test_")):
        t0 = time.time()
        fn()
        print(f"ok  {name}  ({time.time() - t0:.1f} s)")
    return 0


if __name__ == "__main__":
    sys.exit(main())

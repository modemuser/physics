"""The anomalous magnetic moment on the signed histories (run 2591; physics.observer.particles.anomalous_moment).

The constructions were fixed here and in the run's lab notes before any comparison with Schwinger's alpha/(2 pi): the
line a charged lepton root ticking with the lifted tick; an external field inserted at one tick, as the charge Q or as
the turn J (the screen's turn, or E9's theta); g = g_Dirac x the loop's change of the turn's coupling over the charge's;
the photon either as its Cartan element (keeps the root) or as its twelve roots (six chronon pairs) standing as corners.
Exploring: a match is a guide; a target the package does not reach is a test that states it, marked an expected
failure (rule 14)."""
from __future__ import annotations

import math
import sys
from fractions import Fraction
from functools import lru_cache

import numpy as np

from physics.math import alphabet
from physics.data import codata
from physics.math.e8 import INDEX, ROOTS
from physics.observer.light import light_charge
from physics.machine.tick import DAY
from physics.observer.particles import anomalous_moment as A
from physics.modem.screen import feynman
from physics.tests.targets import expected_failure, run_module
from physics.modem.projection.reading_point import reading_point


# ------------------------------------------------------------------------------------------------ the constructions

def test_the_dirac_table_gives_g_two() -> None:
    """At zero corners: the walk's Gordon split, sum x x j = 2 S / tan m, is g = 2 (modem.translation.walk_spin, run 2573).
    tolerance: 1e-5 bounds the central finite-difference error from walk_spin.link_current_moment (fd_step = 1e-4, h = 1e-6)."""
    for m in (0.1, 0.3, 0.6):
        assert abs(A.dirac_g(m) - 2) < 10 ** -5


def test_the_lines_are_the_charged_leptons_and_return_after_a_day() -> None:
    """Five right singlets e and ten L of charge -1; each comes back to itself after a day with no corner, sign +1
    (the lifted tick has order 30)."""
    lines = A.lines()
    assert len(lines["e"]) == 5 and len(lines["L"]) == 10
    for a in lines["e"] + lines["L"]:
        assert light_charge(a) == -1
        assert feynman.returns(a, A.photon_corners(), DAY, 0)[DAY, 0] == 1


def test_the_photon_is_six_chronon_pairs_closed_under_the_tick() -> None:
    """Twelve roots, +-chi_1..+-chi_5 and +-u2; the tick maps the set to itself; their Cartan weights give the charge
    on all 240 roots."""
    ph = A.photon_roots()
    assert len(ph) == 12 and len(set(ph)) == 12
    assert {tuple(-x for x in b) for b in ph} == set(ph)
    perm = feynman.tick_perm()
    assert {ROOTS[perm[INDEX[b]]] for b in ph} == set(ph)
    for a in ROOTS:
        assert sum(w * A.inner_frac(b, a) for b, w in A.photon_weights().items()) == light_charge(a)


def test_the_insertion_with_one_is_the_return_times_the_day() -> None:
    """With X = 1 the insertion amplitude is N times feynman's return amplitude, order by order, for every e and L line
    (the matrix power and the histories agree)."""
    M = A.photon_corners()
    one = {r: Fraction(1) for r in ROOTS}
    for name, ns in (("e", (5, DAY)), ("L", (10, DAY))):
        for a in A.lines()[name]:
            for n in ns:
                ins = A.insertion(a, M, n, 4, one)
                ret = feynman.returns(a, M, n, 4)[n]
                assert [ins[k] for k in range(5)] == [n * int(ret[k]) for k in range(5)]


def test_the_turn_is_the_same_on_every_tick_of_a_line() -> None:
    """The screen's turn of a lepton root is a property of its orbit: -1/10 on every e, -1/8 on five L(-1) and -17/40
    on the other five."""
    perm = feynman.tick_perm()
    for name, js in (("e", {Fraction(-1, 10): 5}), ("L", {Fraction(-1, 8): 5, Fraction(-17, 40): 5})):
        found: dict[Fraction, int] = {}
        for a in A.lines()[name]:
            i, seen = INDEX[a], set()
            for _ in range(DAY):
                seen.add(A.turn(ROOTS[i]))
                i = perm[i]
            assert len(seen) == 1
            j = seen.pop()
            found[j] = found.get(j, 0) + 1
        assert found == js


def test_a_photon_that_keeps_the_root_gives_no_anomaly() -> None:
    """(P1) The Cartan photon multiplies the line by its charge and keeps the root: its corners factor out of both
    insertions, so a = 0 at every order, exactly, on every e and L line for both turns."""
    M = A.cartan_corners()
    for name in ("e", "L"):
        for a in A.lines()[name]:
            for turn in (A.turn, A.theta_turn):
                s = A.anomaly_series(a, M, DAY, 4, turn)
                assert s is not None
                assert s == [0] * 5


# ------------------------------------------------------------------- what was found (written after computing)

@lru_cache(maxsize=None)
def _series(name: str, n_ticks: int, turn, k_max: int = 4) -> list[list[Fraction]]:
    return A.anomaly_by_line(A.photon_corners(), n_ticks, k_max, turn)[name]


def test_odd_orders_vanish_and_one_loop_does_not_depend_on_the_window() -> None:
    """(P2) Every photon root moves the charge by one: odd orders are zero. The one-loop term a_2 is the same for a
    window of an hour, two hours, a day and two days: the loop is a constant, not a rate (prediction 5 failed)."""
    e = A.lines()["e"][0]
    for n in (10, 20, DAY, 2 * DAY):
        s = A.anomaly_series(e, A.photon_corners(), n, 3, A.theta_turn)
        assert s == [0, 0, Fraction(8, 5), 0]
    for n in (DAY, 2 * DAY):
        for turn in (A.turn, A.theta_turn):
            for name in ("e", "L"):
                assert all(s[1] == 0 and s[3] == 0 for s in _series(name, n, turn))


def test_one_loop_with_thetas_turn_is_the_same_for_every_family() -> None:
    """With E9's theta as the turn, a_2 = 8/5 on all five e and -18/5 on all ten L(-1): the one-loop moment is the
    same for every family, as Schwinger's term is the same for the electron and the muon. With the screen's turn it is
    not: 17, 9, 17, 11, 11 on the five e."""
    for n in (DAY, 2 * DAY):
        assert [s[2] for s in _series("e", n, A.theta_turn)] == [Fraction(8, 5)] * 5
        assert [s[2] for s in _series("L", n, A.theta_turn)] == [Fraction(-18, 5)] * 10
        assert [s[2] for s in _series("e", n, A.turn)] == [17, 9, 17, 11, 11]


def test_two_loops() -> None:
    """a_4 with theta's turn on the five e: -196/25, -227/50, -17/50, -246/25, -296/25, the same over one, two and four
    days (converged), all negative; on L(-1) it grows by -72 a day (a rate); with the screen's turn on e it changes
    with the window too."""
    e4 = [Fraction(-196, 25), Fraction(-227, 50), Fraction(-17, 50), Fraction(-246, 25), Fraction(-296, 25)]
    assert all(v < 0 for v in e4)
    for n in (DAY, 2 * DAY):
        assert [s[4] for s in _series("e", n, A.theta_turn)] == e4
    assert [A.anomaly_series(a, A.photon_corners(), 4 * DAY, 4, A.theta_turn)[4] for a in A.lines()["e"]] == e4
    L = A.lines()["L"][0]
    l4 = [A.anomaly_series(L, A.photon_corners(), n * DAY, 4, A.theta_turn)[4] for n in (1, 2, 3, 4)]
    assert [b - a for a, b in zip(l4, l4[1:])] == [-72] * 3
    assert _series("e", DAY, A.turn)[0][4] != _series("e", 2 * DAY, A.turn)[0][4]


def test_the_one_loop_coefficient_on_the_discrete_day() -> None:
    """With alpha = g_c^2 the one-loop coefficient on the discrete day is 8/5 (theta's turn, e): in units of
    Schwinger's 1/(2 pi), 16 pi/5 = 10.05; with the screen's turn the mean over the five e is 13, 2 pi 13 = 81.7. The 8/5
    is rational: the sum over a finite day supplies no pi. (Facts of the package; Schwinger's coefficient and the
    measured anomalies are the targets at the end of this module.)"""
    T = alphabet.turn()                                  # 2 pi, the full turn
    assert [s[2] for s in _series("e", DAY, A.theta_turn)] == [Fraction(8, 5)] * 5
    assert math.isclose(float(Fraction(8, 5)) * T, 10.05, abs_tol=10 ** -2)
    assert np.mean([float(s[2]) for s in _series("e", DAY, A.turn)]) == 13
    assert math.isclose(13 * T, 81.7, abs_tol=10 ** -1)


def test_against_petermann_the_sign_holds() -> None:
    """The second coefficient, of alpha^2, is Petermann and Sommerfield's (1957) closed form
    (197/144 + pi^2/12 - (pi^2/2) ln 2 + (3/4) zeta(3))/pi^2 = -0.328479/pi^2; the machine's a_4 with theta's turn on e
    is negative on all five families: the sign holds. (Its size is the target at the end of this module.)
    tolerance: rel_tol=1e-12 is floating-point equivalence between the closed form _petermann() and config.get("lamb_two_loop_moment") / pi^2 (pending a physics.data.published entry so _petermann() can be retired)."""
    from physics import config
    assert math.isclose(_petermann(), -0.033282, abs_tol=10 ** -6)
    assert math.isclose(_petermann(), config.get("lamb_two_loop_moment") / alphabet.half_turn() ** 2, rel_tol=1e-12)
    assert config.get("lamb_two_loop_moment") < 0
    assert all(float(s[4]) < 0 for s in _series("e", DAY, A.theta_turn))


def test_what_the_matrix_power_collapses() -> None:
    """Single histories over a day with k corners of the photon's roots, k = 0..6: returning to the electron root
    1, 0, 1740, 0, 548100, 0, 66502800; ending anywhere 1, 120, 3480, 129920, 1753920, 36481536, 304012800 (times the
    day's 30 insertion ticks for the vertex). The matrix power does it in 2 x 30 x (k + 1) products of a 240-vector:
    300 through k = 4."""
    ret, every = A.history_counts(A.lines()["e"][0], DAY, 6)
    assert ret == [1, 0, 1740, 0, 548100, 0, 66502800]
    assert every == [1, 120, 3480, 129920, 1753920, 36481536, 304012800]
    retL, _ = A.history_counts(A.lines()["L"][0], DAY, 6)
    assert retL == [1, 0, 1740, 0, 931770, 0, 219696750]
    assert A.matrix_products(DAY, 4) == 300


# ------------------------------------------- run 2592: the window, the coupling's normalisation, the modem's read-out

def test_each_line_comes_back_after_its_own_period() -> None:
    """The tick carries an e root round an orbit of five roots and back with the sign -1 (S^5 E_a = -E_a); an L(-1)
    root round ten, sign +1. The tree of the insertion is non-zero only on whole periods of the line."""
    for name, period in (("e", (5, -1)), ("L", (10, 1))):
        for a in A.lines()[name]:
            assert A.return_period(a) == period


def test_one_loop_belongs_to_the_lines_period_not_to_the_day() -> None:
    """(Q1) a_2(N) exists only where the line comes back (N a multiple of 5 on e, of 10 on L) and there it does not
    move: 8/5 on e and -18/5 on L with theta's turn at every such N up to ten days, so a_2(N)/N -> 0: a constant of the
    loop, set by the line's own period (5 ticks on e, a sixth of the day), not by the day. The screen's turn on e is
    not a constant of the window: 17 at even multiples of five, -4 at odd ones (the return's sign -1)."""
    e, L = A.lines()["e"][0], A.lines()["L"][0]
    sweep = A.window_sweep(e, range(1, 2 * DAY + 1), A.theta_turn)
    assert {n for n, v in sweep.items() if v is not None} == set(range(5, 2 * DAY + 1, 5))
    assert {v for v in sweep.values() if v is not None} == {Fraction(8, 5)}
    assert A.window_sweep(e, [10 * DAY], A.theta_turn) == {10 * DAY: Fraction(8, 5)}
    sweep_L = A.window_sweep(L, range(1, 2 * DAY + 1), A.theta_turn)
    assert {n for n, v in sweep_L.items() if v is not None} == set(range(10, 2 * DAY + 1, 10))
    assert {v for v in sweep_L.values() if v is not None} == {Fraction(-18, 5)}
    screen = A.window_sweep(e, range(5, 2 * DAY + 1, 5), A.turn)
    assert {(n // 5) % 2: v for n, v in screen.items()} == {0: 17, 1: -4}


def test_the_coupling_is_not_fixed_by_the_structure() -> None:
    """(Q2) Three readings of the corner amplitude g_c against alpha, none forced (no computation joins a corner of
    the photon's roots to the Coulomb law): Gaussian e^2 = alpha (as observer.light.kernel writes V -> alpha/r); the walk's own
    kernel, V = q q (pi alpha) K_walk with K_walk -> 1/(pi r) over four poles (g_c^2 = pi alpha); Heaviside-Lorentz
    e^2 = 4 pi alpha at one pole. Every reading with a pi moves the one-loop coefficient AWAY from Schwinger's:
    8/5 alpha is 16 pi/5 = 10.05 times 1/(2 pi); 8 pi/5 alpha is 16 pi^2/5 = 31.6 times; 32 pi/5 alpha 64 pi^2/5 = 126."""
    readings = A.coupling_readings()
    assert readings == {"gaussian": (Fraction(1), 0), "walk kernel": (Fraction(1), 1),
                        "heaviside-lorentz": (Fraction(4), 1)}
    a2 = Fraction(8, 5)
    T = alphabet.turn()
    h = T / 2                                            # pi, the half turn
    times = {k: A.one_loop_per_alpha(a2, k) * T for k in readings}
    assert math.isclose(times["gaussian"], 16 * h / 5)
    assert math.isclose(times["walk kernel"], 16 * h ** 2 / 5)
    assert math.isclose(times["heaviside-lorentz"], 64 * h ** 2 / 5)
    assert min(times.values()) == times["gaussian"]


def test_the_steady_part_of_a_turn_is_a_multiple_of_the_charge() -> None:
    """Averaged over the tick's orbit, theta's turn is -1/10 of the averaged charge on all 240 roots (the tick fixes one
    direction of the Cartan); the screen's turn is already steady. So the steady part of the insertion gives no anomaly:
    the moment comes from the part of the turn that turns with the tick."""
    J, Q = A.steady_part(A.theta_turn), A.steady_part(A.charge)
    assert all(J[r] == Fraction(-1, 10) * Q[r] for r in ROOTS)
    assert A.steady_part(A.turn) == {r: A.turn(r) for r in ROOTS}


def test_the_modems_read_out_keeps_the_tree_and_the_odd_orders() -> None:
    """(Q3) The insertion read at a continuous phase: S^u = sum_j P_j e^(2 pi i j u/30), j the principal angle, and
    over one tick X_bar = int_0^1 S^-u X S^u du = D + (30/(2 pi)) Y. At every return window the tree is the discrete
    one (a full period integrates a trigonometric polynomial exactly) and the order g_c is zero."""
    for name, n in (("e", 5), ("e", DAY), ("L", 10)):
        a = A.lines()[name][0]
        for X in (A.theta_turn, A.charge):
            steady, turning = A.insertion_modem(a, A.photon_corners(), n, 2, X, nyquist=1)
            assert steady[0] == A.insertion(a, A.photon_corners(), n, 0, X)[0]
            assert A.cyclo_is_zero(turning[0]) and A.cyclo_is_zero(turning[1]) and steady[1] == 0


def test_the_modems_read_out_has_schwingers_one_over_two_pi_with_coefficient_8_46() -> None:
    """(Q3) With theta's turn, on all five e and for either reading of the tick's eigenvalue -1 (Nyquist j = +-15):
    a_2 = (1/(2 pi)) (2/3)(11 phi - 7) sqrt(3 - phi), exactly: the steady part gives 0 and the turning part y is the
    number of Q(zeta_60) y = (2/3)(11 phi - 7) sqrt(3 - phi)/30 with phi = 2 cos(pi/5), sqrt(3 - phi) = 2 sin(pi/5).
    The 1/(2 pi) of Schwinger's term is the read-out's own; its coefficient is 8.4628 where Schwinger has 1 (the discrete
    day gave 10.05): a_2 = 1.3469 against 8/5. The same at windows of 5, 10 and 30 ticks."""
    z = A.cyclo_zeta_power
    phi = A.cyclo_add(z(6), z(-6))                                         # 2 cos(pi/5)
    root = A.cyclo_mul(z(DAY + DAY // 2), A.cyclo_add(z(6), A.cyclo_scale(z(-6), -1)))   # -i (z^6 - z^-6) = 2 sin(pi/5)
    closed = A.cyclo_scale(A.cyclo_mul(A.cyclo_add(A.cyclo_scale(phi, 11), A.cyclo_scale(z(0), -7)), root),
                           Fraction(2, 3 * DAY))
    for a in A.lines()["e"]:
        for nyq in (1, -1):
            r, y = A.one_loop_modem(a, DAY, A.theta_turn, nyquist=nyq)
            assert r == 0 and A.cyclo_is_zero(A.cyclo_add(y, A.cyclo_scale(closed, -1)))
    for n in (5, 10):
        r, y = A.one_loop_modem(A.lines()["e"][0], n, A.theta_turn)
        assert r == 0 and A.cyclo_is_zero(A.cyclo_add(y, A.cyclo_scale(closed, -1)))
    coefficient = DAY * A.cyclo_value(closed)                             # a_2 = coefficient/(2 pi)
    g = (1 + math.sqrt(5)) / 2
    assert math.isclose(coefficient.real, 2 / 3 * (11 * g - 7) * math.sqrt(3 - g)) and abs(coefficient.imag) < 10 ** -12
    assert math.isclose(coefficient.real, 8.4628, abs_tol=10 ** -4)
    assert math.isclose(A.one_loop_modem_value(A.lines()["e"][0], DAY, A.theta_turn).real, 1.3469, abs_tol=10 ** -4)


def test_the_modems_read_out_on_the_left_lines_and_the_screens_turn() -> None:
    """(Q3) On the ten L(-1) the read-out is not settled: the tick's eigenvalue -1 has no principal angle, and the two
    readings (+15, -15) give complex conjugate a_2 (imaginary parts up to 0.27); the real part, the same in both, takes
    four values 1.94, 2.02, 2.27, 2.93 (not family-blind). The screen's turn is steady on every orbit, so Y = 0 and the
    read-out changes nothing: 17, 9, 17, 11, 11 on the five e as in the discrete day."""
    reals = set()
    for a in A.lines()["L"]:
        v1 = A.one_loop_modem_value(a, 10, A.theta_turn, nyquist=1)
        v2 = A.one_loop_modem_value(a, 10, A.theta_turn, nyquist=-1)
        assert math.isclose(v1.real, v2.real) and math.isclose(v1.imag, -v2.imag, abs_tol=10 ** -12)
        assert abs(v1.imag) < 0.28
        reals.add(round(v1.real, 2))
    assert reals == {1.94, 2.02, 2.27, 2.93}
    for a, s in zip(A.lines()["e"], (17, 9, 17, 11, 11)):
        r, y = A.one_loop_modem(a, DAY, A.turn)
        assert r == s and A.cyclo_is_zero(y)


def test_gravitys_full_turn_on_the_electrons_line_moves_only_the_coupling() -> None:
    """(Run 2763) Run 2760's screening, 1/alpha -> 1/alpha - S with S = 2/3 over one full turn (config
    gravity_full_turn), read on the electron's loop: the series in alpha keeps a_2 and adds S a_2 to the coefficient of
    alpha^2 (screened_series), exactly, on the discrete day's five e. With Schwinger's a_2 = 1/(2 pi) the turn's share
    of the alpha^2 coefficient is S/(2 pi) = 1/(3 pi), i.e. pi/3 in units of (alpha/pi)^2 (Petermann's place; the
    comparison is the target below)."""
    from physics import config
    S = A.full_turn_shift()
    assert math.isclose(S, 2 / 3)
    third = Fraction(2, 3)
    expected_s = Fraction(config.get("gravity_full_turn") / (3 * alphabet.half_turn())).limit_denominator(10 ** 6)
    assert math.isclose(S, float(expected_s), rel_tol=1e-12)
    shift = Fraction(S).limit_denominator(10 ** 6)
    assert shift == expected_s == third
    for s in _series("e", DAY, A.theta_turn):
        c = A.screened_series(s, shift)
        assert c[:4] == s[:4] and c[4] == s[4] + shift * s[2]
    h = alphabet.half_turn()                             # pi
    assert math.isclose(S / alphabet.turn() * h ** 2, h / 3)


def test_photon_split_and_cartan_weights_at_one_loop() -> None:
    """(Run 2764) Splitting the photon's 12 roots into 10 +-chi_i and 2 +-u2, and weighting corners by photon_weights()
    (+-1/12 on +-chi_i, +-1/4 on +-u2): +-u2 gives 0 identically on BOTH e and L(-1) (on e because <e, +-u2> = 0, on
    L(-1) because L0 + u2 lies on L0's own tick orbit so sJ[2]/sJ[0] = sQ[2]/sQ[0] = 5 and y = 0); on L(-1),
    cartan_signed breaks the order-g_c turning cancellation (None). Every Cartan-weighted variant rescales e by a
    rational factor (-1/144, 1/144, 1/36, 1/192 with |h_Q|^2 = 4/3, 1/28 with sum w_b^2 = 7/36) and keeps the
    algebraic factor (11 phi - 7) sqrt(3 - phi)."""
    e0, L0 = A.lines()["e"][0], A.lines()["L"][0]
    split_e = A.one_loop_photon_split(e0, DAY)
    assert split_e["ten_chi"] == split_e["unit_12"]
    assert split_e["two_u2"][0] == 0 and A.cyclo_is_zero(split_e["two_u2"][1])
    split_L = A.one_loop_photon_split(L0, 10)
    assert split_L["ten_chi"] == split_L["unit_12"]
    assert split_L["two_u2"][0] == 0 and A.cyclo_is_zero(split_L["two_u2"][1])
    assert split_L["cartan_signed"] is None

    r0, y0 = split_e["unit_12"]
    assert r0 == 0
    for key, fac in (("cartan_signed", Fraction(-1, 144)),
                     ("cartan_magnitude", Fraction(1, 144)),
                     ("cartan_unhalved_magnitude", Fraction(1, 36)),
                     ("cartan_over_hQ2", Fraction(1, 192)),
                     ("cartan_over_sum_w2", Fraction(1, 28))):
        rk, yk = split_e[key]
        assert rk == 0
        assert yk == A.cyclo_scale(y0, fac)


def test_one_loop_by_corner_separation_generates_the_golden_factor() -> None:
    """(Run 2764) On e, every 1-corner intermediate root chi_j - chi_i lies in one of two 5-root orbits of A_4 = V_5:
    nearest-neighbour chronons (step_1, d = +-1 mod 5) or next-nearest-neighbour (step_2, d = +-2 mod 5). Their exact
    Q(zeta_60) contributions are equal (half of y each) and sum to y of one_loop_modem."""
    e0 = A.lines()["e"][0]
    _, y0 = A.one_loop_modem(e0, DAY, A.theta_turn)
    sep = A.one_loop_by_corner_separation(e0, DAY)
    assert sep["step_1"] == sep["step_2"] == A.cyclo_scale(y0, Fraction(1, 2))
    assert A.cyclo_add(sep["step_1"], sep["step_2"]) == y0
    assert A.golden_sine_decomposition(A.cyclo_scale(y0, DAY)) == (
        Fraction(0), Fraction(0), Fraction(-14, 3), Fraction(22, 3))


def test_turn_normalization_and_wards_identity_at_one_loop() -> None:
    """(Run 2764) Exact decomposition of one_loop_modem into J and Q numerators, tree denominators, and corner
    partitions: sJ[0] = (-1/10) sQ[0] (scaling yJ[2] by -10 relative to sQ[0]), yQ[2] = 0 on both e and L(-1),
    sQ[2]/sQ[0] != R^(2)/R^(0) (intermediate neutral ring roots drop ticks from A_Q^(2)), and yJ[2] splits exactly
    into -1/4 external legs + 5/4 vertex on e."""
    e0, L0 = A.lines()["e"][0], A.lines()["L"][0]
    d_e = A.one_loop_turn_and_ward_split(e0, DAY)
    assert d_e["sQ0"] == -DAY and d_e["sJ0"] == Fraction(DAY, 10)
    assert d_e["tree_ratio"] == Fraction(-1, 10)
    assert A.cyclo_is_zero(d_e["yQ2"])
    assert d_e["r"] == 0
    assert d_e["sQ2"] / d_e["sQ0"] != d_e["return_ratio"]
    assert d_e["yJ_external"] == A.cyclo_scale(d_e["yJ2"], Fraction(-1, 4))
    assert d_e["yJ_vertex"] == A.cyclo_scale(d_e["yJ2"], Fraction(5, 4))
    assert A.cyclo_add(d_e["yJ_external"], d_e["yJ_vertex"]) == d_e["yJ2"]
    assert d_e["yJ_over_sJ0"] == A.cyclo_scale(d_e["yJ_over_neg_sQ0"], 10)
    assert A.golden_sine_decomposition(A.cyclo_scale(d_e["yJ_over_neg_sQ0"], DAY)) == (
        Fraction(0), Fraction(0), Fraction(-7, 15), Fraction(11, 15))

    d_L = A.one_loop_turn_and_ward_split(L0, 10)
    assert A.cyclo_is_zero(d_L["yQ2"])
    assert d_L["sQ2"] / d_L["sQ0"] != d_L["return_ratio"]


def test_modem_read_out_variants_at_one_loop() -> None:
    """(Run 2764) Placement and integration-window variants of insertion_modem on e: X_bar S (after_tick) differs from
    S X_bar (before_tick) because of the corner on the insertion's own tick, giving -(2/3)(9 phi + 2) sqrt(3 - phi);
    integrating over the return period p = 5 or DAY = 30 kills all turning modes (y = 0); symmetric placement
    u in [-1/2, 1/2] gives (2/15)(51 phi - 26) sqrt(3 - phi), still in Q(phi) sqrt(3 - phi) and not 1/(2 pi)."""
    e0 = A.lines()["e"][0]
    v = A.one_loop_modem_variants(e0, DAY)
    assert v["before_tick"] == A.one_loop_modem(e0, DAY, A.theta_turn)
    assert A.golden_sine_decomposition(A.cyclo_scale(v["after_tick"][1], DAY)) == (
        Fraction(0), Fraction(0), Fraction(-4, 3), Fraction(-6))
    assert v["period_average"] == (Fraction(0), A.cyclo_scale(A.cyclo_zeta_power(0), 0))
    assert v["day_average"] == v["period_average"]
    r_sym, y_sym = v["symmetric_tick"]
    assert r_sym == 0
    assert A.golden_sine_decomposition(A.cyclo_scale(y_sym, DAY)) == (
        Fraction(0), Fraction(0), Fraction(-52, 15), Fraction(34, 5))


def test_orbit_block_turning_operator_matches_direct_sum() -> None:
    """Guard: the tick orbits partition all 240 roots; orbit-reduced insertion_modem (using signed permutations and
    skipping orbit-constant observables) matches the direct dense matrix-power sum identically (exact Fraction and
    Cyclo equality) on e[0] (n=5), L[0] (n=10), nyquist in (1, -1), for theta_turn, charge, and turn; and any
    orbit-constant observable (turn) has identically zero turning part."""
    orbits = A._tick_orbits()
    assert sorted(i for o in orbits for i in o) == list(range(len(ROOTS)))
    M = A.photon_corners()
    e0, L0 = A.lines()["e"][0], A.lines()["L"][0]
    for start, n in ((e0, 5), (L0, 10)):
        for nyq in (1, -1):
            for obs in (A.theta_turn, A.charge, A.turn):
                got = A.insertion_modem(start, M, n, 2, obs, nyquist=nyq)
                ref = A._insertion_modem_direct(start, M, n, 2, obs, nyquist=nyq)
                assert got == ref, (start, n, nyq, obs.__name__)
                if obs is A.turn:
                    assert all(A.cyclo_is_zero(c) for c in got[1])


# ---------------------------------------------------------------------------------------------------- the targets

def _petermann() -> float:
    """Petermann's and Sommerfield's coefficient of (alpha/pi)^2, divided by pi^2: the coefficient of alpha^2"""
    from scipy.special import zeta
    zeta3 = float(zeta(3))
    return (Fraction(197, 144) + math.pi ** 2 / 12 - math.pi ** 2 / 2 * math.log(2) + 0.75 * zeta3) / math.pi ** 2  # the paper's pi


def _alpha() -> float:
    return codata.value("fine-structure constant")[0]


def _modem_a_e() -> float:
    return A.one_loop_modem_value(A.lines()["e"][0], DAY, A.theta_turn).real * _alpha()


def _two_loops(alpha: float) -> list[float]:
    return [A.anomaly(alpha, s) for s in _series("e", DAY, A.theta_turn)]


def _times(values: list[float], measured: float) -> str:
    r = [v / measured for v in values]
    return f"{min(r):.2f} to {max(r):.2f} times" if len(r) > 1 else f"{r[0]:.2f} times"


def _a_e_reason() -> str:
    from physics.modem.modulation.tick_laws import fine_structure
    a_e = codata.value("electron mag. mom. anomaly")[0]
    return (f"through the modem's read-out at one loop {_times([_modem_a_e()], a_e)} the measured anomaly; through two "
            f"loops on the discrete day {_times(_two_loops(_alpha()), a_e)} on the five e "
            f"({_times(_two_loops(float(fine_structure(reading_point()))), a_e)} with the hinge's 1/128)")


def _a_mu_reason() -> str:
    a_mu = codata.value("muon mag. mom. anomaly")[0]
    return (f"the discrete day's two loops on the five e give {_times(_two_loops(_alpha()), a_mu)} the muon's "
            f"measured anomaly; no line of the muon's own")


def _one_loop_reason() -> str:
    return (f"the modem's read-out gives "
            f"{A.one_loop_modem_value(A.lines()['e'][0], DAY, A.theta_turn).real * alphabet.turn():.4f}/(2 pi) "
            f"= (2/3)(11 phi - 7) sqrt(3 - phi)/(2 pi) (discrete day 8/5 = {float(Fraction(8, 5)) * alphabet.turn():.2f}/(2 pi)): "
            f"factor -10 from sJ[0] = (-1/10) sQ[0] times V_5 chronon-loop factor (11 phi - 7) sqrt(3 - phi)/15 = 0.8463; "
            f"no photon weight, read-out placement, or coupling reading gives 1")


@expected_failure(_one_loop_reason)
def test_target_the_one_loop_coefficient_is_schwingers() -> None:
    """Target (Schwinger 1948): the one-loop anomalous moment from the package is alpha/(2 pi), the coefficient 1/(2 pi)
    on every charged lepton.
    tolerance: rel_tol=1e-9 is numerical precision for comparing against the exact analytical coefficient 1/(2 pi)."""
    a2 = A.one_loop_modem_value(A.lines()["e"][0], DAY, A.theta_turn).real
    assert math.isclose(a2, 1 / alphabet.turn(), rel_tol=10 ** -9), a2


def _two_loop_reason() -> str:
    return (f"a_4 with theta's turn on the five e is negative (the sign holds) and "
            f"{min(float(s[4]) / _petermann() for s in _series('e', DAY, A.theta_turn)):.1f} to "
            f"{max(float(s[4]) / _petermann() for s in _series('e', DAY, A.theta_turn)):.0f} times Petermann's")


@expected_failure(_two_loop_reason)
def test_target_the_two_loop_coefficient_is_petermanns() -> None:
    """Target (Petermann, Sommerfield 1957): the package's coefficient of alpha^2 in the electron's anomaly is
    (197/144 + pi^2/12 - (pi^2/2) ln 2 + (3/4) zeta(3))/pi^2.
    tolerance: rel_tol=1e-6 is numerical comparison precision for the analytical closed form (pending a physics.data.published entry so _petermann() can be replaced)."""
    a4 = float(_series("e", DAY, A.theta_turn)[0][4])
    assert math.isclose(a4, _petermann(), rel_tol=10 ** -6), a4


@expected_failure(_a_e_reason)
def test_target_the_electron_anomaly_is_codatas() -> None:
    """Target (CODATA 2022): the electron's anomalous magnetic moment from the package (one loop through the modem's
    read-out, the measured alpha put in) is CODATA's within its standard uncertainty."""
    a_e, s, _ = codata.value("electron mag. mom. anomaly")
    assert abs(_modem_a_e() - a_e) <= s, _modem_a_e()


@expected_failure(_a_mu_reason)
def test_target_the_muon_anomaly_is_codatas() -> None:
    """Target (CODATA 2022): the muon's anomalous magnetic moment from the package is CODATA's within its standard
    uncertainty (today the discrete day's series on the electron's first line, summed at the measured alpha: no line
    of the muon's own)."""
    a_mu, s, _ = codata.value("muon mag. mom. anomaly")
    ours = A.anomaly(_alpha(), _series("e", DAY, A.theta_turn)[0])
    assert abs(ours - a_mu) <= s, ours


def _full_turn_reason() -> str:
    from physics.tests.observer.atoms.test_alpha_from_the_hinge import _pairs_and_scales
    pairs, m = _pairs_and_scales()
    a_e = codata.value("electron mag. mom. anomaly")[0]
    turned = A.electron_anomaly_read_through_the_screening(reading_point(), m["Z"], pairs, m["W"])
    plain = A.electron_anomaly_read_through_the_screening(reading_point(), m["Z"], pairs, m["W"], full_turn=False)
    h = alphabet.half_turn()
    return (f"the modem's one loop read with the full turn's coupling gives {turned:.5e}, {turned / a_e:.3f} times the "
            f"measured ({plain / a_e:.3f} times with the package's alpha(0) unturned): the coefficient 8.4628/(2 pi) "
            f"dominates; the turn moves alpha up by {(turned / plain - 1) * 100:.2f} per cent, "
            f"and adds pi/3 = {h / 3:.3f} to the coefficient of (alpha/pi)^2, against Petermann's {_petermann() * h ** 2:.3f}")


@expected_failure(_full_turn_reason)
def test_target_the_electron_anomaly_through_gravitys_full_turn_is_codatas() -> None:
    """Target (CODATA): the electron's anomalous magnetic moment from the package alone, one loop through the modem's
    read-out with the coupling the package reads as gravity's (run 2760: the hinge's 1/128 read down to 1/alpha(0) by
    the modem's screening, then one full turn of unit charge, 1/alpha(0) - 2/3), is CODATA's within its standard
    uncertainty: the full turn's independent second target."""
    from physics.tests.observer.atoms.test_alpha_from_the_hinge import _pairs_and_scales
    pairs, m = _pairs_and_scales()
    a_e, s, _ = codata.value("electron mag. mom. anomaly")
    ours = A.electron_anomaly_read_through_the_screening(reading_point(), m["Z"], pairs, m["W"])
    assert abs(ours - a_e) <= s, ours


def main() -> int:
    return run_module(globals())


if __name__ == "__main__":
    sys.exit(main())

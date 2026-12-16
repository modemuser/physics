"""The quantum of action, hbar, across the storeys, the holon, the modem and the views (run 2533).

hbar is the exchange rate between a phase and an action (energy x time, momentum x length). An action is a whole
number of quanta where something turns and comes back: over one closed period every mode turns a whole number of full
turns, h = 2 pi hbar each (Bohr and Sommerfeld). So each test asks where a period closes and whether the action over it
is whole; where nothing closes, hbar cannot be read as a quantum (E10, E16).

Run: PYTHONPATH=. python -m physics.tests.modem.translation.test_action
"""
from __future__ import annotations

import math
import sys
from fractions import Fraction

import numpy as np

from physics.math import alphabet, e8
from physics.data import codata
from physics.math.alphabet import BETH, DALETH, GIMEL
from physics.math.e8 import series as S
from physics.modem.screen import reflect
from physics.machine import tick
from physics.math.e8 import orbits
from physics.modem import readout
from physics.modem.translation import action as A
from physics.modem import modulation
from physics.modem.modulation import tick_laws
from physics.observer.quantum import walk


# ---- the storeys below the holon: the clock of E_n turns whole turns a period -----------------------------------------

def test_each_storey_clock_turns_whole_turns_a_period() -> None:
    """E1..E8: the Coxeter element C_n (exact integers) returns after h steps, C_n^h = 1, and every eigenvalue is
    exp(2 pi i m/h) with m whole: in one period every mode turns m full turns, an action of m h (h = 2 pi hbar, hbar = 1
    the unit of turn). E1 the chronon's reflection: half a turn a step, m = 1 in 2 steps. The forms are positive
    definite (no direction of space beside the storey), so the action there is energy x time only: no momentum x length."""
    expected = {1: (2, (1,)), 2: (2, (1, 1)), 3: (6, (2, 3, 4)), 4: (5, (1, 2, 3, 4)), 5: (8, (1, 3, 4, 5, 7)),
                6: (12, (1, 4, 5, 7, 8, 11)), 7: (18, (1, 5, 7, 9, 11, 13, 17)), 8: (DALETH, (1, 7, 11, 13, 17, 19, 23, 29))}
    for n, (h, ms) in expected.items():
        assert A.storey_turns(n) == (h, ms), n
        assert S.coxeter_order(n) == h
        assert len(ms) == n                                  # every mode of the storey turns and returns
        assert S.inertia(n) == (n, 0, 0)                     # positive definite: no space beside
        # the eigenvalues really are exp(2 pi i m/h): the characteristic polynomial is prod (x - zeta^m)
        C = np.array(S.coxeter_exact(n).tolist(), dtype=float)
        T = alphabet.turn()
        ev = sorted(np.angle(np.linalg.eigvals(C)) % T)
        want = sorted((T * m / h) % T for m in ms)
        assert max(abs(a - b) for a, b in zip(ev, want)) < 1e-9, n
    assert A.storey_turns(8)[0] == DALETH                    # the day is E8's period


# ---- the holon: a whole action per day ----------------------------------------------------------------------------------

def test_the_holon_counts_a_whole_action_a_day() -> None:
    """One root over a day: the action S = sum_t g_t^2 (the squared bits, t = 0..29) is E_e + E_o, a whole number;
    every g_t is 0, +-1 or +-2, so a tick adds 0, 1 or 4 quanta and the least action a tick is 1: hbar = 1, one squared
    bit a tick. The 240 roots act 6, 12, 14, 15, 19, 20 or 30 quanta a day, 15 on average (the mean squared bit 1/2
    times the day)."""
    per_tick: set[int] = set()
    actions = []
    for r in e8.ROOTS:
        root = e8.Root(r)
        g = readout.bits(root)
        per_tick |= {x * x for x in g}
        S_day = A.day_action(root)
        assert S_day == sum(x * x for x in g) == sum(reflect.sides(root))
        actions.append(S_day)
    assert per_tick == {0, 1, 4}
    assert min(x for x in per_tick if x) == 1
    assert set(actions) == {6, 12, 14, 15, 19, 20, 30}
    assert Fraction(sum(actions), len(actions)) == 15 == DALETH * readout.mean_square_bit()


# ---- the holons: the action handed over in a meeting is whole -----------------------------------------------------------

def test_a_meeting_hands_over_whole_quanta() -> None:
    """Two roots meet (a hands b the root h, physics.modem.screen.reflect); in every meeting that keeps both sides of the pair
    and changes a's sides (a recoil), the action a hands over a day, Delta S = S(a) - S(a'), is whole and b takes
    exactly it. Over one root of each of the tick's 23 rings against all 240 roots (6456 recoils): the least nonzero
    |Delta S| is 1, a single quantum; |Delta S| runs over 0 .. 9, 11, 13, 15 (0: only momentum moves; never 10, 12,
    14, never more than half a day)."""
    firsts = [ring[0] for ring in orbits(tick.tick_matrix())]
    moved = A.handed_over(firsts, [e8.Root(r) for r in e8.ROOTS])
    assert moved and all(isinstance(x, int) for x in moved)
    assert min(abs(x) for x in moved if x) == 1
    assert len(moved) == 6456
    assert sorted({abs(x) for x in moved}) == [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 13, 15]
    assert max(abs(x) for x in moved) == DALETH // 2


# ---- the waves: the carriers turn whole turns a period -------------------------------------------------------------------

def test_each_carrier_returns_after_its_period_with_whole_turns() -> None:
    """On the tick's carriers d = 2, 3, 5 (physics.modem.modulation) the tick returns after exactly d ticks,
    w^d P_d = P_d and w^k P_d != P_d for 0 < k < d; Phi_d(w) P_d = 0 with rank phi(d), so the modes turn j whole turns
    a period, j coprime to d (d = 2: 1; d = 3: 1, 2; d = 5: 1, 2, 3, 4): the action of a period is j h. The steady
    part does not turn (period 1, j = 0). Over a day each mode turns DALETH j/d whole turns."""
    assert A.carrier_period(1) == 1 and A.carrier_turns(1) == (0,)
    for d, js in ((2, (1,)), (3, (1, 2)), (5, (1, 2, 3, 4))):
        assert A.carrier_period(d) == d
        assert A.carrier_turns(d) == js
        assert A.cyclotomic_kills(d)
        assert modulation.rank(d) == len(js)
        assert all(DALETH * j % d == 0 for j in js)          # whole turns over a day


# ---- the projection: the windows read E = h nu with one h -------------------------------------------------------------------

def test_every_window_reads_the_same_action() -> None:
    """A window of k ticks reads E_k = m c^2 DALETH/k (modem.modulation.tick_laws.window_energy), so E_k k = DALETH m c^2 for
    every window: the tick, the carriers' periods 2, 3, 5, the hour, the day and the year. With nu = 1/k turns a tick
    that is Planck's E = h nu with h = DALETH m c^2: the rest energy turns once a day (the day is its Compton period)."""
    rest = 1.0
    hs = {k: A.window_action(k, rest) for k in (1, 2, 3, 5, GIMEL, DALETH, BETH)}
    assert all(math.isclose(v, DALETH * rest) for v in hs.values())
    for k in hs:
        assert math.isclose(tick_laws.window_energy(k, rest), A.planck_h(rest) * Fraction(1, k))
    assert math.isclose(A.planck_h(rest) / DALETH, rest)       # one turn a day at the rest energy


# ---- the screen: energy a step and momentum a link are angles --------------------------------------------------------------

def test_on_the_screen_a_step_and_a_link_are_phases_of_period_one_turn() -> None:
    """The walk on E12's four links (physics.observer.quantum.walk): its law F(a, b, c, nu) = (1/4) sum cos p_i is unchanged
    when any link phase a, b, c or the step's phase nu moves by 2 pi, and the step V*(k) is orthogonal (its eigenvalues
    are phases e^{-i omega}); with k = 2a, V*(k + 4 pi e_x) = V*(k) and V*(k + 2 pi e_x) = -V*(k). So the energy a step
    and the momentum a link are angles, defined up to one full turn: E = hbar omega, p = hbar k with hbar = 1 and
    h = 2 pi hbar the period. CODATA: h/hbar = 2 pi."""
    rng = np.random.default_rng(2533)
    T = alphabet.turn()
    for _ in range(200):
        a, b, c, nu = rng.uniform(-T / 2, T / 2, 4)
        F0 = walk.law_F(a, b, c, nu)
        for shift in ((T, 0, 0, 0), (0, T, 0, 0), (0, 0, T, 0), (0, 0, 0, T)):
            assert math.isclose(walk.law_F(a + shift[0], b + shift[1], c + shift[2], nu + shift[3]), F0, abs_tol=1e-12)
        k = np.array([2 * a, 2 * b, 2 * c])
        V = walk.tick(k)
        assert np.allclose(V @ V.T, np.eye(V.shape[0]), atol=1e-12)
        assert np.allclose(np.abs(np.linalg.eigvals(V)), 1, atol=1e-9)
        assert np.allclose(walk.tick(k + np.array([2 * T, 0, 0])), V, atol=1e-12)
        assert np.allclose(walk.tick(k + np.array([T, 0, 0])), -V, atol=1e-12)
    h, hbar = codata.value("Planck constant")[0], codata.value("reduced Planck constant")[0]
    assert math.isclose(h / hbar, 2 * math.pi, rel_tol=1e-9)     # the paper's pi


# ---- the lens: the circular levels hold n quanta -------------------------------------------------------------------------

def test_the_lens_circular_levels_hold_whole_quanta() -> None:
    """The lens reads a circular level (n_r = 0, j = n - 1/2) at u = alpha/n (modem.projection.lens.level_speed). With the orbit's
    balance m u^2/r = alpha/r^2 (hbar = c = 1) the action of one orbit is 2 pi m u r = 2 pi alpha/u = n h: angular
    momentum n hbar. With CODATA's hbar, m_e, c and alpha (SI), L = m_e (u c) r = n hbar and the first orbit's radius
    hbar/(m_e c alpha) is CODATA's Bohr radius."""
    alpha = codata.value("fine-structure constant")[0]
    for n in range(1, 8):
        assert math.isclose(A.orbit_quanta(n, alpha), n, rel_tol=1e-12)
    hbar = codata.value("reduced Planck constant")[0]
    me = codata.value("electron mass")[0]
    c = codata.value("speed of light in vacuum")[0]
    a0 = codata.value("Bohr radius")[0]
    for n in range(1, 6):
        L, r = A.orbit_si(n, alpha, hbar, me, c)
        assert math.isclose(L / hbar, n, rel_tol=1e-12)
        assert math.isclose(r, n * n * a0, rel_tol=1e-9)


# ---- the Einstein view: one hbar for energy and momentum ---------------------------------------------------------------------

def test_one_hbar_for_energy_and_momentum() -> None:
    """Scale the holon's energy E = E_e + E_o by a and its momentum p = E_e - E_o by b. The rest phase rate (the mass,
    hbar omega_0 = m c^2) m^2 = 4 E_e E_o is kept as a^2 m^2 = (aE)^2 - (bp)^2 only if b^2/a^2 = (E^2 - 4 E_e E_o)/p^2,
    and over the 240 roots that ratio is 1 on every moving root: E and p take one and the same hbar, a Lorentz scalar."""
    ratios = A.momentum_to_energy_scale_squared()
    assert ratios == {Fraction(1)}
    assert sum(1 for r in e8.ROOTS if (lambda s: s[0] != s[1])(reflect.sides(e8.Root(r)))) > 0


# ---- the Newton view: many quanta --------------------------------------------------------------------------------------------

def test_the_newtonian_limit_is_many_quanta() -> None:
    """Over D days, ticked out one tick at a time (no use of w^DALETH = 1), a root's action is D (E_e + E_o) exactly; the
    share of one quantum in it, 1/(D (E_e + E_o)), falls as 1/D: hbar/S -> 0, the classical limit."""
    for r in e8.ROOTS[::24]:
        root = e8.Root(r)
        S1 = A.day_action(root)
        for D in (1, 2, 4):
            assert A.action_over(root, D * DALETH) == D * S1
        assert Fraction(1, 4 * S1) < Fraction(1, S1)


# ---- above the space-time storey: where the clock only stretches, no quantum -------------------------------------------------

def test_no_quantum_of_turn_where_the_clock_only_stretches() -> None:
    """From E10 the Coxeter element stretches (a Salem root lambda_n > 1). At E10 and E16 its polynomial has no
    cyclotomic factor: no eigenvalue is a root of unity (Kronecker), so no mode ever returns and no action closes to
    a whole number of turns; the roots on the unit circle turn by angles that are no fraction of a turn. There hbar has
    no quantum to count: the cells are white. At E11, E13, E14, E15 the cyclotomic part (the storey's clocks) returns
    with whole turns, E11: m = 1 in 2 steps; E13: 1, 3, 4, 5, 7 in 8; E14: 1, 2, 3, 4 in 5; E15: 2, 3, 4 in 6; the
    stretch carries none."""
    for n in (10, 16):
        assert S.clocks(n) == {}
        f = S.salem_factor(n)
        assert f is not None and f.degree() == n                    # the whole polynomial is the Salem factor
        assert A.storey_turns(n) == (None, ())
        roots = [complex(z) for z in f.nroots(n=30)]
        on_circle = [z for z in roots if abs(abs(z) - 1) < 1e-12]
        assert len(on_circle) == n - 2                              # they turn, by no fraction of a turn
        C = S.coxeter_exact(n)
        M = C
        for _ in range(1, DALETH + 1):
            assert (M - M.eye(n)).det() != 0                        # no vector returns, for any k <= DALETH
            M = M * C
    assert A.storey_turns(11) == (2, (1,))
    assert A.storey_turns(13) == (8, (1, 3, 4, 5, 7))
    assert A.storey_turns(14) == (5, (1, 2, 3, 4))
    assert A.storey_turns(15) == (6, (2, 3, 4))
    for n in (11, 13, 14, 15):
        assert S.coxeter_order(n) is None                           # the whole element never returns
        assert len(A.storey_turns(n)[1]) < n


def main() -> int:
    for k, t in list(globals().items()):
        if k.startswith("test_"):
            t()
            print("ok", k, flush=True)
    return 0


if __name__ == "__main__":
    sys.exit(main())

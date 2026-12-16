"""The chronon's hand flip on the walk: mass as flips a tick (run 2777).

The walk's mass term (modem.translation.walk_spin: W(q, m) = (cos m - i sin m X16) diag(V_L, V_R)) turns the rest state
of one hand into the other. At q = 0 the rest state of a hand is a fixed vector of V (eigenvalue 1), and X16 carries
it to the other hand's, so the walk is a two-level turn there:

    |<psi_L, W(0, m)^t psi_L>| = |cos(m t)|,     wholly in the other hand at t = pi/(2m),

the Margolus-Levitin time (Physica D 120, 188, 1998) for the rest energy m a tick (cos w = cos m prod cos q_a, w = m at
q = 0): the bound is reached. So a body of mass m (a tick) flips 2m/pi times a tick, and m = (pi/2)(flips per tick):
mass is bits per tick with a quarter turn per flip rate, forced by the walk, not put in.
"""
from __future__ import annotations

import numpy as np

from physics.math import alphabet
from physics.modem.translation import walk_spin as W

SPACE = 3


def rest_state() -> np.ndarray:
    """one hand's rest state at q = 0: a fixed vector of V_L(0) = Rev S8, on the first eight of the sixteen components"""
    w, vecs = np.linalg.eigh(W.REV @ W.S8)
    psi = np.zeros(2 * len(w), dtype=complex)                # two hands of eight
    psi[:len(w)] = vecs[:, np.isclose(w, 1)][:, 0]
    return psi


def _run(m: float, ticks: int) -> list[np.ndarray]:
    u = W.pair_step(np.zeros(SPACE), m)
    s, out = rest_state(), []
    for _ in range(ticks):
        s = u @ s
        out.append(s)
    return out


def overlaps(m: float, ticks: int) -> list[float]:
    """|<psi_L, W(0, m)^t psi_L>| for t = 1..ticks"""
    psi = rest_state()
    return [float(abs(np.vdot(psi, s))) for s in _run(m, ticks)]


def weight_in_the_other_hand(m: float, ticks: int) -> float:
    """the weight on the other hand's eight components after the given ticks"""
    s = _run(m, ticks)[-1]
    return float(np.vdot(s[8:], s[8:]).real)


def rest_energy(m: float) -> float:
    """the walk's eigenphase a tick at q = 0, the rest energy in units of hbar a tick: w(0, m) = m"""
    return W._omegas(np.zeros(SPACE), m)[0]


def flips_per_tick(m: float) -> float:
    """orthogonal flips of the hand a tick: one each pi/(2m) ticks"""
    return 1 / (alphabet.turn() / 4 / m)

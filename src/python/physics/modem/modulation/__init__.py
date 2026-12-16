"""Modulation: the modem's carriers as the tick's own parts (run 2297).

The tick w (order 30) splits the eight directions into four orthogonal parts [C CRY-1893, run 2163]:

    steady   ker(w - 1)             rank 1   the day vector b, |b|^2 = 30, f(a) = <a, b>
    two      ker(w + 1)             rank 1   (A1, Gram determinant 2)
    three    ker(w^2 + w + 1)       rank 2   (A2, determinant 3)
    five     ker(w^4 + .. + w + 1)  rank 4   (A4, determinant 5)

Their projectors are the day averaged with Ramanujan's sums c_d(t) (the sum of the d-th primitive roots of unity to
the power t):  P_d = (1/30) sum_{t=0}^{29} c_d(t) w^t.  A root's brightness on a part is the squared length of its
piece there; the four add to 2; the steady one is f^2/30; a root's tick period is the lcm of the carriers it lights.

Read as an LCD pixel: a steady backlight and three sub-screens, one per carrier. The same weights act on the day's
corners: D_d = sum_t c_d(t) w^-t M w^t is the day as the carrier d sees it; D_1 is the day of run 2282, and
sum_d D_d over all d | 30 is 30 M. The lowest harmonic a carrier shows is twice the carrier (run 2299).

Put in: nothing beyond the tick (physics.machine.tick, standard order) and, for D_d, the corners M
(physics.modem.screen.feynman). The lens (physics.modem.projection.lens) combines the carriers for an observer.
"""
from __future__ import annotations

from fractions import Fraction
from functools import lru_cache
from math import gcd

import numpy as np
from numpy.typing import NDArray

from physics.math import alphabet
from physics.cache import freeze
from physics.math.e8 import CARTAN, ROOTS, Root
from physics.machine.tick import DAY, tick_matrix
from physics.math.counts import RANK

CARRIERS: tuple[int, ...] = (1, 2, 3, 5)          # 1 = the steady part
DIVISORS_30: tuple[int, ...] = tuple(d for d in range(1, DAY + 1) if DAY % d == 0)     # the divisors of the day


def _mobius(n: int) -> int:
    out, k, m = 1, 2, n
    while k * k <= m:
        if m % k == 0:
            m //= k
            if m % k == 0:
                return 0
            out = -out
        k += 1
    return -out if m > 1 else out


def _phi(n: int) -> int:
    return sum(1 for k in range(1, n + 1) if gcd(k, n) == 1)


def ramanujan(d: int, t: int) -> int:
    """c_d(t) = sum of zeta^t over the primitive d-th roots of unity = mu(d/g) phi(d)/phi(d/g), g = gcd(d, t)."""
    g = gcd(d, t % d) if t % d else d
    q = d // g
    return _mobius(q) * _phi(d) // _phi(q)


@lru_cache(maxsize=None)
def _powers() -> tuple[NDArray[np.int64], ...]:
    w = tick_matrix()
    out = [np.eye(RANK, dtype=np.int64)]
    for _ in range(DAY - 1):
        out.append(w @ out[-1])
    return freeze(tuple(out))


@lru_cache(maxsize=None)
def projector(d: int) -> tuple[tuple[Fraction, ...], ...]:
    """P_d = (1/30) sum_t c_d(t) w^t, exact, acting on simple-root coordinates (column vectors)."""
    assert d in CARRIERS
    acc = sum((ramanujan(d, t) * wt for t, wt in enumerate(_powers())), np.zeros((RANK, RANK), dtype=np.int64))
    return tuple(tuple(Fraction(int(x), DAY) for x in row) for row in acc)


@lru_cache(maxsize=None)
def form(d: int) -> NDArray[np.int64]:
    """30 G P_d = sum_t c_d(t) G w^t: a carrier's brightness as one integer quadratic form, |P_d a|^2 = a^T form(d) a / 30
    (run 2445). Symmetric; the four add to 30 G; the steady one is b b^T (b the day vector in the dual coordinates),
    so f^2 = a^T b b^T a."""
    assert d in CARRIERS
    G = np.array(CARTAN, dtype=np.int64)
    return freeze(sum((ramanujan(d, t) * (G @ wt) for t, wt in enumerate(_powers())), np.zeros((RANK, RANK), dtype=np.int64)))


def brightness_of(root, d: int) -> Fraction:
    """|P_d a|^2 by the form: the same number as norm(piece(root, d)), without building the piece."""
    a = np.array([int(x) for x in root], dtype=np.int64)
    return Fraction(int(a @ form(d) @ a), DAY)


def piece(root: Root, d: int) -> tuple[Fraction, ...]:
    """The part of a root on carrier d (simple-root coordinates)."""
    P = projector(d)
    return tuple(sum((P[i][j] * root[j] for j in range(RANK)), Fraction(0)) for i in range(RANK))


def norm(v: tuple[Fraction, ...]) -> Fraction:
    return sum((v[i] * int(CARTAN[i, j]) * v[j] for i in range(RANK) for j in range(RANK)), Fraction(0))


def brightness(root: Root) -> dict[int, Fraction]:
    """{carrier: |P_d a|^2} for d = 1 (steady), 2, 3, 5; the values add to |a|^2 = 2."""
    return {d: norm(piece(root, d)) for d in CARRIERS}


def period(root: Root) -> int:
    """The tick period read from the sub-screens the root lights: lcm of the carriers with nonzero brightness."""
    out = 1
    for d, b in brightness(root).items():
        if b:
            out = out * d // gcd(out, d)
    return out


def rank(d: int) -> int:
    """Rank of the part: 1, 1, 2, 4 (the trace of the projector)."""
    P = projector(d)
    return int(sum((P[i][i] for i in range(RANK)), Fraction(0)))


def tick_operator(tick: NDArray[np.int64]) -> NDArray[np.int64]:
    """The tick on the 240 root vectors as a matrix: a permutation (feynman.tick_perm: index i goes to tick[i]) or,
    given already as a 240 x 240 signed permutation (feynman.signed_tick, the tick lifted to the signs), that."""
    if tick.ndim == 2:
        return tick
    n = len(ROOTS)
    wm = np.zeros((n, n), dtype=np.int64)
    wm[tick, np.arange(n)] = 1
    return wm


def _perm_and_signs(tick: NDArray[np.int64]) -> tuple[NDArray[np.int64], NDArray[np.int64]]:
    if tick.ndim == 1:
        return tick, np.ones(len(tick), dtype=np.int64)
    perm = np.argmax(np.abs(tick), axis=0)
    return perm, tick[perm, np.arange(tick.shape[1])]


def carrier_day(M: NDArray[np.int64], perm: NDArray[np.int64], d: int) -> NDArray[np.int64]:
    """D_d = sum_t c_d(t) w^-t M w^t on the 240 roots, w the tick: a permutation (feynman.tick_perm: the root at
    index i goes to index perm[i]) or the signed tick (feynman.signed_tick).  d any divisor of 30."""
    n = len(ROOTS)
    wm = tick_operator(perm)
    out = np.zeros((n, n), dtype=np.int64)
    A, Ainv = np.eye(n, dtype=np.int64), np.eye(n, dtype=np.int64)
    for t in range(DAY):
        out += ramanujan(d, t) * (Ainv @ M @ A)
        A, Ainv = wm @ A, Ainv @ wm.T
    return out


def primes_of(d: int) -> tuple[int, ...]:
    """The carriers a beat d | 30 is made of: 6 -> (2, 3), 30 -> (2, 3, 5), 1 -> ()."""
    return tuple(p for p in (2, 3, 5) if d % p == 0)


def carrier_day_float(M: NDArray[np.float64], perm: NDArray[np.int64], d: int) -> NDArray[np.float64]:
    n = len(ROOTS)
    p, s = _perm_and_signs(perm)
    out = np.zeros((n, n))
    cur, sg = np.arange(n), np.ones(n)   # w^t E_i = sg[i] E_cur[i]
    for t in range(DAY):
        # (w^-t M w^t)[i, j] = sg[i] sg[j] M[cur[i], cur[j]]
        out += ramanujan(d, t) * (sg[:, None] * M[np.ix_(cur, cur)] * sg[None, :])
        sg, cur = sg * s[cur], p[cur]
    return out


# ---- the focus (run 2299) -----------------------------------------------------------------------------------
def _plane_projectors(d: int) -> list[NDArray[np.float64]]:
    """The real planes (or line) of carrier d: for 5 the two planes of e^(+-2 pi i/5) and e^(+-4 pi i/5)."""
    full_turn = alphabet.turn()
    ws = [wt.astype(float) for wt in _powers()]
    if d == 5:
        return [sum(2 * np.cos(full_turn * k * t / 5) * wt for t, wt in enumerate(ws)) / DAY for k in (1, 2)]
    return [np.array([[float(x) for x in row] for row in projector(d)])]


def lowest_harmonic(d: int, m_max: int = 60) -> int:
    """m_d: the smallest m >= 1 with sum over the 240 roots of e^(i m psi) != 0, psi a root's angle on a plane (line)
    of carrier d; the smallest over the planes of the carrier.  Computed (run 2299)."""
    I = alphabet.i()  # the chronon's i
    G = CARTAN.astype(float)
    best = m_max
    for P in _plane_projectors(d):
        pieces = [P @ np.array(r, dtype=float) for r in ROOTS]
        pieces = [v for v in pieces if v @ G @ v > 1e-9]
        e1 = pieces[0] / np.sqrt(pieces[0] @ G @ pieces[0])
        e2 = None
        for v in pieces:
            w = v - (v @ G @ e1) * e1
            if w @ G @ w > 1e-9:
                e2 = w / np.sqrt(w @ G @ w)
                break
        ang = [np.arctan2(0.0 if e2 is None else float(v @ G @ e2), float(v @ G @ e1)) for v in pieces]
        for m in range(1, m_max + 1):
            if abs(sum(np.exp(I * m * a) for a in ang)) > 1e-6:
                best = min(best, m)
                break
    return best




def tick_nodes() -> tuple[int, ...]:
    """The tick as the modem hands it up to space-time: its nine reflections in the order they act, numbered as nodes of
    E_n's diagram (the affine node 0 is node 9). Space-time takes its tick from here, never from the machine; that this
    is the one global tick everywhere above the modem is to be proven, not assumed."""
    from physics.machine.tick import STANDARD_ORDER
    return tuple(9 if i == 0 else i for i in STANDARD_ORDER)


def pair_period(a: Root, b: Root) -> int:
    """The shared clock of two holons: the ticks after which both are back, lcm of their periods."""
    p, q = period(a), period(b)
    return p * q // gcd(p, q)

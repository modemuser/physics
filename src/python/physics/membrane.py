"""The screen's three sub-screens: the modem's carriers 2, 3 and 5 as the tick's own parts (run 2297).

The tick W (order 30) splits the eight directions into four orthogonal parts [C CRY-1893, run 2163]:

    steady   ker(W - 1)             rank 1   the day vector b, |b|^2 = 30, f(a) = <a, b>
    two      ker(W + 1)             rank 1   (A1, Gram determinant 2)
    three    ker(W^2 + W + 1)       rank 2   (A2, determinant 3)
    five     ker(W^4 + .. + W + 1)  rank 4   (A4, determinant 5)

Their projectors are the day averaged with Ramanujan's sums c_d(t) (the sum of the d-th primitive roots of unity to
the power t):  P_d = (1/30) sum_{t=0}^{29} c_d(t) W^t.  A root's brightness on a part is the squared length of its
piece there; the four add to 2; the steady one is f^2/30; a root's tick period is the lcm of the carriers it lights.

Read (Tom, 12 Dec) as an LCD pixel: a steady backlight and three sub-screens, one per carrier of the modem's
modulation.  The same weights act on the day's corners: D_d = sum_t c_d(t) W^-t M W^t is the mass matrix as the
carrier d sees it; D_1 is the day of run 2282, and sum_d D_d over all d | 30 is 30 M.

Put in: nothing beyond the tick (physics.tick, standard order) and, for D_d, the corners M (physics.feynman).

The lens as the combiner (run 2298; Tom: "only the lens puts it together from the perspective of an observer"):
each sub-screen d = 2, 3, 5 has its own fish-eye, a root seen with w_d = 4/(1 + r^2/R_d^2)^2, r^2 its brightness and
R_d^2 = rank_d/4 the mean brightness of the 240 roots; the steady part is the backlight (weight 1); a beat d | 30 sees
the product of its waves' weights; the observer adds amplitudes (observed_day).  PUT IN: the fish-eye on every
sub-screen, R_d, the backlight's weight 1 and the product rule for beats.
"""
from __future__ import annotations

from fractions import Fraction
from functools import lru_cache
from math import gcd
from typing import Callable

import numpy as np
from numpy.typing import NDArray

from .e8 import CARTAN, ROOTS, Root
from .tick import DAY, tick_matrix

CARRIERS: tuple[int, ...] = (1, 2, 3, 5)          # 1 = the steady part
DIVISORS_30: tuple[int, ...] = (1, 2, 3, 5, 6, 10, 15, 30)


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
    W = tick_matrix()
    out = [np.eye(8, dtype=np.int64)]
    for _ in range(DAY - 1):
        out.append(W @ out[-1])
    return tuple(out)


@lru_cache(maxsize=None)
def projector(d: int) -> tuple[tuple[Fraction, ...], ...]:
    """P_d = (1/30) sum_t c_d(t) W^t, exact, acting on simple-root coordinates (column vectors)."""
    assert d in CARRIERS
    acc = sum((ramanujan(d, t) * Wt for t, Wt in enumerate(_powers())), np.zeros((8, 8), dtype=np.int64))
    return tuple(tuple(Fraction(int(x), DAY) for x in row) for row in acc)


def piece(root: Root, d: int) -> tuple[Fraction, ...]:
    """The part of a root on carrier d (simple-root coordinates)."""
    P = projector(d)
    return tuple(sum((P[i][j] * root[j] for j in range(8)), Fraction(0)) for i in range(8))


def _norm(v: tuple[Fraction, ...]) -> Fraction:
    return sum((v[i] * int(CARTAN[i, j]) * v[j] for i in range(8) for j in range(8)), Fraction(0))


def brightness(root: Root) -> dict[int, Fraction]:
    """{carrier: |P_d a|^2} for d = 1 (steady), 2, 3, 5; the values add to |a|^2 = 2."""
    return {d: _norm(piece(root, d)) for d in CARRIERS}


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
    return int(sum((P[i][i] for i in range(8)), Fraction(0)))


def carrier_day(M: NDArray[np.int64], perm: NDArray[np.int64], d: int) -> NDArray[np.int64]:
    """D_d = sum_t c_d(t) W^-t M W^t on the 240 roots, W given as the permutation perm (feynman.tick_perm:
    the root at index i goes to index perm[i]).  d any divisor of 30."""
    n = len(ROOTS)
    Wm = np.zeros((n, n), dtype=np.int64)
    Wm[perm, np.arange(n)] = 1
    out = np.zeros((n, n), dtype=np.int64)
    A, Ainv = np.eye(n, dtype=np.int64), np.eye(n, dtype=np.int64)
    for t in range(DAY):
        out += ramanujan(d, t) * (Ainv @ M @ A)
        A, Ainv = Wm @ A, Ainv @ Wm.T
    return out


def primes_of(d: int) -> tuple[int, ...]:
    """The carriers a beat d | 30 is made of: 6 -> (2, 3), 30 -> (2, 3, 5), 1 -> ()."""
    return tuple(p for p in (2, 3, 5) if d % p == 0)


def fisheye(root: Root, d: int) -> Fraction:
    """w_d = 4/(1 + r^2/R_d^2)^2 with r^2 = |P_d a|^2 and R_d^2 = rank_d/4 (exact)."""
    x = brightness(root)[d] / Fraction(rank(d), 4)
    return 4 / (1 + x) ** 2


def observed_day(corners: dict[Root, NDArray[np.int64]], perm: NDArray[np.int64],
                 weight: Callable[[Root, int], float]) -> NDArray[np.float64]:
    """D_obs = sum over d | 30 of D_d[ sum_h prod_{p | d} weight(h, p) M_h ] (amplitudes added).
    corners maps each vacuum root h to its corner matrix M_h (feynman.corner_matrix([h]))."""
    n = len(ROOTS)
    out = np.zeros((n, n))
    for d in DIVISORS_30:
        Md = np.zeros((n, n))
        for h, Mh in corners.items():
            w = 1.0
            for p in primes_of(d):
                w *= float(weight(h, p))
            Md += w * Mh
        out += _carrier_day_float(Md, perm, d)
    return out


def _carrier_day_float(M: NDArray[np.float64], perm: NDArray[np.int64], d: int) -> NDArray[np.float64]:
    n = len(ROOTS)
    out = np.zeros((n, n))
    idx = np.arange(n)
    cur = idx.copy()                      # W^t as an index map: root i -> cur[i]
    for t in range(DAY):
        # (W^-t M W^t)[i, j] = M[cur[i], cur[j]]
        out += ramanujan(d, t) * M[np.ix_(cur, cur)]
        cur = perm[cur]
    return out

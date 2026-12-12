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


# ---- the focus (run 2299) -----------------------------------------------------------------------------------
def _plane_projectors(d: int) -> list[NDArray[np.float64]]:
    """The real planes (or line) of carrier d: for 5 the two planes of e^(+-2 pi i/5) and e^(+-4 pi i/5)."""
    Ws = [Wt.astype(float) for Wt in _powers()]
    if d == 5:
        return [sum(2 * np.cos(2 * np.pi * k * t / 5) * Wt for t, Wt in enumerate(Ws)) / DAY for k in (1, 2)]
    return [np.array([[float(x) for x in row] for row in projector(d)])]


def lowest_harmonic(d: int, m_max: int = 60) -> int:
    """m_d: the smallest m >= 1 with sum over the 240 roots of e^(i m psi) != 0, psi a root's angle on a plane (line)
    of carrier d; the smallest over the planes of the carrier.  Computed (run 2299)."""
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
            if abs(sum(np.exp(1j * m * a) for a in ang)) > 1e-6:
                best = min(best, m)
                break
    return best


def focus_weight(d: int, y: float, m: dict[int, int] | None = None) -> float:
    """The amplitude with which an observer at Mercator row y sees carrier d | 30: prod over its carriers p of
    sech(y)^(m_p); 1 for the steady backlight (d = 1)."""
    mm = m if m is not None else {p: lowest_harmonic(p) for p in (2, 3, 5)}
    w = 1.0
    for p in primes_of(d):
        w *= (1 / np.cosh(y)) ** mm[p]
    return w


def focused_day(carrier_days: dict[int, NDArray[np.int64]], y: float, m: dict[int, int] | None = None) -> NDArray[np.float64]:
    """D_obs(y) = sum_{d | 30} focus_weight(d, y) D_d, given the carrier days D_d (carrier_day)."""
    return sum((focus_weight(d, y, m) * carrier_days[d].astype(float) for d in DIVISORS_30), np.zeros_like(carrier_days[1], dtype=float))


def observer_masses(carrier_days: dict[int, NDArray[np.int64]], y: float | None = None) -> NDArray[np.float64]:
    """The masses an observer at depth y sees (singular values of the focused day, heaviest first); y defaults to
    config's observer_depth (kind 'given': swept like a probe's scale, run 2300)."""
    from . import config
    depth = float(config.get("observer_depth")) if y is None else y
    return np.linalg.svd(focused_day(carrier_days, depth, {2: 2, 3: 6, 5: 10}), compute_uv=False)


# ---------------------------------------------------------------------------------------------------------------
# The light state (run 2299, made a tool in run 2301). The day D_1 has one zero mode on the electron's copies (old
# labels): left (e_4 - e_2)/sqrt2, right (-1, -1, 3, 3)/sqrt20 on -e^c. Seen through the focus it is lifted first by
# the two-carrier, whose weight is sech^2 y = 1 - u^2, so to first order
#     m_light = c (1 - u^2) = 4 c alpha omega = c N psi^2,    c^2 = (u^T D_2 v)^2 / (|u|^2 |v|^2) = 242/5,
# i.e. c times the modem's interval (hinge.Hinge.interval), and alpha omega is the two streams' meeting share
# (EIN-122): the light state's mass is a rate of meetings, linear in the rarer stream (BOD-012, CRY-1185).
# Exact: c^2 (Fractions). First order only: the full lightest singular value differs by O(sech^4 y).

def _null_vector(A: list[list[Fraction]]) -> list[Fraction]:
    """One rational vector spanning the kernel of A (rank n - 1 assumed), by Gauss-Jordan elimination."""
    m = [row[:] for row in A]; n = len(m[0]); piv: list[int] = []; r = 0
    for c in range(n):
        p = next((i for i in range(r, len(m)) if m[i][c] != 0), None)
        if p is None:
            continue
        m[r], m[p] = m[p], m[r]; m[r] = [x / m[r][c] for x in m[r]]
        for i in range(len(m)):
            if i != r and m[i][c] != 0:
                m[i] = [a - m[i][c] * b for a, b in zip(m[i], m[r])]
        piv.append(c); r += 1
    free = [c for c in range(n) if c not in piv]
    if len(free) != 1:
        raise ValueError(f"kernel has dimension {len(free)}, expected 1")
    v = [Fraction(0)] * n; v[free[0]] = Fraction(1)
    for i, c in enumerate(piv):
        v[c] = -m[i][free[0]]
    return v


def light_state(D1: NDArray[np.int64], D2: NDArray[np.int64]) -> tuple[list[Fraction], list[Fraction], Fraction]:
    """Exact: the day's zero modes (right v: D1 v = 0; left w: w^T D1 = 0) and c^2 = (w^T D2 v)^2 / (|w|^2 |v|^2)."""
    A = [[Fraction(int(x)) for x in row] for row in D1]
    v = _null_vector(A); w = _null_vector([list(col) for col in zip(*A)])
    num = sum(w[i] * int(D2[i][j]) * v[j] for i in range(len(w)) for j in range(len(v)))
    return v, w, num * num / (sum(x * x for x in w) * sum(x * x for x in v))


# c^2 = 242/5 was the electron's copies in the old labels (runs 2299-2301). Retired 12 Dec with the old labels: in the one
# label set (particles) no table has a zero mode of the day that the two-carrier lifts; the day's zero modes stay zero
# under every carrier (run 2310, test_zero_modes_in_the_one_label_set). The interval law below takes c explicitly.


def light_mass(u: float | Fraction, c2: Fraction) -> float:
    """m_light = c (1 - u^2), u = tanh y the observer's depth on the lens (first order in sech^2 y)."""
    return float(c2) ** 0.5 * float(1 - Fraction(u) * Fraction(u)) if isinstance(u, Fraction) else float(c2) ** 0.5 * (1 - u * u)


def light_mass_squared_from_shares(alpha: Fraction, omega: Fraction, c2: Fraction) -> Fraction:
    """Exact: m_light^2 = c^2 (4 alpha omega)^2, the observer's shares (alpha + omega = 1)."""
    if alpha + omega != 1:
        raise ValueError("shares must add to one")
    return c2 * (4 * alpha * omega) ** 2


def light_mass_from_counts(E: int, Q: int, c2: Fraction) -> float:
    """m_light from the modem's two counts: c times hinge.from_counts(E, Q).interval."""
    from .hinge import from_counts
    return float(c2) ** 0.5 * float(from_counts(E, Q).interval)


def light_mass_in_field(M: Fraction, rho: Fraction, c2: Fraction) -> float:
    """m_light at isotropic radius rho of a mass M, the observer's shares there (gravity.shares, u = M/(2 rho))."""
    from .gravity import shares
    a, w = shares(Fraction(M), Fraction(rho))
    return float(light_mass_squared_from_shares(a, w, c2)) ** 0.5



def zero_modes(days: dict[int, NDArray], tol: float = 1e-9) -> dict[str, object]:
    """The day's zero modes of a table and what each carrier does on them: {'rank', 'left', 'right', 'lift': {d: s}}.
    A light state of the focus needs a zero mode on both sides that some carrier lifts (singular values s > 0)."""
    D1 = np.asarray(days[1], dtype=float)
    U, s, Vt = np.linalg.svd(D1)
    r = int(np.sum(s > tol))
    kR, kL = Vt[r:].T, U[:, r:]
    lift = {}
    if kR.shape[1] and kL.shape[1]:
        for d, D in days.items():
            if d != 1:
                lift[d] = np.linalg.svd(kL.T @ np.asarray(D, dtype=float) @ kR, compute_uv=False)
    return {"rank": r, "left": kR.shape[1], "right": kL.shape[1], "lift": lift}

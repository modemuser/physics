"""Lights with headings at E12 (run 2783): which moves are null in E12's form, what a light carries, and how many ways
null headings of the links' net leave a pair at rest.

E12 = E8 + four null links (modem.stack.e12_tick: G12 = E8's form beside 1 - J on the links). On a move d of the links

    Q(d) = |d|^2 - (sum d)^2 = -2 sum_{i<k} d_i d_k = |x|^2 - (3/4) T^2,      T = sum d,  x = d . SPACE2 / 2

(SPACE2 the raster's twice-space of the links), so a link e_j is null (T = 1, |x|^2 = 3/4), P e_j too, and a move with
T = 0 and x != 0, the observer's 'travels without ticking' of +-u2 (modem.screen.photon.moves_null), is spacelike.

The null list (null_roots): over a whole period of a link order (lcm(DAY, its length) ticks), from every start, no
root's move is null in E12's form (sims/run2783): under 't mod 4' +-u2 are spacelike, under the default order every
root moves along the links' time or not at all.

The twelve-form reading (config light_heading, an ansatz): a state is a 12-vector (A, p), A its E8 part, p its move
on the links; null in G12 means Q(p) = -<A, A>. A root (<A, A> = 2) then has a timelike p, a body; a light, null p,
carries <A, A> = 0, so A = 0 (E8 is definite): a light's E8 content is weight nought, a Cartan state, which the day
does not see, and the bracket's C takes it to minus itself (math.e8.bracket.charge_conjugation): a light is C-odd.

Counting on the net: n null headings d_i in Z^4 with T_i >= 1 adding to K (1, 1, 1, 1) (a pair at rest, its move
K a tick on each link): lights_at_rest(n, K). One light never (K (1, 1, 1, 1) has Q = -12 K^2); two need T_1 = 2 K
(back to back); three fill a Dalitz plot. The eight headings the places use (e_j, P e_j) point to a cube's corners and
balance only in opposite pairs, never three.
"""
from __future__ import annotations

from collections import Counter
from functools import lru_cache
from math import gcd
from typing import Any, Mapping, Sequence

import numpy as np
from numpy.typing import NDArray

from physics.cache import freeze
from physics.math import e8
from physics.math.counts import DAY
from physics.math.e8 import bracket
from physics.modem.screen import raster as E
from physics.modem.stack import links as L

Move = tuple[int, ...]


def form(d: Sequence[Any]) -> int:
    """E12's form on the links, 1 - J: Q(d) = |d|^2 - (sum d)^2."""
    v = [int(x) for x in d]
    return sum(x * x for x in v) - sum(v) ** 2


def twelve_form(A: Sequence[int], p: Sequence[Any]) -> int:
    """G12 on (A, p): E8's <A, A> plus Q(p)."""
    return e8.inner(tuple(int(x) for x in A), tuple(int(x) for x in A)) + form(p)


def time_and_space(d: Sequence[Any]) -> tuple[int, NDArray[np.int64]]:
    """(T, 2x): the links' time sum d and twice the space part, d . SPACE2."""
    v = np.array([int(x) for x in d], dtype=np.int64)
    return int(v.sum()), v @ E.SPACE2


# ================================================================================================ the null list


def period(order: str) -> int:
    n = len(L.ORDERS[order])
    return DAY * n // gcd(DAY, n)


def period_move(a: int, order: str = L.DEFAULT, start: int = 0) -> Move:
    """The hop's move of root a over one whole period of the link order, its first tick on the order's place `start`:
    sum_t g(w^t a) e_(link(start + t))."""
    d = [0, 0, 0, 0]
    r = int(a)
    for t in range(period(order)):
        d[L.link(start + t, order)] += int(E.HOP[r])
        r = int(E.TICK_PERM[r])
    return tuple(d)


def _kind(d: Move) -> str:
    if not any(d):
        return "still"
    q = form(d)
    return "null" if q == 0 else ("timelike" if q < 0 else "spacelike")


@lru_cache(maxsize=None)
def _kinds(order: str) -> tuple[tuple[int, int, str], ...]:
    return tuple((a, s, _kind(period_move(a, order, s))) for a in range(len(e8.ROOTS))
                 for s in range(len(L.ORDERS[order])))


def move_kinds(order: str = L.DEFAULT) -> Counter[str]:
    """How the 240 roots' period moves fall in E12's form, every start counted: null, timelike, spacelike, still."""
    return Counter(k for _, _, k in _kinds(order))


def null_roots(order: str = L.DEFAULT) -> list[int]:
    """The roots whose period move is null in E12's form (and not still), from some start."""
    return sorted({a for a, _, k in _kinds(order) if k == "null"})


# ================================================================================================ what a light carries


def light_content_norm(p: Sequence[Any]) -> int:
    """ansatz: light_heading. The E8 part's <A, A> of a state null in G12 whose move on the links is p: -Q(p). Nought for
    a null heading: a light carries weight nought."""
    return -form(p)


def light_c_parity() -> int:
    """C on a weight-nought (Cartan) state, read from the bracket's charge conjugation (H -> -H): -1."""
    c = bracket.charge_conjugation()
    n = len(e8.ROOTS)
    block = c[n:, n:]
    sign = int(block[0, 0])
    assert (block == sign * np.eye(len(block), dtype=block.dtype)).all()
    return sign


# ================================================================================================ headings on the net


@lru_cache(maxsize=None)
def _null(T: int) -> NDArray[np.int64]:
    r = np.arange(-T, T + 1, dtype=np.int64)
    a, b, c = np.meshgrid(r, r, r, indexing="ij")
    d = np.stack([a.ravel(), b.ravel(), c.ravel()], axis=1)
    d = np.concatenate([d, (T - d.sum(axis=1))[:, None]], axis=1)
    keep = (np.abs(d[:, 3]) <= T) & ((d * d).sum(axis=1) == T * T)
    return freeze(d[keep])


def null_headings(T: int) -> NDArray[np.int64]:
    """Every d in Z^4 with sum d = T and Q(d) = 0 (|d|^2 = T^2 bounds each |d_i| by T)."""
    return _null(int(T))


def place_headings() -> list[tuple[int, ...]]:
    """The places' headings as whole directions: e_j and 2 P e_j = (1, 1, 1, 1) - 2 e_j."""
    out = []
    for j in range(4):
        out.append(tuple(int(x) for x in L.heading(j)))
        out.append(tuple(int(2 * x) for x in L.parity(L.heading(j))))
    return out


def _space(h: Sequence[int]) -> NDArray[np.float64]:
    return (np.array(h, dtype=np.int64) @ E.SPACE2).astype(np.float64)


def balanced_pairs(hs: Sequence[Sequence[int]]) -> int:
    """Unordered pairs of headings whose space parts are opposite (two lights back to back balance)."""
    n = 0
    for i in range(len(hs)):
        for j in range(i + 1, len(hs)):
            x, y = _space(hs[i]), _space(hs[j])
            n += bool(np.allclose(np.cross(x, y), 0) and x @ y < 0)
    return n


def balanced_triples(hs: Sequence[Sequence[int]]) -> int:
    """Unordered triples of distinct headings with positive weights whose space parts add to nought (three lights
    leaving a pair at rest): the three space vectors span a plane and the kernel of their 3 x 3 matrix is positive."""
    n = 0
    for i in range(len(hs)):
        for j in range(i + 1, len(hs)):
            for k in range(j + 1, len(hs)):
                m = np.array([_space(hs[i]), _space(hs[j]), _space(hs[k])]).T
                if np.linalg.matrix_rank(m) != 2:
                    continue
                v = np.linalg.svd(m)[2][-1]
                n += bool((v > 1e-12).all() or (v < -1e-12).all())
    return n


@lru_cache(maxsize=None)
def _all_null(tmax: int) -> NDArray[np.int64]:
    return freeze(np.concatenate([null_headings(T) for T in range(1, tmax + 1)]))


@lru_cache(maxsize=None)
def _triples(K: int) -> tuple[int, Mapping[tuple[int, int], int]]:
    """Ordered triples (d1, d2, d3) of null headings, T_i >= 1, adding to K (1, 1, 1, 1): the total and the count by
    (T_1, T_2)."""
    total = 4 * K
    allv = _all_null(total - 2)
    t = allv.sum(axis=1)
    P = np.full(4, K, dtype=np.int64)
    by: Counter[tuple[int, int]] = Counter()
    for d1 in allv:
        T1 = int(d1.sum())
        rest = allv[t <= total - T1 - 1]
        d3 = P - d1 - rest
        ok = (d3 * d3).sum(axis=1) == (d3.sum(axis=1)) ** 2
        if ok.any():
            for T2, n in zip(*np.unique(rest[ok].sum(axis=1), return_counts=True)):
                by[(T1, int(T2))] += int(n)
    return sum(by.values()), freeze(dict(by))


def lights_at_rest(n: int, K: int) -> int:
    """The ordered n-tuples of null headings on the net (T_i >= 1) adding to K (1, 1, 1, 1), n = 1, 2, 3."""
    if n == 1:
        return int(form((K,) * 4) == 0)
    if n == 2:
        return len(null_headings(2 * K))          # T_1 = 2 K forces Q(K (1,1,1,1) - d_1) = 0 (by hand: -12 K^2 + 6 K T_1)
    if n == 3:
        return _triples(int(K))[0]
    raise ValueError("n = 1, 2 or 3")


def dalitz(K: int) -> Mapping[tuple[int, int], int]:
    """Three lights at rest counted by (T_1, T_2)."""
    return _triples(int(K))[1]


def dalitz_bands(K: int, bands: int = 3) -> list[float]:
    """The mean count per (T_1, T_2) inside the Dalitz triangle (T_1, T_2 < 2 K, T_1 + T_2 > 2 K), in `bands` equal
    bands of T_1: flat for the textbook's phase space."""
    by = dalitz(K)
    sums = [0] * bands
    cells = [0] * bands
    for T1 in range(1, 2 * K):
        b = min(bands - 1, (T1 * bands) // (2 * K))
        for T2 in range(2 * K - T1 + 1, 2 * K):
            sums[b] += by.get((T1, T2), 0)
            cells[b] += 1
    if 0 in cells:
        raise ValueError(f"K = {K} leaves a band of the Dalitz triangle empty")
    return [s / c for s, c in zip(sums, cells)]

"""Signed histories: a line that ticks and meets the vacuum's roots at corners (run 2282).

E8's structure constants: [E_a, E_b] = eps(a, b) E_(a+b) when a + b is a root, with the standard bimultiplicative sign
eps(a, b) = prod_ij e_ij^(a_i b_j) on simple-root coordinates, e_ii = -1, e_ij = -1 for i < j joined in the diagram,
+1 otherwise (Frenkel-Kac). A line is a root that ticks (a -> W a); on a tick it may meet a vacuum root h with
<a, h> = -1 and become a + h, with amplitude g eps(a, h). The amplitude for a line to come back to itself after N ticks
with k corners is a sum over histories, signed (Feynman) or unsigned (counting). Put in: the vacuum's set of roots,
that one tick allows at most one corner, and that the tick moves E_a to E_(Wa) with no sign.
"""
from __future__ import annotations

from functools import lru_cache
from typing import Iterable

import numpy as np
from numpy.typing import NDArray

from .e8 import CARTAN, INDEX, ROOTS, Root, act, inner
from .tick import tick_matrix

N_ROOTS = len(ROOTS)


@lru_cache(maxsize=None)
def _e() -> tuple[tuple[int, ...], ...]:
    out: list[tuple[int, ...]] = []
    for i in range(8):
        row: list[int] = []
        for j in range(8):
            row.append(-1 if i == j or (i < j and int(CARTAN[i][j]) == -1) else 1)
        out.append(tuple(row))
    return tuple(out)


def eps(a: Root, b: Root) -> int:
    """The sign of [E_a, E_b] = eps(a, b) E_(a+b)."""
    e = _e()
    s = 0
    for i in range(8):
        if a[i] % 2 == 0:
            continue
        for j in range(8):
            if b[j] % 2 and e[i][j] == -1:
                s += 1
    return -1 if s % 2 else 1


def tick_perm() -> NDArray[np.int64]:
    """Index of W a for every root a."""
    W = tick_matrix()
    return np.array([INDEX[act(W, r)] for r in ROOTS], dtype=np.int64)


def corner_matrix(vacuum: Iterable[Root], signed: bool = True) -> NDArray[np.int64]:
    """M[b, a] = sum over vacuum roots h with <a, h> = -1 and a + h = b of eps(a, h) (or 1)."""
    M = np.zeros((N_ROOTS, N_ROOTS), dtype=np.int64)
    vac = list(vacuum)
    for ia, a in enumerate(ROOTS):
        for h in vac:
            if inner(a, h) == -1:
                b = tuple(x + y for x, y in zip(a, h))
                M[INDEX[b], ia] += eps(a, h) if signed else 1
    return M


def histories(start: Root, M: NDArray[np.int64], n_ticks: int, k_max: int) -> NDArray[np.int64]:
    """amp[N, k, b]: sum over histories of N ticks with k corners from `start` to root b."""
    perm = tick_perm()
    v = np.zeros((k_max + 1, N_ROOTS), dtype=np.int64)
    v[0, INDEX[start]] = 1
    out = np.zeros((n_ticks + 1, k_max + 1, N_ROOTS), dtype=np.int64)
    out[0] = v
    for n in range(1, n_ticks + 1):
        w = np.zeros_like(v)
        w[:, perm] = v
        new = w.copy()
        new[1:] += (M @ w[:-1].T).T
        v = new
        out[n] = v
    return out


def returns(start: Root, M: NDArray[np.int64], n_ticks: int, k_max: int) -> NDArray[np.int64]:
    """A[N, k]: amplitude to come back to `start` after N ticks with k corners."""
    return histories(start, M, n_ticks, k_max)[:, :, INDEX[start]]

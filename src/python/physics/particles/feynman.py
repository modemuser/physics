"""Signed histories: a line that ticks and meets the standing roots at corners (run 2282).

E8's structure constants: [E_a, E_b] = eps(a, b) E_(a+b) when a + b is a root, with the standard bimultiplicative sign
eps(a, b) = prod_ij e_ij^(a_i b_j) on simple-root coordinates, e_ii = -1, e_ij = -1 for i < j joined in the diagram,
+1 otherwise (Frenkel-Kac). A line is a root that ticks (a -> W a); on a tick it may meet a standing root h with
<a, h> = -1 and become a + h, with amplitude g eps(a, h). The amplitude for a line to come back to itself after N ticks
with k corners is a sum over histories, signed (Feynman) or unsigned (counting). Put in: the set of standing roots (the roots the tick keeps standing for every meeting to borrow from; seen
through the modem, the Higgs field),
that one tick allows at most one corner, and that the tick moves E_a to E_(Wa) with no sign.
"""
from __future__ import annotations

from functools import lru_cache
from typing import Iterable

import numpy as np
from numpy.typing import NDArray

from physics.e8 import CARTAN, INDEX, ROOTS, Root, act, inner
from physics.machine.tick import tick_matrix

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


def corner_matrix(standing: Iterable[Root], signed: bool = True) -> NDArray[np.int64]:
    """M[b, a] = sum over standing roots h with <a, h> = -1 and a + h = b of eps(a, h) (or 1)."""
    M = np.zeros((N_ROOTS, N_ROOTS), dtype=np.int64)
    vac = list(standing)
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


def theta_bits() -> NDArray[np.int64]:
    """<a, theta> for every root: the level step a line with root a takes on a tick."""
    from physics.machine.tick import _THETA_ROW  # pyright: ignore[reportPrivateUsage]
    return np.array([int(_THETA_ROW @ np.array(r, dtype=np.int64)) for r in ROOTS], dtype=np.int64)


def histories_stack(start: Root, M: NDArray[np.int64], n_ticks: int, k_max: int,
                    span: int = 200) -> NDArray[np.int64]:
    """amp[k, n + span, b] after n_ticks: histories on E9's stack (root, level), level -= <a, theta> before each tick,
    a corner with a standing root at level 0 keeps the level."""
    perm, g = tick_perm(), theta_bits()
    v = np.zeros((k_max + 1, 2 * span + 1, N_ROOTS), dtype=np.int64)
    v[0, span, INDEX[start]] = 1
    for _ in range(n_ticks):
        w = np.zeros_like(v)
        for step in np.unique(g):
            idx = np.where(g == step)[0]
            sh = -int(step)
            src = v[:, :, idx]
            if sh >= 0:
                w[:, sh:, perm[idx]] += src[:, :2 * span + 1 - sh, :]
            else:
                w[:, :sh, perm[idx]] += src[:, -sh:, :]
        new = w.copy()
        new[1:] += np.einsum("ij,klj->kli", M, w[:-1])
        v = new
    return v

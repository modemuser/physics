"""The full tick on E12 = E8 + L4 (CRY-1057 in Lean; CRY-NEW-235): what the tick does to a root and to the links.

One tick, three forms on the same vectors (run 2443): the machine's w keeps E8's form; the modem's tick (restricted)
keeps E8 with four mutually orthogonal null links (four E9 stacks); the full T_j keeps E12's form, where the links
pair with each other. Each keeps its own form and not the next one's.

In the split basis (a vector of E8 in root coordinates A, and its coordinates c on the four null links n_0..n_3, with
<n_i, n_i> = 0 and <n_i, n_k> = -1), the tick T_j that lays its bit on link j is

    T_j = [[ w,                theta (1 - e_j)^T     ],
           [ n_j theta^T G w,  I + n_j (1 - e_j)^T    ]]

    T_j (A + sum_k c_k n_k) = (w A + s theta) + (c + (g + s) e_j),   g = <w A, theta>,  s = sum_{k != j} c_k.

The machine's tick (modem.screen.chronons) and the places (modem.screen.places) use the restriction s = 0: (A, c) -> (w A, c + g e_j).
The full T_j is an isometry of E12's form; it is not of finite order. Laid in the order t mod 4 it stretches by
lambda_12 = 1.26123... a tick, the largest eigenvalue of E12's Coxeter element (four ticks have the factor
x^2 + x + 1 of E12's Coxeter polynomial): the 0 and the 1 of the restriction remove exactly this stretch.
"""
from __future__ import annotations

from typing import Sequence

import numpy as np

from physics.math import e8
from physics.machine import tick
from physics.modem.stack import links as L
from physics.math.counts import RANK, LINKS

def w() -> np.ndarray:
    """the machine's tick in use, read at the call"""
    return np.array(tick.tick_matrix(), dtype=np.int64)


THETA = np.array(e8.THETA, dtype=np.int64)
G8 = np.array(e8.CARTAN, dtype=np.int64)
ROW = THETA @ G8                                         # <x, theta> = ROW @ x
G12 = np.block([[G8, np.zeros((RANK, LINKS), dtype=np.int64)],
                [np.zeros((LINKS, RANK), dtype=np.int64), np.eye(LINKS, dtype=np.int64) - np.ones((LINKS, LINKS), dtype=np.int64)]])

G_MODEM = np.block([[G8, np.zeros((RANK, LINKS), dtype=np.int64)],
                    [np.zeros((LINKS, RANK), dtype=np.int64), np.zeros((LINKS, LINKS), dtype=np.int64)]])
"""The modem's form (run 2443): E8 with four null links that do not pair with each other, four stacks side by side, each
link a delta of E9 (the radical of E9's form). E12's form G12 differs only by the links' mutual pairing <n_i, n_k> = -1."""


def restricted(j: int) -> np.ndarray:
    """The modem's tick: (A, c) -> (w A, c + g e_j), [[w, 0], [n_j theta^T G w, I]]. It keeps G_MODEM (not G12): the
    0 and the 1 are forced, as in E9, where every isometry fixes the radical delta."""
    m = np.zeros((RANK + LINKS, RANK + LINKS), dtype=np.int64)
    m[:RANK, :RANK] = w()
    m[RANK:, RANK:] = np.eye(LINKS, dtype=np.int64)
    m[RANK + j, :RANK] = ROW @ w()
    return m


def matrix(j: int) -> np.ndarray:
    """T_j as a 12 x 12 integer matrix on (A, c)."""
    m = np.zeros((RANK + LINKS, RANK + LINKS), dtype=np.int64)
    m[:RANK, :RANK] = w()
    m[RANK:, RANK:] = np.eye(LINKS, dtype=np.int64)
    m[RANK + j, :RANK] = ROW @ w()
    for k in range(LINKS):
        if k != j:
            m[:RANK, RANK + k] = THETA
            m[RANK + j, RANK + k] += 1
    return m


def apply(j: int, A: Sequence[int], c: Sequence[int]) -> tuple[np.ndarray, np.ndarray]:
    """One tick on link j: (A, c) -> (w A + s theta, c + (g + s) e_j)."""
    A, c = np.array(A, dtype=np.int64), np.array(c, dtype=np.int64)
    s = int(c.sum() - c[j])
    wA = w() @ A
    c2 = c.copy()
    c2[j] += int(ROW @ wA) + s
    return wA + s * THETA, c2


def product(order: str, ticks: int) -> np.ndarray:
    """T_(L(ticks-1)) ... T_(L(0)) for a link order of modem.stack.links (object integers: no overflow)."""
    P = np.eye(RANK + LINKS, dtype=object)
    for t in range(ticks):
        P = matrix(L.link(t, order)).astype(object).dot(P)
    return P

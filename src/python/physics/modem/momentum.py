"""Energy, momentum and mass read through the modem (run 2447): the shape physics gives, pushed onto the tick.

The move of a body over a window is c = M_w a (modem.durations.link_map; a the summed root of its chronons), a
4-vector on E12's four null links with the form eta = 1 - J (<n_i, n_i> = 0, <n_i, n_j> = -1). Read as:

    E(c) = (1/4) sum_j c_j          the time part (the links' common move)
    p(c) = c - E(c)                 the space part
    m2(c) = -c^T eta c = (sum c)^2 - |c|^2      the invariant: 0 on one link (light), 12 E^2 for c = E (1, 1, 1, 1)

The tests (tests/modem/test_momentum.py) hold the shape: what holds, and, named 'owed', exactly how it fails today.
"""
from __future__ import annotations

from typing import Iterable, Sequence

import numpy as np

from physics.modem import durations as D
from physics.modem import links as L
from physics.modem import modulation as Mo

ETA = np.eye(4, dtype=np.int64) - np.ones((4, 4), dtype=np.int64)


def move(roots: Iterable[Sequence[int]], window: int, start: int = 0, order: str = L.DEFAULT) -> np.ndarray:
    """c = M_w (sum of the roots): the body's move on the four links over the window."""
    A = sum((np.array(r, dtype=np.int64) for r in roots), np.zeros(8, dtype=np.int64))
    return D.link_map(window, start, order) @ A


def move_in(root: Sequence[int], seq: Sequence[int], window: int) -> np.ndarray:
    """The move under an explicit link sequence (tick t on link seq[t mod len(seq)]), for orders not in modem.links."""
    from physics import e8
    from physics.machine import tick
    W = np.array(tick.tick_matrix(), dtype=np.int64)
    row = np.array(e8.THETA, dtype=np.int64) @ np.array(e8.CARTAN, dtype=np.int64)
    v, c = W @ np.array(root, dtype=np.int64), np.zeros(4, dtype=np.int64)
    for t in range(window):
        c[seq[t % len(seq)]] += row @ v
        v = W @ v
    return c


def energy(c: np.ndarray) -> float:
    return float(np.sum(c)) / 4


def momentum(c: np.ndarray) -> np.ndarray:
    return np.asarray(c, dtype=float) - energy(c)


def m2(c: np.ndarray) -> int:
    """-c^T (1 - J) c: zero for a move on one link (light), positive for a move along the links' time."""
    c = np.asarray(c, dtype=np.int64)
    return int(-(c @ ETA @ c))


def mass_form(window: int, order: str = L.DEFAULT) -> np.ndarray:
    """Q = -M^T eta M averaged over the start: m2 of a root's move as a quadratic form on E8."""
    Q = np.zeros((8, 8))
    for s in range(120):
        M = D.link_map(window, s, order).astype(float)
        Q += -M.T @ ETA @ M
    return Q / 120


def clock_split(window: int, order: str = L.DEFAULT) -> tuple[np.ndarray, float]:
    """(k, residual): m2 = sum_d k_d |P_d a|^2 over the carriers (steady, 2, 3, 5), by least squares on the forms;
    residual 0 when the mass form is exactly a combination of the tick's clocks."""
    Q = mass_form(window, order)
    B = np.array([Mo.form(d).astype(float).ravel() / 30 for d in Mo.CARRIERS]).T
    k, *_ = np.linalg.lstsq(B, Q.ravel(), rcond=None)
    return k, float(np.linalg.norm(B @ k - Q.ravel()) / np.linalg.norm(Q.ravel()))


def brightness(roots: Iterable[Sequence[int]]) -> int:
    """The quadratic candidate for energy: the summed brightness of a body's chronons, sum |a_i|^2 (every root 2)."""
    from physics.e8 import CARTAN
    G = np.array(CARTAN, dtype=np.int64)
    return int(sum(int(np.array(r) @ G @ np.array(r)) for r in roots))

"""The sum over ways with the observer's phases (run 2444): E12's form reads the tick, the stretch is divided out.

A way is a choice of link at each of n ticks (4^n ways). A chronon starts as a root at place 0 and after a way is
v_w = T_(j_n) ... T_(j_1) v_0, with the full tick of modem.stack.e12_tick (or the modem's restricted tick, as a control).
The observer's clock is the full tick over one period of the default link order, P; its eigenvalues on the unit circle
are the observer's phases (CRY-NEW-238). The amplitude of a way is the phase of its projection on a left eigenvector of
P for one circle eigenvalue: the projection removes the stretch's directions, keeping only the phase removes growth on
the circle. Ways are grouped by place (the link part of v_w): at a place S = sum of the amplitudes, I = |S|^2 / n.
Readings, not forced: the clock's period, which circle eigenvalue, phase only.
"""
from __future__ import annotations

from dataclasses import dataclass

import numpy as np

from physics.math import alphabet
from physics.modem.stack import e12_tick as F
from physics.modem.stack import links as L
from physics.math.counts import RANK


def clock(order: str = L.DEFAULT, period: int = 8) -> list[tuple[float, np.ndarray]]:
    """The observer's phases: (angle in turns, left eigenvector) for each circle eigenvalue of P with angle in (0, 1/2]."""
    full_turn = alphabet.turn()
    P = np.array(F.product(order, period), dtype=float)
    w, V = np.linalg.eig(P)
    left = np.linalg.inv(V)
    out = []
    for k, mu in enumerate(w):
        ang = float(np.angle(mu)) / full_turn
        if abs(abs(mu) - 1) < 1e-9 and 1e-9 < ang <= 0.5 + 1e-12:
            out.append((ang, left[k]))
    return sorted(out, key=lambda x: x[0])


def ways(n: int, root, tick: str = "full") -> np.ndarray:
    """v_w for all 4^n ways, rows in the order of the ways (the first tick's link is the slowest index)."""
    mats = [F.matrix(j) if tick == "full" else F.restricted(j) for j in range(4)]
    v = np.concatenate([np.array(root, dtype=np.int64), np.zeros(4, dtype=np.int64)])[None, :]
    for _ in range(n):
        v = np.concatenate([v @ m.T for m in mats], axis=1).reshape(-1, 12)
    return v


@dataclass(frozen=True)
class Screen:
    places: np.ndarray        # (k, 4) the distinct places
    count: np.ndarray         # ways to each place
    total: np.ndarray         # complex sum of the amplitudes at each place

    @property
    def visibility(self) -> np.ndarray:
        """I = |S|^2 / n at each place: n if all in phase, 1 on average for random phases, 0 if they cancel."""
        return np.abs(self.total) ** 2 / self.count

    def ratio(self) -> float:
        """sum |S|^2 / sum n over places reached by two or more ways."""
        m = self.count >= 2
        return float((np.abs(self.total[m]) ** 2).sum() / self.count[m].sum())

    def coherence(self) -> float:
        """sum |S|^2 / sum n^2 over places reached by two or more ways: 1 if every place's ways are in phase, about
        1/n for random phases."""
        m = self.count >= 2
        return float((np.abs(self.total[m]) ** 2).sum() / (self.count[m].astype(float) ** 2).sum())


def screen(v: np.ndarray, row: np.ndarray | None = None, phases: np.ndarray | None = None) -> Screen:
    """Group ways by place; amplitudes are the phases of v @ row (or given phases)."""
    I = alphabet.i()  # the chronon's i
    if phases is None:
        a = v.astype(float) @ row
        phases = a / np.abs(a)
    places, inv, count = np.unique(v[:, RANK:], axis=0, return_inverse=True, return_counts=True)
    inv = inv.ravel()
    total = np.bincount(inv, weights=phases.real, minlength=len(places)) + I * np.bincount(inv, weights=phases.imag, minlength=len(places))
    return Screen(places, count, total)

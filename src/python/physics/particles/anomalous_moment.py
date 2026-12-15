"""The anomalous magnetic moment on the signed histories (run 2591): g = 2 from the walk, the loop from the histories.

A line is a charged lepton root a (the five right singlets e, the ten L of charge -1). It ticks with the lifted tick S
(order 30, physics.particles.feynman) and may take one corner a tick, g_c eps(a, h) with a standing root h,
<a, h> = -1, a -> a + h. An external field acts at one tick by a diagonal insertion X on the line's root then:

    the charge   Q(a) = (1/6) sum_i <chi_i, a> + (1/2) <u2, a>    (physics.light: the photon's Cartan element)
    the turn     J(a) = sigma(a), the screen's turn of the root  (physics.modem.angular_momentum.screen_spin)
                 J_theta(a) = <a, theta>/2, E9's theta su(2)     (physics.modem.walk_spin, item 4)

    A_X^(k)(N) = sum over histories a -> a in N ticks with k corners of amp x sum_(t<N) X(line at t)
               = sum_t sum_(k1 + k2 = k) row_(N-t)^(k2) X col_t^(k1)

with col_t the matrix power ((1 + g_c C) S)^t applied to E_a and row_s the same power read back to a, cut by order:
no history is listed. The g-factor is the walk's Dirac value times the loop's change of the turn's coupling over the
charge's,

    g(g_c) = g_Dirac [A_J(g_c)/A_J^(0)] / [A_Q(g_c)/A_Q^(0)],     a = g/2 - 1 = sum_k a_k g_c^k,

so the return amplitude (the self-energy) cancels in the ratio, as Ward's identity cancels it in QED.

The photon, two ways: its Cartan element (cartan_corners: keeps the root, multiplies it by its charge) or its twelve
roots +-chi_1..+-chi_5 (the e^c roots, the day's five chronons) and +-u2 (the W root), standing as corners of amplitude
one (photon_corners); the set is closed under the tick.

Choices of this construction, for the ledger: the photon's twelve roots at amplitude one, the screen's turn as the
spin, the corner's amplitude squared read as the fine-structure constant (alpha = g_c^2), the day as the loop's window.
"""
from __future__ import annotations

from fractions import Fraction
from functools import lru_cache
from math import lcm
from typing import Callable, Mapping, Sequence

import numpy as np
from numpy.typing import NDArray

from physics import particles as P
from physics.e8 import INDEX, ROOTS, THETA, Root, inner
from physics.light import CHRONON_WEIGHT, W_WEIGHT, light_charge
from physics.machine.tick import DAY
from physics.modem import walk_spin
from physics.modem.angular_momentum import screen_spin
from physics.modem.screen import U2, five_chi
from physics.particles import feynman

N_ROOTS = len(ROOTS)
CARTAN_SCALE = 6          # 6 Q is whole on every root (the photon's weights 1/6 and 1/2)


# ---- the objects --------------------------------------------------------------------------------------------------

def dirac_g(m: float) -> float:
    """g at zero corners: the walk's Gordon split sum x x j = 2 S / tan m (modem.walk_spin.gordon_ratio) is g = 2."""
    return 2 * walk_spin.gordon_ratio(m)


def lines() -> dict[str, list[Root]]:
    """The charged leptons: the right singlets e and the L of charge -1."""
    return {"e": [p.root for p in P.all_particles() if p.name == "e"],
            "L": [p.root for p in P.all_particles() if p.name == "L" and p.charge == -1]}


def photon_weights() -> dict[Root, Fraction]:
    """The photon's twelve roots with their Cartan weights: +-chi_i at +-1/6 x 1/2 each way, +-u2 at +-1/2 x 1/2, so
    sum_b w_b <b, a> = Q(a) (the pair (b, -b) counted from both ends)."""
    out: dict[Root, Fraction] = {}
    for b, w in [(Root(c), CHRONON_WEIGHT) for c in five_chi()] + [(Root(U2), W_WEIGHT)]:
        out[b] = w / 2
        out[Root(tuple(-x for x in b))] = -w / 2
    return out


def photon_roots() -> list[Root]:
    return list(photon_weights())


def inner_frac(a: Root, b: Root) -> Fraction:
    return Fraction(inner(a, b))


def photon_corners(signed: bool = True) -> NDArray[np.int64]:
    """(P2) the photon's twelve roots standing, each corner g_c eps(a, h) (feynman.corner_matrix)."""
    return feynman.corner_matrix(photon_roots(), signed)


def cartan_corners() -> NDArray[np.int64]:
    """(P1) the photon as its Cartan element: [h_q, E_a] = Q(a) E_a, the root kept; stored as 6 Q (whole)."""
    return np.diag([int(CARTAN_SCALE * light_charge(r)) for r in ROOTS]).astype(np.int64)


@lru_cache(maxsize=None)
def turn(a: Root) -> Fraction:
    """The screen's turn of a root (run 2571)."""
    return screen_spin(tuple(a))


def theta_turn(a: Root) -> Fraction:
    """J_3 of E9's theta su(2): <a, theta>/2."""
    return Fraction(inner(a, THETA), 2)


def charge(a: Root) -> Fraction:
    return light_charge(a)


# ---- the insertion, by matrix powers ----------------------------------------------------------------------------

def _graded_powers(start: Root, M: NDArray[np.int64], n_ticks: int, k_max: int
                   ) -> tuple[list[NDArray[np.int64]], list[NDArray[np.int64]]]:
    """cols[t][k] = (step^t E_a) cut at k corners; rows[s][k] = (E_a^T step^s) cut at k corners; step = (1 + C) S."""
    S = feynman.signed_tick(DAY)
    MS = M @ S
    col = np.zeros((k_max + 1, N_ROOTS), dtype=np.int64)
    col[0, INDEX[tuple(start)]] = 1
    row = col.copy()
    cols, rows = [col], [row]
    for _ in range(n_ticks):
        w = (S @ col.T).T
        new = w.copy()
        new[1:] += (M @ w[:-1].T).T
        col = new
        r = row @ S
        r[1:] += row[:-1] @ MS
        row = r
        cols.append(col)
        rows.append(row)
    return cols, rows


def insertion(start: Root, M: NDArray[np.int64], n_ticks: int, k_max: int,
              X: Mapping[Root, Fraction] | Callable[[Root], Fraction]) -> list[Fraction]:
    """A_X^(k)(N), k = 0..k_max, exact: the insertion of X at each tick t < N on every history a -> a."""
    f = X if callable(X) else (lambda r: X[r])
    vals = [Fraction(f(r)) for r in ROOTS]
    d = lcm(*(v.denominator for v in vals))
    x = np.array([int(v * d) for v in vals], dtype=np.int64)
    cols, rows = _graded_powers(start, M, n_ticks, k_max)
    out = [0] * (k_max + 1)
    for t in range(n_ticks):
        c, r = cols[t] * x[None, :], rows[n_ticks - t]
        for k1 in range(k_max + 1):
            for k2 in range(k_max + 1 - k1):
                out[k1 + k2] += int(r[k2] @ c[k1])
    return [Fraction(v, d) for v in out]


def _divide(num: Sequence[Fraction], den: Sequence[Fraction]) -> list[Fraction]:
    """Power series num/den, as many terms as num has."""
    q: list[Fraction] = []
    for k in range(len(num)):
        q.append((num[k] - sum((q[j] * den[k - j] for j in range(k)), Fraction(0))) / den[0])
    return q


def anomaly_series(start: Root, M: NDArray[np.int64], n_ticks: int, k_max: int,
                   turn_of: Callable[[Root], Fraction] = turn) -> list[Fraction] | None:
    """a_k with a = g/2 - 1 = sum_k a_k g_c^k, g = 2 [A_J/A_J^(0)]/[A_Q/A_Q^(0)]; None if an insertion has no tree."""
    AJ = insertion(start, M, n_ticks, k_max, turn_of)
    AQ = insertion(start, M, n_ticks, k_max, charge)
    if AJ[0] == 0 or AQ[0] == 0:
        return None
    ratio = _divide([v / AJ[0] for v in AJ], [v / AQ[0] for v in AQ])
    return [ratio[0] - 1] + ratio[1:]


def anomaly_by_line(M: NDArray[np.int64], n_ticks: int, k_max: int,
                    turn_of: Callable[[Root], Fraction] = turn) -> dict[str, list[list[Fraction] | None]]:
    return {name: [anomaly_series(a, M, n_ticks, k_max, turn_of) for a in roots] for name, roots in lines().items()}


def anomaly(alpha: float, series: Sequence[Fraction]) -> float:
    """a = sum_k a_k g_c^k with g_c^2 = alpha."""
    return sum(float(c) * alpha ** (k / 2) for k, c in enumerate(series))


# ---- the cost: what the matrix power collapses ------------------------------------------------------------------

def history_counts(start: Root, n_ticks: int, k_max: int) -> tuple[list[int], list[int]]:
    """(returning, all): the number of single histories with k corners of the photon's roots in n ticks that come back
    to the start, and that end anywhere (unsigned tick and corners, every history counted once)."""
    h = feynman.histories(start, photon_corners(signed=False), n_ticks, k_max, lifted=False)[n_ticks]
    return [int(h[k, INDEX[tuple(start)]]) for k in range(k_max + 1)], [int(h[k].sum()) for k in range(k_max + 1)]


def matrix_products(n_ticks: int, k_max: int) -> int:
    """Products of a 240-vector with the step's two tables, forward and back, for every order up to k_max."""
    return 2 * n_ticks * (k_max + 1)

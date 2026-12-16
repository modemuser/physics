"""Energy, momentum and mass read through the modem (run 2447): the shape physics gives, pushed onto the tick.

The move of a body over a window is c = M_w a (modem.demodulation.durations.link_map; a the summed root of its chronons), a
4-vector on E12's four null links with the form eta = 1 - J (<n_i, n_i> = 0, <n_i, n_j> = -1). Read as:

    E(c) = (1/4) sum_j c_j          the time part (the links' common move)
    p(c) = c - E(c)                 the space part
    m2(c) = -c^T eta c = (sum c)^2 - |c|^2      the invariant: 0 on one link (light), 12 E^2 for c = E (1, 1, 1, 1)

The tests (tests/modem/translation/test_momentum.py) hold the shape: what holds, and, named 'owed', exactly how it fails today.
"""
from __future__ import annotations

import functools
from collections.abc import Mapping
from typing import Iterable, Sequence

import numpy as np

from physics.math.alphabet import BETH, DALETH
from physics.cache import freeze
from physics.modem.demodulation import durations as D
from physics.modem.stack import links as L
from physics.modem import modulation as Mo
from physics.math.counts import RANK
from physics.modem import day_sums

ETA = np.eye(4, dtype=np.int64) - np.ones((4, 4), dtype=np.int64)


def move(roots: Iterable[Sequence[int]], window: int, start: int = 0, order: str = L.DEFAULT) -> np.ndarray:
    """c = M_w (sum of the roots): the body's move on the four links over the window."""
    A = sum((np.array(r, dtype=np.int64) for r in roots), np.zeros(RANK, dtype=np.int64))
    return D.link_map(window, start, order) @ A


def move_in(root: Sequence[int], seq: Sequence[int], window: int) -> np.ndarray:
    """The move under an explicit link sequence (tick t on link seq[t mod len(seq)]), for orders not in modem.stack.links."""
    from physics.math import e8
    from physics.machine import tick
    from physics.modem import day_sums
    w = np.array(tick.tick_matrix(), dtype=np.int64)
    row = np.array(e8.THETA, dtype=np.int64) @ np.array(e8.CARTAN, dtype=np.int64)
    v, c = w @ np.array(root, dtype=np.int64), np.zeros(4, dtype=np.int64)
    for t in range(window):
        c[seq[t % len(seq)]] += row @ v
        v = w @ v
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
    Q = np.zeros((RANK, RANK))
    for s in range(BETH):
        M = D.link_map(window, s, order).astype(float)
        Q += -M.T @ ETA @ M
    return Q / BETH


def clock_split(window: int, order: str = L.DEFAULT) -> tuple[np.ndarray, float]:
    """(k, residual): m2 = sum_d k_d |P_d a|^2 over the carriers (steady, 2, 3, 5), by least squares on the forms;
    residual 0 when the mass form is exactly a combination of the tick's clocks."""
    Q = mass_form(window, order)
    B = np.array([Mo.form(d).astype(float).ravel() / DALETH for d in Mo.CARRIERS]).T
    k, *_ = np.linalg.lstsq(B, Q.ravel(), rcond=None)
    return k, float(np.linalg.norm(B @ k - Q.ravel()) / np.linalg.norm(Q.ravel()))


def brightness(roots: Iterable[Sequence[int]]) -> int:
    """The quadratic candidate for energy: the summed brightness of a body's chronons, sum |a_i|^2 (every root 2)."""
    from physics.math.e8 import CARTAN
    G = np.array(CARTAN, dtype=np.int64)
    return int(sum(int(np.array(r) @ G @ np.array(r)) for r in roots))


# ---- where energy and momentum land on the tick's clocks (run 2449) ----------------------------------------------------
# The tick acts on quadratic forms by B -> w^T B w. A day's sum of a form is fixed by it: energy is a w-invariant form.
# A form summed over the ticks of one parity is fixed by w^2; its part that w negates is what flips between even and
# odd links: momentum. Both spaces are computed exactly here.

def _form_basis() -> list[tuple[int, int]]:
    return [(i, j) for i in range(RANK) for j in range(i, RANK)]


def _conjugation():
    import sympy as sp
    from physics.machine import tick
    w = sp.Matrix(tick.tick_matrix())
    idx = _form_basis()
    cols = []
    for m in range(len(idx)):
        B = sp.zeros(RANK, RANK)
        i, j = idx[m]
        B[i, j] = B[j, i] = 1
        C = w.T * B * w
        cols.append(sp.Matrix([C[i, j] for i, j in idx]))
    return sp.Matrix.hstack(*cols), idx


@functools.lru_cache(maxsize=None)
def tick_forms(sign: int) -> tuple:
    """The symmetric forms B on E8 with w^T B w = sign B, as exact sympy matrices: sign +1 the energies (dimension 5),
    sign -1 the momenta that flip with the tick's parity (dimension 1)."""
    import sympy as sp
    C, idx = _conjugation()
    out = []
    for v in (C - sign * sp.eye(len(idx))).nullspace():
        B = sp.zeros(RANK, RANK)
        for k, (i, j) in enumerate(idx):
            B[i, j] = B[j, i] = v[k]
        out.append(B)
    return freeze(tuple(out))


@functools.lru_cache(maxsize=None)
def clock_projectors() -> Mapping:
    """P_d, the tick's clocks as exact projectors on E8 (sympy), from the brightness forms: form(d) = 30 G P_d."""
    import sympy as sp
    from physics.math import e8
    Gi = sp.Matrix(e8.CARTAN).inv()
    return freeze({d: Gi * sp.Matrix(Mo.form(d).tolist()) / DALETH for d in Mo.CARRIERS})


def clock_blocks(B) -> tuple:
    """The pairs of clocks (d, e) on which the form B has a nonzero block P_d^T B P_e."""
    P = clock_projectors()
    return tuple((d, e) for d in Mo.CARRIERS for e in Mo.CARRIERS if not (P[d].T * B * P[e]).is_zero_matrix)


# ---- the one place: energy, momentum and mass on the modem's projection (run 2449) -----------------------------------

def seesaw(root):
    """A chronon's day read through the modem's projection: its two sides (E_even, E_odd), the squared bits on even and
    on odd ticks, are the projection's two counts. from_counts(E_odd, E_even) gives B = E (energy), B u = p (momentum,
    E_even - E_odd), B^2 interval = m^2 = 4 E_even E_odd (mass), u = v = tanh(phi) (velocity, rapidity phi),
    N = E_odd / E_even = exp(-2 phi). One tick swaps the sides: p -> -p, E and m kept."""
    from physics.modem.screen import reflect as F
    from physics.modem import projection
    ev, od = F.sides(root)
    return projection.from_counts(od, ev)


def seesaw_boost(root, y: float) -> tuple[float, float, float]:
    """Boost the chronon's seesaw by rapidity y: (E_e, E_o) -> (E_e e^y, E_o e^-y), returning (E', p', m^2)."""
    import math
    from physics.modem.screen import reflect as F
    ev, od = F.sides(root)
    ep = ev * math.exp(y)
    op = od * math.exp(-y)
    return ep + op, ep - op, 4.0 * ep * op


# ---- a chronon's velocity on the waves, and a move's speed on the screen (run 2510) --------------------------------------

def wave_velocity(root):
    """u = f s2 / (15 E) from the clocks alone: f the day's sum (the steady wave), s2 its alternating sum (the wave of
    period two), E = b1 + 15 b2 + 10 b3 + 6 b5 the brightness weighted by turns (exact Fraction)."""
    from fractions import Fraction
    from physics.machine import tick
    b = Mo.brightness(root)
    E = b[1] + 15 * b[2] + 10 * b[3] + 6 * b[5]
    return Fraction(day_sums.day_sum(root) * day_sums.alternating_sum(root)) / (15 * E)


def screen_speed(c) -> float:
    """|dx|/dt of a link move c on E12's screen (modem.modem.point): 1 for a move on one link (null), 0 for a body at rest."""
    from physics.modem import modem
    d = modem.point(tuple(int(x) for x in c))
    return float(np.linalg.norm(d[1:]) / d[0]) if d[0] else float("inf")

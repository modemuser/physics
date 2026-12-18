"""The bit of size two (run 2767): where the bit g = <w^t alpha, theta> is -2 or +2, what crosses the modem then, and
how the place moves.

    g_t(alpha) = <w^t alpha, theta>  in {-2, -1, 0, 1, 2} on 1, 56, 126, 56, 1 roots at any tick   [L CRY-1148, CRY-1234]
    |g_t(alpha)| = 2  <=>  w^t alpha = +-theta                                                     [L CRY-1645]

So 60 of the 240 roots (theta's ring and -theta's, thirty each) carry one bit of size two a day, at the tick they stand
on the root of the ninth reflection s_0 = s_theta; the other 180 are ternary all day.

What this module finds, all exact, from structure the package already has (the tick, the stack, the places):

    the stencil      around the size-two tick the bits are (0, -s, 2s, -s, 0), s = +-1: a second difference, so
                     the place on one line moves -s, +2s, -s and is back after three ticks
    the line         over any window of k >= 2 consecutive ticks |sum g| <= k for every root: only the single tick
                     exceeds one unit, by one
    the links        on E12's four links (the modem lays consecutive ticks on different links) the same window is
                     a displacement u = -s n_a + 2s n_b - s n_c with sum |u_j| = 4 > 3 links in three ticks
    the mirror level l = n + <alpha, theta>/2 (the stack level read from the mirror of s_0, which s_0 fixes) moves
                     by -(g_t + g_(t+1))/2 a tick: never more than one, but in halves
    the read-out     no nonzero vector v of E8's lattice reads every root ternary: max_r |<r, v>| >= 2, with equality
                     and only two roots of size two exactly when v is a root (E8 has no minuscule weight); theta is a
                     best read-out, not a broken one
    the closing root gamma (w gamma = -gamma, <gamma, theta> = 1; CRY-1100): at the size-two tick the pair
                     (<., theta>, <., gamma>) is (2s, s); the gamma bit has its own size two on +-gamma every tick

Nothing here names: which multiplets the 60 are is the dictionary's (tests/modem/stack/test_size_two.py).
"""
from __future__ import annotations

from fractions import Fraction
from functools import lru_cache

import numpy as np

from physics.math.counts import DAY, YEAR
from physics.math.e8 import CARTAN, ROOTS, THETA, Root, act, inner
from physics.machine import tick
from physics.modem.stack import levels
from physics.modem import readout
from physics.modem.stack import bit_readings as BR
from physics.modem.stack import links as L
from physics.cache import tick_cache


@tick_cache()
def size_two() -> tuple[tuple[Root, int, int], ...]:
    """Every (root, tick of the day, bit) with |bit| = 2, standard order."""
    return tuple((Root(r), t, g) for r in ROOTS for t, g in enumerate(readout.bits(r)) if abs(g) == 2)


def ternary(root: Root) -> bool:
    """All thirty bits of the root in {-1, 0, 1}."""
    return all(abs(g) <= 1 for g in readout.bits(root))


def stencil(root: Root, half: int = 2) -> tuple[int, ...]:
    """The bits from `half` ticks before to `half` ticks after the root's size-two tick (cyclic over the day)."""
    g = readout.bits(root)
    (t,) = [s for s, x in enumerate(g) if abs(x) == 2]
    return tuple(g[(t + d) % DAY] for d in range(-half, half + 1))


def line_excess(root: Root, k_min: int = 2, k_max: int = 2 * DAY, reading: str | None = None) -> int | Fraction:
    """max over windows of k consecutive ticks, k_min <= k <= k_max, of |sum of the bits| - k: the move on one line (the
    stack's level) beyond one unit a tick. Bits repeat each day, so windows up to two days cover every remainder. The bit
    read as a step by `reading` (modem.stack.bit_readings, run 2768), by default the ledger's (setting: bit_reading)."""
    g = [BR.velocity(x, reading) for x in readout.bits(root)]
    best = -10 ** 9
    for t0 in range(DAY):
        s = 0
        for k in range(1, k_max + 1):
            s += g[(t0 + k - 1) % DAY]
            if k >= k_min:
                best = max(best, abs(s) - k)
    return best


def link_path(root: Root, ticks: int = YEAR, order: str = L.DEFAULT, reading: str | None = None) -> list[tuple]:
    """The place of a lone chronon on the four links under the package's rule c -> c + g n_(link(t))
    (modem.screen.places, modem.stack.links), from c = 0: the point after each tick, the origin first. The bit read as a
    step by `reading` (modem.stack.bit_readings, run 2768), by default the ledger's (setting: bit_reading)."""
    g = [BR.velocity(x, reading) for x in readout.bits(root)]
    c, out = [0, 0, 0, 0], [(0, 0, 0, 0)]
    for t in range(ticks):
        c[L.link(t, order)] += g[t % DAY]
        out.append(tuple(c))
    return out


def link_excess(root: Root, k_min: int = 1, ticks: int = YEAR, order: str = L.DEFAULT,
                reading: str | None = None) -> int | Fraction:
    """max over windows k >= k_min (inside `ticks`) of sum_j |c_j(t + k) - c_j(t)| - k: links travelled beyond one a
    tick. The link order and the day both repeat within a year (120 ticks), so two years cover every window."""
    path = link_path(root, 2 * ticks, order, reading)
    whole = all(isinstance(x, int) for p in path for x in p)
    den = 1 if whole else int(np.lcm.reduce([Fraction(x).denominator for p in path for x in p]))
    c = np.array([[int(x * den) for x in p] for p in path], dtype=np.int64)       # the path in whole 1/den
    best = max(int(np.abs(c[k:k + ticks] - c[:ticks]).sum(axis=1).max()) - k * den for k in range(k_min, ticks + 1))
    return best if whole else Fraction(best, den)


def interval(u) -> int:
    """E12's form on the links, <u, u> = sum u_j^2 - (sum u_j)^2 (modem.stack.frame): < 0 time-like, > 0 space-like."""
    return sum(x * x for x in u) - sum(u) ** 2


def mirror_level_steps(root: Root) -> tuple[Fraction, ...]:
    """The step a tick of l = n + <alpha_t, theta>/2, the stack level read from the mirror of s_0 (s_0 fixes l).
    With n's step -g_(t+1) (modem.stack.levels.stack_level_after): l's step is -(g_t + g_(t+1))/2."""
    g = readout.bits(root)
    out = []
    for t in range(DAY):
        n0, n1 = levels.stack_level_after(root, t), levels.stack_level_after(root, t + 1)
        out.append(Fraction(n1 - n0) + Fraction(g[(t + 1) % DAY] - g[t], 2))
    return tuple(out)


@tick_cache()
def closing_root() -> Root:
    """gamma: the one root with w gamma = -gamma and <gamma, theta> = +1 (CRY-1100)."""
    w = tick.tick_matrix()
    (g,) = [Root(r) for r in ROOTS if act(w, r) == tuple(-x for x in r) and inner(r, THETA) == 1]
    return g


def pair_bits(root: Root) -> tuple[tuple[int, int], ...]:
    """(<w^t alpha, theta>, <w^t alpha, gamma>) for t = 0..29: the two bits of CRY-1136."""
    gam = closing_root()
    w = tick.tick_matrix()
    out, x = [], Root(root)
    for _ in range(DAY):
        out.append((inner(x, THETA), inner(x, gam)))
        x = act(w, x)
    return tuple(out)


@lru_cache(maxsize=None)
def read_out_floor() -> tuple[int, int, int, int]:
    """Over the lattice vectors v of norm 2 (the 240 roots) and norm 4 (2160): (min max_r |<r, v>| on norm 2, the least
    number of roots with |<r, v>| = 2 on norm 2, the same two on norm 4). A ternary read-out would need max 1."""
    G = np.array(CARTAN, dtype=np.int64)
    R = np.array(ROOTS, dtype=np.int64)
    gram = R @ G @ R.T
    v4 = {tuple(int(x) for x in R[i] + R[j]) for i in range(len(R)) for j in np.nonzero(gram[i] == 0)[0]}
    V4 = np.array(sorted(v4), dtype=np.int64)
    P2, P4 = np.abs(gram), np.abs(V4 @ G @ R.T)
    return (int(P2.max(1).min()), int((P2 >= 2).sum(1).min()), int(P4.max(1).min()), int((P4 >= 2).sum(1).min()))


def dominant_floor() -> int:
    """<v, theta> for a nonzero dominant v = sum m_i omega_i (m_i >= 0) is sum m_i a_i with a_i theta's marks; the least
    mark is 2, so every nonzero vector of the lattice has a root it reads as 2 or more (by hand; this returns min a_i)."""
    return min(int(x) for x in THETA)

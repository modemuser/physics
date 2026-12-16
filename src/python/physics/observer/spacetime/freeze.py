"""A wave sent at the clock's stop, stepped tick by tick on the package's own clock (run 2706). Chapter:
tests/observer/spacetime/test_freeze.py.

Places outside the stop rho = M/2 + d_k, d_k shrinking geometrically toward the stop, and the stop itself (N = 0,
no ticks left). On each tick of the outside a share of the count at place k gets a tick and advances one place:

    p_k = (N/psi^2)(rho_k) dt / (d_k - d_(k+1))       (gravity.light_speed: light's speed in rho, clock over ruler)

the rest waits for its next tick. Counts are carried by ticks; nothing in the clock turns a count around, so no share
goes back out, and at the stop p = 0. Near the stop N/psi^2 -> kappa d (kappa = 1/4M per unit d), so the waiting per
place is constant while the places shrink geometrically: each tenfold nearer costs the same ln 10/kappa' ticks, and
the front never arrives (the tortoise r_* -> -infinity, read as ticks). A share's own ticks while it waits at place k
are N_k per outside tick, N_k/p_k = psi^2 (d_k - d_(k+1))/(N... ) summed: the proper distance to the stop, finite.

Against WAL-140 (run 1249, the old map): there a wave was an amplitude on a two-angle walk, the clock entered as a turn
angle, and the band edge turned it back (all light returned). Here the wave is counts carried by ticks: a share that
has no tick waits; nothing turns. One picture at the stop (run 2710): the freeze; nothing is evaluated beyond the
stop anywhere in the package (tests/observer/spacetime/test_freeze.py). The walk's turn-back (gravity.walk_turn_back_clock,
N = N0 m/(pi - m)) is restated as what happens OUTSIDE the stop: the walk's bounded band turns a massive walker back
before the stop; light (m -> 0) is not turned back and freezes. The wave reading of that band edge (run 2706's
fraction of a link) was withdrawn and has left the package.
"""
from __future__ import annotations

from collections.abc import Mapping
from fractions import Fraction

import numpy as np

from physics.cache import disk_cache, freeze
from physics.observer.spacetime import gravity

_SHRINK = Fraction(9, 10)       # number: the places' geometric spacing toward the stop (a numerics setting)
_FLOOR_DIGITS = 200             # how near the last place before the stop sits: 10^-digits (numerics)


def places(M: Fraction = Fraction(1)) -> list[Fraction]:
    """d_k from M down to 10^-digits M, then the stop (d = 0)."""
    d, out = M, []
    floor = M / 10 ** _FLOOR_DIGITS
    while d > floor:
        out.append(d)
        d = d * _SHRINK
    return out + [Fraction(0)]


@disk_cache
def hop_shares(M: Fraction = Fraction(1), dt: float = 0.3) -> np.ndarray:
    """p_k for each place; zero at the stop (no ticks left)."""
    d = places(M)
    stop = M / 2
    p = [float(gravity.light_speed(M, stop + d[k])) * dt / float(d[k] - d[k + 1]) for k in range(len(d) - 1)]
    return freeze(np.array(p + [0.0]))


@disk_cache
def _send_cached(ticks: int, M: Fraction, dt: float) -> Mapping[str, float | int]:
    p = hop_shares(M, dt)
    assert p.max() <= 1
    u = np.zeros(len(p))                 # inward counts
    v = np.zeros(len(p))                 # outward counts: only a turn at a place could feed them
    u[0] = 1.0
    out = 0.0
    for _ in range(ticks):
        move, back = p * u, p * v
        u = u - move
        u[1:] += move[:-1]
        v = v - back
        v[:-1] += back[1:]
        out += back[0]                   # outward flow past the start
    return freeze({"crossed": float(u[-1] + v[-1]), "returned": float(out), "held": float(u[:-1].sum()),
                   "front_place": int(np.argmax(u))})


def send(ticks: int, M: Fraction = Fraction(1), dt: float = 0.3) -> dict:
    """A unit count at the outermost place moving in; after `ticks` ticks: share at the stop or beyond (crossed),
    share gone back out past the start (returned), and where the rest stands."""
    return dict(_send_cached(int(ticks), Fraction(M), float(dt)))


def _sum_to(eps: Fraction, w, M: Fraction):
    d = places(M)
    p = hop_shares(M)
    stop = M / 2
    return sum(w(k, stop + d[k]) / p[k] for k in range(len(d) - 1) if d[k + 1] >= eps * M)


@disk_cache
def ticks_to_reach(eps: Fraction, M: Fraction = Fraction(1)) -> float:
    """The outside's ticks a share waits, in mean, to reach distance eps M from the stop: sum of 1/p_k."""
    return _sum_to(eps, lambda k, rho: 1.0, M)


@disk_cache
def own_ticks_to_reach(eps: Fraction, M: Fraction = Fraction(1)) -> float:
    """The share's own ticks on the way: N_k per outside tick while it waits, sum of N_k/p_k (dt units)."""
    return _sum_to(eps, lambda k, rho: float(gravity.clock(M, rho)), M)

"""The mirrors of the tick and what they do to light's halves (run 2840).

A mirror here is a symmetry of E8's roots that carries the tick to its reverse (the sixty of CRY-1107). The fifteen
that keep the day vector and u2 keep every kind, time part and charge; they read a root's day backwards. Light's
least sets of five half-lights (halves_charge.half_light_fives) are sorted into the rings two ticks turn them in.

Conventions: a mirror is a whole 8 x 8 matrix on the simple roots' coordinates. Nothing is put in.

Side: the modem (reads the machine's tick and E8).
"""
from __future__ import annotations

from functools import lru_cache
from typing import Sequence

import numpy as np

from physics.math import counts
from physics.machine import tick
from physics.math import e8
from physics.modem.stack import halves_charge, still_five

Root = tuple


def apply(g, v: Sequence[int]) -> Root:
    return tuple(int(x) for x in np.asarray(g) @ np.array(v, dtype=np.int64))


@lru_cache(maxsize=None)
def carrying_the_tick_to(power: int) -> tuple:
    """every symmetry of the roots g with g (tick) = (tick to the power) g"""
    roots = [tuple(int(x) for x in r) for r in e8.ROOTS]
    have = set(roots)
    w = np.array(tick.tick_matrix(), dtype=np.int64)
    to = np.rint(np.linalg.matrix_power(w.astype(float), power % counts.DAY)).astype(np.int64)
    gram = np.array(e8.CARTAN, dtype=np.int64)

    def orbit(m, a):
        out = [a]
        for _ in range(29):
            out.append(apply(m, out[-1]))
        return np.array(out, dtype=np.int64).T

    start = next(orbit(w, a) for a in roots if np.linalg.matrix_rank(orbit(w, a)) == 8)
    inverse = np.linalg.pinv(start.astype(float))
    out = []
    for a in roots:
        image = orbit(to, a)
        g = image @ inverse
        whole = np.rint(g).astype(np.int64)
        if (np.abs(g - whole).max() < 1e-8 and (whole @ start == image).all()
                and (whole.T @ gram @ whole == gram).all() and all(apply(whole, r) in have for r in roots)):
            out.append(whole)
    return tuple(out)


def mirrors() -> tuple:
    """every symmetry of the roots g with g (tick) = (tick reversed) g"""
    return carrying_the_tick_to(-1)


def keeps(g) -> tuple[bool, bool]:
    """(the day vector is kept, u2 is kept)"""
    b, u2, _ = still_five._still()
    b, u2 = tuple(int(x) for x in b), tuple(int(x) for x in u2)
    return apply(g, b) == b, apply(g, u2) == u2


@lru_cache(maxsize=None)
def keeping(power: int = -1) -> tuple:
    """the symmetries that carry the tick to its power and keep both the day vector and u2; for the tick
    reversed (the default) the fifteen mirrors"""
    return tuple(g for g in carrying_the_tick_to(power) if keeps(g) == (True, True))


def mirror_set(g, frames: Sequence[Sequence[int]]) -> tuple[Root, ...]:
    return tuple(sorted(apply(g, r) for r in frames))


@lru_cache(maxsize=None)
def rings_of_fives() -> tuple[tuple[tuple[Root, ...], ...], ...]:
    """light's least sets of five half-lights in the rings that two ticks carry them round"""
    twice = np.array(tick.tick_matrix(), dtype=np.int64)
    twice = twice @ twice
    left = {tuple(sorted(f)) for f in halves_charge.half_light_fives()}
    rings = []
    while left:
        f = min(left)
        ring = [f]
        while True:
            nxt = mirror_set(twice, ring[-1])
            if nxt == f:
                break
            ring.append(nxt)
        left -= set(ring)
        rings.append(tuple(ring))
    return tuple(rings)


def ring_index(frames: Sequence[Sequence[int]]) -> int:
    key = tuple(sorted(tuple(r) for r in frames))
    return next(i for i, ring in enumerate(rings_of_fives()) if key in ring)

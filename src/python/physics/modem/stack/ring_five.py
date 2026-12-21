"""E8's roots on the ring's five places (run 2826): the half of E8 the links' map (still_five) leaves out.

The tick keeps one direction, reverses one and turns a plane by a third; a root's part in those four dimensions is a
whole sum of the four links (still_five.links_of). In the other four dimensions the tick has order five. There lie
five vectors p_0, .., p_4, the ring parts of the five roots that land on n_1 + n_2 + n_3 (the right-handed charged
leptons), with

    <p_i, p_i> = 4/5,   <p_i, p_j> = -1/5,   p_0 + .. + p_4 = 0,   tick: p_k -> p_(k+1),

the corners of a pentagon in four dimensions (A4's weights). A root's ring part is a whole sum y_0 p_0 + .. + y_4 p_4,
fixed up to adding one to every y: ring_of takes the least entry 0. E8's whole form on a root is its links' part
plus its ring part: 2 = (2 - n (5 - n)/5) + n (5 - n)/5 for a root on n places.

Conventions: place k is the place modem.kind gives the right-handed charged lepton there. Nothing is put in.

Side: the modem (reads the machine's tick and E8).
"""
from __future__ import annotations

from fractions import Fraction
from functools import lru_cache
from typing import Sequence

from physics.machine import tick
from physics.math import e8
from physics.modem.stack import still_five

Vec = tuple[Fraction, ...]


def ring_part(v: Sequence) -> Vec:
    """a vector less its parts along the day vector, the reversed vector and the plane of thirds"""
    parts = still_five.parts(v)
    return tuple(Fraction(x) - a - b - c for x, a, b, c in zip(v, *parts))


@lru_cache(maxsize=None)
def places() -> tuple[Vec, Vec, Vec, Vec, Vec]:
    """p_0, .., p_4: the ring parts of the five roots landing on n_1 + n_2 + n_3, by their place (modem.kind)"""
    from physics.modem import kind
    found = {}
    for r in e8.ROOTS:
        r = tuple(int(x) for x in r)
        if still_five.links_of(r) == (1, 1, 1, 0):
            (k,) = kind.particle(r).places
            found[k] = ring_part(r)
    return tuple(found[k] for k in range(5))


def stepped(v: Sequence) -> Vec:
    """the tick on a vector"""
    m = tick.tick_matrix()
    return tuple(sum((int(m[i][j]) * Fraction(v[j]) for j in range(8)), Fraction(0)) for i in range(8))


@lru_cache(maxsize=None)
def _ring_of(r: tuple) -> tuple[int, ...]:
    z = [still_five._inner(r, p) for p in places()]          # y_k - (sum y)/5
    low = min(z)
    y = tuple(v - low for v in z)
    assert all(v.denominator == 1 for v in y), (r, y)
    return tuple(int(v) for v in y)


def ring_of(r: Sequence) -> tuple[int, ...]:
    """(y_0, .., y_4): the ring part of r is sum y_k p_k, least entry 0"""
    return _ring_of(tuple(int(x) for x in r))


def ring_length_squared(r: Sequence) -> Fraction:
    part = ring_part(r)
    return still_five._inner(part, part)


# ---- the energy as the clocks' turns a day (run 2827) -----------------------------------------------------------------

TURNS_A_DAY = {"day": 1, "two": 15, "three": 10, "five": 6}      # the day itself once; 30/2, 30/3, 30/5


def energy_shares(v: Sequence) -> dict[str, Fraction]:
    """the four shares of a vector's energy: each clock's turns a day times the vector's length^2 on that clock's
    part (the day vector, the reversed vector, the plane of thirds, the ring)"""
    p1, p2, p3 = still_five.parts(v)
    ring = ring_part(v)
    lengths = {"day": still_five._inner(p1, p1), "two": still_five._inner(p2, p2),
               "three": still_five._inner(p3, p3), "five": still_five._inner(ring, ring)}
    return {k: TURNS_A_DAY[k] * lengths[k] for k in TURNS_A_DAY}


def energy_by_clocks(v: Sequence) -> Fraction:
    """E = |day part|^2 + 15 |two's part|^2 + 10 |three's part|^2 + 6 |ring part|^2"""
    return sum(energy_shares(v).values(), Fraction(0))

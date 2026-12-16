"""A root's two pairs of whole counts over a day, and the projection's reading of each (tests/modem/demodulation/test_two_pairs.py).

The day's bits g_t = <w^t v, theta> (modem.readout.bits; linear in v, so any lattice vector has them) give two pairs:

    the ticks  (E, Q)      E ticks empty (g_t = 0), Q ticks with a bit, E + Q = DAY;
               alpha = E/DAY, omega = Q/DAY (the owner's shares), u = omega - alpha;
    the sides  (E_e, E_o)  the squared bits summed over even and odd ticks (modem.screen.reflect.sides), B = E_e + E_o;
               sigma_e = E_e/B, sigma_o = E_o/B (the side shares), u_s = sigma_e - sigma_o.

The projection (modem.projection.from_counts) reads either: from_counts(E, Q) the ticks, from_counts(E_o, E_e) the
sides; its fields alpha, omega are the owner's shares only in the first reading. The link:

    B = Q + sum over the ticks with a bit of (g_t^2 - 1)    (the surplus: 3 n_2 on a root, n_2 the ticks with |g| = 2)
    E_e - E_o = f s_2 / 15,   f = sum g_t,  s_2 = sum (-1)^t g_t       (run 2452: -12 Y T3 on a root)
"""
from __future__ import annotations

from fractions import Fraction
from typing import Sequence

from physics.math import alphabet
from physics.modem.screen import reflect
from physics.machine import tick
from physics.modem import readout
from physics.modem import projection

PAIRS = ("ticks", "sides")
OTHER = {"ticks": "sides", "sides": "ticks"}


def _bits(v: Sequence[int]) -> tuple[int, ...]:
    return readout.bits(tuple(int(x) for x in v))


def ticks(v: Sequence[int]) -> tuple[int, int]:
    """(E, Q): ticks empty and ticks with a bit over a day (readout.counts, for any vector)."""
    g = _bits(v)
    empty = sum(1 for x in g if x == 0)
    return empty, len(g) - empty


def sides(v: Sequence[int]) -> tuple[int, int]:
    """(E_e, E_o): the squared bits on even and on odd ticks (reflect.sides)."""
    return reflect.sides(tuple(int(x) for x in v))


def tick_shares(v: Sequence[int]) -> tuple[Fraction, Fraction]:
    """(alpha, omega) = (E, Q)/DAY: the share of empty ticks and of ticks with a bit (alphabet.tick_shares)."""
    return alphabet.tick_shares(*ticks(v))


def side_shares(v: Sequence[int]) -> tuple[Fraction, Fraction]:
    """(sigma_e, sigma_o) = (E_e, E_o)/B: the side shares (alphabet.side_shares)."""
    return alphabet.side_shares(*sides(v))


def tick_u(v: Sequence[int]) -> Fraction:
    """u = omega - alpha = (Q - E)/DAY."""
    alpha, omega = tick_shares(v)
    return omega - alpha


def side_u(v: Sequence[int]) -> Fraction:
    """u_s = sigma_e - sigma_o = (E_e - E_o)/B."""
    se, so = side_shares(v)
    return se - so


def reading(v: Sequence[int], pair: str) -> projection.Hinge:
    """The projection of one pair: from_counts(E, Q) for the ticks, from_counts(E_o, E_e) for the sides."""
    if pair == "ticks":
        return projection.from_counts(*ticks(v))
    if pair == "sides":
        ev, od = sides(v)
        return projection.from_counts(od, ev)
    raise ValueError(pair)


def surplus(v: Sequence[int]) -> int:
    """B - Q = sum over the ticks with a bit of (g_t^2 - 1): zero when every bit is +-1."""
    return sum(g * g - 1 for g in _bits(v) if g != 0)


def side_u_from_the_ticks(v: Sequence[int]) -> Fraction:
    """u_s from the day's bits: f s_2 / (15 (Q + surplus)), f the day sum, s_2 the alternating sum."""
    g = _bits(v)
    f = sum(g)
    s2 = sum(x if t % 2 == 0 else -x for t, x in enumerate(g))
    return Fraction(f * s2, (tick.DAY // 2) * (ticks(v)[1] + surplus(v)))


def fused(a: Sequence[int], b: Sequence[int]) -> tuple[int, ...]:
    """a + b, a pair fused into one vector (as observer.particles.composites.vsum)."""
    return tuple(int(x) + int(y) for x, y in zip(a, b))

"""Where the machine's day meets the observer's links: the observer's durations with the day filled in, and which of
the machine's clocks each one sees (run 2418; the link order made a parameter in the cleanup of 14 Dec, run 2445).
Space-time's own counts are in observer.spacetime.durations, which imports nothing of the machine; the day reaches it here,
through the modem.

The machine names its own durations from its own clocks (machine.tick): the tick; the hour, ten ticks; the day,
thirty ticks, 30 = 2 x 3 x 5, the clocks of two, three and five; the year, 120 ticks, a day in each of the four
frames the turn of four makes on E8. They are E8's.

Space-time has its own number, the four null links of E12; which link tick t goes onto is the modem's link order
(modem.stack.links). Under the default order (forward then mirror, length 8) the observer's durations are

    STEP       = 1          one tick on one link: a step g n_j, light or nothing
    FOUR       = 4          one tick on each link: the least window in which a body can appear
    LINK_SHARE = 30         the ticks one link gets in a period: every tick of the day exactly once
    PERIOD     = 120        lcm(day, 8): the machine's year

and over a period every clock but the steady one adds to nothing on every link: a root moves c_j = f (its day sum) on
each link, along time only (run 2436). Under 't mod 4' (length 4) they were 15 and 60: a link got one parity of the
day, the clock of two piled on alternate links (direction in space, faster than light for lone doublets):

    c_j = 15 (f / 30 - (sigma / 2) (-1)^j)        over 60 ticks in 't mod 4' (CRY-NEW-213)
"""
from __future__ import annotations

import functools
from fractions import Fraction

import numpy as np

from physics.math import counts, e8
from physics.cache import freeze
from physics.machine import tick
from physics.modem.stack import links as L
from physics.observer.spacetime import durations as ST
from physics.math.counts import RANK

DAY: int = counts.DAY                             # the machine's day, as the modem passes it on
LINKS, STEP, FOUR = ST.LINKS, ST.STEP, ST.FOUR    # space-time's own
SHARED: int = ST.shared(DAY)                      # 2: what the day and the default order share
PERIOD: int = ST.period(DAY)                      # 120, the machine's year
LINK_SHARE: int = ST.link_share(DAY)              # 30, the whole day

OBSERVER = {"step": STEP, "four": FOUR, "link share": LINK_SHARE, "period": PERIOD}
MACHINE = {"tick": 1, "hour": counts.HOUR, "day": tick.DAY, "year": counts.YEAR}


def link_ticks(j: int, window: int | None = None, start: int = 0, order: str = L.DEFAULT) -> list[int]:
    """The ticks of the day (t mod DAY) that link j gets in the window [start, start + window) (a period of the order
    by default), in order."""
    return ST.link_ticks(j, DAY, window, start, order)


def link_map(window: int, start: int = 0, order: str = L.DEFAULT) -> np.ndarray:
    """The window's move on the links as one 4 x 8 integer matrix M (run 2445): M_j = sum over the ticks t of the window
    on link j of theta^T G w^(t+1), so a root (or any vector of E8) moves c = M a. Over the default order's period
    (the year) every row is the day vector's: rank 1, every link reads only the day sum; over 't mod 4''s 60, rank 2."""
    w = np.array(tick.tick_matrix(), dtype=np.int64)
    row = np.array(e8.THETA, dtype=np.int64) @ np.array(e8.CARTAN, dtype=np.int64)
    r = row @ np.linalg.matrix_power(w, (start + 1) % tick.DAY)
    M = np.zeros((LINKS, RANK), dtype=np.int64)
    for t in range(start, start + window):
        M[L.link(t, order)] += r
        r = r @ w
    return M


def per_link(root: e8.Root | tuple, window: int, start: int = 0, order: str = L.DEFAULT) -> tuple[Fraction, ...]:
    """What a root (or any vector of E8, in simple-root coordinates, Fractions allowed) moves on each link over the
    window: c_j = sum of its bits <w^(t+1) a, theta> over the ticks t of the window on link j; c = link_map(...) a."""
    M = _link_map_cached(window, start, order)
    v = [Fraction(x) for x in root]
    return tuple(sum((Fraction(int(M[j, i])) * v[i] for i in range(RANK)), Fraction(0)) for j in range(LINKS))


@functools.lru_cache(maxsize=None)
def _link_map_cached(window: int, start: int, order: str) -> np.ndarray:
    return freeze(link_map(window, start, order))


def fold(root: e8.Root | tuple, window: int, start: int = 0, order: str = L.DEFAULT) -> tuple[Fraction, ...]:
    """per_link tick by tick (the slow path, kept as the check of link_map)."""
    w = np.array(tick.tick_matrix(), dtype=object)
    row = np.array(e8.THETA, dtype=object) @ np.array(e8.CARTAN, dtype=object)
    v = np.array([Fraction(x) for x in root], dtype=object)
    P = np.linalg.matrix_power(w.astype(np.int64), start + 1).astype(object)
    v = P @ v
    c = [Fraction(0)] * LINKS
    for t in range(start, start + window):
        c[L.link(t, order)] += row @ v
        v = w @ v
    return tuple(c)


def clocks_seen(window: int, start: int = 0, order: str = L.DEFAULT) -> dict[int, bool]:
    """Which of the machine's clocks (carriers of period 1, 2, 3, 5) leave something on some link over the window,
    for some root: the clocks an observer counting in this window can see."""
    from physics.modem import modulation
    M = link_map(window, start, order).astype(object)
    out = {}
    for d in modulation.CARRIERS:
        P = np.array(modulation.projector(d), dtype=object)
        out[d] = any(x != 0 for x in (M @ P).ravel())       # the roots span E8: some root shows d iff M P_d != 0
    return out


def pair_drift(a: e8.Root | tuple, b: e8.Root | tuple, window: int | None = None) -> tuple[Fraction, ...]:
    """How the separation of two places carrying a and b moves over the window (a year by default): what a moves minus
    what b moves on each link."""
    w = PERIOD if window is None else window
    return tuple(x - y for x, y in zip(per_link(a, w), per_link(b, w)))
def clock_moves(root: e8.Root | tuple, window: int, start: int = 0, order: str = L.DEFAULT) -> dict[int, tuple[Fraction, ...]]:
    """The window's move split by the tick's clocks (run 2510): {d: M_w P_d a} for d = 1 (steady), 2, 3, 5, each on the
    four links; they add to per_link(root, window, start, order) exactly (the projectors add to the identity)."""
    from physics.modem import modulation
    a = [Fraction(x) for x in root]
    out = {}
    for d in modulation.CARRIERS:
        P = modulation.projector(d)
        piece = [sum((P[i][k] * a[k] for k in range(RANK)), Fraction(0)) for i in range(RANK)]
        out[d] = per_link(tuple(piece), window, start, order)
    return out


def space_part(c) -> tuple[Fraction, ...]:
    """c - (1/4) sum c on the four links: the move's space part (what the links' common time leaves)."""
    t = sum((Fraction(x) for x in c), Fraction(0)) / 4
    return tuple(Fraction(x) - t for x in c)

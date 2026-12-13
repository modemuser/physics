"""Where the machine's day meets the observer's links: the observer's durations with the day filled in, and which of
the machine's clocks each one sees (run 2418). Space-time's own counts are in spacetime.durations, which imports
nothing of the machine; the day reaches it here, through the modem.

The machine names its own durations from its own clocks (machine.tick): the tick; the hour, ten ticks; the day,
thirty ticks, 30 = 2 x 3 x 5, the clocks of two, three and five; the year, 120 ticks, a day in each of the four
frames the turn of four makes on E8. They are E8's.

Space-time has its own number: the four null links of E12 (n - 8 at E_n). On E12's tick the tick at t goes onto the
link t mod 4 (put in: link_order). So the observer counts in its own durations, derived here, not set:

    STEP       = 1          one tick on one link: a step g n_j, light or nothing
    FOUR       = 4          one tick on each link: the least window in which a body can appear
    LINK_SHARE = 15         the ticks one link gets in a period: one half of the day, the even ticks or the odd
    PERIOD     = 60         lcm(day, links): tick and link line up again; two days, half the machine's year

Where the two counts meet: gcd(day, links) = SHARED = 2. Over a period, link j holds only the ticks t = j (mod 2)
of the day, so of the machine's clocks (modem.modulation's carriers, periods 1, 2, 3, 5) the links keep the steady
part (time, the same on every link) and the clock of two (constant on a link, opposite on the even and odd pair:
direction in space); the clocks of three and five run through all their phases on each link (15 = 3 x 5) and add
to nothing. Within one four every clock shows. Over a whole machine day the links get 8, 8, 7, 7 ticks and
nothing cancels cleanly: the day is not one of the observer's durations.

A chronon's place after a period, with these names (CRY-NEW-213):

    c_j = LINK_SHARE (f / DAY - (sigma / 2) (-1)^j)        f its day sum, sigma = <alpha, u2>
"""
from __future__ import annotations

from fractions import Fraction

import numpy as np

from physics import e8
from physics.machine import tick
from physics.spacetime import durations as ST

DAY: int = tick.DAY                               # the machine's day, as the modem passes it on
LINKS, STEP, FOUR = ST.LINKS, ST.STEP, ST.FOUR    # space-time's own
SHARED: int = ST.shared(DAY)                      # 2: the one factor the day and the links share
PERIOD: int = ST.period(DAY)                      # 60
LINK_SHARE: int = ST.link_share(DAY)              # 15

OBSERVER = {"step": STEP, "four": FOUR, "link share": LINK_SHARE, "period": PERIOD}
MACHINE = {"tick": 1, "hour": tick.HOUR, "day": tick.DAY, "year": tick.YEAR}


def link_ticks(j: int, window: int = PERIOD, start: int = 0) -> list[int]:
    """The ticks of the day (t mod DAY) that link j gets in the window [start, start + window), in order."""
    return ST.link_ticks(j, DAY, window, start)


def per_link(root: e8.Root | tuple, window: int, start: int = 0) -> tuple[Fraction, ...]:
    """What a root (or any vector of E8, in simple-root coordinates, Fractions allowed) moves on each link over the
    window: c_j = sum of its bits <W^(t+1) a, theta> over the ticks t of the window on link j."""
    W = np.array(tick.tick_matrix(), dtype=object)
    row = np.array(e8.THETA, dtype=object) @ np.array(e8.CARTAN, dtype=object)
    v = np.array([Fraction(x) for x in root], dtype=object)
    P = np.linalg.matrix_power(W.astype(np.int64), start + 1).astype(object)
    v = P @ v
    c = [Fraction(0)] * LINKS
    for t in range(start, start + window):
        c[t % LINKS] += row @ v
        v = W @ v
    return tuple(c)


def clocks_seen(window: int, start: int = 0) -> dict[int, bool]:
    """Which of the machine's clocks (carriers of period 1, 2, 3, 5) leave something on some link over the window,
    for some root: the clocks an observer counting in this window can see."""
    from physics.modem import modulation
    out = {}
    for d in modulation.CARRIERS:
        out[d] = any(any(per_link(modulation.piece(r, d), window, start)) for r in e8.ROOTS)
    return out

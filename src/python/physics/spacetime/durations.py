"""The observer's durations: what space-time counts its time in, given the day the modem passes it (run 2418).

Space-time has its own number: the four null links of E12 (n - 8 at E_n). It knows nothing of the machine; the day
reaches it as a number through the modem (modem.durations). Counting one tick on one link at a time:

    STEP = 1                         one tick on one link: a step g n_j, light or nothing
    FOUR = LINKS = 4                 one tick on each link: the least window in which a body can appear
    period(day) = lcm(day, LINKS)    tick and link line up again (60 for a day of 30: two days)
    link_share(day) = period / LINKS the ticks one link gets in a period (15: one half of the day)
    shared(day) = gcd(day, LINKS)    the one factor the two counts share (2)
"""
from __future__ import annotations

import math

from physics.spacetime import null_links

LINKS: int = len(null_links(12))
STEP: int = 1
FOUR: int = LINKS


def period(day: int) -> int:
    return math.lcm(day, LINKS)


def link_share(day: int) -> int:
    return period(day) // LINKS


def shared(day: int) -> int:
    return math.gcd(day, LINKS)


def link_ticks(j: int, day: int, window: int | None = None, start: int = 0) -> list[int]:
    """The ticks of the day (t mod day) that link j gets in the window [start, start + window) (a period by default)."""
    window = period(day) if window is None else window
    return [t % day for t in range(start, start + window) if t % LINKS == j]

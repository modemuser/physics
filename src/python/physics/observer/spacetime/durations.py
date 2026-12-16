"""The observer's durations: what space-time counts its time in, given the day the modem passes it (run 2418; the
link order made a parameter in the cleanup of 14 Dec, run 2445).

Space-time has its own number: the four null links of E12 (n - 8 at E_n). It knows nothing of the machine; the day
reaches it as a number through the modem (modem.demodulation.durations), and which link a tick goes to is the modem's link order
(modem.stack.links, of length m: 4 for 't mod 4', 8 for the default 'forward then mirror'). Counting one tick on one link:

    STEP = 1                                  one tick on one link: a step g n_j, light or nothing
    FOUR = LINKS = 4                          one tick on each link: the least window in which a body can appear
    period(day) = lcm(day, m)                 tick and link order line up again
    link_share(day) = period / LINKS          the ticks one link gets in a period (every order here is fair)
    shared(day) = gcd(day, m)                 what the day and the order share

Default order (m = 8): period 120, the machine's year; each link gets 30 ticks, every tick of the day exactly once.
't mod 4' (m = 4): period 60, two days; each link gets 15 ticks, one half of the day (its parity).
"""
from __future__ import annotations

import math

from physics.modem.stack import links as L
from physics.observer.spacetime import null_links

LINKS: int = len(null_links(12))
STEP: int = 1
FOUR: int = LINKS


def period(day: int, order: str = L.DEFAULT) -> int:
    return math.lcm(day, len(L.ORDERS[order]))


def link_share(day: int, order: str = L.DEFAULT) -> int:
    return period(day, order) // LINKS


def shared(day: int, order: str = L.DEFAULT) -> int:
    return math.gcd(day, len(L.ORDERS[order]))


def link_ticks(j: int, day: int, window: int | None = None, start: int = 0, order: str = L.DEFAULT) -> list[int]:
    """The ticks of the day (t mod day) that link j gets in the window [start, start + window) (a period by default)."""
    window = period(day, order) if window is None else window
    return [t % day for t in range(start, start + window) if L.link(t, order) == j]

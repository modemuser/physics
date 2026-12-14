"""Which of the four null links the modem lays tick t's bit on (run 2435): the modem's, not the machine's.

The machine gives each chronon one bit a tick, g = <W alpha, theta>; the modem lays it on one of the four links, and
which one is this order. It is a put in (config `link_order`). Under 't mod 4' the even ticks always go to links 0
and 2 and the odd to 1 and 3, so the period-two part of the bit (the clock of two) piles on alternate links: over a
period every lone weak doublet drifts in space, faster than light (c_j = (f - 15 sigma (-1)^j)/2). Under an order that
gives every link as many even ticks as odd, no lone root moves in space: 212 roots move along time only, the 28 roots
of the tick's clocks (W, gluons, ring) not at all (sims/run2435).

    't mod 4'              0 1 2 3                  realigns with the day after 60 ticks
    'forward then mirror'  0 1 2 3 1 0 3 2          the forward order, then its CPT mirror; realigns after a year (120)
    'shifted'              (t + t // 4) mod 4       period 16; realigns after 240
"""
from __future__ import annotations

ORDERS: dict[str, tuple[int, ...]] = {
    "t mod 4": (0, 1, 2, 3),
    "forward then mirror": (0, 1, 2, 3, 1, 0, 3, 2),
    "shifted": tuple((t + t // 4) % 4 for t in range(16)),
}
DEFAULT = "t mod 4"


def link(t: int, order: str = DEFAULT) -> int:
    """The link tick t's bit is laid on."""
    seq = ORDERS[order]
    return seq[t % len(seq)]

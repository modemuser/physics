"""Which of the four null links the modem lays tick t's bit on (run 2435): the modem's, not the machine's.

The machine gives each chronon one bit a tick, g = <w alpha, theta>; the modem lays it on one of the four links, and
which one is this order (config `link_order`; the default since run 2436 is 'forward then mirror'). Under 't mod 4'
(the default until then, and the raster's order) the even ticks always go to links 0
and 2 and the odd to 1 and 3, so the period-two part of the bit (the clock of two) piles on alternate links: over a
period every lone weak doublet drifts in space, faster than light (c_j = (f - 15 sigma (-1)^j)/2). Under an order that
gives every link as many even ticks as odd, no lone root moves in space: 212 roots move along time only, the 28 roots
of the tick's clocks (W, gluons, ring) not at all (sims/run2435). Over all 4^8 orders of period dividing 8: an order
that ties tick parity to links always has roots faster than light; every other order moves all roots by one common
boost (f/8) N, N the links' shares; equal shares are the rest frame.

    't mod 4'              0 1 2 3                  realigns with the day after 60 ticks
    'forward then mirror'  0 1 2 3 1 0 3 2          the forward order, then its CPT mirror; realigns after a year (120)
    'shifted'              (t + t // 4) mod 4       period 16; realigns after 240
"""
from __future__ import annotations

from fractions import Fraction

ORDERS: dict[str, tuple[int, ...]] = {
    "t mod 4": (0, 1, 2, 3),
    "forward then mirror": (0, 1, 2, 3, 1, 0, 3, 2),
    "shifted": tuple((t + t // 4) % 4 for t in range(16)),
}
DEFAULT = "forward then mirror"   # run 2436: nothing faster than light, no link preferred (run 2435)


def link(t: int, order: str = DEFAULT) -> int:
    """The link tick t's bit is laid on."""
    seq = ORDERS[order]
    return seq[t % len(seq)]


# ---- light's heading (run 2448) ---------------------------------------------------------------------------------------
# A light moves along a null direction d of the links (E12's form 1 - J): free along link j, d = e_j. Parity on the links
# is P = J/2 - I, P(d) = (sum d / 2)(1, 1, 1, 1) - d: an isometry of 1 - J, an involution, it keeps time (1, 1, 1, 1) and
# negates every momentum. A reflection turns a light's heading d into P d.

def heading(j: int) -> tuple[Fraction, ...]:
    """The heading of a light along link j: e_j."""
    return tuple(Fraction(int(k == j)) for k in range(4))


def parity(d) -> tuple[Fraction, ...]:
    """P d = (sum d / 2)(1, 1, 1, 1) - d: the same light heading the other way in space."""
    s = Fraction(sum(Fraction(x) for x in d), 2)
    return tuple(s - Fraction(x) for x in d)


# ---- the order read backwards (run 2720) ------------------------------------------------------------------------------

def reversed_links(order: str = DEFAULT) -> tuple[int, ...]:
    """sigma with link(p - 1 - s) = sigma(link(s)) for every s, p the order's period: the order read backwards is the
    order relabelled by sigma (for a run of a whole number of periods). The reversal of E12's tick mirrors the places by
    it (tests/machine/test_cpt_sweep). Raises ValueError when no relabelling does it."""
    seq = ORDERS[order]
    p = len(seq)
    sigma: dict[int, int] = {}
    for s in range(p):
        if sigma.setdefault(seq[s], seq[p - 1 - s]) != seq[p - 1 - s]:
            raise ValueError(f"{order!r} read backwards is not a relabelling of itself")
    return tuple(sigma[j] for j in range(4))

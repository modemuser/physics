"""Readings of a root on the machine's side: its day's counts and drift, the counts of a body, the drift as
hypercharge (runs 2305, 2306, 2308, 2309). Moved from physics.observer on 14 Dec (run 2426): they read roots and the
machine's day, which the observer never sees; the observer takes counts as numbers (observer.from_counts).
"""
from __future__ import annotations

from dataclasses import dataclass
from fractions import Fraction

from physics.machine.tick import DAY  # a 30 is the day: thirty ticks
from physics.math.counts import REFLECTIONS


# ---------------------------------------------------------------------------------------------------------------
# The arrow (run 2305). A root's day gives three counts: n0 = E empty ticks, n+ and n- (Q = n+ + n-). Two tilts:
#   u = (Q - E)/30        alpha against omega (the modem's angle, hinge.from_counts), and
#   f = n+ - n- (+2s)     the day sum: the root's level falls f a day, f frames down E9's stack (CRY-056, CRY-1653).
# f = 0 (28 roots): the level stays in {-1, 0, +1} for ever: the now, no arrow. f != 0: the level marches one way.
# Reversing the order of the nine reflections reverses every march (and the observer's starting depth at E_n):
# the arrow is the order of the reflections.

@dataclass(frozen=True)
class RootReading:
    E: int
    Q: int
    n_plus: int
    n_minus: int
    f: int
    u: Fraction
    in_the_now: bool
    drift_per_day: int


def read_root(root, order: tuple[int, ...] | None = None) -> RootReading:
    from physics.machine import tick as TK
    from physics.modem.stack import levels
    from physics.modem import readout
    o = tuple(order) if order is not None else tuple(TK.STANDARD_ORDER)
    g = readout.bits(root, o)
    E = sum(1 for x in g if x == 0); Q = DAY - E
    f = sum(g)
    return RootReading(E, Q, sum(1 for x in g if x > 0), sum(1 for x in g if x < 0), f, Fraction(Q - E, DAY), f == 0,
                       levels.stack_level_after(root, DAY, o))


def tick_order_in_En(n: int = 12, extra_first: bool = False) -> tuple[int, ...]:
    """The tick's order of the nine reflections (tick.STANDARD_ORDER, node 0 = the affine node, a_9 here) in E_n's
    0-based indices, with the nodes 10..n appended (or put first)."""
    from physics.machine.tick import STANDARD_ORDER
    nine = tuple(8 if k == 0 else k - 1 for k in STANDARD_ORDER)
    extra = tuple(range(REFLECTIONS, n))
    return extra + nine if extra_first else nine + extra


# ---------------------------------------------------------------------------------------------------------------
# A body of many constituents (run 2306: add them all up into one fraction). The modem's counts add:
#     alpha = sum E_i / sum B_i,   omega = sum Q_i / sum B_i   (the mediant of the constituents' fractions),
# so u_body = (sum Q_i - sum E_i) / sum B_i, the mean of the constituents' u when every B_i = 30; the drifts add too,
# F = sum f_i frames a day. r and -r have the same counts and opposite drift.

@dataclass(frozen=True)
class Body:
    E: int
    Q: int
    F: int
    size: int

    @property
    def alpha(self) -> Fraction:
        return Fraction(self.E, self.E + self.Q)

    @property
    def omega(self) -> Fraction:
        return Fraction(self.Q, self.E + self.Q)

    @property
    def u(self) -> Fraction:
        return self.omega - self.alpha

    @property
    def in_the_now(self) -> bool:
        return self.F == 0


def body_of(roots, order: tuple[int, ...] | None = None) -> Body:
    rs = [read_root(r, order) for r in roots]
    return Body(sum(x.E for x in rs), sum(x.Q for x in rs), sum(x.f for x in rs), len(rs))


# ---------------------------------------------------------------------------------------------------------------
# Drift by family (run 2308) was read in the old labels, where the drift mixes colour and copies; retired 12 Dec with the
# old labels (particles.py is the one label set; there the drift is -6 Y and does not see the ring place).
# A body read in a state drawn afresh each day walks with drift -mean f and variance var(f) a day: Brownian.

def copy_walk_variance(drifts: list[int], days: int = 200, walkers: int = 2000, seed: int = 1) -> tuple[float, float]:
    """(mean drift a day, variance a day) of a walker that marches -f frames a day, f drawn each day from drifts."""
    import random
    rng = random.Random(seed); ends = []
    for _ in range(walkers):
        ends.append(-sum(drifts[rng.randrange(len(drifts))] for _ in range(days)))
    m = sum(ends) / walkers
    return m / days, sum((x - m) ** 2 for x in ends) / walkers / days



# ---------------------------------------------------------------------------------------------------------------
# The drift is a conserved charge (run 2309): f(r) = <r, b> is linear, so it adds at every meeting of three roots
# (all 2240 vertices). In the one label set (particles, the tick's frame) it is hypercharge exactly: f = -6 Y on all 240
# roots; the now (f = 0) is Y = 0. In the old labels b = -3 h_T3 - 3 h_Y - 2 h_c1 - 2 h_c2 + b_rest, <b_rest, b_rest> = 10
# of <b, b> = 30: there the drift reaches into colour and into the copies (one frame a day per copy).

def drift_as_hypercharge(root) -> Fraction:
    """-f/6: the hypercharge the day's drift reads, equal to particles.particle(root).Y (tested)."""
    from physics.modem.day_sums import day_sum
    return Fraction(-day_sum(root), 6)

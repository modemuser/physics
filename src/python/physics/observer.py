"""The observer, in one place: depth, shares, counts, angle per tick, and the light mass it sees (runs 2299-2302).

An observer is fixed by its two counts E (empty ticks) and Q (ticks with a bit), or equally by
    alpha = E/B, omega = Q/B, u = omega - alpha = tanh y   (y the depth on the lens, the Mercator row),
    interval 1 - u^2 = 4 alpha omega = N psi^2,   angle per tick alpha omega (BOT-126),
    light mass  m = c (1 - u^2),  c^2 = 242/5   (membrane.light_state; first order in sech^2 y).
What fixes the counts is open. Candidates carried here (run 2302): the thirds (u = 1/3, BOT-119); the E12 tilt
(u = 0.14837, run 1766, a cited number, not recomputed here); and the Coxeter boost of E_n (run 1763, CRY-781): each
turn above E9 stretches one light-like direction by lambda_n and shrinks the other, so counts read along the two
after k turns stand as E : Q = 1 : lambda_n^(2k), i.e. y = k ln lambda_n (a reading: that the observer's counts are
those two is not derived).
"""
from __future__ import annotations

import math
from dataclasses import dataclass
from fractions import Fraction

from .membrane import LIGHT_MASS_C2
from .tower_numbers import spectral

THIRDS_U = Fraction(1, 3)          # BOT-119, BOT-126: shares 1/3, 2/3
E12_TILT_U = 0.14837               # run 1766: |space|/|time| of the E12 Coxeter boost against the links' own time (cited)


@dataclass(frozen=True)
class Observer:
    """An observer at depth y (u = tanh y). All else follows."""
    y: float

    @property
    def u(self) -> float:
        return math.tanh(self.y)

    @property
    def alpha(self) -> float:
        return 1 / (1 + math.exp(2 * self.y))          # (1 - u)/2

    @property
    def omega(self) -> float:
        return 1 / (1 + math.exp(-2 * self.y))         # (1 + u)/2

    @property
    def interval(self) -> float:
        return 1 / math.cosh(self.y) ** 2             # 1 - u^2 = 4 alpha omega

    @property
    def angle_per_tick(self) -> float:
        return self.interval / 4                       # alpha omega

    @property
    def count_ratio(self) -> float:
        return math.exp(2 * self.y)                    # Q / E = omega / alpha

    def light_mass(self, c2: Fraction = LIGHT_MASS_C2) -> float:
        return math.sqrt(c2) * self.interval


def from_u(u: float | Fraction) -> Observer:
    return Observer(math.atanh(float(u)))


def from_counts(E: int, Q: int) -> Observer:
    """E empty ticks, Q ticks with a bit (both > 0)."""
    return Observer(0.5 * math.log(Q / E))


def stretch(n: int) -> float:
    """lambda_n, the Coxeter element's stretch of E_n (n >= 10); tends to the plastic number 1.3247..."""
    return spectral(n)[0]


def after_turns(k: float, n: int = 12) -> Observer:
    """Counts along the Coxeter boost's two light-like directions after k turns: E : Q = 1 : lambda_n^(2k)."""
    return Observer(k * math.log(stretch(n)))

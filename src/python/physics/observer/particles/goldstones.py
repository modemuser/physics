"""The Goldstone the W eats, counted on E8's roots, and what alpha(0) allows of extra charged states (run 2544).

E8's bracket joins two roots alpha, beta (not opposite) exactly when alpha + beta is a root, that is <alpha, beta> = -1
(simply laced). The 40 colourless roots with the doublet's charges (|T3| = |Y| = 1/2, run 2343) are 20 pairs of opposite
roots, one complex field each, grouped by their two ring places into 10 complex doublets

    H_{jk} = (H^0_{jk}, H^-_{jk}),   {j, k} a pair of the ring's five places.

The W's two roots (Q = +1, -1) carry each neutral doublet root to exactly one charged one on the same places:

    [E_{W-}, E_{beta0}] ~ E_{beta-},   [E_{W+}, E_{-beta0}] ~ E_{-beta-}.

A vev along any neutral direction is therefore carried by the W pair to one pair of opposite charged roots: one complex
charged scalar G^+-, the Goldstone the W eats (for a vev spread over several doublets each W root carries it to one
vector, the sum of its images, so the count stays one per W pair). Its charge trace over its two roots is

    Tr_G Q^2 = 2 = Tr_W Q^2,

and a complex scalar counts its pair of roots once, so the W's screening is

    (c(1) Tr_W Q^2 + c(0) Tr_G Q^2 / 2) / (4/3) = (2 (-11/3) + 1 (1/3)) / (4/3) = -21/4,

every number a count on roots, times the one spin law (config "spin_screening_law", borrowed).

With k0 set aside (the ring place no family uses), 4 of the 10 doublets are the families' L (places {j, k0}) and 6 are
Higgs-shaped (places away from k0): with one doublet's charged part eaten, 5 charged complex scalars remain physical.

What alpha(0) allows. In the modem's reading (run 2538) a charged state of weight w (in units of a Dirac pair) lighter
than the scale mu = M_Z adds (w / 3 pi) ln(mu^2 / m^2) to 1/alpha(0); heavier, nothing. A charged complex scalar has
w = c(0) / (2 c(1/2)) = 1/4 per unit Q^2, a family's charged Dirac pairs w = (1/2) Tr Q^2 over its sixteen roots.
With room r left in the budget, k states of weight w at one mass m must have

    m >= mu exp(-3 pi r / (2 k w)).

Nothing measured is held here: masses, alpha(0) and the budget are arguments.
"""
from __future__ import annotations

import math
from dataclasses import dataclass
from typing import Callable
from fractions import Fraction

from physics.math import alphabet
from physics.math.e8 import inner
from physics.modem.kind import KIND_GAUGE_WEAK, Particle, all_particles, in_family, particle, with_kind


def doublet_roots() -> list[Particle]:
    """The 40 colourless roots with |T3| = |Y| = 1/2 (L and Lbar)."""
    return [p for p in all_particles()
            if p.colour == (0, 0, 0) and abs(p.T3) == Fraction(1, 2) and abs(p.Y) == Fraction(1, 2)]


def neutral_doublet_roots() -> list[Particle]:
    return [p for p in doublet_roots() if p.charge == 0]


def w_roots() -> list[Particle]:
    return with_kind(KIND_GAUGE_WEAK)


def _add(a: Particle, b: Particle) -> Particle:
    return particle(tuple(x + y for x, y in zip(a.root, b.root)))


def w_links() -> list[tuple[Particle, Particle, Particle]]:
    """(W root alpha, doublet root beta, alpha + beta) for every pair with <alpha, beta> = -1."""
    return [(a, b, _add(a, b)) for a in w_roots() for b in doublet_roots() if inner(a.root, b.root) == -1]


@dataclass(frozen=True)
class Doublet:
    """One complex doublet: its two ring places and its four roots (neutral, charged and their opposites)."""
    places: tuple[int, ...]
    roots: tuple[Particle, ...]


def complex_doublets() -> list[Doublet]:
    by: dict[tuple[int, ...], list[Particle]] = {}
    for p in doublet_roots():
        by.setdefault(p.places, []).append(p)
    return [Doublet(k, tuple(v)) for k, v in sorted(by.items())]


def in_a_family(d: Doublet, k0: int = 0) -> bool:
    """A doublet whose roots are a family's L and Lbar (places {j, k0})."""
    return all(in_family(p, k0) for p in d.roots)


def higgs_shaped_doublets(k0: int = 0) -> list[Doublet]:
    return [d for d in complex_doublets() if not in_a_family(d, k0)]


def eaten(beta0: Particle) -> list[Particle]:
    """The roots the W's two roots carry +-beta0 to (beta0 a neutral doublet root): the eaten Goldstone's roots."""
    assert beta0.charge == 0 and beta0 in doublet_roots()
    out = []
    for a in w_roots():
        for b in (beta0, beta0.conjugate()):
            if inner(a.root, b.root) == -1:
                out.append(_add(a, b))
    return sorted(out, key=lambda p: p.charge)


def goldstone_charge_trace(beta0: Particle) -> Fraction:
    return sum((p.charge ** 2 for p in eaten(beta0)), Fraction(0))


def eaten_complex_scalars() -> int:
    """Complex charged scalars the W pair eats: half the roots it carries a neutral direction to, the same for every
    neutral doublet root."""
    counts = {len(eaten(b)) // 2 for b in neutral_doublet_roots()}
    assert len(counts) == 1
    return counts.pop()


def w_charge_trace() -> Fraction:
    """Tr Q^2 over the W's two roots."""
    return sum((p.charge ** 2 for p in w_roots()), Fraction(0))


def family_charge_trace(k0: int = 0) -> Fraction:
    """Tr Q^2 over one family's sixteen left-handed roots (the same for each of the four families leaving out k0)."""
    per: dict[int, Fraction] = {}
    for p in all_particles():
        if in_family(p, k0) and p.hand == 1:
            j = [i for i in p.places if i != k0][0]
            per[j] = per.get(j, Fraction(0)) + p.charge ** 2
    assert len(set(per.values())) == 1
    return next(iter(per.values()))


# The spin law c(s) is the modem's (modem.translation.screening.spin_weight, config "spin_screening_law"); it is passed in as
# `c`, a function of 2s, so the roots' side reads no modem.

def w_weight_from_the_goldstone_roots(c: Callable[[int], Fraction]) -> Fraction:
    """The W's screening in units of a Dirac pair (2 c(1)), the Goldstone's part counted on its roots:
    (c(2) Tr_W Q^2 + c(0) n_G Tr_G Q^2 / 2) / (2 c(1))."""
    traces = {goldstone_charge_trace(b) for b in neutral_doublet_roots()}
    assert len(traces) == 1
    t_g = traces.pop()
    return (c(2) * w_charge_trace() + c(0) * eaten_complex_scalars() * t_g / 2) / (2 * c(1))


def charged_scalar_weight(c: Callable[[int], Fraction]) -> Fraction:
    """A complex scalar of unit charge, in units of a Dirac pair: c(0) / (2 c(1))."""
    return c(0) / (2 * c(1))


def family_weight(c: Callable[[int], Fraction], k0: int = 0) -> Fraction:
    """One family's charged Dirac pairs, in units of a Dirac pair: c(1) Tr Q^2 over its sixteen roots / (2 c(1))."""
    return c(1) * family_charge_trace(k0) / (2 * c(1))


def alpha_zero_room(inverse_alpha0: float, target: float, budget: float) -> float:
    """What a light charged state may still add to 1/alpha(0) (it only adds): budget - (predicted - target)."""
    return budget - (inverse_alpha0 - target)


def lightest_allowed(mu: float, weight: float, room: float) -> float:
    """The lightest common mass for charged states of total weight `weight` read at mu: mu exp(-3 pi room / (2 weight))."""
    return mu * math.exp(-3 * alphabet.half_turn() * room / (2 * weight))     # pi, the half turn


def most_allowed_at(mass: float, mu: float, weight: float, room: float) -> int | None:
    """How many charged states of weight `weight` at `mass` the room allows; None at or above mu (decoupled)."""
    if mass >= mu:
        return None
    each = weight / (3 * alphabet.half_turn()) * 2 * math.log(mu / mass)
    return math.floor(room / each)

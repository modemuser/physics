"""What one way weighs (run 2946).

What goes several ways at once is split and joined again. N ways alike, no one told from another: the splitting gives each
1/sqrt N, the joining takes 1/sqrt N of each, so with t_i the turn on way i

    <u| diag(t_1 ... t_N) |u> = (t_1 + ... + t_N)/N,    u = (1, ..., 1)/sqrt N,

and one way counts 1/N. The weights add to one: what nothing turns goes through as it is, nothing comes out bigger than it went
in, and ways one after the other multiply, 1/N times 1/N'. So

    M = (S_d + S_d^-1)/2,    C = ((S^1/2 + S^-1/2) + (e^(i delta) P + e^(-i delta) P^-1))/4,

two ways and four. By the wheel C is the mean of two cosines, that of staying and that of the generations' step,

    C = (cos(half a quarter)^n + cos(delta + k/3 of a turn))/2.

Run 2941 had one half a way in C as well (each_way_half.py). That is the splitting alone, 1/sqrt 4. It keeps the size of a state
of one generation; but a particle of definite mass is spread over three, and there it made the tau 1.68 times as long, and photon
and gluons twice.
"""
from __future__ import annotations

import math
from fractions import Fraction

import numpy as np

from physics.observer.particles.mass_choices import mass_cache

PUT_IN: tuple[str, ...] = ()
BORROWED_LAWS: tuple[str, ...] = ()


def way(n: int) -> Fraction:
    """what one of n ways alike counts, split and joined"""
    return Fraction(1, n)


def ways_in_c() -> int:
    """half the state's own mirror and the generations' step, each there and back"""
    parts, senses = ("half the mirror", "the step"), (1, -1)
    return len(parts) * len(senses)


def ways_in_m() -> int:
    return len((1, -1))


def split_turned_and_joined(n: int) -> float:
    """how far n ways, each with a turn of its own, are from the mean of the turns"""
    from physics.math import alphabet
    turns = np.exp(alphabet.i() * np.arange(1, n + 1) ** 2 / n)              # any turns, no two alike
    u = np.ones(n) / math.sqrt(n)
    return float(abs(u @ np.diag(turns) @ u - float(way(n)) * turns.sum()))


# ------------------------------------------------------------------------------------------------ sizes

def _biggest(X: np.ndarray) -> float:
    return float(np.linalg.svd(X, compute_uv=False)[0])


@mass_cache()
def biggest_through_c(sector: str, weight: Fraction | None = None) -> float:
    """the longest a state of size one of this kind comes out, over all states and all turns that join its halves"""
    from physics.observer.particles import keeps_hand as KH
    own = way(ways_in_c())
    return max(_biggest(C) for _, C in KH._joins(sector)) * float((weight or own) / own)


@mass_cache()
def biggest_through_m(sector: str) -> float:
    from physics.observer.particles import keeps_hand as KH
    return max(_biggest(M) for M, _ in KH._joins(sector))


def _factor(X: np.ndarray, x: np.ndarray) -> Fraction:
    """X x = f x"""
    f = Fraction(float((x @ X @ x / (x @ x)).real)).limit_denominator(1000)  # number: finer than any answer
    assert np.abs(X @ x - float(f) * x).max() < 1e-9                         # number: rounding
    return f


def _untouched(acts) -> dict[str, set[Fraction]]:
    from physics.observer.particles import there_and_back as TB
    return {n: {_factor(X, x) for X in acts for x in TB.carriers()[n].T} for n in ("photon", "gluon")}


def untouched_through_c() -> dict[str, set[Fraction]]:
    """the generations' step leaves them where they are, and staying has no turn (keeps_hand.py)"""
    from physics.observer.particles import shift_order as SO
    from physics.observer.particles import still_turns as ST
    step = SO._generation_step(Fraction(0))
    return _untouched([float(way(ways_in_c())) * (half + step) for _, half in ST._acts()])


def untouched_through_m() -> dict[str, set[Fraction]]:
    from physics.observer.particles import mirror_both_ways as MB
    from physics.observer.particles import still_turns as ST
    return _untouched([MB._one(i, Fraction(0)) for i in range(len(ST.turns()))])


def masses_at(sector: str, weight: Fraction) -> list[float]:
    """the equation's masses with another weight for a way in C"""
    from physics.observer.particles import each_way_half as EH
    return [math.sqrt(x) for x in EH.masses_squared(sector, 0, weight)]

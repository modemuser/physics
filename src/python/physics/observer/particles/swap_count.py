"""One count for matter and carriers (run 2947).

A carrier's m^2 is its quarter turns squared (still_turns.py): -k^2 is nought, one or four on what a mirror leaves, moves by a
quarter or turns over. In matter's m^2 = A^2 sum |C M C x|^2 the swap M had counted one, however many mirrors it took. Counted as
the W is, the swap carries the root of its mirrors' quarter turns squared,

    M  ->  M sqrt(-k^2),    for two in one go    M sqrt(-k^2 - k'^2),

one for a swap by one mirror, sqrt2 for the heaviest up quark's by two. That is again n = N(d)/16 of mass_in_ticks.py. On a
neutrino the same rule gives two where a mirror turns it right over into its antineutrino, and nought where a mirror leaves it
alone; that had counted one.

NO SIGN. k and -k are one mirror, so a swap k k' has no sign that could be compared with another's. What does not hang on the
choice is the sum of squares: so the eight add, and so do the two empty places.
"""
from __future__ import annotations

import itertools
import math

import numpy as np

from physics.observer.particles.mass_choices import mass_cache

PUT_IN: tuple[str, ...] = ()
BORROWED_LAWS: tuple[str, ...] = ()
TOL = 1e-7


def _st():
    from physics.observer.particles import still_turns as ST
    return ST


@mass_cache()
def root_of_quarter_turns(first: int, *others: int) -> np.ndarray:
    """sqrt(sum over the turns of -k^2), turns that commute"""
    which = (first, *others)
    parts = [_st()._parts(_st().turns()[i]) for i in which]
    out = np.zeros_like(parts[0][0])
    for quarters in itertools.product(range(len(parts[0])), repeat=len(which)):
        on = np.eye(len(out))
        for p, q in zip(parts, quarters):
            on = on @ p[q]
        out = out + math.sqrt(sum(q * q for q in quarters)) * on
    return out


def _swaps(sector: str) -> list[tuple[int, ...]]:
    from physics.observer.particles import two_in_one_go as TG
    ST = _st()
    return [(i,) for i, t in enumerate(ST.turns()) if t.mirrors in ST._joining(sector)] + list(TG._joining(sector))


def of_the_swaps(sector: str) -> set[int]:
    """quarter turns squared of what each swap of the kind takes to the right half"""
    from physics.observer.particles import two_in_one_go as TG
    ST, out = _st(), set()
    pairs = {p: S for p, S, _ in TG._acts()}
    for which in _swaps(sector):
        S = pairs[which] if len(which) > 1 else ST._acts()[which[0]][0]
        plain, counted = (ST._onto(sector, X) for X in (S, S @ root_of_quarter_turns(*which)))
        moved = np.abs(plain) > TOL
        (n,) = {round(float(x)) for x in np.abs(counted[moved] / plain[moved]) ** 2}
        assert np.abs(np.abs(counted) - math.sqrt(n) * np.abs(plain)).max() < TOL
        out.add(n)
    return out


def no_sign_is_seen() -> bool:
    """each swap's |k k' x|^2 is the same for k and -k, and the sum of two swaps before squaring is not"""
    from physics.observer.particles import two_in_one_go as TG
    ST, V = _st(), _st()._modes("up")[0]
    (a, b), (c, d) = TG._joining("up")
    one, two = ST.turns()[a].k @ ST.turns()[b].k @ V, ST.turns()[c].k @ ST.turns()[d].k @ V

    def size(x) -> float:
        return float((np.abs(x) ** 2).sum())
    return abs(size(one) - size(-one)) < TOL < abs(size(one + two) - size(one - two))


def against_before(sector: str) -> float:
    """the heaviest mass against that with every swap counting one"""
    from physics.observer.particles import mass_in_ticks as MT
    n, k = max(MT._ways(sector), key=lambda w: MT._mass(sector, *w))
    places = MT._empty_places() if n > 1 else 1
    return MT._mass(sector, n, k) / (math.sqrt(places) * MT.left_there_and_back(sector, n) * MT._wheel(sector, n, k))

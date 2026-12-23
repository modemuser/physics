"""Each way counts one half (run 2941); in C one quarter since run 2946.

SINCE RUN 2946 (split_and_join.py): the one half below is the splitting alone. It keeps the size of a state of one generation and
not of a particle of definite mass, which is spread over three. Split and joined again a way counts one over the number of ways:
one half in M, as below, one quarter in C. The equation's masses at the foot of this module use that.

What goes there and back in the central equation was a sum in one place and a mean in another: C added its four ways over
sqrt2, the middle mirror M took the mean of its two. A state keeps its size, and that settles it. On an electron or a down
quark

    S^1/2 x + S^-1/2 x    has the size squared 2,    P x + P^-1 x    has 2,

and they stand at right angles. So with one weight for every way it is one half,

    C = (S^1/2 + S^-1/2 + e^(i delta) P + e^(-i delta) P^-1)/2,    M = (S_d + S_d^-1)/2,

and of a state half stays, a quarter goes a generation on and a quarter a generation back. A carrier's quarter turns squared
are the same both ways, one half and one half.

All matter is half as heavy against the W as before, and no ratio among matter moves. Put in: nothing; "count once each"
becomes "each way counts one half", and the mean in M is no choice of its own any more.
"""
from __future__ import annotations

import math
from fractions import Fraction

import numpy as np

from physics.cache import tick_cache

PUT_IN: tuple[str, ...] = ()
BORROWED_LAWS: tuple[str, ...] = ("a mass joins opposite hands (Dirac 1928, Majorana 1937)",)
TOL = 1e-9
WAY = Fraction(1, 2)                                                        # found by weight_that_keeps_a_state


def _mb():
    from physics.observer.particles import mirror_both_ways as MB
    return MB


@tick_cache()
def _sizes(sector: str) -> tuple[float, float, float]:
    """|ways of half the mirror|^2, |ways of the step|^2 and |all four|^2 on every state of the kind, one value"""
    from physics.math import counts
    from physics.observer.particles import fewer_put_ins as FP
    from physics.observer.particles import lifted_wheel as LW
    from physics.observer.particles import shift_order as SO
    from physics.observer.particles import still_turns as ST
    d = SO.step_angle(sector)
    step, at = SO._generation_step(d), [LW._idx(r) for half in FP._halves(sector) for r in half]
    x, out = np.eye(counts.DIMENSION)[:, at], []
    for mirror, half in _mb()._acts(d):
        if np.abs(ST._onto(sector, mirror)).max() < TOL:                    # it joins nothing of this kind
            continue
        ways = [(np.abs(y) ** 2).sum(axis=0) for y in (half @ x, step @ x, (half + step) @ x)]
        out += [tuple(float(w[i]) for w in ways) for i in range(len(at))]
    assert max(max(abs(a - b) for a, b in zip(row, out[0])) for row in out) < TOL
    return out[0]


def weight_that_keeps_a_state() -> Fraction:
    (w,) = {Fraction(1 / math.sqrt(_sizes(s)[2])).limit_denominator(1000) for s in ("leptons", "down")}
    return w


def stays_and_goes(sector: str) -> tuple[Fraction, Fraction]:
    """what stays with half the mirror and what goes a generation on or back, of a state of size one"""
    a, b, _ = _sizes(sector)
    return tuple((WAY ** 2 * Fraction(x)).limit_denominator(1000) for x in (a, b))


def weight_in_the_mirror() -> Fraction:
    """what each way counts in M: there alone against what M has of it"""
    from physics.observer.particles import still_turns as ST
    MB, d = _mb(), Fraction(0)
    (i,) = [i for i, t in enumerate(ST.turns()) if t.mirrors in ST._joining("leptons")]
    there, back = (MB._one_way(i, d, way) for way in (1, -1))
    w = np.linalg.lstsq(np.column_stack([there.ravel(), back.ravel()]), MB._one(i, d).ravel(), rcond=None)[0]
    (one,) = {Fraction(float(x.real)).limit_denominator(1000) for x in w}
    return one


# ------------------------------------------------------------------------------------------------ the equation

def _way_in_c() -> Fraction:
    from physics.observer.particles import split_and_join as SJ
    return SJ.way(SJ.ways_in_c())


@tick_cache()
def masses_squared(sector: str, half: int = 0, way: Fraction | None = None) -> tuple[float, ...]:
    """C as two brackets (row_of_brackets.py, run 2953); with a way given, as four ways added, each counting that"""
    from physics.observer.particles import fewer_put_ins as FP
    from physics.observer.particles import fewest_turns as FT
    from physics.observer.particles import mode_apart as M
    from physics.observer.particles import row_of_brackets as RB
    from physics.observer.particles import shift_order as SO
    from physics.observer.particles import still_turns as ST
    roots, d = FP._halves(sector)[half], SO.step_angle(sector)
    if way is None:
        return FT.table(sector, M._modes(roots), d) if half == 0 else ST._table(roots, M._modes(roots), d, _mb()._acts(d),
                                                                                cs=RB.rows(d))
    return ST._table(roots, M._modes(roots), d, _mb()._acts(d), float(way))


@tick_cache()
def neutrinos_squared(delta: Fraction) -> tuple[float, ...]:
    """by the fewest turns, one each, and C as two brackets, in whichever order (fewest_turns.py, run 2954)"""
    from physics.observer.particles import fewest_turns as FT
    from physics.observer.particles import neutrino_mirror as N
    return FT.table("neutrinos", N._columns(N.neutrinos()), delta)

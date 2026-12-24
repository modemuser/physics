"""Counting over the day (run 2917): no way of it makes a carrier or a neutrino's partner heavy.

The tick w keeps hypercharge and colour and turns T3 round. So w^k carries the twenty mirrors that spare photon and
gluons into themselves for even k; for odd k ten of them stand in roots of charge one and move the photon. Three counts:

    tick by tick              every m^2 times one number, no ratio changes
    the turns run on, read
    at the end of the day     T^30 = 1 and S^30 = S^2: X and Z have no mass
    the tick carries them     on even ticks the first count again; odd ticks give the photon a mass

A tick makes at most two quarter turns, so the day at most sixty, below twenty times the W's mass.
"""
from __future__ import annotations

import math
from collections import Counter
from collections.abc import Iterable
from fractions import Fraction

import numpy as np

from physics.observer.particles.mass_choices import mass_cache

PUT_IN: tuple[str, ...] = ()
BORROWED_LAWS: tuple[str, ...] = ()
Vec = tuple[int, ...]


@mass_cache()
def _tick() -> np.ndarray:
    from physics.machine import tick
    return np.array(tick.tick_matrix())


def _carry(r: Vec, k: int) -> Vec:
    return tuple(int(x) for x in np.linalg.matrix_power(_tick(), k) @ np.array(r))


def _one_of_two(r: Vec) -> Vec:
    return max(r, tuple(-x for x in r))


def the_twenty() -> frozenset[Vec]:
    from physics.observer.particles import all_mirrors as AM
    return frozenset(_one_of_two(h) for h in AM.allowed())


@mass_cache()
def carried(k: int) -> frozenset[Vec]:
    """the twenty mirrors k ticks on"""
    return frozenset(_one_of_two(_carry(h, k)) for h in the_twenty())


def charges_carried(k: int) -> dict[Fraction, int]:
    from physics.observer.particles import all_mirrors as AM
    return dict(Counter(abs(Fraction(AM._particle(h).charge)) for h in carried(k)))


def one_tick() -> dict[str, Fraction]:
    from physics.observer.particles import charge_turn as CT
    return CT.carriers_squared()


def _by(mirrors: Iterable[Vec]) -> dict[str, Fraction]:
    """quarter turns squared of the carriers under these mirrors, and under the turn by the charge"""
    from physics.observer.particles import charge_turn as CT
    from physics.observer.particles import higgs_mirror as HM
    each = [HM.carriers_squared(h) for h in mirrors]
    out = {n: sum((c[n] for c in each), Fraction(0)) for n in each[0]}
    return {**out, "X": CT.quarter_turns(_x()) ** 2}


def _x() -> Fraction:
    from physics.observer.particles import all_mirrors as AM
    ((_, q),) = [k for k in AM.unmoved_roots() if k[0]]
    return q


def summed(ticks: Iterable[int], carry: bool) -> dict[str, Fraction]:
    """the counts of these ticks added, the mirrors standing still or carried along by the tick"""
    each = [_by(sorted(carried(k if carry else 0))) for k in ticks]
    return {n: sum((c[n] for c in each), Fraction(0)) for n in each[0]}


def x_after(k: int) -> Fraction:
    """quarter turns of X from where it was, k ticks on"""
    from physics.observer.particles import charge_turn as CT
    return CT.quarter_turns(_x(), Fraction(k))


def at_the_end_of_the_day() -> dict[str, Fraction]:
    """each mirror and the turn made once a tick and run on: quarter turns squared from the day's start to its end"""
    from physics.math import counts
    from physics.observer.particles import higgs_mirror as HM
    from physics.observer.particles import neutral_mass as NM
    from physics.observer.particles import there_and_back as TB
    form, out = NM._forms()[1], {"X": x_after(counts.DAY) ** 2}
    for n, x in TB.carriers().items():
        total = Fraction(0)
        for h in the_twenty():
            S = np.linalg.matrix_power(HM._lift(h), counts.DAY)
            count = (3 * np.eye(len(S)) - 2 * (S + np.linalg.inv(S)) + S @ S) / 2
            (v,) = {TB._fraction(y) for y in np.einsum("ik,ij,jk->k", x, form @ count, x)}
            total += v
        out[n] = total
    return out


def neutral_alike(ticks: Iterable[int]) -> bool:
    """on every one of these ticks as many mirrors move, and reverse, a neutrino as a partner"""
    from physics.observer.particles import all_mirrors as AM
    from physics.observer.particles import neutrino_mirror as N
    states = (*N.neutrinos(), *N.partners())
    return all(len({(sum(AM._reflect(r, h) != r for h in carried(k)), sum(AM._reflect(r, h) == AM._opp(r) for h in carried(k)))
                    for r in states}) == 1 for k in ticks)


def most() -> float:
    """the heaviest a day could make X, over the W's mass of one tick"""
    from physics.math import counts
    return counts.DAY * 2 / math.sqrt(one_tick()["W"])                    # number: quarter turns in half a turn

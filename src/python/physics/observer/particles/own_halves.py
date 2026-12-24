"""A particle's body is its own two halves (run 2943).

The ticks of a body give its E, its p and with them delta = (even)(odd)/E^2. The body was taken to be a left and a right of one
generation that E8 joins directly (ONE-624). For an electron and a down quark that is the particle, its halves standing one
mirror apart. An up quark's own halves stand two mirrors apart (mass_in_ticks.py), so no root joins them, and the rule picked
an up quark's left half with the right half of another colour: two up quarks, charge 4/3, E = 15 and |p| = 5.

A body is the left and the right half of equal charge and colour, the two that the mass step joins. By the clocks:

    electron     w^2 = 1/2,  c^2 = 0,    r^2 = 14/5,  s^2 = 27/10:    E = 27,  |p| = 9,  delta = 2/9,
    down quark   w^2 = 1/2,  c^2 = 8/3,  r^2 = 14/5,  s^2 = 1/30:     E = 51,  |p| = 1,  delta = 650/2601,
    up quark     w^2 = 1/2,  c^2 = 8/3,  r^2 = 0,     s^2 = 5/6:      E = 35,  |p| = 5,  delta = 12/49.

THE CLOCK OF THREE is in a quark's mass through delta and nowhere else. Its 10 c^2 stand on the even ticks and on the odd ones
alike, so it draws delta towards one quarter. Between two steps it drops out: every part of the equation commutes with the
gluons, the clock of three turns both halves by the same turn, and a join of the two does not see it.

Put in: nothing. One rule for the three kinds, where the old one meant two things.
"""
from __future__ import annotations

from fractions import Fraction

import numpy as np

from physics.observer.particles.mass_choices import mass_cache

PUT_IN: tuple[str, ...] = ()
BORROWED_LAWS: tuple[str, ...] = ()
Vec = tuple[int, ...]
TOL = 1e-9


def _vec(r) -> Vec:
    return tuple(int(x) for x in r)


@mass_cache()
def _gluons() -> np.ndarray:
    from physics.math import e8
    from physics.observer.particles import massless as ML
    return np.array([_vec(r) for r in ML._named("gluon")]) @ np.array(e8.CARTAN)


def _charge(v: Vec) -> Fraction:
    from physics.observer.particles import one_formula as F
    Y, T3, _, _ = F.charges(v)
    return Y + T3


def _one_colour(a: Vec, b: Vec) -> bool:
    """no gluon tells them apart"""
    return not (_gluons() @ (np.array(a) - np.array(b))).any()


@mass_cache()
def halves(sector: str) -> tuple[tuple[Vec, Vec], ...]:
    """(left, right) of one generation, equal in charge and colour, for every generation and colour"""
    from physics.observer.particles import lifted_wheel as LW
    left, right = (LW.generation_roots(n) for n in LW.SECTORS[sector])
    return tuple((_vec(a), _vec(b)) for ls, rs in zip(left, right) for a in ls for b in rs
                 if _charge(_vec(a)) == _charge(_vec(b)) and _one_colour(_vec(a), _vec(b)))


def fused(sector: str) -> tuple[Vec, ...]:
    return tuple(tuple(x + y for x, y in zip(a, b)) for a, b in halves(sector))


def charges_of_the_halves(sector: str) -> set[tuple[Fraction, Fraction, bool]]:
    return {(_charge(a), _charge(b), _one_colour(a, b)) for a, b in halves(sector)}


def steps_of_the_bodies(sector: str) -> set[Fraction]:
    """N(left less right)/16, the mirrors between the halves"""
    from physics.observer.particles import by_the_clocks as BC
    from physics.observer.particles import mass_in_ticks as MT
    return {MT._whole(BC.mass_by_clocks(np.array(a) - np.array(b))[0]) / MT._mirror() for a, b in halves(sector)}


def delta_without_the_clock_of_three(sector: str) -> Fraction:
    from physics.observer.particles import by_the_clocks as BC
    from physics.observer.particles import mass_in_ticks as MT
    from physics.observer.particles import one_formula as F
    out = set()
    for v in fused(sector):
        rest = MT._whole(F.energy(v) - BC.weights_of_energy()["three"] * BC.parts(np.array(v))["c2"][0])
        out.add((rest ** 2 - F.momentum(v) ** 2) / (4 * rest ** 2))
    (one,) = out
    return one


def every_part_commutes_with_the_gluons() -> bool:
    from physics.observer.particles import lifted_wheel as LW
    from physics.observer.particles import massless as ML
    from physics.observer.particles import mirror_both_ways as MB
    from physics.observer.particles import mode_apart as M
    from physics.observer.particles import shift_order as SO
    ads, d = M._ads(), SO.step_angle("up")
    parts = [SO._generation_step(d)] + [x for pair in MB._acts(d) for x in pair]
    return all(np.abs(x @ ads[g] - ads[g] @ x).max() < TOL for g in (LW._idx(_vec(r)) for r in ML._named("gluon")) for x in parts)

"""The one join of quarks in which everything seen cancels: all six at once (run 2968).

A TURN takes a quark's right half in and gives its left half out, in one colour; a mass is a blend of the generations,
so either half may have any. It has no colour and no electric charge, and a half each of hypercharge and weak charge,
the Higgs's: up types one way, down types the other.

THE FIVE PLACES of the ring are the three generations and two spare ones. An up type's turn counts two on its own
generation, a down type's one on each of the three, as an electron's.

THE JOIN. Several quarks turned at once are a join. Of all joins of up to three up types and up to three down types one
is left in which hypercharge, weak and electric charge and colour are nought and the three generations are even: three
and three, all six quarks. Up, down and strange alone leave a unit over; an up type with a down type cancels the charges
and not the generations. That is 't Hooft's join (1976): an instanton turns every kind of quark at once. It asks for
three generations of both.

It goes as the product of the six masses, the two determinants, and a boost (boost_of_the_wheel.py) keeps the product of
a kind's three. To one quark's mass such a join adds a piece as the product of the other five.

LEFT OVER is five on each generation against the two spare places, which nobody sees. One mass has such a rest too and
its mirror takes it; what takes the join's is not known. Not known either is the join's size; none is put in here.
"""
from __future__ import annotations

import collections
import itertools
from fractions import Fraction

import numpy as np

from physics.observer.particles.mass_choices import mass_cache
from physics.observer.particles import part_of_a_whole as PW

PUT_IN: tuple[str, ...] = ()
BORROWED_LAWS: tuple[str, ...] = ()
PLACES, GENERATIONS = 5, 3                                              # number: the ring's places, those with a generation
QUARKS = ("up", "down")
Vec = tuple[int, ...]


def _form() -> np.ndarray:
    from physics.observer.particles import least_moved as LM
    return np.array(LM._tl()._form(), dtype=int)


def _kind(name: str) -> list[Vec]:
    from physics.observer.particles import one_dictionary as OD
    return [tuple(int(x) for x in r) for r in OD._by_name()[name]]


def _charges(v: Vec) -> tuple[Fraction, Fraction, Fraction]:
    from physics.observer.particles import ticks_and_charges as TC
    read = TC.from_the_ticks(v)
    return read["Y"], read["T3"], read["Q"]


def _colour(v: Vec) -> tuple[int, ...]:
    return tuple(int(x) for x in np.array(_kind("gluon")) @ _form() @ np.array(v))


def _less(a: Vec, b: Vec) -> Vec:
    return tuple(int(x) for x in np.subtract(a, b))


@mass_cache()
def _turns(quark: str) -> tuple[Vec, ...]:
    """left half less right half, of one colour and any two generations"""
    halves: dict[tuple[int, ...], tuple[set[Vec], set[Vec]]] = collections.defaultdict(lambda: (set(), set()))
    for left, right in PW._halves(quark):
        halves[_colour(left)][0].add(left)
        halves[_colour(right)][1].add(right)
    return tuple(sorted({_less(a, b) for lefts, rights in halves.values() for a in lefts for b in rights}))


@mass_cache()
def _ring() -> tuple[tuple[Fraction, ...], ...]:
    """a row for each of the ring's five places, the generations first, to multiply a vector with: the quark doublets that
    differ in their place only, each less the mean of the five"""
    ups = [left for left, _ in PW._halves("up")]
    alike = [r for r in _kind("quark doublet") if _charges(r) == _charges(ups[0]) and _colour(r) == _colour(ups[0])]
    first = sorted(alike, key=lambda r: r not in ups)
    assert len(first) == PLACES and sum(r in ups for r in first) == GENERATIONS
    rows = np.array(first) @ _form()
    return tuple(tuple(Fraction(int(PLACES * x - s), PLACES) for x, s in zip(row, rows.sum(axis=0))) for row in rows)


def _on_the_ring(v: Vec) -> tuple[int, ...]:
    """what v counts on the five places, the least of them as nought"""
    read = [sum(a * x for a, x in zip(row, v)) for row in _ring()]
    out = [x - min(read) for x in read]
    assert all(x.denominator == 1 for x in out)
    return tuple(int(x) for x in out)


# ------------------------------------------------------------------------------------------------ one turn

def charges_of_a_turn(quark: str) -> set[tuple[Fraction, Fraction, Fraction]]:
    return {_charges(t) for t in _turns(quark)}


def a_turn_has_colour() -> bool:
    return any(any(_colour(t)) for q in QUARKS for t in _turns(q))


def own_turns(sector: str) -> set[tuple[int, ...]]:
    """on the five places, both halves of one generation"""
    return {_on_the_ring(_less(left, right)) for left, right in PW._halves(sector)}


# ------------------------------------------------------------------------------------------------ joins

def _sums(quark: str, many: int) -> set[Vec]:
    out: set[Vec] = {(0,) * len(_turns(quark)[0])}
    for _ in range(many):
        out = {tuple(int(x) for x in np.add(v, t)) for v in out for t in _turns(quark)}
    return out


@mass_cache()
def _joins(ups: int, downs: int) -> tuple[Vec, ...]:
    return tuple(sorted({tuple(int(x) for x in np.add(a, b)) for a in _sums("up", ups) for b in _sums("down", downs)}))


def _even(v: Vec) -> bool:
    return len(set(_on_the_ring(v)[:GENERATIONS])) == 1


def cancels(ups: int, downs: int) -> tuple[bool, bool]:
    """(are the charges nought, can the generations be even) in a join of so many up and down types"""
    joins = _joins(ups, downs)
    return not any(any(_charges(v)) for v in joins), any(_even(v) for v in joins)


def joins_that_cancel() -> tuple[tuple[int, int], ...]:
    many = range(GENERATIONS + 1)
    return tuple((a, b) for a, b in itertools.product(many, many) if a + b and all(cancels(a, b)))


def left_over() -> set[tuple[int, ...]]:
    return {_on_the_ring(v) for v in _joins(GENERATIONS, GENERATIONS) if _even(v)}

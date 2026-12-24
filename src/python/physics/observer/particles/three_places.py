"""Three generations, because no other number of like places is consistent (run 2938).

Matter stands on a ring of five places (run 2879): a left quark doublet Q, a right up quark u and a right electron e on a
place, a right down quark d and a lepton doublet L on a pair of places. A root's opposite is its antiparticle (CRY-832), so a
kind of matter has one hand, and charge and colour are kept in every loop only if the anomalies add up to nought. With
n_Q, n_u, n_d, n_L, n_e of each kind that asks

    2 n_Q = n_u + n_d,   n_Q + n_d = 2 n_u,   n_L = n_Q,   n_e = n_L:    as many of every kind.

LIKE PLACES. If no place in use is told from another, a kind stands on all k of them or on none, on all k (k - 1)/2 pairs or on
none. Then as many of every kind is k = k (k - 1)/2, and that is k = 3: any three of the five places, and all five kinds.

WHAT IT TAKES. Like places, and not consistency alone: one generation adds up to nought by itself, and so do five on five of
the ten pairs, but an exchange of two places in use changes both. Asked only that a turn round the
places leaves matter as it is, four and five do as well as three (24 Dec; the other value of nothing_told_apart). Which three places is no choice, the ten sets being alike.
The day walks the places round the ring; after each of its ticks matter stands on three like places again.

THE OTHERS are not heavy, they are not there. A mass blind to colour, weak force and charge would have to join two states of
one hand whose charges cancel, and among the hundred on five places there is none.

The equation takes from here the states a mass can land on (fewer_put_ins.py). It had them as "the three observed ones".
"""
from __future__ import annotations

import itertools
from collections import Counter
from fractions import Fraction
from typing import Iterable

import numpy as np

from collections.abc import Mapping
from physics import config
from physics.observer.particles.mass_choices import mass_cache

PUT_IN: tuple[str, ...] = ("no place in use is told from another",)
BORROWED_LAWS: tuple[str, ...] = ("law_anomalies_cancel",)
Vec = tuple[int, ...]
KINDS = ("Q", "u", "d", "L", "e")


# ------------------------------------------------------------------------------------------------ matter on places

def _opp(r: Vec) -> Vec:
    return tuple(-x for x in r)


def _particle(r: Vec):
    from physics.modem import kind as P
    return P.particle(r)


@mass_cache()
def _matter() -> Mapping[Vec, tuple[str, frozenset[int]]]:
    """every matter state by its left-handed root, a right state's reversed: (kind, the places it stands on)"""
    from physics.observer import dictionary as D
    from physics.observer.particles import all_mirrors as AM
    out = {}
    for r in AM._roots():
        p = _particle(r)
        if D.name(p) in KINDS:
            out[r if p.T3 != 0 else _opp(r)] = (D.name(p), frozenset(p.places))
    return out


@mass_cache()
def _ring() -> Mapping[frozenset[int], Vec]:
    """two places -> the ring root whose mirror exchanges them"""
    from physics.observer import dictionary as D
    from physics.observer.particles import all_mirrors as AM
    return {frozenset(_particle(r).places): r for r in AM._roots() if D.name(_particle(r)) == "ring"}


def all_places() -> frozenset[int]:
    return frozenset().union(*(on for _, on in _matter().values()))


def matter(places: Iterable[int], kinds: Iterable[str] = KINDS) -> frozenset[Vec]:
    """the kinds on all of these places and on all their pairs"""
    here, some = frozenset(places), frozenset(kinds)
    return frozenset(r for r, (kind, on) in _matter().items() if on <= here and kind in some)


def alike(states: frozenset[Vec]) -> bool:
    """does the exchange of any two places in use leave the matter as it is"""
    from physics.observer.particles import all_mirrors as AM
    used = frozenset().union(*(_matter()[r][1] for r in states))
    return all(frozenset(AM._reflect(r, _ring()[frozenset(two)]) for r in states) == states
               for two in itertools.combinations(sorted(used), 2))


# ------------------------------------------------------------------------------------------------ the anomalies

@mass_cache()
def _colour() -> tuple[tuple[Vec, ...], Vec]:
    """(the gluons, a direction of colour that tells a colour from an anticolour)"""
    from physics.observer.particles import massless as ML
    gluons = tuple(ML._named("gluon"))
    a = gluons[0]
    b = next(g for g in gluons if _inner(a, g) == 1)
    return gluons, tuple(x + y for x, y in zip(a, b))


def _inner(a: Vec, b: Vec) -> int:
    from physics.math import e8
    return int(np.array(a) @ e8.CARTAN @ np.array(b))


@mass_cache()
def _parts(r: Vec) -> tuple[Fraction, ...]:
    """one left-handed state's part of the sums: colour^3, colour^2 Y, weak^2 Y, Y^3, Y"""
    gluons, c = _colour()
    p = _particle(r)
    Y, T3 = Fraction(p.Y), Fraction(p.T3)
    return Fraction(_inner(r, c) ** 3), Y * sum(_inner(r, g) ** 2 for g in gluons), Y * T3 ** 2, Y ** 3, Y


def _sums(states: Iterable[Vec]) -> tuple[Fraction, ...]:
    return tuple(map(sum, zip(*map(_parts, states))))


def adds_up(states: frozenset[Vec]) -> bool:
    """no anomaly, and an even number of doublets"""
    doublets = sum(_particle(r).T3 != 0 for r in states)
    return not any(_sums(states)) and doublets % 4 == 0                      # number: two states a doublet, two doublets


def _choices() -> list[tuple[frozenset[int], frozenset[str]]]:
    def some(of):
        of = sorted(of)
        return [frozenset(c) for n in range(1, len(of) + 1) for c in itertools.combinations(of, n)]
    return list(itertools.product(some(all_places()), some(KINDS)))


def choices_tried() -> int:
    return len(_choices())


def _alike_round_the_places() -> tuple[tuple[frozenset[int], frozenset[str]], ...]:
    """with less asked, that the places in use look alike to a turn round them and not to an exchange of any two: Q, u and
    e stand on all, d and L on the pairs so many steps apart"""
    out = []
    for n in range(1, len(all_places()) + 1):
        for on in itertools.combinations(sorted(all_places()), n):
            for apart in range(1, n // 2 + 1):
                pairs = {frozenset((on[i], on[(i + apart) % n])) for i in range(n)}
                some = frozenset(r for r in matter(on) if len(_matter()[r][1]) == 1 or _matter()[r][1] in pairs)
                if adds_up(some):
                    out.append((frozenset(on), frozenset(KINDS)))
                    break
    return tuple(out)


@mass_cache()
def consistent_and_alike() -> tuple[tuple[frozenset[int], frozenset[str]], ...]:
    """the sets of places and the kinds of matter, alike on all of them, whose anomalies add up to nought
    (ansatz: nothing_told_apart)"""
    if config.get("nothing_told_apart") == "a turn round the places only":
        return _alike_round_the_places()
    return tuple((places, kinds) for places, kinds in _choices() if matter(places, kinds) and adds_up(matter(places, kinds)))


def colour_sums(k: int) -> set[Fraction]:
    """the colour sum of all matter on any k places, in units of one colour triplet"""
    triplet = [r for r in matter([0], ["Q"]) if _particle(r).T3 > 0]
    (unit, *_), sets = _sums(triplet), itertools.combinations(sorted(all_places()), k)
    return {_sums(matter(places))[0] / unit for places in sets}


# ------------------------------------------------------------------------------------------------ the three in use

def places() -> tuple[int, ...]:
    """the package's three; the ten sets of three are alike"""
    from physics.observer.dictionary import generations as G
    three = tuple(G.places())
    if frozenset(three) not in {on for on, _ in consistent_and_alike()}:
        raise ValueError("matter on these places is not consistent")
    return three


def places_the_step_moves() -> set[int]:
    from physics.observer.particles import lifted_wheel as LW
    return {k for r, (kind, on) in _matter().items() if kind == "e" and tuple(LW.cycle(r)) != r for k in on}


def content(on: Iterable[int]) -> dict[str, int]:
    return dict(Counter(_matter()[r][0] for r in matter(on)))


def neutrinos() -> int:
    return sum(_particle(r).charge == 0 for r in matter(places(), ["L"]))


def one_generation() -> frozenset[Vec]:
    """Q, u, e on one place and d, L on the pair of the two others"""
    g, *others = places()
    return matter([g]) | frozenset(r for r in matter(others) if len(_matter()[r][1]) == 2)


def five_generations() -> frozenset[Vec]:
    """Q, u, e on all five places and d, L on five of the ten pairs, one after the other round the ring"""
    ring = sorted(all_places())
    pairs = {frozenset((a, b)) for a, b in zip(ring, ring[1:] + ring[:1])}
    return frozenset(r for r in matter(ring) if len(_matter()[r][1]) == 1 or _matter()[r][1] in pairs)


def sizes_over_the_day() -> set[int]:
    """after each tick of the day: on how many places matter then stands, all of it and consistent"""
    from physics.observer.particles import one_exchange as OE
    day, now, out = OE._day(), matter(places()), set()
    for _ in range(OE._tl()._ticks(day) + 1):
        on = frozenset().union(*(_matter()[r][1] for r in now))
        out.add(len(on) if now == matter(on) and adds_up(now) else 0)
        now = frozenset(OE._vec(day @ np.array(r)) for r in now)
    return out


@mass_cache()
def states() -> frozenset[Vec]:
    """where a mass can land: matter on the three places, the antiparticles, and the steps from one place to another"""
    mine = matter(places())
    return mine | frozenset(map(_opp, mine)) | _steps()


def _steps() -> frozenset[Vec]:
    steps = {r for two, r in _ring().items() if two <= set(places())}
    return frozenset(steps) | frozenset(map(_opp, steps))


# ------------------------------------------------------------------------------------------------ the others

@mass_cache()
def _under_the_forces(r: Vec) -> tuple:
    """what colour, the weak force and hypercharge see of a state"""
    p = _particle(r)
    return (*(_inner(r, g) for g in _colour()[0]), p.T3, p.Y)


def states_on_five_places() -> int:
    return len(matter(all_places()))


def with_a_partner_blind_to_the_forces() -> int:
    """how many of them have a state of the same hand whose charges under all the forces are the opposite"""
    seen = {_under_the_forces(r) for r in matter(all_places())}
    return sum(tuple(-x for x in _under_the_forces(r)) in seen for r in matter(all_places()))


def states_without_a_charge() -> int:
    from physics.observer.particles import all_mirrors as AM
    return sum(not any(_under_the_forces(r)) for r in AM._roots())


def carriers_moved_by_hypercharge() -> dict[str, int]:
    from physics.observer import dictionary as D
    from physics.observer.particles import all_mirrors as AM
    kinds = {r for m in matter(all_places()) for r in (m, _opp(m))}
    return dict(Counter(D.name(_particle(r)) for r in AM._roots() if r not in kinds and _particle(r).Y != 0))

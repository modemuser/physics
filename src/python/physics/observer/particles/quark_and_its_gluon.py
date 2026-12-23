"""A quark with its gluon, and three of them a proton (run 2962).

THE GLUON IN A QUARK. A quark's body is the least state of its number and a gluon at right angles to it (one_dictionary.py),
in two ways: colour 1 handed to 2 or 1 handed to 3. An electron's has none.

THE PROTON. Three quarks of three colours have their three gluons round a ring, 1 to 2 to 3 to 1 or the other way about, and
round a ring they add up to nothing. Colour's energy is gone then, and for a quark with its antiquark, and for no other set
of up to three. Alone the quarks count 35 + 35 + 51 = 121, together 27, and the whole is the electron's body turned over
(whole_body.py).

THE DOWN QUARK'S ANGLE. Colour is never seen, so a quark is counted with a whole that has none. The three generations of a
down quark count alike in two such wholes only, of all with one or two quarks beside it: the proton, E = 27 and delta = 2/9,
and the charged meson, E = 48 and 15/64. In the others one generation costs more than another and there is no one angle. The
least is the proton. So a down quark has the electron's 2/9 because the proton has it, and what run 2952 put in, that the
day stands at the body's own corner (day_and_height.py), is this: the proton of its generation stands there.

An up quark's generation turns no whole: its two halves cancel on the ring of five and its body is one vector for all three
generations. Its angle is its own, 12/49.

The central equation counts so since run 2963: counted_bodies is what it takes from here.

THE HEIGHT of run 2952 is the quark's share of the proton's second loop, which is its charge, 2/3 and -1/3. That a mass has
it to the power -J is still put in there.

WHAT THE GLUON DOES NOT DO. It stands at right angles to the mirror and to the swaps of generations and moves all three
alike, as QCD has it. So its own turn changes no ratio, and beside mirror and step it would move the number that stays and
not the angle.
"""
from __future__ import annotations

import collections
import functools
import itertools
from fractions import Fraction

import numpy as np

from physics.cache import tick_cache
from physics.observer.particles import four_polygons as FP
from physics.observer.particles import one_dictionary as OD
from physics.observer.particles import one_formula as OF

PUT_IN: tuple[str, ...] = ()
BORROWED_LAWS: tuple[str, ...] = ()
Vec = tuple[int, ...]
QUARKS = ("down", "up")
BARYONS = {"proton": ("up", "up", "down"), "neutron": ("up", "down", "down"), "three ups": ("up",) * 3,
           "three downs": ("down",) * 3}


def _add(*vs: Vec) -> Vec:
    return tuple(int(x) for x in np.sum(vs, axis=0))


def _opp(v: Vec) -> Vec:
    return tuple(-x for x in v)


def _met(a: Vec, b: Vec) -> int:
    return int(np.array(a) @ FP._lm()._tl()._form() @ np.array(b))


def _gluons() -> tuple[Vec, ...]:
    return OD._by_name()["gluon"]


@functools.lru_cache(maxsize=None)
def _by_colour(quark: str) -> dict[Vec, tuple[Vec, ...]]:
    """colour -> the three generations' bodies"""
    out: dict[Vec, list[Vec]] = collections.defaultdict(list)
    for b in OD._bodies(quark):
        out[FP._colour_of(b)].append(b)
    return {c: tuple(bs) for c, bs in sorted(out.items())}


# ------------------------------------------------------------------------------------------------ the gluon

def gluons_that_move_a_half() -> dict[str, set[int]]:
    """sector -> of the three pairs of gluon roots, how many move a half, over both halves and all generations"""
    from physics.observer.particles import fewer_put_ins as FW
    from physics.observer.particles import one_exchange as OE
    return {s: {sum(_met(OE._vec(r), g) != 0 for g in _gluons()) // 2 for half in FW._halves(s) for r in half}
            for s in OF.SECTORS}


def gluons_meet_mirror_and_swaps() -> set[int]:
    others = (*FP._lm()._neutral(), *OD._by_name()["generation swap"])
    return {_met(g, r) for g in _gluons() for r in others}


@functools.lru_cache(maxsize=None)
def _own_gluons(body: Vec) -> tuple[Vec, ...]:
    """those at right angles to what is left of the body without them"""
    return tuple(g for g in _gluons() if _met(_add(body, _opp(g)), g) == 0)


def gluons_in_a_body() -> dict[str, set[int]]:
    return {s: {len(_own_gluons(b)) for b in OD._bodies(s)} for s in OF.SECTORS}


# ------------------------------------------------------------------------------------------------ three quarks

@functools.lru_cache(maxsize=None)
def _baryons(name: str) -> tuple[tuple[Vec, ...], ...]:
    """three bodies in three colours, in all generations; the order of quarks alike does not count. A generation is told by
    its place and not by its body, the up quark's three being one vector"""
    seen = {}
    for colours in itertools.permutations(_by_colour("up")):
        choices = [[(q, c, k, b) for k, b in enumerate(_by_colour(q)[c])] for q, c in zip(BARYONS[name], colours)]
        for three in itertools.product(*choices):
            seen.setdefault(frozenset(x[:-1] for x in three), tuple(x[-1] for x in three))
    return tuple(seen.values())


def rings_of_gluons(name: str) -> dict[int, int]:
    """in how many ways the quarks' gluons add up to nothing -> for how many of the baryons"""
    return dict(collections.Counter(sum(not any(_add(*gs)) for gs in itertools.product(*map(_own_gluons, three)))
                                    for three in _baryons(name)))


def apart_and_together(name: str) -> set[tuple[int, int]]:
    return {(sum(OF.energy(b) for b in three), OF.energy(_add(*three))) for three in _baryons(name)}


def colourless_sets() -> dict[tuple[str, ...], int]:
    """what one, two or three quarks and antiquarks are, if colour's triangle has no length -> in how many colourings"""
    one = {("quark", c): bs[0] for c, bs in _by_colour("down").items()}
    one |= {("antiquark", c): _opp(b) for (_, c), b in tuple(one.items())}
    order = sorted(one, reverse=True)                                       # quarks first
    return dict(collections.Counter(
        tuple(kind for kind, _ in some) for size in range(1, len(_by_colour("down")) + 1)
        for some in itertools.combinations_with_replacement(order, size)
        if FP._length_on("colour", _add(*(one[x] for x in some))) == 0))


# ------------------------------------------------------------------------------------------------ the angle in the whole

def _delta(E: int, p: int) -> Fraction:
    return Fraction(E * E - p * p, 4 * E * E)


@functools.lru_cache(maxsize=None)
def _turned(quark: str) -> dict[str, tuple[tuple[Vec, ...], ...]]:
    """colourless whole -> for every choice of what is beside the quark, the whole with the quark in its three generations"""
    out = {}
    for name, three in BARYONS.items():
        if quark in three:
            beside = list(three)
            beside.remove(quark)
            out[name] = tuple(tuple(_add(b, *rest) for b in _by_colour(quark)[mine])
                              for mine, *theirs in itertools.permutations(_by_colour(quark))
                              for rest in itertools.product(*(_by_colour(q)[c] for q, c in zip(beside, theirs))))
    for other in QUARKS:
        out[f"{quark} and anti-{other}"] = tuple(tuple(_add(b, _opp(a)) for b in bs) for c, bs in _by_colour(quark).items()
                                                 for a in _by_colour(other)[c])
    return out


def wholes_with_one_angle(quark: str) -> dict[str, tuple[int, Fraction]]:
    """whole -> (E, delta), if the quark's generations turn the whole and count alike in it, whatever is beside it"""
    out = {}
    for name, sets in _turned(quark).items():
        counts = {(OF.energy(v), abs(OF.momentum(v))) for whole in sets for v in whole}
        if len(counts) == 1 and all(len(set(whole)) == len(whole) for whole in sets):
            ((E, p),) = counts
            out[name] = (E, _delta(E, p))
    return out


def wholes_an_up_quarks_generation_changes() -> tuple[str, ...]:
    return tuple(name for name, sets in _turned("up").items() if any(len(set(whole)) > 1 for whole in sets))


def angle_in_the_whole(sector: str) -> Fraction:
    """of the least whole that the generations turn and that counts them alike; with none, and for an electron, its own"""
    wholes = wholes_with_one_angle(sector) if sector in QUARKS else {}
    return min(wholes.values())[1] if wholes else OF.body_phase(sector)


@tick_cache()
def counted_bodies(sector: str) -> tuple[Vec, ...]:
    """what the day counts for the equation: that least whole, in all colours and generations; else a particle's own body"""
    wholes = wholes_with_one_angle(sector) if sector in QUARKS else {}
    if not wholes:
        return tuple(OD._bodies(sector))
    least = min(wholes, key=wholes.__getitem__)
    return tuple(sorted({v for whole in _turned(sector)[least] for v in whole}))


def shares_of_the_proton() -> dict[str, Fraction]:
    """each quark's part of the sum of the proton's ticks over the second loop"""
    from physics.observer.particles import whole_body as WB

    def count(v: Vec) -> int:
        return sum(WB._values("second loop", v))
    (whole,) = {count(_add(*three)) for three in _baryons("proton")}
    out = {}
    for quark in ("up", "down"):
        (one,) = {count(b) for b in OD._bodies(quark)}
        out[quark] = Fraction(one, whole)
    return out

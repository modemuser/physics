"""The extra mirror is the mass: every body needs its other half, and the least moved wins (run 2957).

The central equation had three things put in beside the day: that one mirror acts once more, that one direction stays
still and that colour's turn survives. They follow from one sentence, nature's simplest path:

    every body goes to its other half by the fewest turns, and of those by the ones that move the least.

THE DAY CANNOT. A mass joins opposite hands. The day's fourteen mirrors, weak, colour's and the ring's, leave the
hypercharge still, and a body's halves differ in it. So none of them joins any, and one mirror more is the fewest.

SIX KINDS. The day's mirrors take the other 106 round in six kinds, by the hypercharge, 1 to 6 sixths. A mirror acts
with all those that leave still what it leaves still of the forces; nothing tells them apart. Then one turn gives an
other half to

    kind                       1    2    3    4    5    6
    left-handed states of 100 25  100  100   25    0   25
    forces' directions still   5    7    9    7    5   11      of twelve

so two kinds serve every body: 2, a mirror in a colour triplet, and 3, in a weak doublet. The first moves 14/5 of the
forces' unit turns, by size, the second 9/5, the W's and the Z's. The second it is: all eight gluons and one direction
stay, Q = T3 + Y.

WHAT FOLLOWS. The mirrors that leave these still are the equation's twenty; cos^2 = |Y|^2/|Q|^2 = 5/8. Of the ten
neutral ones with a weak part one leaves the generations' step still, the electron's own (one_exchange.py); beside the
day it makes the second loop, 24 ticks, colour's turn in it. So that loop is a result.

SAID TOO. Simplest by ticks would be the other: a mirror of kind n is a bracket filled over n ticks (tick_brackets.py),
and two are fewer than three. The least is meant by what is moved, not by how long it takes.

A relative in the literature: Michel's rule that a scalar field leaves a largest symmetry still. Here it is asked with
the condition that every body has its half; without it kind 6 would leave more, eleven.
"""
from __future__ import annotations

import collections
from fractions import Fraction

import numpy as np

from collections.abc import Mapping
from physics import config
from physics.observer.particles.mass_choices import mass_cache

PUT_IN: tuple[str, ...] = ()
BORROWED_LAWS: tuple[str, ...] = ("law_mass_joins_hands",)
TOL = 1e-9
Vec = tuple[int, ...]


def _tl():
    from physics.observer.particles import two_loops as TL
    return TL


def _oe():
    from physics.observer.particles import one_exchange as OE
    return OE


def _ip(a, b) -> int:
    return int(np.array(a) @ _tl()._form() @ np.array(b))


def _reflect(x: Vec, h: Vec) -> Vec:
    return tuple(int(i) for i in np.array(x) - _ip(x, h) * np.array(h))


@mass_cache()
def _roots() -> tuple[Vec, ...]:
    return tuple(_oe()._vec(r) for r in _tl()._roots())


@mass_cache()
def _kind_of() -> Mapping[Vec, int]:
    """six times the hypercharge, a whole number on every root"""
    Y = _tl()._charge_vector("Y")
    form = _tl()._form()
    return {r: int(6 * sum(Fraction(int(c)) * y for c, y in zip(np.array(r) @ form, Y))) for r in _roots()}


# ------------------------------------------------------------------------------------------------ the day, and the six kinds

@mass_cache()
def _forces() -> tuple[Vec, ...]:
    return tuple(_oe()._vec(r) for name in ("W", "gluon") for r in _tl()._named(name))


def day_mirrors() -> tuple[Vec, ...]:
    ring = [_oe()._vec(r) for r in _tl()._named("ring")]
    return tuple(r for r in (*_forces(), *ring) if r > _reflect(r, r))


def kinds() -> dict[int, int]:
    return dict(sorted(collections.Counter(k for k in _kind_of().values() if k > 0).items()))


def _of_kind(kind: int) -> tuple[Vec, ...]:
    return tuple(r for r, k in _kind_of().items() if k == kind)


def kinds_are_whole() -> bool:
    """from one mirror of a kind the day's mirrors reach every other"""
    for kind in kinds():
        reached, new = set(), {_of_kind(kind)[0]}
        while new:
            reached |= new
            new = {_reflect(r, d) for r in new for d in day_mirrors()} - reached
        if reached != set(_of_kind(kind)):
            return False
    return True


# ------------------------------------------------------------------------------------------------ the other half

@mass_cache()
def _left() -> frozenset[Vec]:
    """left-handed matter: the states on one of the ring's five places or on a pair (three_places.py), not their opposites"""
    left = (1, 2, -3, -4, 6)    # number: quark doublet, anti-down, lepton doublet, anti-up, positron, in sixths
    return frozenset(r for r, k in _kind_of().items() if k in left)


def matter() -> int:
    return len(_left())


def joined_by(mirrors) -> int:
    """how many left-handed states one of these mirrors takes to a right-handed one"""
    right = {_reflect(r, r) for r in _left()}
    return sum(any(_reflect(x, h) in right and _reflect(x, h) != x for h in mirrors) for x in _left())


def _still_parts(h: Vec) -> tuple[np.ndarray, tuple[Vec, ...]]:
    """what a mirror leaves still of the forces: directions as rows, and roots"""
    span = np.array([*[r for k, r in _oe()._seven() if k in ("weak", "colour")], _tl()._charge_vector("Y")], dtype=float)
    meets = span @ _tl()._form() @ np.array(h, dtype=float)
    _, _, turned = np.linalg.svd(meets[None, :])
    return turned[1:] @ span, tuple(r for r in _forces() if _ip(r, h) == 0)


@mass_cache()
def _acting(h: Vec) -> tuple[Vec, ...]:
    """all mirrors that leave still what h does, one root of each"""
    directions, roots = _still_parts(h)
    return tuple(b for b in _roots() if b > _reflect(b, b) and not any(_ip(b, r) for r in roots)
                 and np.abs(directions @ _tl()._form() @ np.array(b, dtype=float)).max() < TOL)


def joined_by_kind(kind: int) -> int:
    """the same for every mirror of the kind"""
    (n,) = {joined_by(_acting(h)) for h in _of_kind(kind)}
    return n


# ------------------------------------------------------------------------------------------------ the least moved

def left_still(kind: int) -> int:
    """of the forces' twelve directions"""
    (n,) = {len(d) + len(r) for d, r in map(_still_parts, _of_kind(kind))}
    return n


def moved_by_size(kind: int) -> Fraction:
    """the size of [T, k] in E8's form, summed over an orthonormal set T of the forces' twelve, k the mirror's unit turn"""
    form, h = _tl()._form().astype(float), np.array(_of_kind(kind)[0], dtype=float)
    span = np.array([*[r for k, r in _oe()._seven() if k in ("weak", "colour")], _tl()._charge_vector("Y")], dtype=float)
    meets = span @ form @ h
    directions = float(meets @ np.linalg.solve(span @ form @ span.T, meets))
    roots = sum(_ip(r, _of_kind(kind)[0]) != 0 for r in _forces()) / 2      # each pair two turns of one half
    return Fraction(directions + roots).limit_denominator(60)               # number: sixtieths are enough


def picked_kind() -> int:
    """every body has its half by one turn, and the least is moved, by size and by count alike
    (ansatz: least_moved)"""
    serve = [k for k in kinds() if joined_by_kind(k) == matter()]
    if config.get("least_moved") == "the fewest ticks":
        return min(serve, key=ticks_in_the_bracket)
    by_size, by_count = min(serve, key=moved_by_size), max(serve, key=left_still)
    assert by_size == by_count
    return by_size


def ticks_in_the_bracket(kind: int) -> int:
    from physics.observer.particles import tick_brackets as TB
    (n,) = {TB._brackets()[TB._mirror_name(h)] for h in _of_kind(kind)}
    return int(n)


# ------------------------------------------------------------------------------------------------ what follows

def _neutral() -> tuple[Vec, ...]:
    """the picked kind has two weak members, alike; the one that names the charge as the package does"""
    from physics.observer.particles import all_mirrors as AM
    return tuple(h for h in _of_kind(picked_kind()) if AM._particle(h).charge == 0)


def gluons_stay() -> bool:
    gluons = {_oe()._vec(r) for r in _tl()._named("gluon")}
    return all(gluons == set(_still_parts(h)[1]) for h in _of_kind(picked_kind()))


def _across_colour(h: Vec) -> np.ndarray:
    """the one still direction at right angles to colour"""
    TL = _tl()
    plane = np.array([TL._charge_vector("Y"), TL._charge_vector("T3")], dtype=float)
    a, b = plane @ TL._form() @ np.array(h, dtype=float)
    return b * plane[0] - a * plane[1]


def still_direction() -> str:
    """Q or, on the other weak member, the same with up and down exchanged"""
    TL = _tl()
    named = [np.array(TL._vector(Fraction(1), Fraction(s)), dtype=float) for s in (1, -1)]
    for h in _of_kind(picked_kind()):
        d = _across_colour(h)
        if not any(np.linalg.matrix_rank(np.array([d, n]), tol=TOL) == 1 for n in named):
            return "another"
    return "Q"


def cosine_squared() -> float:
    form, d = _tl()._form().astype(float), _across_colour(_neutral()[0])
    Y = np.array(_tl()._charge_vector("Y"), dtype=float)
    return float((d @ form @ Y) ** 2 / ((d @ form @ d) * (Y @ form @ Y)))


def acting_are_the_equations() -> bool:
    from physics.observer.particles import all_mirrors as AM
    return all({max(b, _reflect(b, b)) for b in _acting(h)} == set(AM.allowed()) for h in _neutral())


def is_the_loops_mirror() -> bool:
    """one of the neutral ones, up to its opposite, leaves the generations' step still"""
    from physics.observer.particles import fewer_put_ins as FP
    from physics.observer.particles import still_turns as ST
    still = {max(h, _reflect(h, h)) for h in _neutral() if ST._still(FP._ad(h) + FP._ad(FP._opp(h)))}
    picked = _oe()._picked()
    return still == {max(picked, _reflect(picked, picked))}


def loop_with_the_day() -> tuple[int, bool]:
    """(ticks, is colour's turn one of its powers)"""
    loop = _oe().second_loop()
    return _tl()._ticks(loop), _tl()._keeps_colours_turn(loop)

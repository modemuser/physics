"""Mirrors are brackets around ticks (run 2926).

The hub's root a, which completes the day's seven mirrors to E8's diagram, goes round in the day H: a(t) = H^t a,
thirty ticks, thirty roots. A bracket around ticks is a sum of these, of two kinds.

Two opposite ends, a(0) - a(k): a root only for a half, a third or a fifth of a day. Fifteen ticks turn the weak sign
alone, so the ends leave the weak root; ten or twenty turn colour alone; six, twelve, eighteen, twenty-four move the ring
alone. Thirty bring the root home: no mirror, one frame along the stack.

Filled, a(0) + a(s) + a(2s) + ... over one to six ticks, s a step that visits every tick of the day. Three ticks are the
three colours once, so colour is left alone, + - + of the weak sign, so a doublet, and three places of the ring's walk, so
the two left over are neighbours when the ticks are in a row. That is the mirror that comes in (one_exchange, mirror_order).

All 120 mirrors of E8 are such brackets, and each lands on its root by E8's own bracket, [[E(0), E(1)], E(2)].

Half a day is the weak mirror, H^15 = s_W, so the day without it is H^16 and the second loop is

    L = s_[0,2] H^16.

Put any one of the 120 beside any number of the day's ticks and ask for one direction still and colour's turn kept: there
are two loops, the day itself and this one. Nothing need be said of weak, of neighbours or of the hub.
"""
from __future__ import annotations

import collections
import functools
import math
from fractions import Fraction

import numpy as np

PUT_IN: tuple[str, ...] = ("one mirror acts once more beside the day, one direction stays still, and colour's turn of "
                           "three survives",)
BORROWED_LAWS: tuple[str, ...] = ()
Vec = tuple[int, ...]
TOL = 1e-9
FORCE = {"weak": "W", "colour": "gluon", "ring": "ring"}


def _tl():
    from physics.observer.particles import two_loops as TL
    return TL


def _oe():
    from physics.observer.particles import one_exchange as OE
    return OE


def _vec(r) -> Vec:
    return tuple(int(x) for x in r)


def _opp(r) -> Vec:
    return tuple(-x for x in r)


def _inner(a, b) -> int:
    return int(np.array(a) @ _tl()._form() @ np.array(b))


@functools.lru_cache(maxsize=None)
def _roots() -> frozenset[Vec]:
    return frozenset(map(_vec, _tl()._roots()))


# ------------------------------------------------------------------------------------------------ the root that goes round

@functools.lru_cache(maxsize=None)
def _completing() -> tuple[Vec, ...]:
    """the roots that join each of the three chains once and with it make E8's diagram: weak, an end of colour's two, an
    end of the ring's four"""
    def joins(r: Vec, force: str) -> list[int]:
        return sorted(_inner(r, s) for k, s in _oe()._seven() if k == force)

    def once(n: int) -> list[int]:
        return [-1] + [0] * (n - 1)
    many = _oe().mirrors_of_the_day()
    ends = {s for k, s in _oe()._seven() if sum(_inner(s, u) != 0 for _, u in _oe()._seven()) <= 2}     # itself and one
    found = (r for r in _roots() if all(joins(r, k) == once(n) for k, n in many.items())
             and all(s in ends for _, s in _oe()._seven() if _inner(r, s) != 0))
    return tuple(sorted(found, reverse=True))


def roots_that_complete_the_day() -> int:
    return len(_completing())


@functools.lru_cache(maxsize=None)
def _round() -> tuple[Vec, ...]:
    """a(0), a(1), ...: the hub's root after each tick of the day"""
    H, out = _oe()._day(), [_completing()[0]]
    while (nxt := _vec(H @ np.array(out[-1]))) != out[0]:
        out.append(nxt)
    return tuple(out)


def they_are_one_round() -> bool:
    return all(r in _round() or _opp(r) in _round() for r in _completing())


def roots_in_a_day() -> int:
    return len(set(_round()))


def _at(t: int) -> Vec:
    return _round()[t % len(_round())]


# ------------------------------------------------------------------------------------------------ two ends

def _two_ends(t: int, span: int) -> Vec:
    return tuple(x - y for x, y in zip(_at(t), _at(t + span)))


@functools.lru_cache(maxsize=None)
def _with_two_ends() -> dict[Vec, int]:
    """root -> the span of its bracket, for every start and span"""
    n = len(_round())
    return {r: k for k in range(1, n) for t in range(n) if (r := _two_ends(t, k)) in _roots()}


def _force_of(r: Vec) -> str:
    return next(k for k, name in FORCE.items() if r in set(map(_vec, _tl()._named(name))))


def spans() -> dict[str, set[int]]:
    n, out = len(_round()), collections.defaultdict(set)
    for k in range(1, n):
        for t in range(n):
            if _two_ends(t, k) in _roots():
                out[_force_of(_two_ends(t, k))].add(k)
    return dict(out)


def roots_with_two_ends() -> dict[str, int]:
    return dict(collections.Counter(map(_force_of, _with_two_ends())))


def half_a_day_is_the_weak_mirror() -> bool:
    half = len(_round()) // 2
    weak = next(r for k, r in _oe()._seven() if k == "weak")
    return (np.array_equal(np.linalg.matrix_power(_oe()._day(), half), _tl()._mirror(np.array(weak)))
            and _two_ends(0, half) in (weak, _opp(weak)))


def frames_a_day() -> dict[int, int]:
    """|frames climbed in a day| -> how many roots, with the day of nine mirrors on E9, out from the hub: the closing
    mirror takes a root of E8 along the frames by its product with the highest root"""
    TL = _tl()
    unit = np.eye(len(TL._form()), dtype=int)
    top = np.array(max(_roots(), key=sum))
    order = (0, 5, 6, 7, 8, 1, 3, 2, 4)                                     # number: Bourbaki's nodes, 4 the hub
    out: collections.Counter = collections.Counter()
    for r in _roots():
        v, frame = np.array(r), 0
        for _ in range(len(_round())):
            for node in reversed(order):
                if node == 0:
                    frame += _inner(v, top)
                v = TL._mirror(top if node == 0 else unit[node - 1]) @ v
        if _vec(v) != r:
            raise ValueError("not home after a day")
        out[abs(frame)] += 1
    return dict(out)


# ------------------------------------------------------------------------------------------------ filled

def _steps() -> list[int]:
    n = len(_round())
    return [s for s in range(1, n) if math.gcd(s, n) == 1]


def _filled(t: int, ticks: int, step: int = 1) -> Vec:
    return tuple(sum(x) for x in zip(*(_at(t + step * j) for j in range(ticks))))


def filled_is_a_root(ticks: int) -> bool:
    """for some start and some step"""
    return any(_filled(t, ticks, s) in _roots() for s in _steps() for t in range(len(_round())))


@functools.lru_cache(maxsize=None)
def _brackets() -> dict[Vec, str | int]:
    """root -> its bracket: a force, by its two ends, or the number of ticks filled; every root and its opposite"""
    out: dict[Vec, str | int] = {r: _force_of(r) for r in _with_two_ends()}
    ticks = 1
    while filled_is_a_root(ticks):
        for s in _steps():
            for t in range(len(_round())):
                r = _filled(t, ticks, s)
                if r not in _roots() or out.get(r, ticks) != ticks:
                    raise ValueError("a bracket that is no root, or a root with two brackets")
                out[r] = out[_opp(r)] = ticks
        ticks += 1
    return out


def mirrors_by_bracket() -> dict[str | int, int]:
    """one of a root and its opposite"""
    return dict(collections.Counter(k if isinstance(k, int) else "two ends" for r, k in _brackets().items() if r > _opp(r)))


def _three(t: int) -> Vec:
    return _filled(t, 3)                                                    # number: the three colours once


def _mirror_name(r: Vec) -> Vec:
    return max(r, _opp(r))


def three_in_a_row_are_the_ten() -> bool:
    from physics.observer.particles import mirror_order as MO
    walk = MO._walk(_oe()._product(MO._of("ring")))
    ten = {_mirror_name(h) for h in _oe()._others() if MO._leaves_colour_alone(h) and MO._how(h, walk) == "neighbours"}
    return {_mirror_name(_three(t)) for t in range(len(_round()))} == ten


def _starts_with_the_charge_still() -> list[int]:
    five = set(map(_mirror_name, _oe()._five()))
    return [t for t in range(len(_round())) if _mirror_name(_three(t)) in five]


def neutral_at_every_second_start() -> bool:
    starts, n = _starts_with_the_charge_still(), len(_round())
    return starts == list(range(starts[0], n, 2)) and len(starts) == n // 2


def made_by_the_hubs_mirrors() -> bool:
    return all(np.array_equal(_tl()._mirror(np.array(_three(t))),
                              _oe()._product([_at(t), _at(t + 1), _at(t + 2), _at(t + 1), _at(t)]))
               for t in range(len(_round())))


def brackets_land_on_their_roots() -> bool:
    from physics.observer.particles import fewer_put_ins as FP
    from physics.observer.particles import neutrino_mirror as N

    def lands(roots: list[Vec]) -> bool:
        state, total = N._columns([roots[0]])[:, 0], tuple(sum(x) for x in zip(*roots))
        for r in roots[1:]:
            state = FP._ad(r) @ state
        aim = N._columns([total])[:, 0]
        return min(np.abs(state - aim).max(), np.abs(state + aim).max()) < TOL
    filled = [[_at(j) for j in range(k)] for k in _brackets().values() if isinstance(k, int) and k > 1]
    ends = [[_at(0), _opp(_at(k))] for ks in spans().values() for k in ks]
    return all(map(lands, [*{len(f): f for f in filled}.values(), *ends]))


# ------------------------------------------------------------------------------------------------ one bracket beside the day

@functools.lru_cache(maxsize=None)
def _days_ticks() -> tuple[np.ndarray, ...]:
    return tuple(np.linalg.matrix_power(_oe()._day(), n) for n in range(len(_round())))


def loops_with_one_bracket() -> dict[tuple[int, Fraction], set[str | int]]:
    """(ticks, cos^2 of the still direction to the hypercharge) -> the brackets that give it, over all 120 mirrors and
    every number of the day's ticks beside them"""
    TL = _tl()
    G, y = TL._form(), np.array([int(x) for x in TL._primitive(TL._charge_vector("Y"))])
    out = collections.defaultdict(set)
    for r, kind in _brackets().items():
        if r < _opp(r):
            continue
        s = TL._mirror(np.array(r))
        for H in _days_ticks():
            M = s @ H
            if TL._still(M) == 1 and TL._keeps_colours_turn(M):
                v = sum(np.linalg.matrix_power(M, k) for k in range(TL._ticks(M))) @ y        # the still part of 6Y
                cos2 = Fraction(int(v @ G @ y) ** 2, int(v @ G @ v) * int(y @ G @ y))
                out[TL._ticks(M), cos2].add(kind)
    return dict(out)


def second_loop() -> np.ndarray:
    """L = s_h H^16, h three ticks in a row, from the first start whose three are the mirror the generation step leaves
    still (one_exchange._picked)"""
    three = next(x for x in map(_three, _starts_with_the_charge_still()) if _mirror_name(x) == _mirror_name(_oe()._picked()))
    return _tl()._mirror(np.array(three)) @ _days_ticks()[len(_round()) // 2 + 1]


def second_loop_leaves_the_charge_still() -> bool:
    TL = _tl()
    q = np.array([int(x) for x in TL._primitive(TL._charge())])
    L = second_loop()
    return np.array_equal(L @ q, q) and TL._still(L) == 1 and TL._ticks(L) == 24                    # number: its ticks


def is_one_of_the_exchanges() -> bool:
    return np.array_equal(second_loop(), _oe().second_loop())

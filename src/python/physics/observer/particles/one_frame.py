"""One frame at a time (run 2931).

The shift is made tick by tick, each tick at its place on the coil (day_of_sixty). So a tick's shift takes no longer step
along the stack than a tick can. How far that is, E8 says: of the nine mirrors one alone, in the root delta - theta, one
frame up less the highest root, touches the stack, and it takes v + n delta to

    v + <v, theta> (delta - theta) + n delta:    <v, theta> frames on.

No two roots of E8 have a product beyond 2, so a tick moves a state by 0, 1 or 2 frames and never by three; 2 only where
the state meets its own mirror. The frames moved are the tick's value (hub_ticks), read when the tick is done.

With n frames at a time the coil's quarters are i^n. For n = 2 the ends are half a round apart, and alpha - omega is left
over: a body with unequal ends does not come back. For n = 1 it does, and turns by delta. n = 3 and n = 5 would come back
too, and no tick reaches them. So one frame at a time is what is left, and not put in.
"""
from __future__ import annotations

import functools
import itertools
from fractions import Fraction

import numpy as np

PUT_IN: tuple[str, ...] = ()
BORROWED_LAWS: tuple[str, ...] = ()
Vec = tuple[int, ...]


def _ht():
    from physics.observer.particles import hub_ticks as HT
    return HT


@functools.lru_cache(maxsize=None)
def _nine() -> tuple[tuple[Vec, int], ...]:
    """E9's simple roots (E8's part, frames), in the package's numbering: node 0 is delta - theta"""
    theta = _ht()._reader()
    simple = [(tuple(int(i == j) for j in range(len(theta))), 0) for i in range(len(theta))]
    return ((tuple(-x for x in theta), 1), *simple)


def frames_of_the_nine_roots() -> dict[int, int]:
    many: dict[int, int] = {}
    for _, frames in _nine():
        many[frames] = many.get(frames, 0) + 1
    return many


def _tick(order: tuple[int, ...]) -> tuple[np.ndarray, np.ndarray]:
    """the nine mirrors in this order, on (v, n): the turn of v, and the row that says how many frames it moves"""
    form = _ht()._form()
    size = len(form)
    turn, moved = np.eye(size, dtype=int), np.zeros(size, dtype=int)
    for k in order:
        root, frames = np.array(_nine()[k][0]), _nine()[k][1]
        product = root @ form @ turn                                        # with the state as it stands by now
        turn, moved = turn - np.outer(root, product), moved - frames * product
    return turn, moved


@functools.lru_cache(maxsize=None)
def _roots() -> np.ndarray:
    return np.array([r for r, _ in _ht()._table()]).T


def _counted(moved: np.ndarray) -> dict[int, int]:
    values, many = np.unique(np.abs(moved @ _roots()), return_counts=True)
    return {int(v): int(m) for v, m in zip(values, many)}


def _in_use() -> tuple[int, ...]:
    from physics.machine import tick
    return tick.applied()


def frames_moved_in_a_tick() -> dict[int, int]:
    return _counted(_tick(_in_use())[1])


@functools.lru_cache(maxsize=None)
def _orders() -> tuple[tuple[int, ...], ...]:
    """one for each way the joined mirrors can follow each other; mirrors not joined commute"""
    form, nine = _ht()._form(), [np.array(r) for r, _ in _nine()]
    joined = [(i, j) for i, j in itertools.combinations(range(len(nine)), 2) if nine[i] @ form @ nine[j]]
    out = []
    for ways in itertools.product((False, True), repeat=len(joined)):
        before = [(j, i) if turned else (i, j) for (i, j), turned in zip(joined, ways)]
        order: list[int] = []
        while len(order) < len(nine):
            order.append(next(k for k in range(len(nine)) if k not in order and
                              all(a in order for a, b in before if b == k)))
        out.append(tuple(order))
    return tuple(out)


def the_same_in_other_orders() -> bool:
    """all of the ways, 256"""
    ways = _orders()
    return len(ways) == 2 ** (len(_nine()) - 1) and all(_counted(_tick(o)[1]) == frames_moved_in_a_tick() for o in ways)


def reach() -> int:
    """the largest product of two roots, times the frames of the longest mirror"""
    products = _roots().T @ _ht()._form() @ _roots()
    return int(products.max()) * max(frames_of_the_nine_roots())


def frames_moved_are_the_bits() -> bool:
    """in every tick of a frame the way along the stack is the bit <theta, state> read after it, one sign for all"""
    turn, moved = _tick(_in_use())
    reader = np.array(_ht()._reader()) @ _ht()._form()
    states, same = _roots(), set()
    for _ in range(len(_ht()._going_round())):
        way, states = moved @ states, turn @ states
        bit = reader @ states
        same.add(1 if np.array_equal(way, bit) else -1 if np.array_equal(way, -bit) else 0)
    return same in ({1}, {-1})


# ------------------------------------------------------------------------------------------------ what comes back

def _back(sector: str, up_to: int) -> dict[int, Fraction]:
    from physics.observer.particles import day_of_sixty as DS
    days = {n: DS.day(sector, frames=n) for n in range(1, up_to + 1)}
    return {n: turn for n, (left, turn) in days.items() if left == (0, 0)}


def steps_that_come_back(sector: str, up_to: int) -> set[int]:
    return set(_back(sector, up_to))


def steps_in_reach_that_come_back(sector: str) -> dict[int, Fraction]:
    """frames at a time: the turn of a day"""
    return _back(sector, reach())

"""The second loop as a screw on E9 (run 2923).

On E9 a loop is a mirror turn L of E8 with a step mu along the frames, v -> L v + mu: a screw, as the day is. In n ticks
the day climbs <mu, 6Y> 6Y, the second loop 2 <mu, 3Q> 3Q.

After eight ticks, and after sixteen, the mirrors' part of the second loop is home and only colour has turned: S, with a
climb nu = 2 m Q + nu_c, m = <mu, 3Q>, nu_c in colour's plane. The axis of that screw stands off the middle of the plane by
c, (1 - S) c = nu_c, and the turn by the axis is C, each colour its own third. The climb takes every root a whole number
of frames, <a, nu> whole, so what S and C leave is

    S C S^-1 C^-1 = e^(2 pi i <a, S c - c>) = e^(-2 pi i <a, nu_c>) = e^(2 pi i 2 m Q),

the whole turn by the charge or its reverse, T^(2m), unless m is a multiple of three. So T is not put in beside the second
loop. By itself a power k of the screw leaves k/4 of a turn by the charge; that the power counted is the one that turns
colour alone is the second loop's own mark (two_loops), and any other but the fourth ones would turn the W.

The twenty-four is no choice: of E8's eight loops with one still direction only it and the thirty have a power that is a
third of a turn in one plane. With colour's turn kept it can stand in 27 places; the charge is the nearest to the
hypercharge, cos^2 = 5/8. The loop itself is one bracket of three ticks beside sixteen ticks of the day (tick_brackets.py, run 2926).
"""
from __future__ import annotations

import collections
from fractions import Fraction

import numpy as np

from collections.abc import Mapping
from physics.observer.particles.mass_choices import mass_cache

PUT_IN: tuple[str, ...] = ()
BORROWED_LAWS: tuple[str, ...] = ()
TOL = 1e-9
FracVec = tuple[Fraction, ...]


# ------------------------------------------------------------------------------------------------ the screws

def _tl():
    from physics.observer.particles import two_loops as TL
    return TL


@mass_cache()
def _turn_of(which: str) -> np.ndarray:
    from physics.observer.particles import tick_brackets as TB
    return _tl()._day() if which == "day" else TB.second_loop()


@mass_cache()
def _still_vector(which: str) -> np.ndarray:
    """6Y, 3Q: the shortest whole vector along the still direction"""
    TL = _tl()
    v = TL._charge_vector("Y") if which == "day" else TL._charge()
    return np.array([int(x) for x in TL._primitive(v)])


def _after(which: str, ticks: int) -> tuple[np.ndarray, np.ndarray]:
    """(turn, table that takes the first step mu to the climb) after so many ticks"""
    L = _turn_of(which)
    turn, climb = np.eye(len(L), dtype=int), np.zeros_like(L)
    for _ in range(ticks):
        turn, climb = L @ turn, L @ climb + np.eye(len(L), dtype=int)
    return turn, climb


def climbs_as_said(which: str) -> bool:
    TL = _tl()
    n = TL._ticks(_turn_of(which))
    turn, climb = _after(which, n)
    w = _still_vector(which)
    times = Fraction(n, int(w @ TL._form() @ w))
    home = np.array_equal(turn, np.eye(len(turn), dtype=int))
    return home and all(tuple(climb @ r) == tuple(times * int(r @ TL._form() @ w) * int(x) for x in w) for r in TL._roots())


def ticks_that_turn_colour_alone() -> tuple[int, ...]:
    TL = _tl()
    S = TL._colours_turn()
    L = _turn_of("second")
    powers = {k: np.linalg.matrix_power(L, k) for k in range(1, TL._ticks(L) + 1)}
    return tuple(k for k, X in powers.items() if np.array_equal(X, S) or np.array_equal(X, S @ S))


# ------------------------------------------------------------------------------------------------ the axis

def _solve(columns: list[np.ndarray], v) -> list[Fraction]:
    """the exact parts of v along two gluon roots, by their products"""
    G = _tl()._form()
    a, b = columns
    p, q, r = (int(x @ G @ y) for x, y in ((a, a), (a, b), (b, b)))
    s, t = (sum((Fraction(int(z)) * x for z, x in zip(col @ G, v)), Fraction(0)) for col in (a, b))
    det = p * r - q * q
    return [Fraction(s * r - t * q) / det, Fraction(t * p - s * q) / det]


def _colour_roots() -> list[np.ndarray]:
    TL = _tl()
    g = list(TL._named("gluon"))
    return next([a, b] for a in g for b in g if a @ TL._form() @ b == -1)


def _axis(mu: np.ndarray, ticks: int) -> tuple[FracVec, FracVec]:
    """(S c, c): the axis of the screw after so many ticks, in colour's plane, and where the turn takes it"""
    turn, climb = _after("second", ticks)
    a, b = _colour_roots()
    s, t = _solve([a, b], [Fraction(int(x)) for x in climb @ mu])
    # 1 - S on the plane, as a two-by-two table in a, b
    cols = [_solve([a, b], [Fraction(int(x)) for x in y - turn @ y]) for y in (a, b)]
    (p, q), (r, u) = cols
    det = p * u - q * r
    x, y = (s * u - t * r) / det, (t * p - s * q) / det
    c = tuple(x * int(i) + y * int(j) for i, j in zip(a, b))
    moved = tuple(sum((int(e) * z for e, z in zip(row, c)), Fraction(0)) for row in turn)
    return moved, c


def _products(v: FracVec) -> list[Fraction]:
    TL = _tl()
    rows = TL._roots() @ TL._form()
    return [sum((int(x) * y for x, y in zip(row, v)), Fraction(0)) for row in rows]


def _step(m: int) -> np.ndarray:
    """a first step, one of the roots, with <mu, 3Q> = m"""
    TL = _tl()
    return next(r for r in TL._roots() if r @ TL._form() @ _still_vector("second") == m)


def axis_thirds(m: int) -> set[Fraction]:
    """the turn by the axis on the 240 roots, as a part of a whole turn"""
    return {x % 1 for x in _products(_axis(_step(m), ticks_that_turn_colour_alone()[0])[1])}


def _left(mu: np.ndarray, ticks: int) -> list[Fraction]:
    """S C S^-1 C^-1 on each root, as a part of a whole turn"""
    moved, c = _axis(mu, ticks)
    return [(x - y) % 1 for x, y in zip(_products(moved), _products(c))]


def turns_left(m: int) -> set[Fraction]:
    """on the roots of a third of a charge"""
    left = _left(_step(m), ticks_that_turn_colour_alone()[0])
    return {x for x, q in zip(left, _charges()) if q.denominator > 1}


def _charges() -> list[Fraction]:
    from physics.observer.particles import all_mirrors as AM
    return [Fraction(AM._particle(tuple(int(x) for x in r)).charge) for r in _tl()._roots()]


def order_is_the_charge_turn() -> bool:
    TL = _tl()
    q, w = _charges(), _still_vector("second")
    full = TL._ticks(_turn_of("second"))
    for k in ticks_that_turn_colour_alone():
        for mu in TL._roots():
            power = Fraction(k * int(mu @ TL._form() @ w), full) * 6        # number: 2 <mu, 3Q> 3Q in a whole loop
            if _left(mu, k) != [(power * x) % 1 for x in q]:
                return False
    return True


# ------------------------------------------------------------------------------------------------ what it does

def _quarters(x: Fraction) -> Fraction:
    """quarter turns, the short way round"""
    return 4 * min(x % 1, 1 - x % 1)                                        # number: quarters in a turn


def unmoved(with_the_screw: bool = True) -> int:
    """directions of the 248 that neither the twenty mirrors nor what the screw leaves moves"""
    from physics.observer.particles import all_mirrors as AM
    from physics.observer.particles import lifted_wheel as LW
    table = np.array(AM._gram(AM.allowed()), dtype=float)
    if with_the_screw:
        for r, x in zip(_tl()._roots(), _left(_step(1), ticks_that_turn_colour_alone()[0])):
            i = LW._idx(tuple(int(z) for z in r))
            table[i, i] += float(_quarters(x)) ** 2
    return int(np.sum(np.linalg.eigvalsh(table) < TOL))


def carriers_as_before() -> bool:
    """the screw's count on every root is the whole turn's by the charge, so every carrier's mass is (charge_turn)"""
    from physics.observer.particles import charge_turn as CT
    return all([_quarters(x) for x in _left(_step(m), k)] == [CT.quarter_turns(q) for q in _charges()]
               for m in (1, -1) for k in ticks_that_turn_colour_alone())


def ticks_that_bring_the_w_back() -> tuple[int, ...]:
    """after k ticks the climb along the still direction is <mu, 3Q> 3Q k/12; the turn it leaves on charge one"""
    TL = _tl()
    w = _still_vector("second")
    n = TL._ticks(_turn_of("second"))
    per_tick = Fraction(3, int(w @ TL._form() @ w))                         # number: 3Q
    return tuple(k for k in range(1, n + 1) if (k * per_tick).denominator == 1)


# ------------------------------------------------------------------------------------------------ which loop, where

def eight_loops() -> dict[int, bool]:
    """ticks of each loop that leaves one direction still (one simple mirror left out) -> has it a power that is a third
    of a turn in one plane; two of the eight have twelve ticks"""
    TL = _tl()
    G = TL._form()
    out: dict[int, bool] = {}
    for w in np.round(np.linalg.inv(G)).astype(int):
        M = TL._loop(TL._roots()[TL._roots() @ G @ w == 0])
        n, one, X = TL._ticks(M), False, M
        for _ in range(n):
            one = one or (TL._ticks(X) == 3 and TL._still(X) == len(M) - 2)  # number: a third of a turn, one plane
            X = X @ M
        out[n] = out.get(n, False) or one
    return out


@mass_cache()
def _places() -> Mapping[tuple[int, ...], Fraction]:
    """every place of the second loop's still vector with the gluons at right angles, reached by the mirrors that spare
    the gluons -> cos^2 of its angle to the hypercharge"""
    TL = _tl()
    G, R = TL._form(), TL._roots()
    spare = [r for r in R if not (TL._named("gluon") @ G @ r).any()]
    first = tuple(int(x) for x in _still_vector("second"))
    seen, todo = {first}, [first]
    while todo:
        v = np.array(todo.pop())
        for r in spare:
            w = tuple(int(x) for x in v - int(v @ G @ r) * r)
            if w not in seen:
                seen.add(w)
                todo.append(w)
    y = _still_vector("day")
    long2 = Fraction(1, int(y @ G @ y) * int(np.array(first) @ G @ np.array(first)))
    return {v: int(np.array(v) @ G @ y) ** 2 * long2 for v in seen}


def places() -> dict[Fraction, int]:
    return dict(collections.Counter(_places().values()))


def nearest_is_the_charge() -> bool:
    """the two nearest are Q and its weak mirror image"""
    top = max(_places().values())
    near = {v for v, c in _places().items() if c == top}
    TL = _tl()
    image = tuple(int(x) for x in TL._primitive(TL._vector(Fraction(1), Fraction(-1))))
    return near <= {tuple(int(s * x) for x in v) for v in (_still_vector("second"), image) for s in (1, -1)}

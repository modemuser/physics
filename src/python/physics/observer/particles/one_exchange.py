"""The second loop is the day with one bracket (run 2924).

The day's loop is seven mirrors, H = s_W . S . ring, one weak, two of colour, four of the ring. Exchange the weak one for
another mirror h and ask that colour's turn of three survive as a power of the loop. Of the 107 mirrors that are neither
colour's nor the ring's eleven do: the weak one itself, 30 ticks, hypercharge still, and ten that are colourless weak
doublets, 24 ticks, five neutral ones with Q = Y + T3 still, five charged ones with its weak mirror image. So

    L = (s_h s_W) H,

and s_h s_W is a turn of three, there because W and h have a bracket in E8. What stands in the weak mirror's place has the
Higgs's charges.

That it is the weak mirror is said, not found: a ring mirror exchanged also gives loops that keep colour's turn, with
other still directions, one of them nearer to the hypercharge than Q. The weak clock is the day's only one of a single
mirror.

Which of the five is no choice either (half_loop.py, run 2936): what acts leaves the generation step still, and one of the
five does, the mirror that joins an electron's own halves. It is the loop's.

A year of 120 ticks is four days and five times 24: 24 ticks of the day bring weak and colour home and move the ring one
place. But the second loop is not the day's ticks regrouped: the two do not commute, and their order is two mirrors.
"""
from __future__ import annotations

import collections
import functools
from fractions import Fraction

import numpy as np

from physics.cache import tick_cache

PUT_IN: tuple[str, ...] = ()          # that a mirror acts once more is put in in tick_brackets.py (run 2926)
BORROWED_LAWS: tuple[str, ...] = ()
Vec = tuple[int, ...]
TOL = 1e-9
FORCE = {"weak": "W", "colour": "gluon", "ring": "ring"}


def _tl():
    from physics.observer.particles import two_loops as TL
    return TL


def _vec(r) -> Vec:
    return tuple(int(x) for x in r)


# ------------------------------------------------------------------------------------------------ the day's mirrors

@functools.lru_cache(maxsize=None)
def _seven() -> tuple[tuple[str, Vec], ...]:
    TL = _tl()
    return tuple((k, _vec(r)) for k, name in FORCE.items() for r in TL._simple(TL._named(name)))


def mirrors_of_the_day() -> dict[str, int]:
    return dict(collections.Counter(k for k, _ in _seven()))


def _product(roots) -> np.ndarray:
    TL = _tl()
    out = np.eye(len(TL._form()), dtype=int)
    for r in roots:
        out = out @ TL._mirror(np.array(r))
    return out


def _with(place: int, h: Vec) -> np.ndarray:
    """the day's loop with the mirror at one place exchanged for h"""
    return _product([h if i == place else r for i, (_, r) in enumerate(_seven())])


def ticks_of_the_day() -> int:
    return _tl()._ticks(_product([r for _, r in _seven()]))


# ------------------------------------------------------------------------------------------------ the weak one exchanged

@functools.lru_cache(maxsize=None)
def _others() -> tuple[Vec, ...]:
    """one root of each mirror that is neither colour's nor the ring's"""
    TL = _tl()
    out = {_vec(r) for name in ("gluon", "ring") for r in TL._named(name)}
    return tuple(r for r in map(_vec, TL._roots()) if r > _vec(-np.array(r)) and r not in out)


def tried() -> int:
    return len(_others())


def _still_name(M: np.ndarray) -> str:
    TL = _tl()
    names = {"Y": (1, 0), "Y + T3": (1, 1), "Y - T3": (1, -1), "T3": (0, 1)}
    for name, (a, b) in names.items():
        v = np.array(TL._primitive(TL._vector(Fraction(a), Fraction(b))), dtype=int)
        if np.array_equal(M @ v, v):
            return name
    return "another"


@functools.lru_cache(maxsize=None)
def _survivors() -> tuple[tuple[Vec, int, str], ...]:
    """(h, ticks, what stands still) for every h in the weak mirror's place that leaves one direction still and keeps
    colour's turn"""
    TL = _tl()
    out = []
    for h in _others():
        M = _with(0, h)
        if TL._still(M) == 1 and TL._keeps_colours_turn(M):
            out.append((h, TL._ticks(M), _still_name(M)))
    return tuple(out)


def kept() -> dict[tuple[int, str], int]:
    return dict(collections.Counter((n, name) for _, n, name in _survivors()))


def _five() -> list[Vec]:
    return [h for h, _, name in _survivors() if name == "Y + T3"]


def names_of_the_five() -> set[tuple[Fraction, Fraction, Fraction, str]]:
    """(|charge|, |T3|, |Y|, colour)"""
    from physics.observer.particles import all_mirrors as AM
    ps = [AM._particle(h) for h in _five()]
    return {(abs(Fraction(p.charge)), abs(Fraction(p.T3)), abs(Fraction(p.Y)), "colour" if any(p.colour) else "no colour")
            for p in ps}


def the_five_are_in_the_equation() -> bool:
    from physics.observer.particles import all_mirrors as AM
    return set(_five()) <= set(AM.allowed())


@tick_cache()
def left_still_by_the_step() -> tuple[Vec, ...]:
    """those of the five whose turn commutes with the step of the generations"""
    from physics.observer.particles import fewer_put_ins as FP
    from physics.observer.particles import still_turns as ST
    return tuple(h for h in _five() if ST._still(FP._ad(h) + FP._ad(FP._opp(h))))


def _picked() -> Vec:
    (h,) = left_still_by_the_step()
    return h


def second_loop() -> np.ndarray:
    """the day with the weak mirror exchanged for the one of the five that leaves the generation step still"""
    return _with(0, _picked())


# ------------------------------------------------------------------------------------------------ the bracket

def _weak() -> Vec:
    return _seven()[0][1]


def second_is_bracket_times_day() -> bool:
    TL = _tl()
    H, W = _product([r for _, r in _seven()]), TL._mirror(np.array(_weak()))
    return all(np.array_equal(_with(0, h), TL._mirror(np.array(h)) @ W @ H) for h in _five())


def bracket_is_a_turn_of_three() -> bool:
    TL = _tl()
    return all(TL._ticks(_product([h, _weak()])) == 3 for h in _five())     # number: a turn of three


def w_and_h_have_a_bracket() -> bool:
    """[E_W, E_h] or [E_W, E_-h] is not nought, in the package's bracket"""
    from physics.observer.particles import fewer_put_ins as FP
    from physics.observer.particles import neutrino_mirror as N
    W = FP._ad(_weak())
    return all(np.abs(W @ N._columns([h, FP._opp(h)])).max() > TOL for h in _five())


def same_loop_as_before() -> bool:
    TL = _tl()
    S = TL._colours_turn()
    before = {_vec(r) for r in TL._at_right_angles(TL._charge())}
    for h in _five():
        L = _with(0, h)
        alone = [k for k in range(1, TL._ticks(L) + 1)
                 if any(np.array_equal(np.linalg.matrix_power(L, k), s) for s in (S, S @ S))]
        made = {h} | {r for k, r in _seven() if k != "weak"}                 # the mirrors, and all that they make
        grown = True
        while grown:
            new = {_vec(TL._mirror(np.array(a)) @ np.array(b)) for a in made for b in made} - made
            grown, made = bool(new), made | new
        if (TL._ticks(L), alone, made) != (24, [8, 16], before):             # number: the second loop's ticks
            return False
    return True


# ------------------------------------------------------------------------------------------------ any of the seven

@functools.lru_cache(maxsize=None)
def exchanged(which: str) -> frozenset[tuple[int, Fraction]]:
    """(ticks, cos^2 of the still direction to the hypercharge) of every loop that keeps colour's turn, with any one
    mirror of this force exchanged for any of the 120"""
    from physics.observer.particles import all_mirrors as AM
    TL = _tl()
    G, y = TL._form(), np.array([int(x) for x in TL._primitive(TL._charge_vector("Y"))])
    out = set()
    for place, (force, _) in enumerate(_seven()):
        for h in AM.every() if force == which else ():
            M = _with(place, h)
            if TL._still(M) == 1 and TL._keeps_colours_turn(M):
                v = sum(np.linalg.matrix_power(M, k) for k in range(TL._ticks(M))) @ y        # the still part of 6Y
                out.add((TL._ticks(M), Fraction(int(v @ G @ y) ** 2, int(v @ G @ v) * int(y @ G @ y))))
    return frozenset(out)


# ------------------------------------------------------------------------------------------------ ticks

def _day() -> np.ndarray:
    return _product([r for _, r in _seven()])


def a_pseudo_frame_moves_the_ring_alone() -> bool:
    TL = _tl()
    ring = _product([r for k, r in _seven() if k == "ring"])
    return np.array_equal(np.linalg.matrix_power(_day(), TL._ticks(second_loop())) @ ring, np.eye(len(ring), dtype=int))


def pseudo_frames_in_a_year() -> int:
    from physics.math import counts
    return counts.YEAR // _tl()._ticks(second_loop())


def order_of_day_and_second() -> set[tuple[int, int]]:
    """(ticks, directions moved) of H L H^-1 L^-1, for each of the five"""
    TL = _tl()
    out = set()
    for h in _five():
        H, L = _day(), _with(0, h)
        back = [np.round(np.linalg.inv(x)).astype(int) for x in (H, L)]
        order = H @ L @ back[0] @ back[1]
        out.add((TL._ticks(order), len(H) - TL._still(order)))
    return out


@tick_cache()
def _lifted() -> dict[str, np.ndarray]:
    from physics.observer.particles import higgs_mirror as HM
    rest = [r for _, r in _seven()[1:]]
    return {k: functools.reduce(np.matmul, [HM._lift(r) for r in [first, *rest]])
            for k, first in (("day", _weak()), ("second", _picked()))}


def lifted_ticks() -> dict[str, int]:
    return {k: _tl()._ticks(np.round(M).astype(int)) for k, M in _lifted().items()}


def grades_add_error() -> float:
    """a part of grade j turns by j ticks' angle in one tick; the bracket of grades j and k has grade j + k"""
    from physics.math import alphabet
    from physics.math.e8 import bracket as B
    rng, worst = np.random.default_rng(0), 0.0
    for name, M in _lifted().items():
        n = lifted_ticks()[name]
        powers = [np.eye(len(M))]
        for _ in range(n - 1):
            powers.append(powers[-1] @ M)

        def part(j: int, x: np.ndarray) -> np.ndarray:
            return sum(alphabet.spiral(-j * t / n) * (X @ x) for t, X in enumerate(powers)) / n

        def bracket(u, v):
            return (B.bracket(u.real, v.real) - B.bracket(u.imag, v.imag)
                    + alphabet.i() * (B.bracket(u.real, v.imag) + B.bracket(u.imag, v.real)))
        x, y = rng.normal(size=(2, len(M)))
        for j, k in ((1, 2), (3, 5), (7, n - 6), (2, n - 2)):               # number: grades tried
            z = bracket(part(j, x), part(k, y))
            worst = max(worst, float(np.abs(z - part((j + k) % n, z)).max()))
    return worst

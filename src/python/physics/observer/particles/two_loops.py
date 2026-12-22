"""Two loops, thirty and twenty-four ticks, joined by colour (run 2922).

A loop is every mirror at right angles to a direction, the simple ones of them made once, one after the other; the
direction stands still. The day's is weak x colour x ring, 2 . 3 . 5 = 30 ticks, and leaves the hypercharge still.

The Higgs mixes weak and hypercharge only. Of all directions between the two, those that a loop leaves still alone are
eight: the hypercharge, the weak direction, and three pairs, one of each pair the other with the weak pair's two members
exchanged. The loops are 30, 18, 8, 24 and 20 ticks long. A power of the loop is colour's turn of three, S, in two of
them: the thirty and the twenty-four. The twenty-four leaves Q = T3 + Y still. So the photon is found and not named, and
with it the twenty mirrors that act, D5: those at right angles to Q and to the plane of S. The shortest whole vectors
are 6Y, length squared 30, and 3Q, length squared 12, and

    cos^2(theta_W) = |Y|^2 / |Q|^2 = (30/36)/(12/9) = 5/8.

The loops meet after 120 ticks, a year. Inside E8 they do not make the whole turn by the charge: lifted to the 248 a
mirror has whole numbers only, and so has every product of mirrors; that turn has an i. On E9, where a loop also climbs,
the second does (second_screw.py, run 2923).
"""
from __future__ import annotations

import functools
import math
from fractions import Fraction

import numpy as np

PUT_IN: tuple[str, ...] = ("beside the day's loop a second one acts, which moves only weak and hypercharge into each "
                           "other and keeps colour's turn of three",)
BORROWED_LAWS: tuple[str, ...] = ()
Vec = tuple[int, ...]
TOL = 1e-9


# ------------------------------------------------------------------------------------------------ roots and mirrors

@functools.lru_cache(maxsize=None)
def _form() -> np.ndarray:
    from physics.math import counts
    from physics.observer.particles import shift_order as SO
    G = np.zeros((counts.RANK,) * 2, dtype=int)
    for (i, j), g in SO._gram().items():
        G[i, j] = g
    return G


@functools.lru_cache(maxsize=None)
def _roots() -> np.ndarray:
    from physics.observer.particles import all_mirrors as AM
    return np.array(AM._roots(), dtype=int)


def _named(name: str) -> np.ndarray:
    from physics.modem import kind as P
    from physics.observer import dictionary as D
    if name in ("gluon", "W"):
        from physics.observer.particles import massless as ML
        return np.array([tuple(int(x) for x in r) for r in ML._named(name)])
    return np.array([r for r in _roots() if D.name(P.particle(tuple(int(x) for x in r))) == name])


def _simple(roots: np.ndarray) -> list[np.ndarray]:
    """the simple ones of a closed set of roots: positive, and no sum of two positive ones"""
    side = np.random.default_rng(0).normal(size=roots.shape[1])
    positive = [tuple(int(x) for x in r) for r in roots if r @ side > 0]
    held = set(positive)
    return [np.array(r) for r in positive
            if not any(tuple(x - y for x, y in zip(r, a)) in held for a in positive if a != r)]


def _mirror(r: np.ndarray) -> np.ndarray:
    return np.eye(len(r), dtype=int) - np.outer(r, r @ _form())


def _loop(roots: np.ndarray) -> np.ndarray:
    out = np.eye(roots.shape[1], dtype=int)
    for r in _simple(roots):
        out = out @ _mirror(r)
    return out


def _ticks(M: np.ndarray) -> int:
    X, one = M, np.eye(len(M), dtype=int)
    n = 1
    while not np.array_equal(X, one):
        X, n = X @ M, n + 1
    return n


def _still(M: np.ndarray) -> int:
    return len(M) - int(np.linalg.matrix_rank(M - np.eye(len(M))))


def _colours_turn() -> np.ndarray:
    return _loop(_named("gluon"))


def _keeps_colours_turn(M: np.ndarray) -> bool:
    S = _colours_turn()
    either, X = (S, S @ S), M
    for _ in range(_ticks(M)):
        if any(np.array_equal(X, s) for s in either):
            return True
        X = X @ M
    return False


# ------------------------------------------------------------------------------------------------ the day's loop

def _day() -> np.ndarray:
    return _loop(_named("W")) @ _colours_turn() @ _loop(_named("ring"))


def day_loop() -> tuple[int, int]:
    """(ticks, how many directions stand still)"""
    return _ticks(_day()), _still(_day())


@functools.lru_cache(maxsize=None)
def _charge_vector(which: str) -> tuple[Fraction, ...]:
    """v with <v, r> = Y or T3 of every root r, in the simple roots"""
    from physics.observer.particles import all_mirrors as AM
    unit = np.eye(len(_form()), dtype=int)
    q = [float(getattr(AM._particle(tuple(int(x) for x in u)), which)) for u in unit]
    return tuple(Fraction(float(x)).limit_denominator(60) for x in np.linalg.solve(_form(), q))  # number: sixths


def _length_squared(v) -> Fraction:
    n = range(len(v))
    return sum((v[i] * v[j] * int(_form()[i, j]) for i in n for j in n), Fraction(0))


def _primitive(v) -> tuple[Fraction, ...]:
    """the shortest whole vector along v"""
    den = math.lcm(*(x.denominator for x in v))
    whole = [int(x * den) for x in v]
    g = math.gcd(*whole)
    return tuple(Fraction(x, g) for x in whole)


def still_under_the_day() -> str:
    moved = {w: _day() @ np.array(_charge_vector(w)) for w in ("Y", "T3")}
    (one,) = [w for w, x in moved.items() if tuple(x) == _charge_vector(w)]
    return one


# ------------------------------------------------------------------------------------------------ the search

@functools.lru_cache(maxsize=None)
def _directions() -> tuple[tuple[Fraction, Fraction], ...]:
    """(a, b) of a Y + b T3 for every direction between weak and hypercharge that has a root of its own at right angles;
    a root's products with Y and T3 are its own charges, so these are all; the sign of a direction does not count"""
    from physics.observer.particles import all_mirrors as AM
    out = set()
    for r in AM._roots():
        p = AM._particle(r)
        y, t = Fraction(p.Y), Fraction(p.T3)
        if (y, t) != (0, 0):
            a, b = (Fraction(1), -y / t) if t else (Fraction(0), Fraction(1))
            out.add((a, b))
    return tuple(sorted(out))


def _vector(a: Fraction, b: Fraction) -> tuple[Fraction, ...]:
    return tuple(a * y + b * t for y, t in zip(_charge_vector("Y"), _charge_vector("T3")))


def _at_right_angles(v) -> np.ndarray:
    w = np.array([int(x) for x in _primitive(v)])
    return _roots()[_roots() @ _form() @ w == 0]


@functools.lru_cache(maxsize=None)
def _found() -> tuple[tuple[tuple[Fraction, Fraction], int, int, bool], ...]:
    """((a, b), ticks, length squared of the shortest whole vector, keeps colour's turn), where the loop leaves one
    direction still"""
    out = []
    for a, b in _directions():
        v = _vector(a, b)
        M = _loop(_at_right_angles(v))
        if _still(M) == 1:
            out.append(((a, b), _ticks(M), int(_length_squared(_primitive(v))), _keeps_colours_turn(M)))
    return tuple(out)


def loops() -> set[tuple[int, int]]:
    return {(n, q) for _, n, q, _ in _found()}


def loops_that_keep_colour() -> set[tuple[int, int]]:
    return {(n, q) for _, n, q, keeps in _found() if keeps}


def _second() -> list[tuple[Fraction, Fraction]]:
    """still directions of the loops that keep colour's turn, the day's own aside"""
    return [ab for ab, _, _, keeps in _found() if keeps and ab != (1, 0)]


def second_still_directions() -> set[str]:
    names = {(Fraction(1), Fraction(1)): "Y + T3", (Fraction(1), Fraction(-1)): "Y - T3"}
    return {names.get(ab, str(ab)) for ab in _second()}


def cosine_squared() -> Fraction:
    """|Y|^2 / |v|^2, v the second still direction with the hypercharge's part whole"""
    (c,) = {_length_squared(_charge_vector("Y")) / _length_squared(_vector(*ab)) for ab in _second()}
    return c


# ------------------------------------------------------------------------------------------------ what comes out

def _charge() -> tuple[Fraction, ...]:
    return _vector(*max(_second()))


def mirrors_from_the_loop() -> set[Vec]:
    """roots at right angles to the still direction that colour's turn does not move, one of each pair"""
    S = _colours_turn()
    rs = [r for r in _at_right_angles(_charge()) if np.array_equal(S @ r, r)]
    return {max(tuple(int(x) for x in r), tuple(int(-x) for x in r)) for r in rs}


def equations_mirrors() -> set[Vec]:
    from physics.observer.particles import all_mirrors as AM
    return set(AM.allowed())


def photons() -> int:
    return _still(_loop(_at_right_angles(_charge())))


def meet_after() -> int:
    return math.lcm(_ticks(_day()), _ticks(_loop(_at_right_angles(_charge()))))


def share_colours_turn() -> bool:
    return _keeps_colours_turn(_day()) and _keeps_colours_turn(_loop(_at_right_angles(_charge())))


def lifted_mirrors_have_whole_numbers() -> bool:
    from physics.observer.particles import all_mirrors as AM
    from physics.observer.particles import higgs_mirror as HM
    return all(np.abs(HM._lift(h) - np.round(HM._lift(h))).max() < TOL for h in AM.every())


def charge_turn_has_whole_numbers() -> bool:
    from physics.observer.particles import only_turns as OT
    return OT.keeps_whole_numbers()

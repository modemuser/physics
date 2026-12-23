"""Two turns that commute act as one (run 2939).

WHY ONE TURN IS NOT ENOUGH. The up quarks' join is the sum of three weak mirrors on the pairs of the three places in use, and
exchanging two places turns its sign. So it is a cross product on the three generations,

    M x = h x x,    h = (1, 1, 1)/sqrt3,

h the direction the generation step leaves still, and h x h is nought: the still mode has no join, at any strength. By roots: a
left up quark of place i has +e_i, its own right half -e_i, two mirrors apart (flight.py).

TWO IN ONE GO. A step to an empty place a and the weak turn on the same places take e_i to e_a and on to -e_i. The two turns
commute, k k' = k' k, so there is no order to say, and together they are one turn, k + k': S and C are the equation's own,

    S = e^(pi/2 (k + k')),    sqrt2 C = (S^1/2 + S^-1/2) + (e^(i delta) P + e^(-i delta) P^-1),    m^2 += A^2 |C S C x|^2,

of S^1/2 + S^-1/2 = 1 + k k' only the 1, since C keeps the hand and k k' swaps it (keeps_hand.py, run 2945; until then both),

of S the part both turns take a share in, since what one takes alone is counted with the eight (still_turns.py).

WHICH. Of the 28 pairs of the eight 16 commute. The generation step's own turn is already in C, there and back, and is not
counted again. Of the others two join a left state to its own right half, one for each empty place, both for the up quarks
and both on the still mode only. Electron and down quark would go out to one empty place and back from the other; those two
turns do not commute, and what the order leaves over is the one mirror they have already. So they gain nothing.

The two empty places are alike: E8's own mirror exchanges them, keeps the matter and the step, and swaps the two pairs. No
place is chosen. The carriers stay: two weak turns that commute both move the W, but the quarter turns squared of k + k'
are those of k and those of k' added, which the eight have counted.

Put in: two turns that commute act as one; the step's own is C's.
"""
from __future__ import annotations

import itertools
import math
from fractions import Fraction

import numpy as np

from physics.cache import tick_cache

PUT_IN: tuple[str, ...] = ("two turns that commute act as one",)
BORROWED_LAWS: tuple[str, ...] = ("a mass joins opposite hands (Dirac 1928, Majorana 1937)",)
TOL = 1e-7
Pair = tuple[int, int]


def _st():
    from physics.observer.particles import still_turns as ST
    return ST


# ------------------------------------------------------------------------------------------------ one turn

def _cross(h: np.ndarray) -> np.ndarray:
    return np.array([np.cross(h, e) for e in np.eye(len(h))]).T


def _up_join() -> np.ndarray:
    """the up quarks' join from generation to generation, out of its values on the step's modes"""
    from physics.math import alphabet
    ST = _st()
    (k,) = [t.k for t in ST.turns() if t.mirrors in ST._joining("up")]
    on = np.diag(ST._onto("up", k))
    n = len(on)
    w = np.exp(alphabet.i() * float(alphabet.turn()) / n)
    U = np.array([[w ** (j * m) for m in range(n)] for j in range(n)]) / math.sqrt(n)
    return U @ np.diag(on) @ U.conj().T


def _still_direction() -> np.ndarray:
    n = len(_up_join())
    return np.ones(n) / math.sqrt(n)


def up_join_is_a_cross_product() -> bool:
    M, X = _up_join(), _cross(_still_direction())
    return bool(min(np.abs(M - X).max(), np.abs(M + X).max()) < TOL)


def lost_by_the_cross_product() -> str:
    M, h = _up_join(), _still_direction()
    rank = np.linalg.matrix_rank(M, tol=TOL)
    return "the still mode" if np.abs(M @ h).max() < TOL and rank == len(h) - 1 else "another"


# ------------------------------------------------------------------------------------------------ the pairs

def _all_pairs() -> list[Pair]:
    return list(itertools.combinations(range(len(_st().turns())), 2))


def pairs() -> int:
    return len(_all_pairs())


def _bracket(pair: Pair) -> np.ndarray:
    a, b = (_st().turns()[i].k for i in pair)
    return a @ b - b @ a


@tick_cache()
def commuting() -> tuple[Pair, ...]:
    return tuple(p for p in _all_pairs() if np.abs(_bracket(p)).max() < TOL)


def _is_the_step(i: int) -> bool:
    """the turn of which the generation step is a third: it stands in C"""
    return _st()._step_from(_st().turns()[i].k) < TOL


@tick_cache()
def _acts() -> tuple[tuple[Pair, np.ndarray, np.ndarray], ...]:
    """for each pair in one go: S on what both turns move, and of S^1/2 + S^-1/2 what keeps the hand"""
    from physics.observer.particles import keeps_hand as KH
    ST, out = _st(), []
    for i, j in commuting():
        if _is_the_step(i) or _is_the_step(j):
            continue
        both = np.eye(len(ST.turns()[i].k))
        for t in (i, j):
            both = both @ (ST._acts()[t][0] - ST._parts(ST.turns()[t])[0])
        out.append(((i, j), both, KH.half_of_two(i, j)))
    return tuple(out)


def _joining(sector: str) -> list[Pair]:
    return [p for p, S, _ in _acts() if np.abs(_st()._onto(sector, S)).max() > TOL]


def joined_in_one_go() -> dict[str, int]:
    from physics.observer.particles import one_formula as F
    return {s: len(_joining(s)) for s in F.SECTORS}


def _places(i: int) -> frozenset:
    from physics.modem import kind as P
    return frozenset(frozenset(P.particle(h).places) for h in _st().turns()[i].mirrors)


def both_on_the_same_places() -> bool:
    return all(_places(i) == _places(j) for i, j in _joining("up"))


def shares(sector: str) -> tuple[int, ...]:
    """the part of each left mode the pairs take to the right half, squared, on the modes (kept, omega, conj omega)"""
    total = sum(m.conj().T @ m for _, S, _ in _acts() for m in (_st()._onto(sector, S),))
    out = tuple(round(float(x)) for x in np.diag(total).real)
    assert np.abs(total - np.diag(out)).max() < TOL
    return out


def left_over_by_the_order() -> dict[str, str]:
    """of the pairs that do not commute and join a lepton or a down quark: what their bracket is"""
    ST, out = _st(), {}
    for s in ("leptons", "down"):
        (own,) = [t.k for t in ST.turns() if t.mirrors in ST._joining(s)]
        found = set()
        for i, j in _all_pairs():
            a, b, c = ST.turns()[i].k, ST.turns()[j].k, _bracket((i, j))
            if np.abs(c).max() > TOL and np.abs(ST._onto(s, a @ b + b @ a)).max() > TOL:
                found.add("own mirror" if min(np.abs(c - own).max(), np.abs(c + own).max()) < TOL else "other")
        (out[s],) = found
    return out


# ------------------------------------------------------------------------------------------------ the empty places

def _exchange() -> tuple[int, ...]:
    """the ring root whose mirror exchanges the two places without matter"""
    from physics.observer.particles import three_places as T
    return T._ring()[T.all_places() - frozenset(T.places())]


def exchange_keeps_matter_and_step() -> bool:
    from physics.observer.particles import all_mirrors as AM
    from physics.observer.particles import lifted_wheel as LW
    from physics.observer.particles import three_places as T
    mine, L, P = T.matter(T.places()), LW.lift(_exchange()), _st()._step()
    return frozenset(AM._reflect(r, _exchange()) for r in mine) == mine and bool(np.abs(L @ P - P @ L).max() < TOL)


def exchange_swaps_the_two_pairs() -> bool:
    from physics.observer.particles import lifted_wheel as LW
    ST, L = _st(), LW.lift(_exchange())

    def goes(i: int) -> int:
        k = L @ ST.turns()[i].k @ np.linalg.inv(L)
        return next(j for j, t in enumerate(ST.turns()) if min(np.abs(k - t.k).max(), np.abs(k + t.k).max()) < TOL)
    one, two = _joining("up")
    return {goes(i) for i in one} == set(two) and {goes(i) for i in two} == set(one)


# ------------------------------------------------------------------------------------------------ the equation

@tick_cache()
def masses_squared(sector: str, half: int = 0) -> tuple[float, ...]:
    """the eight and the pairs"""
    from physics.observer.particles import fewer_put_ins as FP
    from physics.observer.particles import mode_apart as M
    from physics.observer.particles import shift_order as SO
    roots = FP._halves(sector)[half]
    return _st()._table(roots, M._modes(roots), SO.step_angle(sector), _with_the_eight())


@tick_cache()
def neutrinos_squared(delta: Fraction) -> tuple[float, ...]:
    from physics.observer.particles import neutrino_mirror as N
    return _st()._table(list(N.neutrinos()), N._columns(N.neutrinos()), delta, _with_the_eight())


def _with_the_eight() -> tuple[tuple[np.ndarray, np.ndarray], ...]:
    """each swap counted by its quarter turns (swap_count.py, run 2947)"""
    from physics.observer.particles import swap_count as SC
    one = tuple((S @ SC.root_of_quarter_turns(i), both_ways) for i, (S, both_ways) in enumerate(_st()._acts()))
    return one + tuple((S @ SC.root_of_quarter_turns(*p), both_ways) for p, S, both_ways in _acts())


def carriers_moved_by_both() -> set[str]:
    from physics.observer.particles import there_and_back as TB
    return {n for n, x in TB.carriers().items() for _, S, _ in _acts() if np.abs(S @ x).max() > TOL}


def quarter_turns_squared_add() -> bool:
    """on every carrier (k + k')^2 counts what k^2 and k'^2 count, for every pair"""
    from physics.observer.particles import neutral_mass as NM
    from physics.observer.particles import there_and_back as TB
    form, ks = NM._forms()[1], [t.k for t in _st().turns()]
    return all(np.abs(np.einsum("ik,ij,jk->k", x, form @ (ks[i] @ ks[j] + ks[j] @ ks[i]), x)).max() < TOL
               for x in TB.carriers().values() for (i, j), _, _ in _acts())

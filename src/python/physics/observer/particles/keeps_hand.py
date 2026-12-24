"""C keeps the hand, and every mass is a square (run 2945).

In the central equation m^2 = A^2 sum |C M C x|^2 the M is the swap from a particle's left half to its right one, and C
is what goes on between two swaps. Between two swaps a body is light (flight.py), and light keeps its hand (Weyl 1929).

WHY IT MUST. Let G be the swap, G^2 = 1, M = m G and C = a + b G on one place of the wheel. Then C M C = m ((a^2 + b^2)
G + 2 a b), with the values m (a + b)^2 and -m (a - b)^2: a particle and its antiparticle would have two masses. So a b
= 0, and b = 0.

ONE MIRROR has it so: S^1/2 = (1 + k)/sqrt2, and there and back the k goes away, sqrt2 is left. TWO IN ONE GO have not:

    S^1/2 + S^-1/2 = (1 + k)(1 + k')/2 + (1 - k)(1 - k')/2 = 1 + k k',

and k k' is the swap itself. It had stood in C since run 2939, and the part 2 a b it makes was dropped without a word by
counting on the opposite hand only. What keeps the hand is what is even in each of the two, half of each one's own there
and back multiplied: 1. So with n mirrors a state stays by

    h_n = 2 cos(half a quarter)^n,    sqrt2 for one, 1 for two,    C = (h_n + T)/4,    C M C = M C^2,

and the root of a mass is linear in the wheel's T = 2 cos(delta + k/3), which is Koide's form (1982), for all nine.

NO TURN ON STAYING. A step turns by the area it makes, delta <d, d'>/2 (flipping_step.py), and staying is d = 0. A turn put on
the half mirror would give electron and positron two masses.
"""
from __future__ import annotations

import math
from fractions import Fraction

import numpy as np

from physics.observer.particles.mass_choices import mass_cache

PUT_IN: tuple[str, ...] = ()
BORROWED_LAWS: tuple[str, ...] = ()
TOL = 1e-7


def _st():
    from physics.observer.particles import still_turns as ST
    return ST


def stays(n: int) -> float:
    """half of n mirrors there and back, the part that keeps the hand"""
    from physics.math import alphabet
    return 2 * math.cos(float(alphabet.turn()) / 8) ** n                    # number: half of a quarter


def half_of_two(i: int, j: int) -> np.ndarray:
    """for two turns in one go: each one's half there and back, multiplied, two ways in all"""
    acts = _st()._acts()
    return acts[i][1] @ acts[j][1] / 2


# ------------------------------------------------------------------------------------------------ on a particle's two halves

def _halves(sector: str) -> tuple[np.ndarray, int]:
    """columns: the three left states, then the three right ones"""
    from physics.math import counts
    from physics.observer.particles import fewer_put_ins as FP
    from physics.observer.particles import lifted_wheel as LW
    left, right = FP._halves(sector)
    return np.eye(counts.DIMENSION)[:, [LW._idx(r) for r in (*left, *right)]], len(left)


def _whole_half(i: int, j: int) -> np.ndarray:
    """S^1/2 + S^-1/2 of the one turn k + k', the swap still in it"""
    from physics.math import alphabet
    from scipy.linalg import expm
    k = (_st().turns()[i].k + _st().turns()[j].k) * float(alphabet.turn()) / 8   # number: half of a quarter
    return expm(k) + expm(-k)


@mass_cache()
def _joins(sector: str, whole: bool = False) -> tuple[tuple[np.ndarray, np.ndarray], ...]:
    """for each turn, or two in one go, that joins the halves: the swap there and back, and C, both on the two halves"""
    from physics.observer.particles import mirror_both_ways as MB
    from physics.observer.particles import shift_order as SO
    from physics.observer.particles import split_and_join as SJ
    from physics.observer.particles import two_in_one_go as TG
    ST, d, (B, _) = _st(), SO.step_angle(sector), _halves(sector)
    step, way, out = SO._generation_step(d), float(SJ.way(SJ.ways_in_c())), []
    for i, t in enumerate(ST.turns()):
        if t.mirrors in ST._joining(sector):
            M = sum(MB._one_way(i, d, way, True) for way in (1, -1)) / 2
            out.append((B.T @ M @ B, way * B.T @ (ST._acts()[i][1] + step) @ B))
    for i, j in TG._joining(sector):
        half = _whole_half(i, j) if whole else half_of_two(i, j)
        out.append((B.T @ MB._two(i, j, d) @ B, way * B.T @ (half + step) @ B))
    return tuple(out)


def _swapped(X: np.ndarray) -> float:
    n = len(X) // 2
    return float(max(np.abs(X[:n, n:]).max(), np.abs(X[n:, :n]).max()))


def swapped_by_c(sector: str) -> float:
    return max(_swapped(C) for _, C in _joins(sector))


def swapped_by_the_whole_half(sector: str) -> float:
    return max(_swapped(C) for _, C in _joins(sector, True))


def _split(M: np.ndarray, C: np.ndarray) -> float:
    """how far the values of C M C are from coming in pairs, plus and minus"""
    values = np.linalg.eigvals(C @ M @ C)
    return float(np.abs(np.sort(values.real) + np.sort(values.real)[::-1]).max() + np.abs(values.imag).max())


def split(sector: str, whole: bool = False) -> float:
    return max(_split(M, C) for M, C in _joins(sector, whole))


def split_with_a_turn_on_the_half(sector: str) -> float:
    """S^1/2 with half the swap's own turn, there and back, for a kind that one mirror joins"""
    from physics.math import alphabet
    from physics.observer.particles import flipping_step as FS
    from physics.observer.particles import shift_order as SO
    from physics.observer.particles import split_and_join as SJ
    ST, d, (B, _) = _st(), SO.step_angle(sector), _halves(sector)
    (i,) = [i for i, t in enumerate(ST.turns()) if t.mirrors in ST._joining(sector)]
    ((M, _),) = _joins(sector)
    z = np.exp(alphabet.i() * float(d * FS.of_a_mirror(i)) / 2)
    k = B.T @ ST.turns()[i].k @ B
    one = np.eye(len(k))
    half = (z * (one + k) + z.conjugate() * (one - k)) / math.sqrt(2)
    return _split(M, float(SJ.way(SJ.ways_in_c())) * (half + B.T @ SO._generation_step(d) @ B))


def is_the_part_that_keeps_the_hand() -> bool:
    """half_of_two against the whole half with its swap struck out, on the still mode, which two in one go join"""
    from physics.observer.particles import two_in_one_go as TG
    B, n = _halves("up")
    still = np.kron(np.eye(2), np.ones((n, 1)) / math.sqrt(n))              # number: the two hands
    keeps = np.kron(np.eye(2), np.ones((n, n)))                             # number: the two hands
    return all(np.abs(((B.T @ _whole_half(i, j) @ B) * keeps - B.T @ half_of_two(i, j) @ B) @ still).max() < TOL
               for i, j in TG._joining("up"))


def turn_of_staying() -> Fraction:
    """the area rule on the step of length nought"""
    from physics.observer.particles import flipping_step as FS
    from physics.observer.particles import one_formula as F
    (turn,) = {FS._round((0,) * len(FS._weak()), s)[1] for s in F.SECTORS}
    return turn

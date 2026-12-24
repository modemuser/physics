"""Why the generations' step stands beside the mirror, and why it stays still (run 2959).

BESIDE THE MIRROR. From one half of a body one turn leads, charge and colour kept and within the three generations, to

    electron, down quark    the same half of the two other generations, and its own other half,
    up quark                the same half of the two others, and the others' other halves; its own is two turns off.

All of these are equally near, at distance two. So the mirror is not told from the generations' step, nor a way from the
way back, and C has the four ways alike, a quarter each:

    C = (S^(1/2) + S^(-1/2) + G^(1/2) + G^(-1/2))/4.

The square root of two in 1 + sqrt2 x + x^2 is this, and with it Koide's 2/3 at whatever angle.

STILL. No generation is told from another. An exchange of two of them, U with U^2 = 1, turns the step round, U P U^-1 =
P^-1, and takes each of the eight turns that act (still_turns.py) to itself or to itself turned back; a sense is not
told. So that what acts leaves the step still is the first put-in. On the masses the exchange turns delta over and swaps
the two light ones' modes: the three stay. They belong to three ways round the places and not to places.

NO STRETCH. The least is moved by a distance, and what keeps E9's form is a turn.

LEFT LOOSE. The four ways count alike, not the three neighbours: with those Koide's number would not come. And the
ring's three one-turns added up go round the generations to 1 on the leptons' halves and the right up quark's, to -1 on
the down quark's and the left up quark's; the step in the equation is a move of the places, which comes back to 1 on
all.
"""
from __future__ import annotations

import math
from fractions import Fraction

import numpy as np

from physics import config
from physics.observer.particles.mass_choices import mass_cache

PUT_IN: tuple[str, ...] = ()
BORROWED_LAWS: tuple[str, ...] = ()
TOL = 1e-7
Vec = tuple[int, ...]


def _lm():
    from physics.observer.particles import least_moved as LM
    return LM


def _sh():
    from physics.observer.particles import shared_turns as SH
    return SH


def _halves(sector: str) -> tuple[list[Vec], list[Vec]]:
    """left and right, by generation"""
    from physics.observer.particles import fewer_put_ins as FP
    left, right = ([_lm()._oe()._vec(r) for r in side] for side in FP._halves(sector))
    return left, right


def _apart(x: Vec, y: Vec) -> int:
    d = np.array(x) - np.array(y)
    return _lm()._ip(d, d)


# ------------------------------------------------------------------------------------------------ equally near

def one_turn_away(sector: str) -> tuple[int, int, int]:
    """(the same half of the others, the own other half, the others' other half), at a root's distance; every half alike"""
    out, one = set(), 2                                                     # number: a root's length squared
    for here, there in (_halves(sector), _halves(sector)[::-1]):
        for i, x in enumerate(here):
            others = sum(_apart(x, y) == one for j, y in enumerate(there) if j != i)
            out.add((sum(_apart(x, y) == one for y in here), int(_apart(x, there[i]) == one), others))
    (found,) = out
    return found


def other_halves(sector: str) -> tuple[int, int]:
    left, right = _halves(sector)
    (own,), (others,) = ({_apart(x, y) for i, x in enumerate(left) for j, y in enumerate(right) if (i == j) is same}
                         for same in (True, False))
    return own, others


def koide(twelfths: int, by_neighbours: bool | None = None) -> float:
    """sum of m over the square of the sum of sqrt m, sqrt m the mode's C with its sign, at an angle in twelfths of a turn
    (ansatz: stay_and_step_alike)"""
    if by_neighbours is None:
        by_neighbours = config.get("stay_and_step_alike") == "the three neighbours alike"
    from physics.math import alphabet
    turn = float(alphabet.turn())
    mirror = math.cos(turn / 8)                                             # number: half of a quarter turn
    steps = [math.cos(turn * (twelfths / 12 + k / 3)) for k in range(3)]    # number: twelfths, and the three modes
    c = [(mirror + 2 * s) / 3 if by_neighbours else (mirror + s) / 2 for s in steps]
    return sum(x * x for x in c) / sum(c) ** 2


# ------------------------------------------------------------------------------------------------ exchanged generations

@mass_cache()
def _steps() -> tuple[np.ndarray, ...]:
    """the ring's one-turns from generation to generation, one after the other"""
    from physics.observer.particles import fewer_put_ins as FP
    left, _ = _halves("leptons")
    return tuple(FP._ad(tuple(int(a) for a in np.array(left[(i + 1) % 3]) - np.array(left[i]))) for i in range(3))


@mass_cache()
def _exchange(i: int) -> np.ndarray:
    """half a turn that exchanges generation i and the next: s = (e_i + e_j)/sqrt2, l the third: e^(i pi (l l^+ - s s^+))"""
    from physics.math import alphabet
    from physics.observer.particles import nearest_point as NP
    from scipy.linalg import expm
    E = _steps()
    weights = [e @ NP._turned(e) - NP._turned(e) @ e for e in E]
    third = (weights[(i + 1) % 3] - weights[(i + 2) % 3]) / 2
    return expm(alphabet.i() * float(alphabet.turn()) / 2 * (third - (E[i] + NP._turned(E[i])) / 2))


def _cycle() -> np.ndarray:
    from physics.observer.particles import mode_apart as M
    return M._cycle()[0]


def is_an_exchange(i: int) -> bool:
    U, P = _exchange(i), _cycle()
    return bool(np.abs(U @ U - np.eye(len(U))).max() < TOL and np.abs(U @ P @ U - np.linalg.inv(P)).max() < TOL)


def eight_under_exchange(i: int) -> tuple[int, ...]:
    """1 where the turn stays, -1 where it is turned back, 0 where it is another"""
    from physics.observer.particles import still_turns as ST
    U, out = _exchange(i), []
    for t in ST.turns():
        W = U @ t.k @ U
        out.append(1 if np.abs(W - t.k).max() < TOL else -1 if np.abs(W + t.k).max() < TOL else 0)
    return tuple(out)


def masses_under_exchange_off(sector: str) -> float:
    from physics.observer.particles import row_of_brackets as RB
    from physics.observer.particles import shift_order as SO
    d = float(SO.step_angle(sector))
    return max(abs(a - b) for a, b in zip(sorted(RB.masses(sector, d)), sorted(RB.masses(sector, -d))))


# ------------------------------------------------------------------------------------------------ left loose

def round_the_three() -> dict[str, tuple[int, int]]:
    """the sum of the three one-turns, made three times, on left and right halves"""
    from physics.observer.particles import still_turns as ST
    T, out = sum(_steps()), {}
    for sector in ("leptons", "down", "up"):
        signs = []
        for V in ST._modes(sector):
            round_once = T @ (T @ (T @ V))
            (sign,) = [s for s in (1, -1) if np.abs(round_once - s * V).max() < TOL]
            signs.append(sign)
        out[sector] = tuple(signs)
    return out


def the_equations_step_goes_round_to() -> Fraction:
    P = _cycle()
    assert np.abs(P @ P @ P - np.eye(len(P))).max() < TOL
    return Fraction(1)

"""Matter's mass is a row of brackets of one kind (run 2953).

A BRACKET is a turn x read there and back, each way one half:

    b(x) = |(1 + e^(ix))/2|^2 = cos^2(x/2).

The equation's C was a sum of four ways: half the state's own mirror S and one step P of the generations with its turn
delta, each there and back, one quarter a way. Two cosines added are a product, 2 cos x + 2 cos y = 4 cos((x+y)/2)
cos((x-y)/2), and so

    C = (R + R^-1)/2 (Q + Q^-1)/2,    R = V s,  Q = V s^-1,    V^2 = e^(i delta) P,  s = S^(1/4).

R is half a step with a quarter of the mirror's turn on it, Q the same with that turn taken back. Half a step is a step
back, P being of order three. The mirror in the middle is a bracket too (mirror_both_ways.py), so each charged mass is a
row,

    m = A n sqrt(b(n half turns + (2n - 1) delta)) b(theta + sigma) b(theta - sigma),    theta = delta + k/3 of a turn,

n the mirrors between the halves, k the place on the wheel, sigma half the mirror: an eighth of a turn for n = 1, a
sixth for n = 2, where 2 cos(an eighth)^2 is 1 and so 2 cos(a sixth). "Each way one over the number of ways" is one
half, once a bracket.

WHERE IT HOLDS. On E8's own turns for every turn that joins the two halves of a charged particle, and the other turns
leave nothing there, so all nine masses are the sum's. A neutrino's mirror joins states of two lengths, which delta
turns differently, so there the row is not the sum; the two brackets may still stand in either order (fewest_turns.py,
run 2954), and the row is the equation's form for all matter. For two mirrors in one go the sixth is the angle of what
they leave, no turn of E8 of its own.

DONE OR NOT. (R + R^-1)/2 = R^-1 (1 + R^2)/2: up to a turn back, which no mass sees, a bracket is a tick with nothing in
it or with one whole step and half the mirror, one half each. The two ticks before the mirror, the mirror forward in one
and back in the other, make no step, one or two: 4 C is 1 + sqrt2 x + x^2, x the step with its turn, and 1 + x + x^2 for
the top.

WHAT EACH LAYER DOES. The middle mirror is one number on the leptons and one on the down quarks: there it is a part of
the scale. The top alone has two mirrors and needs it. The generations stand in the two brackets of the step, and
nowhere else.
"""
from __future__ import annotations

import math
from fractions import Fraction

import numpy as np

from physics import config
from physics.observer.particles.mass_choices import mass_cache

PUT_IN: tuple[str, ...] = ()
BORROWED_LAWS: tuple[str, ...] = ()
TOL = 1e-9
PLACES = 3                                                                  # number: the generations' wheel


def _st():
    from physics.observer.particles import still_turns as ST
    return ST


def _turn() -> float:
    from physics.math import alphabet
    return float(alphabet.turn())


def bracket(x: float) -> float:
    """a turn there and back, each way one half, squared"""
    return math.cos(x / 2) ** 2


# ------------------------------------------------------------------------------------------------ on E8's 248

def _half_a_step(delta: Fraction, way: int = 1) -> np.ndarray:
    """V (way 1) or V^-1: a step back with half of delta's turn, or its reverse (ansatz: three_steps_plus)"""
    from physics.math import alphabet
    from physics.observer.particles import mode_apart as M
    from physics.observer.particles import shift_order as SO
    P = M._cycle()[0]
    half = np.exp(alphabet.i() * way * float(delta) * SO._all_lengths() / 4)
    if config.get("three_steps_plus") == "to minus one":                     # the square turns over: a quarter turn each half
        half = half * alphabet.i() ** way
    return (np.linalg.inv(P) if way > 0 else P) * half[None, :]


def half_a_step_twice_is_a_step() -> bool:
    from physics.observer.particles import shift_order as SO
    d = Fraction(1, 5)                                                      # number: any turn
    there, back = _half_a_step(d), _half_a_step(d, -1)
    return bool(np.abs(there @ there + back @ back - SO._generation_step(d)).max() < TOL)


def _quarter_mirrors(i: int, both_ways: np.ndarray) -> tuple[np.ndarray, np.ndarray]:
    """s and s^-1: of one of the eight its own turn, of two in one go the angle of what they leave"""
    from physics.math import alphabet
    from scipy.linalg import expm
    if i < len(_st().turns()):
        k = _st().turns()[i].k * _turn() / 4 / 4                            # number: a quarter of a quarter turn
        return expm(k), expm(-k)
    values, X = np.linalg.eig(both_ways)
    cosine = values.real / 2
    half = np.arccos(np.where(np.abs(cosine - 1) < TOL, 1, cosine)) / 2     # what nothing turns: exactly nought
    Y = np.linalg.inv(X)
    return tuple((X * np.exp(alphabet.i() * way * half)[None, :]) @ Y for way in (1, -1))


@mass_cache()
def rows(delta: Fraction, mirror: int = 1, step: int = 1) -> tuple[np.ndarray, ...]:
    """C as two brackets, for each of the eight and each two in one go; -1 turns the half mirror or the step round, the
    first of which is the two brackets in the other order"""
    from physics.observer.particles import mirror_both_ways as MB
    V, U, out = _half_a_step(delta, step), _half_a_step(delta, -step), []
    for i, (_, both_ways) in enumerate(MB._acts(delta)):
        s, r = _quarter_mirrors(i, both_ways)[::mirror]
        out.append((V @ s + r @ U) / 2 @ (V @ r + s @ U) / 2)
    return tuple(out)


def off_done_or_not(sector: str) -> float:
    """each bracket against a turn back after "nothing, or the whole turn", one half each; and on the states that whole turn
    against one step with half the mirror"""
    from physics.observer.particles import mirror_both_ways as MB
    X, d, joined = _acting(sector)
    V, U, off = _half_a_step(d), _half_a_step(d, -1), []
    for i, landed in joined:
        for s, r in (_quarter_mirrors(i, MB._acts(d)[i][1]), _quarter_mirrors(i, MB._acts(d)[i][1])[::-1]):
            there, back = V @ s, r @ U
            off += [(there + back) / 2 - back @ (np.eye(len(V)) + there @ there) / 2]
            off += [(there @ there - V @ V @ s @ s) @ x for x in (X, landed)]
    return max(float(np.abs(x).max()) for x in off)


def _sum_of_ways(delta: Fraction) -> tuple[np.ndarray, ...]:
    from physics.observer.particles import mirror_both_ways as MB
    from physics.observer.particles import shift_order as SO
    from physics.observer.particles import split_and_join as SJ
    step, way = SO._generation_step(delta), float(SJ.way(SJ.ways_in_c()))
    return tuple(way * (both_ways + step) for _, both_ways in MB._acts(delta))


def _acting(sector: str) -> tuple[np.ndarray, Fraction, list[tuple[int, np.ndarray]]]:
    """the left modes, delta, and the turns that take them to the right half, with what they give"""
    from physics.observer.particles import mirror_both_ways as MB
    from physics.observer.particles import shift_order as SO
    d, (V, _) = SO.step_angle(sector), _st()._modes(sector)
    return V, d, [(i, S @ V) for i, (S, _) in enumerate(MB._acts(d)) if np.abs(_st()._onto(sector, S)).max() > TOL]


def joining(sector: str) -> tuple[int, ...]:
    return tuple(i for i, _ in _acting(sector)[2])


def off_the_sum(sector: str) -> float:
    """the two brackets against the four ways, on the left modes and on what the joining turns make of them"""
    V, d, joined = _acting(sector)
    row, total = rows(d), _sum_of_ways(d)
    return max(float(np.abs((row[i] - total[i]) @ x).max()) for i, there in joined for x in (V, there))


# ------------------------------------------------------------------------------------------------ in the equation

def off_the_equation_of_before(sector: str) -> float:
    """one_formula's masses, by the brackets, against the same with the four ways added"""
    from physics.observer.particles import each_way_half as EH
    from physics.observer.particles import split_and_join as SJ
    now, before = EH.masses_squared(sector), EH.masses_squared(sector, 0, SJ.way(SJ.ways_in_c()))
    return max(abs(math.sqrt(a) - math.sqrt(b)) for a, b in zip(now, before))


# ------------------------------------------------------------------------------------------------ by the angles

def half_mirror(n: int) -> float:
    """sigma: its double cosine is what half of n mirrors, there and back, leaves"""
    from physics.observer.particles import keeps_hand as KH
    return math.acos(KH.stays(n) / 2)


def half_mirror_in_turns(n: int) -> Fraction:
    x = half_mirror(n) / _turn()
    out = Fraction(x).limit_denominator(100)                                # number: finer than any answer
    assert abs(float(out) - x) < TOL
    return out


@mass_cache()
def row(sector: str, delta: float | None = None) -> tuple[tuple[int, float, float, float], ...]:
    """(n, the middle mirror's turn, step + half mirror, step - half mirror) on the places k = 0, 1, 2"""
    from physics.observer.particles import a_third_of_colour as TC
    from physics.observer.particles import shift_order as SO
    d, out = float(SO.step_angle(sector)) if delta is None else delta, []
    for n, k, by, _, _ in TC._mirrors(sector):
        theta = d + _turn() * k / PLACES
        out.append((n, n * _turn() / 2 + 2 * by * d, theta + half_mirror(n), theta - half_mirror(n)))
    return tuple(out)


def masses(sector: str, delta: float | None = None) -> tuple[float, ...]:
    """at A = 1, on the places k = 0, 1, 2: the heaviest, the lightest, the middle one"""
    return tuple(n * math.sqrt(bracket(mirror)) * bracket(on) * bracket(off) for n, mirror, on, off in row(sector, delta))


def masses_by_steps(sector: str) -> tuple[float, ...]:
    """the same by what is done or not: two ticks make no step, one or two, 1 + stay x + x^2 with x a step and its turn,
    before and after the mirror; the mirror across, and once more there and on or not"""
    from physics.math import alphabet
    from physics.observer.particles import keeps_hand as KH
    from physics.observer.particles import shift_order as SO
    out, one_turn = [], alphabet.i()
    for k, (n, mirror, _, _) in enumerate(row(sector)):
        x = np.exp(one_turn * (float(SO.step_angle(sector)) + _turn() * k / PLACES))
        two_ticks = (1 + KH.stays(n) * x + x * x) / 4
        out.append(n * abs((1 + np.exp(one_turn * mirror)) / 2) * abs(two_ticks) ** 2)
    return tuple(float(m) for m in out)


def middle(sector: str) -> tuple[float, ...]:
    """the middle mirror's brackets that occur"""
    return tuple(sorted({round(bracket(mirror), 12) for _, mirror, _, _ in row(sector)}))

"""Matter's mass in ticks and clocks, one formula for the nine (run 2942).

THE STEP. Let d be a particle's left half less its right half. By the clocks (by_the_clocks.py) it is

    w^2 = 1/2,   c^2 = 0,   s^2 = 3/10,   r^2 = 6/5 or 16/5,

for all matter alike but for the ring of five. It lies wholly in what the mass count sees, N(d) = 8 |d|^2, and among all left
and right halves that is so just where charge and colour agree. A mirror has N = 16, so

    n = N(d)/16

is a whole number of mirrors, one after the other: one from an electron's or a down quark's left half to its right one, two
from an up quark's. To another generation's right half it is the other way about.

THERE AND BACK. A mirror is a quarter turn, and a step of n of them turns the state by (n - 1/2) delta, its part on the
clock of two being over half a frame on (flipping_step.py, run 2944). There and back that leaves |cos(n quarter + (n -
1/2) delta)|: sin(delta/2) for one, cos(3 delta/2) for two. The state's own half of n mirrors, there and back, stays by
2 cos(half a quarter)^n, sqrt2 for one, one for two, and the step of the generations gives T = 2 cos(delta + a third k).
Split over four ways and joined, each way counts one quarter (split_and_join.py, run 2946), so C is the mean of two cosines:

    m = A |cos(n quarter + (n - 1/2) delta)| ((h_n + T)/4)^2,    h_n = 2 cos(half a quarter)^n,

a square for every n, since what stands between two swaps keeps the hand (keeps_hand.py, run 2945; for two mirrors it
had been (2 + 2 T + T^2)/4), and for two mirrors twice that: sqrt2 for their count, quarter turns squared as a carrier's
(swap_count.py, run 2947), and sqrt2 as the way leads over either of the ring's two empty places. delta is ticks: the
squares on even and on odd ticks of the body's day, multiplied, over the square of their sum.

WHICH. Electrons and down quarks have n = 1 on all three places k of the wheel; the up quarks n = 2 on the still place and,
their one-mirror ways going to the two other generations, n = 1 on the two others.

SO A MASS OF MATTER HANGS ON THREE THINGS: n, delta and k. Muon and charm quark agree in n and k; the clock of three, on which
they differ, is in delta alone (own_halves.py, run 2943), and makes the charm quark a fifth heavier. The measured masses
differ by more, so something is missing, and it is not in the step.

Not said: whether the two empty places count both (two_in_one_go.py; the second loop passes one).
"""
from __future__ import annotations

import collections
import math
from fractions import Fraction

import numpy as np

from collections.abc import Mapping
from physics.observer.particles.mass_choices import mass_cache

PUT_IN: tuple[str, ...] = ()
BORROWED_LAWS: tuple[str, ...] = ()
Vec = tuple[int, ...]
TOL = 1e-9


def _bc():
    from physics.observer.particles import by_the_clocks as BC
    return BC


def _whole(x) -> Fraction:
    f = Fraction(float(x)).limit_denominator(1000)
    assert abs(float(f) - float(x)) < TOL
    return f


# ------------------------------------------------------------------------------------------------ the step

def _length(d: np.ndarray) -> int:
    return int(d @ _bc()._form() @ d)


@mass_cache()
def _mirror() -> Fraction:
    """what one of the twenty mirrors has itself of the mass count"""
    from physics.observer.particles import all_mirrors as AM
    (n,) = {_whole(x) for x in _bc().mass_by_clocks(np.array(list(AM.allowed())))}
    return n


def _differences(sector: str, same: bool) -> list[np.ndarray]:
    from physics.observer.particles import fewer_put_ins as FP
    left, right = FP._halves(sector)
    return [np.array(a) - np.array(b) for i, a in enumerate(left) for j, b in enumerate(right) if (i == j) == same]


@mass_cache()
def steps(sector: str, same: bool = True) -> int:
    """mirrors from a left half to the right one of its own or of another generation"""
    (n,) = {_whole(_bc().mass_by_clocks(d)[0]) / _mirror() for d in _differences(sector, same)}
    assert n.denominator == 1
    return int(n)


def step_by_clocks(sector: str, same: bool = True) -> tuple[Fraction, Fraction, Fraction, Fraction]:
    """(w^2, c^2, r^2, s^2) of the step, one answer for the kind"""
    out = set()
    for d in _differences(sector, same):
        p = _bc().parts(d)
        out.add((_whole(p["w"][0] ** 2), _whole(p["c2"][0]), _whole(p["r2"][0]), _whole(p["s"][0] ** 2)))
    (one,) = out
    return one


@mass_cache()
def whole_steps_and_same_charges() -> Mapping[str, int]:
    """over all weak doublets against all weak singlets of the three generations and their opposites, how many differences lie
    wholly in the mass count, how many join equal charge and colour"""
    from physics.observer.particles import one_formula as F
    from physics.observer.particles import three_places as TP
    BC, matter = _bc(), []
    colour = BC._frame()["three"]
    for r in TP.states():
        Y, T3, b3, _ = F.charges(r)
        if Y != 0:                                                          # not a step between places
            matter.append((np.array(r), Y + T3, colour @ BC._form() @ np.array(r), T3 != 0))
    out: collections.Counter = collections.Counter({"both": 0, "neither": 0, "only whole": 0, "only same charges": 0})
    eight = _mirror() / 2
    for a, qa, ca, _ in (x for x in matter if x[3]):
        for b, qb, cb, _ in (x for x in matter if not x[3]):
            whole = abs(BC.mass_by_clocks(a - b)[0] - float(eight) * _length(a - b)) < TOL
            same = qa == qb and np.abs(ca - cb).max() < TOL
            out["both" if whole and same else "only whole" if whole else "only same charges" if same else "neither"] += 1
    return dict(out)


# ------------------------------------------------------------------------------------------------ the formula

def delta(sector: str) -> Fraction:
    from physics.observer.particles import hub_ticks as HT
    a, b = HT.counted(sector)
    return Fraction(a * b, (a + b) ** 2)


def _turn() -> float:
    from physics.math import alphabet
    return float(alphabet.turn())


def left_there_and_back(sector: str, n: int) -> float:
    from physics.observer.particles import flipping_step as FS
    return abs(math.cos(n * _turn() / 4 + float(FS.mass_step_in_delta(sector)[n] * delta(sector))))


def _wheel(sector: str, n: int, k: int) -> float:
    """the generation step and half of n mirrors, there and back, split and joined, on the way over"""
    from physics.observer.particles import keeps_hand as KH
    from physics.observer.particles import split_and_join as SJ
    T = 2 * math.cos(float(delta(sector)) + _turn() * k / 3)
    return (float(SJ.way(SJ.ways_in_c())) * (KH.stays(n) + T)) ** 2


def _empty_places() -> int:
    from physics.observer.particles import two_in_one_go as TG
    return len(TG._joining("up"))


def _ways(sector: str) -> tuple[tuple[int, int], ...]:
    """(mirrors, place on the wheel) of the three"""
    return tuple((steps(sector) if k == 0 else 1, k) for k in range(3))     # number: the wheel's three places


def what_a_mass_hangs_on(sector: str, which: int) -> tuple[int, Fraction, int]:
    """(mirrors, delta, place on the wheel) of the which-th lightest"""
    by_mass = sorted(_ways(sector), key=lambda w: _mass(sector, *w))
    n, k = by_mass[which]
    return n, delta(sector), k


def _mass(sector: str, n: int, k: int) -> float:
    ways = 1 if n == 1 else _empty_places()
    return math.sqrt(ways * n) * left_there_and_back(sector, n) * _wheel(sector, n, k)   # n quarter turns squared, swap_count.py


def masses(sector: str) -> list[float]:
    """at A = 1, sorted"""
    return sorted(_mass(sector, n, k) for n, k in _ways(sector))

"""The least is moved: every piece of the equation is a nearest point in E9's own form (run 2958).

Two sentences carry the central equation. The first puts the question, the second answers it:

    nothing is told apart that the machine does not tell apart,        what must read alike,
    the least is moved,                                                the nearest that does,

near meant by the square of the distance in E9's own form. The shape is Gauss's least constraint (1829): bodies move as
near to their free motion as they can, by squares weighted with their masses. Here a tick's weight is its size, g^2.

THE TICK. One point of E8's chamber is equally far from all its nine walls. Each stands 1/30 of a frame off, since the
marks add to 30, and the next mirrors 2/30. So a tick's nine mirrors are the nearest. None is told from another, so each
is used as often as the others, and the least is once; which comes first is not told either, and all 256 orders are one
kind of turn: thirty ticks, one direction still.

A BRACKET. A turn between two halves is shared evenly, a^2 + (1 - a)^2 being least at a half. The sense of a half turn R
is not told; the nearest to R that reads the same both ways is (R + R^-1)/2 (Fan, Hoffman 1955). Between the halves
stand the mirror and the generations' step, and C is the nearest to the brackets of both, their mean.

THE HALVES. |x - x'|^2/2 is the number of turns from x to x'. So the fewest turns go to the nearest half; and of the two
kinds of mirror that serve every body the picked one moves the day least, by whatever angle (least_moved.py).

DELTA. A side s of the generations' step must be one and the same at all ticks; a tick can make only what lies along
itself. The nearest to s along a tick is n(n.s), and the nearest to these that is alike at all ticks is

    sum of g^2 n(n.s) / sum of g^2 = (M/E) s.

That is there and back between two spaces, by nearest points. The squared cosines of the two angles between them (Jordan
1875) are alpha and omega, the even and the odd ticks' shares, and the area the way leaves is their product: delta =
alpha omega.

First the tick, then the mean: both nearest at once would give 0.1 for the leptons and not 2/9. So there and back are
two ways.

Two conditions stood beside the two sentences in this run, that every body has its other half and that the generations' step
stays still and stands beside the mirror. Both follow since run 2959 (two_halves.py, beside_the_mirror.py).
"""
from __future__ import annotations

import collections
import itertools
import math
from fractions import Fraction

import numpy as np

from physics.observer.particles.mass_choices import mass_cache

PUT_IN: tuple[str, ...] = ()
BORROWED_LAWS: tuple[str, ...] = ()


def _sh():
    from physics.observer.particles import shared_turns as SH
    return SH


def _lm():
    from physics.observer.particles import least_moved as LM
    return LM


# ------------------------------------------------------------------------------------------------ the tick

def _heights() -> list[int]:
    """of the positive roots; from the point equally far from all walls a root of height k stands k/30 off"""
    from physics.math import e8
    return [sum(int(x) for x in r) for r in e8.ROOTS if sum(r) > 0]


def marks_add_to() -> int:
    """each wall's mark times its distance adds to one, so none can be nearer than one over this for all"""
    from physics.math import e8
    return 1 + sum(int(x) for x in e8.THETA)


def mirrors_by_distance() -> list[tuple[Fraction, int]]:
    """(distance in frames, how many), the mirrors of E9 standing on every whole frame"""
    count = collections.Counter()
    for k in _heights():
        off = Fraction(k, marks_add_to())
        count.update((off, 1 - off))
    return sorted(count.items())


def the_nine_are_the_ticks() -> bool:
    """the nearest are the eight simple roots on frame nought and the highest one frame on"""
    from physics.math import e8
    highest = sum(int(x) for x in e8.THETA)
    return _heights().count(1) == len(e8.CARTAN) and _heights().count(highest) == 1 == marks_add_to() - highest


def ticks_over_all_orders() -> set[tuple[int, int, int]]:
    """(ticks until it is back, trace, directions still) of the nine mirrors each made once, in every order"""
    from physics.math import e8
    out = set()
    for signs in itertools.product((1, -1), repeat=len(e8.JOINS)):
        M = e8.word(e8.order_of_signs(signs))
        out.add((e8.matrix_order(M), int(np.trace(M)), len(M) - int(np.linalg.matrix_rank(M - np.eye(len(M))))))
    return out


# ------------------------------------------------------------------------------------------------ brackets

@mass_cache()
def _back() -> np.ndarray:
    return np.linalg.inv(_sh()._form())


def _turned(A: np.ndarray) -> np.ndarray:
    """A's adjoint in E8's own form: a turn's is the turn back"""
    return _back() @ A.conj().T @ _sh()._form()


def _nearest_both_ways(A: np.ndarray) -> np.ndarray:
    """the nearest to A that is its own adjoint"""
    return (A + _turned(A)) / 2


def _half_mirror(i: int) -> np.ndarray:
    from physics.math import alphabet
    from physics.observer.particles import still_turns as ST
    from scipy.linalg import expm
    return expm(ST.turns()[i].k * float(alphabet.turn()) / 8)               # number: half of a quarter turn


def _mirrors_of(i: int) -> tuple[int, ...]:
    """the one or two turns of the acting row"""
    from physics.observer.particles import still_turns as ST
    from physics.observer.particles import two_in_one_go as TG
    n = len(ST.turns())
    return (i,) if i < n else tuple(TG._acts()[i - n][0])


def _joining(sector: str) -> tuple[int, ...]:
    from physics.observer.particles import row_of_brackets as RB
    return tuple(i for i, _ in RB._acting(sector)[2])


def left_over_is_across(sector: str) -> float:
    """what a half turn has beside its bracket is minus its own adjoint, so across all that reads alike both ways"""
    from physics.observer.particles import shift_order as SO
    halves = [_half_mirror(j) for i in _joining(sector) for j in _mirrors_of(i)] + [_sh()._share(SO.step_angle(sector))]
    rest = [R - _nearest_both_ways(R) for R in halves]
    return max(float(np.abs(D + _turned(D)).max()) for D in rest)


def _c(sector: str, i: int) -> np.ndarray:
    """the nearest to the mirror's bracket and the step's, their mean"""
    from physics.observer.particles import shift_order as SO
    mirror = np.eye(len(_back()))
    for j in _mirrors_of(i):
        mirror = mirror @ _nearest_both_ways(_half_mirror(j))
    return (mirror + _nearest_both_ways(_sh()._share(SO.step_angle(sector)))) / 2


def c_off_the_nearest(sector: str) -> float:
    """against the equation's C, on the halves"""
    from physics.observer.particles import row_of_brackets as RB
    X, d, joined = RB._acting(sector)
    rows = RB.rows(d)
    return max(float(np.abs((_c(sector, i) - rows[i]) @ x).max()) for i, landed in joined for x in (X, landed))


def least_share() -> Fraction:
    """a on the one half, 1 - a on the other: what is moved, by squares, over all shares in sixtieths"""
    from physics.math import counts
    n = 2 * counts.DAY
    return min((Fraction(k, n) for k in range(n + 1)), key=lambda a: a ** 2 + (1 - a) ** 2)


# ------------------------------------------------------------------------------------------------ the halves

def turns_are_half_the_distance(sector: str) -> bool:
    """one turn at 2, two at 4, no third needed; by the mirrors that act"""
    from physics.observer.particles import fewer_put_ins as FP
    LM = _lm()
    left, right = ([LM._oe()._vec(r) for r in side] for side in FP._halves(sector))
    acting = LM._acting(LM._neutral()[0])
    for x in left:
        once = {LM._reflect(x, h) for h in acting} - {x}
        twice = {LM._reflect(y, h) for y in once for h in acting} - once - {x}
        for y in right:
            d = np.array(x) - np.array(y)
            if LM._ip(d, d) != 2 * (1 if y in once else 2 if y in twice else 0):
                return False
    return True


def day_moved(kind: int, ring: bool) -> tuple[Fraction, int]:
    """(along, half): the share of the mirror's root that lies in the day's directions, and how many of the day's roots it
    takes along by half its angle; the forces alone or with the ring"""
    LM = _lm()
    form, h = LM._tl()._form().astype(float), LM._of_kind(kind)[0]
    seven = [r for k, r in LM._oe()._seven() if ring or k != "ring"]
    span = np.array([*seven, LM._tl()._charge_vector("Y")], dtype=float)
    roots = [*LM._forces(), *(LM._oe()._vec(r) for r in (LM._tl()._named("ring") if ring else ()))]
    meets = span @ form @ np.array(h, dtype=float)
    along = float(meets @ np.linalg.solve(span @ form @ span.T, meets)) / 2
    return Fraction(along).limit_denominator(60), sum(LM._ip(r, h) != 0 for r in roots)     # number: sixtieths are enough


# ------------------------------------------------------------------------------------------------ delta

@mass_cache()
def _ticks(sector: str) -> tuple[np.ndarray, np.ndarray]:
    """each tick's value and its direction on the coil's plane"""
    from physics.observer.particles import pairs_of_ticks as PT
    g = np.array(PT._bm()._ht().values(PT.bodies(sector)[0]), dtype=float)
    return g, np.array(PT._bm()._ends_at(len(g)), dtype=float)


def off_the_least_constraint(sector: str) -> float:
    """Gauss's sum of squares made least by solving for it, over one side for all ticks; against the body's matrix over E"""
    from physics.observer.particles import pairs_of_ticks as PT
    (g, n), BM, body = _ticks(sector), PT._bm(), PT.bodies(sector)[0]
    M = np.array(BM.matrix(body), dtype=float)
    off = []
    for side in np.eye(2):
        along = n * (n @ side)[:, None]
        alike = np.kron(np.abs(g)[:, None], np.eye(2))
        found = np.linalg.lstsq(alike, (np.abs(g)[:, None] * along).ravel(), rcond=None)[0]
        off.append(np.abs(found - M @ side / np.trace(M)).max())
    return float(max(off))


def squared_cosines(sector: str) -> tuple[float, float]:
    """of the angles between "one side for all ticks" and "each along its tick", both in E9's form"""
    g, n = _ticks(sector)
    alike = np.kron(g[:, None], np.eye(2)) / math.sqrt(float(g @ g))
    each = np.zeros((2 * len(g), len(g)))
    for t, end in enumerate(n):
        each[2 * t:2 * t + 2, t] = end
    one, other = np.linalg.svd(alike.T @ each, compute_uv=False)
    return float(one) ** 2, float(other) ** 2


# ------------------------------------------------------------------------------------------------ the masses

@mass_cache()
def masses(sector: str) -> tuple[float, ...]:
    """at A = 1, sorted: <C right| M |C left> with every C a nearest point"""
    from physics.observer.particles import mirror_both_ways as MB
    from physics.observer.particles import shift_order as SO
    from physics.observer.particles import still_turns as ST
    (V, R), acts, H = ST._modes(sector), MB._acts(SO.step_angle(sector)), _sh()._form()
    elements = []
    for i in _joining(sector):
        C = _c(sector, i)
        elements.append((C @ R).conj().T @ H @ (acts[i][0] @ (C @ V)))
    return tuple(math.sqrt(max(x, 0.0)) for x in np.linalg.eigvalsh(sum(m.conj().T @ m for m in elements)))

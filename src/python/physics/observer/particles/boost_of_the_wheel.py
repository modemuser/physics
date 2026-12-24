"""The generations' boost (run 2964).

ONE DIRECTION. Of E8's 248 directions 134 commute with the generations' step, 17 of them with the equation's eight turns
too, 3 with the gluons too, and one with the W too. Nothing in the equation sees that one. It reads 2, 1, 0, -1, -2 on 1,
56, 134, 56 and 1 states, E8 over E7; on matter 0 on the heaviest generation, 1 on the lightest and -1 on the middle one,
both halves. J of day_and_height.py, made of the step P, is the same but on the two states of grade 2: P cannot tell 2
from -1.

A STRETCH. A turn along it changes no mass. A stretch multiplies the lightest by some k and the middle one by 1/k and
leaves the heaviest. That is not chosen: it is all a stretch can do that no force, no mirror and no step sees. So the
light mass times the middle one is kept, whatever k is, and Georgi and Jarlskog's balance (1979) follows from the one
angle of electron and down quark (one_formula.py, run 2963).

A BOOST. Two numbers with a fixed product, one times k and one over k, and what is across untouched: k is Doppler's factor
of the speed (k^2 - 1)/(k^2 + 1) (Einstein 1905), ahead, and 1/k behind. The machine turns and never stretches
(one_formula's second put-in); boosts are the modem's.

THE SIZE is put in, once, in day_and_height.py: 1/k is the share h of the whole's second loop, 1 for an electron, which
is its own whole, 1/3 and 2/3 for the quarks in a proton (quark_and_its_gluon.py); and it is the middle generation that
has the share. Since run 2965 (part_of_a_whole.py): no other share is open, and which generation has it is one sign.
Since run 2972 the sign is no put-in: that way moves the three less (nearer_way.py).
The direction is one of three that make a chronon of their own beside an E7, and the angle's own spread of the middle and the
lightest generation is a boost along it too (two_boosts.py, run 2973).

WHAT THE MEASURED MASSES ASK. Each ratio asks for a height. The two of the down quarks ask for one, 0.31, and so say that
the shape and the angle are right; the two of the up quarks, 0.63 and 0.65, are a little over two errors apart. Both are 2
to 7 per cent below the share. That is all that is left of the four misses.
"""
from __future__ import annotations

import collections
import math
from fractions import Fraction

import numpy as np

from physics.observer.particles.mass_choices import mass_cache
from physics.observer.particles import day_and_height as DH

PUT_IN: tuple[str, ...] = ()
BORROWED_LAWS: tuple[str, ...] = ()
TOL = 1e-9
SECTORS = ("leptons", "down", "up")


def _ad(root) -> np.ndarray:
    from physics.observer.particles import tetrahedron as TT
    return TT._ad(tuple(root))


# ------------------------------------------------------------------------------------------------ the direction

def _seen_by() -> tuple[tuple[np.ndarray, ...], ...]:
    """what a direction must commute with, one group after the other; each kills it if it does"""
    from physics.observer.particles import one_dictionary as OD
    from physics.observer.particles import still_turns as ST
    step, names = np.asarray(ST._step()), OD._by_name()
    return ((step - np.eye(len(step)),), tuple(np.asarray(t.k) for t in ST.turns()),
            tuple(_ad(r) for r in names["gluon"]), tuple(_ad(r) for r in names["W"]))


@mass_cache()
def _left_over() -> tuple[tuple[int, ...], tuple[complex, ...]]:
    """(how many directions are left after each group, the last one's numbers)"""
    size = len(_seen_by()[0][0])
    space, counts = np.eye(size, dtype=complex), []
    for group in _seen_by():
        killed = np.vstack([a @ space for a in group])
        w, v = np.linalg.eigh(killed.conj().T @ killed)
        space = space @ v[:, w < TOL]
        counts.append(space.shape[1])
    return tuple(counts), tuple(complex(x) for x in space[:, 0])


def unseen_directions() -> tuple[int, ...]:
    return _left_over()[0]


@mass_cache()
def _numbers() -> np.ndarray:
    """the direction as it acts on the 248, its largest number 2, the lightest generation's 1"""
    from physics.observer.particles import mode_apart as M
    raw = sum(x * np.asarray(a) for x, a in zip(_left_over()[1], M._ads()) if abs(x) > TOL)
    J = DH._direction()
    values = np.linalg.eigvals(raw)
    top = values[np.argmax(np.abs(values))]
    g = 2 * raw / top                                                       # number: E8 over E7 has grades to 2
    out = g if np.vdot(J, g).real > 0 else -g
    out.setflags(write=False)
    return out


def grades() -> dict[int, int]:
    values = np.linalg.eigvals(_numbers())
    assert np.abs(values - np.round(values.real)).max() < 1e-6
    return dict(collections.Counter(int(x) for x in np.round(values.real)))


def states_where_j_differs() -> int:
    return int(np.linalg.matrix_rank(_numbers() - DH._direction(), tol=1e-6))


def on_the_wheel(sector: str) -> tuple[int, ...]:
    """on the wheel's places k = 0, 1, 2, for both halves"""
    from physics.math import alphabet
    from physics.observer.particles import fewer_put_ins as FP
    from physics.observer.particles import mode_apart as M
    from physics.observer.particles import still_turns as ST
    P, third, out = np.asarray(ST._step()), float(alphabet.turn()) / DH.PLACES, set()
    for half in FP._halves(sector):
        V = M._modes(half)
        at = {round(float(np.angle(v.conj() @ P @ v)) / third) % DH.PLACES: v for v in V.T}
        read = [at[k].conj() @ _numbers() @ at[k] for k in range(DH.PLACES)]
        assert all(np.abs(_numbers() @ at[k] - x * at[k]).max() < 1e-6 for k, x in enumerate(read))
        out.add(tuple(round(float(x.real)) for x in read))
    (one,) = out
    return one


# ------------------------------------------------------------------------------------------------ a turn and a stretch

def _acting(sector: str, by: complex) -> list[float]:
    """the masses by the equation's matrices, sorted, with e^(by g) on the states"""
    from physics.observer.particles import fewer_put_ins as FP
    from physics.observer.particles import fewest_turns as FT
    from physics.observer.particles import mode_apart as M
    from physics.observer.particles import one_formula as F
    V = M._modes(FP._halves(sector)[0])
    grade = [(v.conj() @ _numbers() @ v).real for v in V.T]
    return [math.sqrt(x) for x in FT.table(sector, V * np.exp(by * np.array(grade)), F.phase(sector))]


def off_after_a_turn(sector: str, by: float) -> float:
    from physics.math import alphabet
    return max(abs(a / b - 1) for a, b in zip(_acting(sector, alphabet.i() * by), _acting(sector, 0)))


def stretched(sector: str, k: float) -> tuple[float, float, float]:
    """what a stretch by k does to (the heaviest, the lightest, the middle one), each over what it was"""
    from physics.observer.particles import row_of_brackets as RB
    from physics.observer.particles import one_formula as F
    before = RB.masses(sector, float(F.phase(sector)))
    grade = on_the_wheel(sector)
    after = sorted(_acting(sector, math.log(k)))
    wanted = sorted(range(DH.PLACES), key=lambda i: before[i] * k ** grade[i])
    at = {i: after[n] / before[i] for n, i in enumerate(wanted)}
    return at[0], at[1], at[2]


# ------------------------------------------------------------------------------------------------ the size

def share(sector: str) -> Fraction:
    """1/k: a quark's part of the proton's second loop, by size; an electron is its own whole. By the modem's rule on the two
    steady counts, the whole's and the body's (one_rule_two_loops.py, run 2967)"""
    from physics.observer.particles import one_rule_two_loops as OR
    return 1 / OR.stretch(sector)


def speed(sector: str) -> Fraction:
    from physics.observer.particles import one_rule_two_loops as OR
    return OR.speed("second loop", sector)


def off_dopplers_law() -> float:
    from physics.observer.matter.thermo import moving
    return max(abs(moving.doppler(float(speed(s)), way) - float(share(s)) ** -way) for s in SECTORS for way in (1, -1))


def masses(sector: str) -> tuple[float, ...]:
    """at A = 1 on the places k = 0, 1, 2: the central equation's, boosted by the share the nearer way round"""
    from physics.observer.particles import nearer_way as NW
    return NW.boosted(sector, NW.way(sector))


# ------------------------------------------------------------------------------------------------ against the measured

def asked(name: str) -> tuple[float, float]:
    """(the height a measured ratio asks for, its error): the middle over the lightest has it twice, the heaviest over the
    middle once and under the line"""
    from physics.observer.particles import one_formula as F
    from physics.observer.particles import row_of_brackets as RB
    sector, over, under = DH.RATIOS[name]
    m, (value, error) = RB.masses(sector, float(F.phase(sector))), DH._measured(name)
    grade = on_the_wheel(sector)
    power = grade[under] - grade[over]                                      # ratio = the equation's times h^power
    h = (value * m[under] / m[over]) ** (1 / power)
    return h, h * error / value / abs(power)


def _two(sector: str) -> list[tuple[float, float]]:
    return [asked(n) for n, (s, *_) in DH.RATIOS.items() if s == sector]


def errors_apart(sector: str) -> float:
    (a, da), (b, db) = _two(sector)
    return abs(a - b) / math.hypot(da, db)


def heights_asked_down_over_up() -> tuple[float, float]:
    """(ln k of the down quarks over the up quarks', its error), each the mean of what its two ratios ask for"""
    def mean(sector: str) -> tuple[float, float]:
        rows = [(-math.log(h), (h / e) ** 2) for h, e in _two(sector)]
        weight = sum(w for _, w in rows)
        return sum(x * w for x, w in rows) / weight, 1 / math.sqrt(weight)
    (d, dd), (u, du) = mean("down"), mean("up")
    return d / u, d / u * math.hypot(dd / d, du / u)


def heights_by_share_down_over_up() -> float:
    return math.log(share("down")) / math.log(share("up"))


def share_hits(sector: str) -> bool:
    return all(abs(h - float(share(sector))) <= 2 * e for h, e in _two(sector))


def report(sector: str) -> str:
    return (f"{sector}: the ratios ask for a height of " + " and ".join(f"{h:.4f} +- {e:.4f}" for h, e in _two(sector))
            + f", {errors_apart(sector):.1f} errors apart; the share is {float(share(sector)):.4f}")

"""The boost's own chronon, and two boosts on it (run 2973).

A CHRONON OF ITS OWN. A chronon is a root with its opposite and what the two make, an SU(2). The direction J of the
generations' boost (boost_of_the_wheel.py) has two partners in E8, one up and one down, and the three close. Its length
squared is a root's, 2, its partner's powers have a root's ranks, and beside it stands an E7:

    248 = 3 + 133 + 2 x 56.

It is none of the 240 roots as they stand but a blend of those that swap generations. Its partner takes the middle
generation to the lightest, on both halves of electron, down and up quark, and does nothing to the heaviest. Charge, W
and gluons lie in the E7 and do not see it; so nothing in E8 ties the size of the boost to them.

THE SIZE. Two counts a and b are drawn together by a boost, a e^(-phi) and b e^(phi). Nothing is told from another that
the machine does not tell apart (one_formula's first put-in): they read alike after one boost and no other,

    a e^(-phi) = b e^(phi),    e^(2 phi) = a/b,

and that is the modem's projection (one_rule_two_loops.py). So the rule is not put in beside the two counts; which two
they are is.

TWO BOOSTS ON ONE LINE. The roots of the lightest and the middle mass have, but for one factor,

    sum 2 (sqrt2 - cos delta),    difference 2 sqrt3 sin delta,

so the angle alone draws the two apart by a boost along J, of speed u = sqrt3 sin(delta)/(sqrt2 - cos(delta)). The charge's
is a second one along the same line, the other way, of speed v = (k - 1)/(k + 1): nought, 1/2, 1/5, by the second loop's sums
(24 - 8)/(24 + 8) and (24 - 16)/(24 + 16). They join as velocities do, (u - v)/(1 - u v), and rapidities add,

    ln(middle/lightest) = 4 artanh u - 2 ln k.

Turned against each other the two would give more. So the boost is no odd piece beside the angle, and the pair has nothing
left to choose. What the measured quark masses ask beyond this is in the ratio chapters.
"""
from __future__ import annotations

import math
from fractions import Fraction

import numpy as np

from physics.observer.particles.mass_choices import mass_cache

PUT_IN: tuple[str, ...] = ()
BORROWED_LAWS: tuple[str, ...] = ()
TOL = 1e-8
Triple = tuple[np.ndarray, np.ndarray, np.ndarray]


def _bw():
    from physics.observer.particles import boost_of_the_wheel as BW
    return BW


def _bracket(a: np.ndarray, b: np.ndarray) -> np.ndarray:
    return a @ b - b @ a


def _unit(a: np.ndarray) -> np.ndarray:
    return a / np.linalg.norm(a)


# ------------------------------------------------------------------------------------------------ the chronon

@mass_cache()
def _basis() -> tuple[np.ndarray, ...]:
    """the 248 as they act on themselves"""
    from physics.observer.particles import mode_apart as M
    return tuple(_unit(np.asarray(a)) for a in M._ads())


def _of_grade(grade: int) -> list[np.ndarray]:
    """all x of E8 with [J, x] = grade x"""
    J, E = _bw()._numbers(), _basis()
    rows = np.array([(_bracket(J, a) - grade * a).ravel() for a in E])
    w, U = np.linalg.eigh(rows @ rows.conj().T)
    return [_unit(sum(c * a for c, a in zip(U[:, i].conj(), E))) for i in np.flatnonzero(w < TOL * w.max())]


@mass_cache()
def _triple() -> Triple:
    """(J, up, down)"""
    (up,), (down,) = _of_grade(2), _of_grade(-2)                            # number: a root's reading of itself
    return _bw()._numbers(), up, down


def partners_found() -> tuple[int, int]:
    return len(_of_grade(2)), len(_of_grade(-2))                            # number: a root's reading of itself


def off_closing() -> float:
    """[up, down] against J, up to its size, which is not nought"""
    J, up, down = _triple()
    made = _bracket(up, down)
    assert np.linalg.norm(made) > TOL
    size = np.vdot(J, made) / np.vdot(J, J)
    return float(np.abs(made - size * J).max() / abs(size))


def length_squared() -> float:
    """by the form in which a root's is 2; E8's trace is 60 of it"""
    J = _triple()[0]
    return float((J @ J).trace().real) / 60                                 # number: twice E8's Coxeter number


def beside() -> int:
    """directions of E8 that all three leave alone"""
    rows = np.array([np.concatenate([_bracket(_unit(x), a).ravel() for x in _triple()]) for a in _basis()])
    return int((np.linalg.eigvalsh(rows @ rows.conj().T) < TOL).sum())


def pairs() -> int:
    """states of reading 1, each with one of -1"""
    grades = _bw().grades()
    assert grades[1] == grades[-1]
    return grades[1]


def _ranks(a: np.ndarray) -> tuple[int, ...]:
    out, power = [], np.eye(len(a))
    for _ in range(3):                                                      # number: a root's third power is nought
        power = power @ _unit(a)
        out.append(int((np.linalg.svd(power, compute_uv=False) > TOL).sum()))
    return tuple(out)


def ranks_of_the_partner() -> tuple[int, ...]:
    return _ranks(_triple()[1])


def _named(name: str) -> list[tuple[int, ...]]:
    from physics.observer.particles import one_dictionary as OD
    return [tuple(int(x) for x in r) for r in OD._by_name()[name]]


def ranks_of_a_root() -> tuple[int, ...]:
    return _ranks(np.asarray(_bw()._ad(_named("gluon")[0])))


def partner_on_matter(sector: str) -> list[tuple[float, float]]:
    """for each half: (how much of the middle generation's image is the lightest, by how much the heaviest is moved)"""
    from physics.math import alphabet
    from physics.observer.particles import day_and_height as DH
    from physics.observer.particles import fewer_put_ins as FP
    from physics.observer.particles import mode_apart as M
    from physics.observer.particles import still_turns as ST
    P, third, up = np.asarray(ST._step()), float(alphabet.turn()) / DH.PLACES, _triple()[1]
    out = []
    for half in FP._halves(sector):
        at = {round(float(np.angle(v.conj() @ P @ v)) / third) % DH.PLACES: v for v in M._modes(half).T}
        image = up @ at[2]
        assert np.linalg.norm(image) > TOL
        out.append((float(abs(np.vdot(_unit(at[1]), _unit(image)))), float(np.linalg.norm(up @ at[0]))))
    return out


@mass_cache()
def _charge() -> np.ndarray:
    """the electric charge as it acts on the 248, a diagonal on the roots, from the package's dictionary"""
    from physics.math import e8
    from physics.modem import kind
    q = [float(kind.particle(r).Y + kind.particle(r).T3) for r in e8.ROOTS]
    return np.diag(q + [0.0] * (len(_basis()) - len(q)))


def _seen_as(name: str) -> list[np.ndarray]:
    return [_charge()] if name == "charge" else [np.asarray(_bw()._ad(r)) for r in _named(name)]


def unseen_by(name: str) -> bool:
    """all three commute with it"""
    return all(np.abs(_bracket(x, a)).max() < TOL for x in _triple() for a in _seen_as(name))


def charge_along_it() -> float:
    J = _triple()[0]
    return float(abs(np.trace(_charge() @ J)))


# ------------------------------------------------------------------------------------------------ the size

def squared_stretch_to_alike(a, b) -> Fraction:
    """e^(2 phi) for the one boost with a e^(-phi) = b e^(phi)"""
    return Fraction(a) / Fraction(b)


# ------------------------------------------------------------------------------------------------ two boosts on one line

def _trig(d):
    """sympy's for an unknown, plain numbers else"""
    if isinstance(d, (int, float, Fraction)):
        return math
    import sympy
    return sympy


def sum_and_difference(d):
    """of the middle and the lightest root of a mass at the angle d, in the bracket's own unit"""
    f = _trig(d)
    return 2 * (f.sqrt(2) - f.cos(d)), 2 * f.sqrt(3) * f.sin(d)


def speed_of_the_angle(sector: str) -> float:
    from physics.observer.particles import one_formula as F
    total, apart = sum_and_difference(float(F.phase(sector)))
    return apart / total


def _stretch(sector: str) -> Fraction:
    from physics.observer.particles import one_rule_two_loops as OR
    return OR.stretch(sector)


def speed_of_the_charge(sector: str) -> Fraction:
    """on the root of a mass, the other way"""
    k = _stretch(sector)
    return (k - 1) / (k + 1)


def log_middle_over_light(sector: str) -> float:
    chi, phi = math.atanh(speed_of_the_angle(sector)), math.log(_stretch(sector))
    return 4 * chi - 2 * phi                                                # number: a mass is a root squared


def log_when_tilted(sector: str, by: float) -> float:
    """if the charge's boost stood at an angle to the pair's own, in radians on the chronon's sphere"""
    chi, phi = math.atanh(speed_of_the_angle(sector)), math.log(_stretch(sector))
    along, across = np.diag([1.0, -1.0]), np.array([[0.0, 1.0], [1.0, 0.0]])
    n, half = along * math.cos(by) + across * math.sin(by), phi / 4         # number: half before and half after, of phi/2
    B = math.cosh(half) * np.eye(2) + math.sinh(half) * n
    low, high = np.linalg.eigvalsh(B @ np.diag([math.exp(-chi), math.exp(chi)]) @ B)
    return 2 * math.log(high / low)

"""What stands in C, the generations' part of the central equation: a field of E8 or a turn (run 2912).

    m^2 = |M s|^2,    M = C [Higgs, .] C,    on every state, with one angle delta

field:  C = 1 + [x, .],    x three neutral roots with their opposites, each at size one (ONE-647)
turn:   C = 1 + (e^(i delta) P + e^(-i delta) P^-1)/sqrt2,    P two mirrors in those same roots (ONE-643)

[x, .] reads X_k on a state and -X_k on its opposite, so as a field the electron would weigh (1 + X_k)^2 and the
positron (1 - X_k)^2, and W+ and W- would differ. A turn is the same on a state and its opposite: P exchanges only the
two modes omega and conj omega. So C is the turn. A carrier is kept by P and reads 1 + sqrt2 cos(delta), one number for
the W and the Z. Put in: the turn's two halves at 1/sqrt2; one angle for the carriers; both Higgses at one strength.
"""
from __future__ import annotations

import functools
import math
from fractions import Fraction

import numpy as np

PUT_IN: tuple[str, ...] = ("the turn's two halves at 1/sqrt2", "one angle for the carriers", "both Higgses have one strength")
BORROWED_LAWS: tuple[str, ...] = ()
SECTORS = ("leptons", "down", "up")
TOL = 1e-8


def x_values(delta: float) -> tuple[float, ...]:
    return tuple(math.sqrt(2) * math.cos(delta + math.tau * k / 3) for k in range(3))


@functools.lru_cache(maxsize=None)
def signs() -> dict[str, tuple[int, int]]:
    """with the triangle or against it, for a sector's left and right half"""
    from physics.observer.particles import lifted_wheel as LW
    from physics.observer.particles import neutral_triangle as NT
    sign = lambda n: next(s for s in (1, -1) if NT.error(n, 0.2, s) < TOL)       # number: any angle but nought
    return {s: tuple(sign(n) for n in LW.SECTORS[s]) for s in SECTORS}


def generations(delta: float, field: bool) -> np.ndarray:
    """C on the 248, as a field or as a turn"""
    from physics.observer.particles import neutral_triangle as NT
    from physics.observer.particles import there_and_back as TB
    return NT.generations(delta) if field else TB.generations(delta)


def _opposite(Y: np.ndarray) -> np.ndarray:
    """a state's antiparticle: every root to its opposite, amounts conjugated, still directions reversed"""
    from physics.observer.particles import neutral_mass as NM
    from physics.observer.particles import neutral_triangle as NT
    n = len(NM._roots())
    out = NT._conjugate(Y.conj())
    out[n:] = -Y[n:].conj()
    return out


@functools.lru_cache(maxsize=None)
def table(sector: str, delta: float, field: bool = False, opposite: bool = False) -> np.ndarray:
    """M from the left half's three modes to its own right half's, or the same for the antiparticles"""
    from physics.observer.particles import there_and_back as TB
    V, R = TB._halves(sector)
    if opposite:
        V, R = _opposite(V), _opposite(R)
    C = generations(delta, field)
    return TB._onto(R, C @ (TB._higgs() @ (C @ V)))


def masses(sector: str, delta: float, field: bool = False, opposite: bool = False) -> np.ndarray:
    return np.sort(np.linalg.svd(table(sector, delta, field, opposite), compute_uv=False))


def particle_against_opposite(delta: float, field: bool) -> float:
    """the largest difference between a mass and its antiparticle's: the three charged sectors, W+ and W-"""
    w = _carrier("W", delta, field)
    return max([float(np.ptp(w))] + [float(np.abs(masses(s, delta, field) - masses(s, delta, field, True)).max())
                                     for s in SECTORS])


def report_opposite() -> str:
    a, b = (", ".join(f"{x:.3f}" for x in masses("leptons", 0.2, True, o)) for o in (False, True))     # number: an angle
    w = ", ".join(f"{x:.3f}" for x in _carrier("W", 0.2, True))                                       # number: an angle
    return f"as a field, at delta = 0.2: charged leptons {a}, antileptons {b}; W+ and W- squared {w}"


def turn_is_two_mirrors_in_the_triangle() -> bool:
    from physics.observer.particles import borrowed_phase as B
    from physics.observer.particles import lifted_wheel as LW
    from physics.observer.particles import mode_apart as M
    from physics.observer.particles import neutral_triangle as NT
    a, b = LW.cycle_roots()
    same = np.abs(M._cycle()[0] - LW.lift(a) @ LW.lift(b)).max() < TOL
    return bool(same) and {B._root(a), B._root(b)} <= NT.triangle_roots()


def form(sector: str, delta: float) -> tuple[float, ...]:
    """the field's three masses at A = 1: on the up quarks each half another X, X_0 being the up Higgs's own"""
    a, b, c = x_values(delta)
    out = {"leptons": [(1 + x) ** 2 for x in (a, b, c)], "down": [(1 - x) ** 2 for x in (a, b, c)],
           "up": [abs((1 + b) * (1 - c)), abs((1 + c) * (1 - b)), 0.0]}
    return tuple(sorted(out[sector]))


def form_error(sector: str, delta: float) -> float:
    return float(np.abs(masses(sector, delta, field=True) - form(sector, delta)).max())


def massless(sector: str, delta: float) -> int:
    return int(np.sum(masses(sector, delta) < TOL))


def report_massless() -> str:
    return "; ".join(f"{s}: {massless(s, 0.2)} of 3 massless" for s in SECTORS) + " at every angle tried"


def _carrier(name: str, delta: float, field: bool) -> np.ndarray:
    """m^2 of the carrier's members, there and back with C on both sides"""
    from physics.observer.particles import neutral_mass as NM
    from physics.observer.particles import there_and_back as TB
    C = generations(delta, field)
    return NM._size2(C @ (TB._higgs() @ (C @ TB.carriers()[name])))


def carriers_over_w(delta: float) -> dict[str, Fraction]:
    """each carrier's m^2 over the W's, with the turn everywhere at one angle"""
    from physics.observer.particles import there_and_back as TB
    w = float(_carrier("W", delta, False)[0])
    return {n: TB._fraction(float(_carrier(n, delta, False).max()) / w) for n in TB.carriers()}


@functools.lru_cache(maxsize=None)
def _left(delta: float) -> np.ndarray:
    """a basis of what neither Higgs, there or back, nor x moves"""
    from physics.observer.particles import massless as ML
    from physics.observer.particles import mode_apart as M
    from physics.observer.particles import neutral_triangle as NT
    return M._null(np.concatenate([*ML._joins(), NT._acting(delta)]))


def left_alone(delta: float) -> int:
    return _left(delta).shape[1]


def left_by_the_higgses() -> int:
    from physics.observer.particles import massless as ML
    from physics.observer.particles import mode_apart as M
    return M._null(np.concatenate(ML._joins())).shape[1]


def left_by_x() -> int:
    from physics.observer.particles import mode_apart as M
    from physics.observer.particles import neutral_triangle as NT
    return M._null(NT._acting(0.2)).shape[1]            # number: any angle


def report_left() -> str:
    return f"the Higgses leave {left_by_the_higgses()} directions, x alone {left_by_x()}, both {left_alone(0.2)}; asked 9"

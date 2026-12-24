"""The generations' part of the central equation as an element of E8 (run 2911).

    C = 1 + [x, .],    x = sum over r of (e^(i delta) E_r + e^(-i delta) E_-r)/sqrt2

over the three roots r that take one generation of L to the next. They carry no charge of any kind, they add to nought,
and they and their opposites are the roots the neutrinos' partners are made of (ONE-645). (E_r + E_-r)/sqrt2 has length
one, so sqrt2 is no number of its own: each of the three stands at size one. x moves no carrier. On L, e and u the three modes read
1 + sqrt2 cos(delta + 2 pi k/3); Q and d carry the opposite triangle and read 1 - sqrt2 cos(delta - 2 pi k/3). Put in:
x is in the vacuum, each of the three at size one. It is not the equation's C: it reads the other way on an antiparticle,
which would then have another mass (one_vacuum.py, run 2912).
"""
from __future__ import annotations

import cmath
import math
from fractions import Fraction

import numpy as np

from physics.math import alphabet
from physics.observer.particles.mass_choices import mass_cache

PUT_IN: tuple[str, ...] = ("the three neutral roots stand in the vacuum, each at size one",)
BORROWED_LAWS: tuple[str, ...] = ()
TOL = 1e-8


@mass_cache()
def _steps() -> tuple[tuple[int, ...], ...]:
    """the root from each generation of L to the next in the cycle"""
    from physics.observer.particles import borrowed_phase as B
    from physics.observer.particles import lifted_wheel as LW
    from physics.observer.particles import mode_apart as M
    L = [B._root(r) for r in next(iter(M._by_colour("L").values()))]
    return tuple(B._add(B._root(LW.cycle(l)), l, -1) for l in L)


def neutral() -> bool:
    from physics.modem import kind as P
    return all(p.Y == 0 and p.T3 == 0 and not any(p.colour) for p in map(P.particle, _steps()))


def closes() -> bool:
    return not np.sum(_steps(), axis=0).any()


def steps_once() -> bool:
    """each is a root, and the generation cycle carries each to the next"""
    from physics.observer.particles import borrowed_phase as B
    from physics.observer.particles import lifted_wheel as LW
    s = _steps()
    return set(s) <= B._roots() and {B._root(LW.cycle(r)) for r in s} == set(s) and len(set(s)) == len(s)


def triangle_roots() -> frozenset:
    return frozenset(_steps()) | frozenset(tuple(-x for x in r) for r in _steps())


def partners_roots() -> frozenset:
    from physics.observer.particles import borrowed_phase as B
    from physics.observer.particles import neutral_mass as NM
    Y = np.abs(NM._landing()[:len(NM._roots())]).max(axis=1)
    return frozenset(B._root(NM._roots()[i]) for i in np.flatnonzero(Y > TOL))


@mass_cache()
def _ups() -> np.ndarray:
    """E_r for the three, as columns, each with the sign that makes it the cycle's step on L"""
    from physics.math import counts
    from physics.observer.particles import lifted_wheel as LW
    from physics.observer.particles import mode_apart as M
    P = M._cycle()[0]
    L = next(iter(M._by_colour("L").values()))
    out = np.zeros((counts.DIMENSION, len(L)))
    for k, (l, r) in enumerate(zip(L, _steps())):
        to = LW._idx(LW.cycle(l))
        i = LW._idx(r)
        out[i, k] = P[to, LW._idx(l)] / M._ads()[i][to, LW._idx(l)]
    return out


def _conjugate(Y: np.ndarray) -> np.ndarray:
    """a root vector to its opposite, so that E_r + its conjugate has real rates"""
    from physics.observer.particles import neutral_mass as NM
    n = len(NM._roots())
    C = np.zeros((n, n))
    C[:] = np.round(NM._forms()[0][:n, :n])
    out = np.zeros_like(Y)
    out[:n] = C @ Y[:n]
    return out


@mass_cache()
def element(delta: float) -> np.ndarray:
    """x"""
    E = _ups().astype(complex)
    e = cmath.exp(alphabet.i() * delta)
    return (e * E + e.conjugate() * _conjugate(E)).sum(axis=1) / math.sqrt(2)


def _exact(x: float) -> Fraction:
    from physics.math import counts
    f = Fraction(float(x)).limit_denominator(counts.DAY)
    assert abs(float(f) - x) < TOL
    return f


def lengths() -> tuple[Fraction, ...]:
    """length^2 of each (E_r + E_-r)/sqrt2 in E8's positive form"""
    from physics.observer.particles import neutral_mass as NM
    return tuple(_exact(x) for x in NM._size2((_ups() + _conjugate(_ups())) / math.sqrt(2)))


def length2(delta: float) -> Fraction:
    from physics.observer.particles import neutral_mass as NM
    return _exact(NM._size2(element(delta)[:, None])[0])


@mass_cache()
def _acting(delta: float) -> np.ndarray:
    from physics.observer.particles import mode_apart as M
    return np.einsum("k,kij->ij", element(delta), M._ads(), optimize=True)


def generations(delta: float) -> np.ndarray:
    """C on the 248"""
    A = _acting(delta)
    return np.eye(len(A)) + A


def error(name: str, delta: float, sign: int) -> float:
    """how far C is from 1 + sign sqrt2 cos(delta + sign 2 pi k/3) on a name's modes, k the mode's place in the cycle"""
    from physics.observer.particles import mode_apart as M
    worst = 0.0
    for roots in M._by_colour(name).values():
        V = M._modes(roots)
        want = [1 + sign * math.sqrt(2) * math.cos(delta + sign * alphabet.turn() * k / 3) for k in range(3)]
        worst = max(worst, float(np.abs(generations(delta) @ V - V * want).max()))
    return worst


def moves_carriers() -> float:
    from physics.observer.particles import there_and_back as TB
    return max(float(np.abs(_acting(0.2) @ x).max()) for x in TB.carriers().values())      # number: any angle


def lepton_round_trip_error() -> float:
    from physics.observer.particles import one_formula as F
    from physics.observer.particles import there_and_back as TB
    V, R = TB._halves("leptons")
    C = generations(TB._delta("leptons"))
    M = TB._onto(R, C @ (TB._higgs() @ (C @ V)))
    return float(np.abs(np.sort(np.linalg.eigvalsh(M.conj().T @ M)) - np.square(F.masses_as_element("leptons"))).max())

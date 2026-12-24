"""Half a mirror, there and back: where the generations' sqrt2 comes from (run 2918).

A mirror S, lifted to the 248, is a quarter turn on what it moves. Half of it, S^1/2, is an eighth turn, on a moved pair
the event of two, (1 + S)/sqrt2. There and back,

    S^1/2 + S^-1/2    is 2 on what S leaves, sqrt2 on what it moves, nought on what it reverses.

The generations' part of the central equation is half the state's own mirror and one step of the generations, each there
and back, each counted once:

    sqrt2 C_S = (S^1/2 + S^-1/2) + (e^(i delta) P + e^(-i delta) P^-1),    m^2 = A^2 sum over S of |C_S S C_S x|^2.

What comes to its own other half was moved by the mirror, so on all charged matter C_S is the C of one_vacuum,
1 + (..)/sqrt2, with no number put in. A neutrino is reversed by its own mirror, and there C_S is another. On the W and
the Z C_S is unlike: with it on them m_W = m_Z cos(theta_W) fails at every angle the charges give, nought to a quarter.
So C stands on matter only. The factor sqrt2 is part of A.
"""
from __future__ import annotations

import functools
import math

import numpy as np

from physics.cache import tick_cache

PUT_IN: tuple[str, ...] = ("half the state's own mirror and one step of the generations, there and back, count once each",)
BORROWED_LAWS: tuple[str, ...] = ()
Vec = tuple[int, ...]


@functools.lru_cache(maxsize=None)
def _half(h: Vec) -> np.ndarray:
    """S^1/2: the eighth turn exp of half the quarter turn, the short way round"""
    from physics.math import alphabet
    from physics.observer.particles import higgs_mirror as HM
    S = HM._lift(h)
    one, S2 = np.eye(len(S)), S @ S
    moved, reversed_ = (one - S2) / 2, _reversing(h)
    left = one - moved - reversed_
    return left + moved @ (one + S) / math.sqrt(2) + alphabet.i() * reversed_


def _reversing(h: Vec) -> np.ndarray:
    """the part S turns by two quarters"""
    from physics.observer.particles import higgs_mirror as HM
    S = HM._lift(h)
    one = np.eye(len(S))
    return (one + S @ S) @ (one - S) / 4                                    # number: the projector on S = -1


@functools.lru_cache(maxsize=None)
def _both_ways(h: Vec) -> np.ndarray:
    half = _half(h)
    return half + np.linalg.inv(half)


def _any() -> Vec:
    from physics.observer.particles import higgs_mirror as HM
    return HM.mirrors("lepton")[0]


def there_and_back() -> dict[int, float]:
    """quarter turns of the mirror -> S^1/2 + S^-1/2 there"""
    from physics.observer.particles import higgs_mirror as HM
    h = _any()
    S, B = HM._lift(h), _both_ways(h)
    one, out = np.eye(len(S)), {}
    parts = {0: (one + S @ S) @ (one + S) / 4, 1: (one - S @ S) / 2, 2: _reversing(h)}      # number: projectors
    for n, p in parts.items():
        value = (np.trace(B @ p) / np.trace(p)).real
        assert np.abs(B @ p - value * p).max() < 1e-9                       # number: a tolerance
        out[n] = abs(round(float(value), 9))                                # number: digits
    return out


def two_halves_make_the_mirror() -> bool:
    from physics.observer.particles import higgs_mirror as HM
    return all(np.abs(_half(h) @ _half(h) - HM._lift(h)).max() < 1e-9 for h in HM.mirrors("all"))   # number: a tolerance


def _step(delta: float) -> np.ndarray:
    """(e^(i delta) P + e^(-i delta) P^-1)/sqrt2"""
    from physics.observer.particles import there_and_back as TB
    C = TB.generations(delta)
    return C - np.eye(len(C))


def generations(h: Vec, delta: float) -> np.ndarray:
    """C_S on the 248"""
    return _both_ways(h) / math.sqrt(2) + _step(delta)


@tick_cache()
def table(sector: str, delta: float, opposite: bool = False) -> np.ndarray:
    """m^2 on the left half's three modes, over the mirrors that take it to its own right half"""
    from physics.observer.particles import higgs_mirror as HM
    from physics.observer.particles import mode_apart as M
    from physics.observer.particles import one_vacuum as OV
    from physics.observer.particles import there_and_back as TB
    V, R = (M._modes(rs) for rs in HM._generations(sector))
    if opposite:
        V, R = OV._opposite(V), OV._opposite(R)
    out = np.zeros((3, 3), dtype=complex)
    for h in HM.mirrors("all"):
        C = generations(h, delta)
        one = TB._onto(R, C @ (HM._lift(h) @ (C @ V)))
        out += one.conj().T @ one
    return out


def masses_squared(sector: str, delta: float, opposite: bool = False) -> np.ndarray:
    return np.sort(np.linalg.eigvalsh(table(sector, delta, opposite)))


def against_the_equation(sector: str, delta: float) -> float:
    """largest difference in m^2 from the equation with C = 1 + (..)/sqrt2 (higgs_mirror)"""
    from physics.observer.particles import higgs_mirror as HM
    return float(np.abs(masses_squared(sector, delta) - HM.masses_squared(sector, delta)).max())


def w_over_z_miss(delta: float | None) -> float:
    """|m_W^2/m_Z^2 - 5/8| under one mirror, with C_S on the carriers at delta on both sides, or without it"""
    from physics.observer.particles import all_mirrors as AM
    from physics.observer.particles import higgs_mirror as HM
    from physics.observer.particles import neutral_mass as NM
    from physics.observer.particles import there_and_back as TB
    h, form = _any(), NM._forms()[1]
    C = np.eye(len(form)) if delta is None else generations(h, delta)
    m2 = {}
    for n in ("W", "Z"):
        x = C @ TB.carriers()[n]
        m2[n] = float(np.einsum("ik,ij,jk->k", x.conj(), form @ HM._count(h), x).real[0])
    want = AM.carriers_squared()
    return abs(m2["W"] / m2["Z"] - float(want["W"] / want["Z"]))


def neutrinos_squared(delta: float, opposite: bool = False) -> tuple[float, ...]:
    """m^2 of the three neutrinos, onto their partners and their own antiparticles (neutrino_mirror), with C_S"""
    from physics.observer.particles import higgs_mirror as HM
    from physics.observer.particles import neutrino_mirror as N
    n = [N._opp(r) for r in N.neutrinos()] if opposite else list(N.neutrinos())
    V, own = N._columns(n), N._columns([N._opp(r) for r in n] + sorted(N.partners()))
    out = np.zeros((3, 3), dtype=complex)
    for h in HM.mirrors("all"):
        C = generations(h, delta)
        one = own.T @ (C @ (HM._lift(h) @ (C @ V)))
        out += one.conj().T @ one
    return tuple(np.sort(np.linalg.eigvalsh(out)))

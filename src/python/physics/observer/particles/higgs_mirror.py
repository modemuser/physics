"""The Higgs as mirrors (run 2913).

The machine has mirrors and turns, no fields. A mirror in a root h, lifted to the 248, is a turn S of order four. Its
eigenvalues 1, +-i, -1 are nought, one and two quarter turns, and

    n^2 = (3 - 2 (S + S^-1) + S^2)/2    is 0, 1, 4 on them.

The leptons' and down quarks' Higgs is one mirror, the up quarks' three, one a generation. Mirrors act one at a time, so
their turns are counted, not added as amounts:

    carriers    m^2 = <x| n^2 |x>, added over the mirrors
    matter      m^2 = |C S C x|^2 onto the state's own other half, added over the mirrors

C the generations' turn (one_vacuum, ONE-648). A root that a mirror moves makes one quarter turn: H is one; one it leaves
makes none: H is nought. Put in: which four roots the mirrors are; m^2 is
the count of quarter turns squared; the mirrors' counts add.
"""
from __future__ import annotations

import functools
from fractions import Fraction

import numpy as np

PUT_IN: tuple[str, ...] = ("which four roots the Higgs's mirrors stand in", "m^2 is the quarter turns squared",
                           "mirrors act one at a time and their counts add")
BORROWED_LAWS: tuple[str, ...] = ()
JOIN = {"lepton": "higgs", "up": "second"}
TOL = 1e-8


def _root(r) -> tuple[int, ...]:
    return tuple(int(x) for x in r)


@functools.lru_cache(maxsize=None)
def mirrors(which: str) -> tuple[tuple[int, ...], ...]:
    """the roots: lepton (one), up (three), all"""
    from physics.observer.particles import borrowed_phase as B
    return tuple(h for k in (JOIN if which == "all" else (which,)) for h in B.higgs_roots(JOIN[k]))


@functools.lru_cache(maxsize=None)
def _lift(h: tuple[int, ...]) -> np.ndarray:
    from physics.observer.particles import lifted_wheel as LW
    return LW.lift(h)


@functools.lru_cache(maxsize=None)
def _count(h: tuple[int, ...]) -> np.ndarray:
    """n^2"""
    S = _lift(h)
    return (3 * np.eye(len(S)) - 2 * (S + np.linalg.inv(S)) + S @ S) / 2


def quarter_turns(h: tuple[int, ...]) -> dict[int, int]:
    """quarter turns -> how many directions of the 248 make them; and the count n^2 agrees"""
    ev = np.linalg.eigvals(_lift(h))
    turns = np.abs(np.round(np.angle(ev) / (np.pi / 2))).astype(int)         # number: a quarter turn
    n2 = np.sort(np.linalg.eigvals(_count(h)).real)
    assert np.abs(np.sort(turns ** 2) - n2).max() < 1e-6                     # number: a tolerance
    return {int(k): int(np.sum(turns == k)) for k in sorted(set(turns))}


@functools.lru_cache(maxsize=None)
def _generations(sector: str) -> tuple[list, list]:
    """the left half's three roots of one colour, and the right half's three of the colour the mirrors join it to"""
    from physics.observer.particles import lifted_wheel as LW
    from physics.observer.particles import mode_apart as M
    left, right = LW.SECTORS[sector]
    V = [_root(r) for r in next(iter(M._by_colour(left).values()))]
    images = {_root(LW._reflect(r, h)) for r in V for h in mirrors("all")}
    (R,) = [[_root(r) for r in rs] for rs in M._by_colour(right).values() if images & {_root(r) for r in rs}]
    return V, R


def own_half(sector: str, which: str) -> tuple[tuple[int, ...], ...]:
    """(left generation, right generation): how many of the mirrors take the one to the other"""
    from physics.observer.particles import lifted_wheel as LW
    V, R = _generations(sector)
    return tuple(tuple(sum(_root(LW._reflect(v, h)) == r for h in mirrors(which)) for r in R) for v in V)


def moved(name: str, which: str) -> int:
    """how many of a name's roots, the three generations' or the carrier's, the mirrors move"""
    from physics.observer.particles import lifted_wheel as LW
    from physics.observer.particles import massless as ML
    roots = ML._named(name) if name in ("gluon", "W") else [r for g in LW.generation_roots(name) for r in g]
    return sum(_root(LW._reflect(r, h)) != _root(r) for r in roots for h in mirrors(which))


def cycle_carries_round(which: str) -> bool:
    from physics.observer.particles import lifted_wheel as LW
    h = mirrors(which)
    return {_root(LW.cycle(x)) for x in h} == set(h) and all(_root(LW.cycle(x)) != x for x in h)


def carriers_squared(h: tuple[int, ...]) -> dict[str, Fraction]:
    """the mean quarter turns squared of each carrier under one mirror"""
    from physics.observer.particles import neutral_mass as NM
    from physics.observer.particles import there_and_back as TB
    form, out = NM._forms()[1], {}
    for n, x in TB.carriers().items():
        (out[n],) = {TB._fraction(v) for v in np.einsum("ik,ij,jk->k", x, form @ _count(h), x)}
    return out


@functools.lru_cache(maxsize=None)
def table(sector: str, delta: float | None, opposite: bool = False) -> np.ndarray:
    """m^2 on the left half's three modes, with the generations' turn at delta, or without it"""
    from physics.observer.particles import mode_apart as M
    from physics.observer.particles import one_vacuum as OV
    from physics.observer.particles import there_and_back as TB
    V, R = (M._modes(rs) for rs in _generations(sector))
    if opposite:
        V, R = OV._opposite(V), OV._opposite(R)
    C = np.eye(len(V)) if delta is None else TB.generations(delta)
    ways = [TB._onto(R, C @ (_lift(h) @ (C @ V))) for h in mirrors("all")]
    return sum(m.conj().T @ m for m in ways)


def strengths_squared(sector: str) -> tuple[int, ...]:
    from physics.observer.particles import one_formula as F
    T = table(sector, None)
    assert np.abs(T - np.diag(T.diagonal())).max() < TOL
    return F._whole(T.diagonal().real)


def masses_squared(sector: str, delta: float, opposite: bool = False) -> np.ndarray:
    return np.sort(np.linalg.eigvalsh(table(sector, delta, opposite)))


def particle_against_opposite(sector: str, delta: float) -> float:
    return float(np.abs(masses_squared(sector, delta) - masses_squared(sector, delta, True)).max())


def earlier_error(sector: str) -> float:
    """against the central equation's masses with the Higgs as an element (ONE-646)"""
    from physics.observer.particles import one_formula as F
    from physics.observer.particles import there_and_back as TB
    return float(np.abs(masses_squared(sector, TB._delta(sector)) - np.square(F.masses_as_element(sector))).max())


def neutrinos_under_up_mirrors() -> tuple[tuple[str, ...], ...]:
    """for each up mirror, in the generations' order: what becomes of the three neutrinos"""
    from physics.modem import kind as P
    from physics.observer.particles import borrowed_phase as B
    from physics.observer.particles import lifted_wheel as LW
    from physics.observer.particles import neutral_mass as NM
    nus = []
    for l in _generations("leptons")[0]:
        (w,) = [_root(r) for r in NM._roots() for p in (P.particle(r),) if p.Y == 0 and p.T3 == 1 and not any(p.colour)]
        nus.append(B._add(l, w))

    def what(n, h) -> str:
        r = _root(LW._reflect(n, h))
        p = P.particle(r)
        if r == tuple(-x for x in n):
            return "opposite"
        return "neutral" if p.Y == 0 and p.T3 == 0 and not any(p.colour) else "same" if r == n else "other"

    rows = [tuple(what(n, h) for n in nus) for h in mirrors("up")]
    return tuple(sorted(rows, key=lambda row: row.index("opposite")))


def carriers_total() -> dict[str, Fraction]:
    """m^2 of each carrier, the four mirrors' counts added"""
    each = [carriers_squared(h) for h in mirrors("all")]
    return {n: sum((c[n] for c in each), Fraction(0)) for n in each[0]}

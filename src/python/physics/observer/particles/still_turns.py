"""The turns the generation step leaves still (run 2935).

A MASS JOINS ONE TO ONE. Dirac's mass takes one left state to one right state. The central equation added squares over the
twenty mirrors that spare photon and gluons, one by one. An electron and a down quark have one of the twenty between their
halves; an up quark has three, the three left neutrinos (four_clocks.py), so one left state had two right ones.

WHAT IS STILL. The generation step P moves the three round, and with them eighteen of the twenty, in six threes. Of a three
only the sum is left still:

    k = (k_1 + k_2 + k_3)/sqrt3,    k_S = E_h + E_-h,    P k P^-1 = k.

With the two mirrors P leaves alone these are eight. Each is a mirror again: its quarter turn moves 112 of the 248, turns 2
over and leaves 134, as every mirror of E8. They close, so(4) and two turns that commute with all eight: the step's own,
of which P is a third of a turn, and the up quarks' join. The equation is the one it was, with S one of the eight:

    m^2 = A^2 sum over S of |C_S S C_S x|^2,    a carrier's m^2 its quarter turns squared.

Leptons and down quarks keep their masses. On the up quarks' three generation modes the join is J, the circle, up to a
phase: one, one and nought. The W and the Z have 1 and 8/5 from each of four, nothing from the others, so m_W^2/m_Z^2 =
5/8 whatever a turn counts.

Put in: that what acts leaves the generation step still. It takes the place of counting the mirrors one by one; the
twenty's one invariant (fewer_put_ins.py) is not needed, no sector has more than one join.
"""
from __future__ import annotations

import math
from fractions import Fraction
from typing import NamedTuple

import numpy as np

from collections.abc import Mapping
from physics.observer.particles.mass_choices import mass_cache

PUT_IN: tuple[str, ...] = ("what acts leaves the generation step still",)
BORROWED_LAWS: tuple[str, ...] = ("law_mass_joins_hands",)
Vec = tuple[int, ...]
TOL = 1e-7


class Turn(NamedTuple):
    mirrors: tuple[Vec, ...]
    k: np.ndarray


# ------------------------------------------------------------------------------------------------ the eight

def _step() -> np.ndarray:
    from physics.observer.particles import mode_apart as M
    return M._cycle()[0].real


def _still(k: np.ndarray) -> bool:
    P = _step()
    return bool(np.abs(P @ k - k @ P).max() < TOL)


@mass_cache()
def turns() -> tuple[Turn, ...]:
    """the mirrors as the step moves them round, each round's sum at a mirror's length"""
    from physics.observer.particles import all_mirrors as AM
    from physics.observer.particles import fewer_put_ins as FP
    P, back = _step(), np.linalg.inv(_step())
    left, out = dict(zip(AM.allowed(), FP._generators())), []
    while left:
        first = next(iter(left))
        ks = [left[first]]
        while np.abs((k := P @ ks[-1] @ back) - ks[0]).max() > TOL:
            ks.append(k)
        names = tuple(next(h for h, g in left.items() if min(np.abs(g - k).max(), np.abs(g + k).max()) < TOL) for k in ks)
        for h in names:
            del left[h]
        out.append(Turn(names, sum(ks) / math.sqrt(len(ks))))
    return tuple(out)


def all_still() -> bool:
    return all(_still(t.k) for t in turns())


def moved_mirrors() -> int:
    from physics.observer.particles import fewer_put_ins as FP
    return sum(not _still(k) for k in FP._generators())


def _parts(t: Turn) -> tuple[np.ndarray, np.ndarray, np.ndarray]:
    """the projectors on what the turn leaves, moves by a quarter and turns over; k (k^2 + 1)(k^2 + 4) = 0"""
    one, k2 = np.eye(len(t.k)), t.k @ t.k
    moved, over = -k2 @ (k2 + 4 * one) / 3, k2 @ (k2 + one) / 12            # number: the projectors' lengths
    assert np.abs(t.k @ (k2 + one) @ (k2 + 4 * one)).max() < TOL            # number: two quarters, squared
    return one - moved - over, moved, over


@mass_cache()
def _acts() -> tuple[tuple[np.ndarray, np.ndarray], ...]:
    """for each of the eight: S, the quarter turn, and S^1/2 + S^-1/2"""
    out = []
    for t in turns():
        kept, moved, over = _parts(t)
        out.append((kept + moved @ t.k - over, 2 * kept + math.sqrt(2) * moved))
    return tuple(out)


def tally(t: Turn) -> dict[int, int]:
    """quarter turns -> on how many of the 248"""
    return {n: round(float(np.trace(p))) for n, p in enumerate(_parts(t))}


def _span(ks) -> int:
    return int(np.linalg.matrix_rank(np.array([k.ravel() for k in ks]), tol=TOL))


def dimension() -> int:
    return _span([t.k for t in turns()])


def _brackets() -> list[np.ndarray]:
    ks = [t.k for t in turns()]
    return [a @ b - b @ a for i, a in enumerate(ks) for b in ks[:i]]


def brackets_span() -> int:
    return _span(_brackets())


def closes() -> bool:
    ks = [t.k for t in turns()]
    return _span([*ks, *_brackets()]) == dimension()


def _step_from(k: np.ndarray) -> float:
    """how far P is from a third of a turn of k, the nearer way round"""
    from physics.math import alphabet
    from scipy.linalg import expm
    return min(float(np.abs(expm(way * float(alphabet.turn()) / 3 * k) - _step()).max()) for way in (1, -1))


def _central() -> list[Turn]:
    ks = [t.k for t in turns()]
    return [t for t in turns() if all(np.abs(t.k @ k - k @ t.k).max() < TOL for k in ks)]


def step_error() -> float:
    return min(_step_from(t.k) for t in _central())


def names_of_the_central_two() -> set[str]:
    return {"the step" if _step_from(t.k) < TOL else "up" if t.mirrors in _joining("up") else "other" for t in _central()}


# ------------------------------------------------------------------------------------------------ one left, one right

def _modes(sector: str) -> tuple[np.ndarray, np.ndarray]:
    from physics.observer.particles import fewer_put_ins as FP
    from physics.observer.particles import mode_apart as M
    left, right = FP._halves(sector)
    return M._modes(left), M._modes(right)


def _onto(sector: str, S: np.ndarray) -> np.ndarray:
    from physics.observer.particles import there_and_back as TB
    V, R = _modes(sector)
    return TB._onto(R, S @ V)


def _joining(sector: str) -> list[tuple[Vec, ...]]:
    return [t.mirrors for t, (S, _) in zip(turns(), _acts()) if np.abs(_onto(sector, S)).max() > TOL]


def joins(sector: str) -> int:
    """how many of the eight take a left state to its own right half"""
    return len(_joining(sector))


def _by_mirrors(sector: str) -> dict[Vec, dict[Vec, Vec]]:
    """mirror -> the left states it takes to a right one of the same name"""
    from physics.observer.particles import all_mirrors as AM
    from physics.observer.particles import fewer_put_ins as FP
    left, right = FP._halves(sector)
    out = {h: {r: t for r in left for t in (AM._reflect(r, h),) if t in set(right)} for h in AM.allowed()}
    return {h: to for h, to in out.items() if to}


def joins_by_mirrors(sector: str) -> int:
    return len(_by_mirrors(sector))


def partners_by_mirrors(sector: str) -> set[int]:
    """to how many right states the mirrors one by one take a left state"""
    from physics.observer.particles import fewer_put_ins as FP
    ways = _by_mirrors(sector).values()
    return {len({to[r] for to in ways if r in to}) for r in FP._halves(sector)[0]}


def shares(sector: str) -> tuple[int, ...]:
    """the part of each left mode the join takes to the right half, squared, on the modes (kept, omega, conj omega)"""
    total = sum(m.conj().T @ m for S, _ in _acts() for m in (_onto(sector, S),))
    out = tuple(round(float(x)) for x in np.diag(total).real)
    assert np.abs(total - np.diag(out)).max() < TOL
    return out


# ------------------------------------------------------------------------------------------------ the equation

def _table(roots: list[Vec], V: np.ndarray, delta: Fraction, acts=None, way: float = 1 / math.sqrt(2), cs=None,
           left=None) -> tuple[float, ...]:
    """sum over the eight, or the turns given, of |C_S S C_S x|^2 on the opposite hand (fewer_put_ins); way, what each
    way in C counts; or cs, a C for each turn (row_of_brackets.py); left, the part of
    the modes on which two in one go act, those after the eight (fewest_turns.py), or all"""
    from physics.modem import kind as P
    from physics.observer.particles import fewer_put_ins as FP
    from physics.observer.particles import masses as MS
    from physics.observer.particles import neutrino_mirror as N
    from physics.observer.particles import shift_order as SO
    own = N._columns(sorted(t for t in FP._three_generations()
                            if all(MS.is_mass(P.particle(r), P.particle(t)) for r in roots)))
    out = np.zeros((V.shape[1],) * 2, dtype=complex)
    for i, (S, both_ways) in enumerate(acts or _acts()):
        C = way * (both_ways + SO._generation_step(delta)) if cs is None else cs[i]
        one = own.T @ (C @ (S @ (C @ V)))
        if left is not None and i >= len(turns()):
            one = one @ left
        out += one.conj().T @ one
    return tuple(np.maximum(np.sort(np.linalg.eigvalsh(out)), 0.0))


@mass_cache()
def masses_squared(sector: str, half: int = 0) -> tuple[float, ...]:
    from physics.observer.particles import fewer_put_ins as FP
    from physics.observer.particles import mode_apart as M
    from physics.observer.particles import shift_order as SO
    roots = FP._halves(sector)[half]
    return _table(roots, M._modes(roots), SO.step_angle(sector))


@mass_cache()
def neutrinos_squared(delta: Fraction) -> tuple[float, ...]:
    from physics.observer.particles import neutrino_mirror as N
    return _table(list(N.neutrinos()), N._columns(N.neutrinos()), delta)


def against_the_mirrors(sector: str) -> float:
    """from the equation with the mirrors one by one"""
    from physics.observer.particles import fewer_put_ins as FP
    return float(np.abs(np.subtract(masses_squared(sector), FP.masses_squared(sector))).max())


# ------------------------------------------------------------------------------------------------ the carriers

def _carriers_under(k: np.ndarray) -> dict[str, Fraction]:
    """the mean quarter turns squared of each carrier"""
    from physics.observer.particles import neutral_mass as NM
    from physics.observer.particles import there_and_back as TB
    form, out = NM._forms()[1], {}
    for n, x in TB.carriers().items():
        (out[n],) = {TB._fraction(v) for v in np.einsum("ik,ij,jk->k", x, form @ (-k @ k), x)}
    return out


@mass_cache()
def _carriers() -> tuple[Mapping[str, Fraction], ...]:
    return tuple(_carriers_under(t.k) for t in turns())


def w_and_z_by_turn() -> list[tuple[Fraction, Fraction]]:
    return [(c["W"], c["Z"]) for c in _carriers()]


def carriers_squared() -> dict[str, Fraction]:
    """over the eight, and the turn by the charge (charge_turn), which commutes with them"""
    from physics.observer.particles import all_mirrors as AM
    from physics.observer.particles import charge_turn as CT
    ((_, x),) = [k for k in AM.unmoved_roots() if k[0]]
    out = {n: sum((c[n] for c in _carriers()), Fraction(0)) for n in _carriers()[0]}
    return {**out, "X": CT.quarter_turns(x) ** 2}

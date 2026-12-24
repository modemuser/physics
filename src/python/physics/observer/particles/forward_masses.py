"""The mass matrix read forward (run 2874).

The electron's switches are the corners of the standing neutral L (modem.stack.switch_spin, ONE-607). The package's
day (observer.particles.masses.day) with the phase delta = turn j / 30 per tick, the one i of the chronon:
D_j = sum_t e^(i delta t) w^-t M w^t, w the lifted tick, M the standing Higgs corners (run 2313). The electron's
masses are the singular values of D_j's block e x L(-1), with their ring modes (masses.masses_by_mode). Measured
charged-lepton masses from physics.data.pdg (S003, S004, S035). Floating point, 1e-9.
Put in: nothing here (the standing corners are the package's, with their own put-in).
"""
from __future__ import annotations

import itertools
from functools import lru_cache

import numpy as np

from physics.cache import tick_cache
from physics.math import counts

PUT_IN: tuple[str, ...] = ()
BORROWED_LAWS: tuple[str, ...] = ()

TOL = 1e-9


def switch_neutrinos_are_neutral_l() -> bool:
    from physics.modem import kind as P
    from physics.modem.stack import both_hands as BH
    from physics.observer import dictionary
    out = True
    for a, b in BH.joins():
        p = P.particle(tuple(int(y) - int(x) for x, y in zip(a, b)))
        out &= dictionary.name(p) == "L" and p.charge == 0
    return out


@tick_cache()
def _corners() -> np.ndarray:
    from physics.observer.particles import masses as MS
    return MS.standing_higgs_corners()


@tick_cache()
def _sides():
    from physics.observer import dictionary
    from physics.observer.particles import masses as MS
    e = MS.select(lambda p: dictionary.name(p) == "e")
    L = MS.select(lambda p: dictionary.name(p) == "L" and p.charge == -1)
    return e, L


@tick_cache()
def _day(j: int) -> np.ndarray:
    from physics.math import alphabet
    from physics.observer.particles import masses as MS
    return MS.day(_corners(), alphabet.turn() * j / counts.DAY)


def by_mode(j: int) -> list:
    from physics.observer.particles import masses as MS
    e, L = _sides()
    return MS.masses_by_mode(_day(j), e, L)


def living_frequencies() -> tuple[int, ...]:
    from physics.observer.particles import masses as MS
    e, L = _sides()
    return tuple(j for j in range(counts.DAY) if np.linalg.norm(MS.block(_day(j), e, L)) > TOL)


def masses(j: int) -> list[float]:
    return sorted(round(m.m, 9) for m in by_mode(j) if m.m > TOL)


def distinct(xs) -> list[float]:
    out: list[float] = []
    for x in sorted(xs):
        if not out or abs(x - out[-1]) > 1e-7:
            out.append(x)
    return out


def mass_of_mode(j: int) -> dict[int, list[float]]:
    out: dict[int, list[float]] = {}
    for m in by_mode(j):
        if m.m > TOL:
            out.setdefault(m.k_left, []).append(round(m.m, 9))
    return out


def pairs_split(j: int) -> bool:
    mm = mass_of_mode(j)
    return any(sorted(mm.get(k, [])) != sorted(mm.get(-k, [])) for k in (1, 2))


@lru_cache(maxsize=None)
def measured_ratios() -> tuple[float, float]:
    from physics.data import pdg
    me, mmu, mtau = (pdg.mass(x).value for x in ("S003", "S004", "S035"))
    return mmu / me, mtau / mmu


def best_ratio_miss() -> float:
    r1, r2 = measured_ratios()
    best = float("inf")
    for j in living_frequencies():
        for a, b, c in itertools.combinations(distinct(masses(j)), 3):
            best = min(best, max(abs(b / a / r1 - 1), abs(c / b / r2 - 1)))
    return best


def table() -> dict:
    return {j: mass_of_mode(j) for j in living_frequencies()}


def why_paired() -> str:
    t = table()
    return ("on the electron's block the day's corners w^-t M w^t repeat every two ticks, so only j = 0 and j = 15 live "
            "(phases +1 and +-1, both real) and the forward day stays real: k and -k keep one mass; j = 15 gives "
            "j = 0's spectrum exactly: " + str({j: {k: v[k] for k in sorted(v)} for j, v in t.items()}) +
            "; three distinct values 15 tan(pi/5), 15 tan(2 pi/5), 15 sqrt10 but five masses, ratios "
            + str([round(x, 4) for x in (46.165253058 / 10.89813792, 47.434164903 / 46.165253058)]) +
            " against measured " + str([round(x, 2) for x in measured_ratios()]))

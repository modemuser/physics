"""The dictionary between ticks and charges (run 2956).

One row of whole numbers, a body's value g(t) = <v, a(t)> at each tick, and everything known of the body is read off it:

    hypercharge       Y  = -1/6  sum of g over the day's thirty ticks,
    weak charge       T3 = +-1/30 (even ticks less odd ticks),
    electric charge   Q  = -1/12 sum of g over the second loop's twenty-four ticks  =  T3 + Y,
    energy            E  = 30 (two-gon/2 + triangle/3 + pentagon/5 + n^2/900), n = 6 |Y| (four_polygons.py)
                         = sum of g^2 = 6|v|^2 - 6 Y^2 + 18 T3^2 + 4 b_3 = the size of the body's state of E9,
    momentum          p  = even g^2 less odd g^2 = -12 Y T3,
    mass              m^2 = E^2 - p^2 = 4 (even g^2)(odd g^2), pairs of ticks at right angles,
    generations       delta = (m/2E)^2, the chance of an even and then an odd tick (shared_turns.py).

The whole table, with the polygons, is in one_dictionary.py (run 2961).

The charges are sums of the ticks, energy and mass sums of their squares. None of these lines is a put-in: each names a
quantity, and that the names of one quantity agree is what is tested, on all roots and every body. E is in tick units;
the masses in GeV need the scale A, which is not given.
"""
from __future__ import annotations

import functools
from fractions import Fraction

import numpy as np

PUT_IN: tuple[str, ...] = ()
BORROWED_LAWS: tuple[str, ...] = ()
Vec = tuple[int, ...]


def _pt():
    from physics.observer.particles import pairs_of_ticks as PT
    return PT


def _f():
    from physics.observer.particles import one_formula as F
    return F


@functools.lru_cache(maxsize=None)
def _all() -> tuple[Vec, ...]:
    return tuple(tuple(int(x) for x in v) for v in _pt().tried())


def _loop(name: str, v: Vec) -> tuple[int, ...]:
    from physics.observer.particles import whole_body as WB
    return WB._values(name, v)


# ------------------------------------------------------------------------------------------------ the charges

def from_the_ticks(v: Vec) -> dict[str, Fraction]:
    g, h = _loop("day", v), _loop("second loop", v)
    return {"Y": Fraction(-sum(g), 6), "T3": Fraction(sum(g[::2]) - sum(g[1::2]), len(g)),
            "Q": Fraction(-sum(h), 12)}                                     # number: by whole_body's first counts


def off(charge: str) -> int:
    """on how many vectors the ticks' sum is not the charge; T3 up to one sign for all"""
    known = [dict(zip(("Y", "T3"), _f().charges(v))) for v in _all()]
    told = [k["T3"] + k["Y"] if charge == "Q" else k[charge] for k in known]
    read = [from_the_ticks(v)[charge] for v in _all()]
    signs = (1, -1) if charge == "T3" else (1,)
    return min(sum(sign * a != b for a, b in zip(read, told)) for sign in signs)


def q_is_t3_and_y() -> bool:
    """by the ticks alone"""
    read = [from_the_ticks(v) for v in _all()]
    return any(all(r["Q"] == sign * r["T3"] + r["Y"] for r in read) for sign in (1, -1))


# ------------------------------------------------------------------------------------------------ energy and mass

def energies() -> dict[str, np.ndarray]:
    from physics.observer.particles import by_the_clocks as BC
    from physics.observer.particles import four_polygons as FP
    from physics.observer.particles import ticks_on_the_coil as TC
    BM, F, vs = _pt()._bm(), _f(), _all()
    return {"ticks": np.array([sum(x * x for x in _loop("day", v)) for v in vs], dtype=float),
            "charges": np.array([float(F.energy_from_charges(v)) for v in vs]),
            "clocks": BC.energy_by_clocks(np.array(vs, dtype=float)),
            "frames": (np.abs(TC._on_the_frames(TC._frame())) ** 2).sum(axis=1),
            "matrix": np.array([float(BM._trace(BM.matrix(v))) for v in vs]),
            "polygons": np.array([float(FP.energy(v)) for v in vs])}


def masses_squared() -> dict[str, np.ndarray]:
    from physics.observer.particles import four_polygons as FP
    BM, F, vs = _pt()._bm(), _f(), _all()
    return {"energy and momentum": np.array([F.energy(v) ** 2 - F.momentum(v) ** 2 for v in vs], dtype=float),
            "pairs of ticks": np.array([4 * _pt().pairs(v) for v in vs], dtype=float),
            "charges": np.array([float(F.energy_from_charges(v) ** 2 - F.momentum_from_charges(v) ** 2) for v in vs]),
            "matrix": np.array([4 * float(BM._det(BM.matrix(v))) for v in vs]),
            "polygons": np.array([float(FP.energy(v) ** 2 - FP.momentum_squared(v)) for v in vs])}


def spread(said: dict[str, np.ndarray]) -> float:
    all_ways = np.array(list(said.values()))
    return float((all_ways.max(axis=0) - all_ways.min(axis=0)).max())

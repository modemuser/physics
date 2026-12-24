"""One dictionary: what everything is in terms of each other (run 2961).

A state is one row of whole numbers, its values g(t) at the thirty ticks of a frame. Every quantity can be said in the
ticks, in the polygons (four_polygons.py) or in the charges (ticks_and_charges.py):

    quantity     ticks                                   polygons                          charges
    n            |sum of g|                              30 x steady = n^2                 6 |Y|
    two-gon      by the sums over every 2nd tick         k (2 - k)/2, k = n mod 2          2 T3^2
    triangle     by the sums over every 3rd tick         k (3 - k)/3, k = n mod 3          b_3, colour's length
    pentagon     by the sums over every 5th tick         k (5 - k)/5, k = n mod 5          |v|^2 - 2 T3^2 - b_3 - 6 Y^2/5
    E            sum of g^2                              15 two + 10 tri + 6 pent + n^2/30    6|v|^2 - 6Y^2 + 18T3^2 + 4b_3
    p            even g^2 less odd g^2                   p^2 = 2 (two-gon) n^2             12 |Y T3|
    m^2          4 (even g^2)(odd g^2)                   E^2 - p^2                         (E + p)(E - p)
    v            (even less odd)/(even and odd)          p/E                               12 |Y T3|/E
    delta        (even g^2)(odd g^2)/E^2                 (1 - v^2)/4                       (1 - v^2)/4

A clock of p seen in the ticks: with S_j the sum of g over the ticks j, j + p, j + 2p, ..., the length is
(p/30)^2 sum S_j^2 - p n^2/900. On a root outside the day a polygon has the length its corner says; on others it is longer
by whole twos.

WHAT THE TABLE TEACHES.
1. MOMENTUM is weak charge times hypercharge. A right half feels no weak force, so it has none, and its mass is its energy.
   A left half has p = n.
2. DELTA IS A CLOCK'S RATE. m/E is the rate of a moving clock (Einstein 1905), and delta = (m/E)^2/4 = (1 - v^2)/4, with
   v = 1/3 for the electron's body, 1/51 for the down quark's, 1/7 for the up quark's.
3. A BODY'S NUMBER is that of its two halves together, n = 6 |Y_L + Y_R| = 6 |2 Q - T3|: 9, 1, 5.
4. A BODY IS the least state of its number and roots of the day's own at right angles to it, so the energies add:
   electron 27 = 15 + 12, a swap of generations; up quark 35 = 15 + 20, a gluon; down quark 51 = 19 + 12 + 20, both.
5. ENERGY AND MOMENTUM name a kind of root, but for one pair: the right up quark and a swap of generations are both
   (12, 0), and only the number, 4 against 0, tells them apart.

Lines 1 and 2 were known as the modem's u = p/E (one_formula.py, run 2901), the sums by twos, threes and fives from
four_clocks.py (run 2934).

The languages name one thing; that they agree is what is tested. The scale in GeV is in none of them.
"""
from __future__ import annotations

import collections
from fractions import Fraction

import numpy as np

from collections.abc import Mapping
from physics.observer.particles.mass_choices import mass_cache
from physics.observer.particles import four_polygons as FP
from physics.observer.particles import one_formula as OF
from physics.observer.particles import ticks_and_charges as TC

PUT_IN: tuple[str, ...] = ()
BORROWED_LAWS: tuple[str, ...] = ()
Vec = tuple[int, ...]
POLYGONS = {"two-gon": "weak", "triangle": "colour", "pentagon": "ring"}
QUANTITIES = ("number", *POLYGONS, "energy", "momentum squared", "mass squared", "speed squared", "delta")
QUARTER = Fraction(1, 4)                                  # number: the even and the odd ticks' shares of E are (1 +- v)/2


# ------------------------------------------------------------------------------------------------ the three languages

def in_ticks(v: Vec) -> dict[str, Fraction]:
    """from the thirty whole numbers g(t) alone"""
    g = TC._loop("day", v)
    n, day = abs(sum(g)), len(g)
    even, odd = (sum(x * x for x in side) for side in (g[::2], g[1::2]))
    said = {"number": Fraction(n), "energy": Fraction(even + odd), "momentum squared": Fraction((even - odd) ** 2),
            "mass squared": Fraction(4 * even * odd), "speed squared": Fraction((even - odd) ** 2, (even + odd) ** 2),
            "delta": Fraction(even * odd, (even + odd) ** 2)}
    for name, clock in POLYGONS.items():
        p = FP.CLOCKS[clock]
        rounds = sum(sum(g[j::p]) ** 2 for j in range(p))
        said[name] = Fraction(p * p * rounds - p * n * n, day * day)
    return said


def in_polygons(v: Vec) -> dict[str, Fraction]:
    """from the lengths on the three polygons and the steady part's number"""
    E, p2 = FP.energy(v), FP.momentum_squared(v)
    return {"number": Fraction(abs(FP._number(v))), **{name: FP._length_on(clock, v) for name, clock in POLYGONS.items()},
            "energy": E, "momentum squared": p2, "mass squared": E * E - p2, "speed squared": p2 / E ** 2,
            "delta": QUARTER * (1 - p2 / E ** 2)}


def in_charges(v: Vec) -> dict[str, Fraction]:
    """from hypercharge, weak charge, colour's length and the length of the whole"""
    Y, T3, b3, size = (Fraction(x) for x in OF.charges(v))
    E, p = OF.energy_from_charges(v), OF.momentum_from_charges(v)
    steady = 6 * Y * Y / FP.CLOCKS["ring"]                # number: n^2/30 with n = 6 Y
    return {"number": 6 * abs(Y), "two-gon": 2 * T3 * T3, "triangle": b3, "pentagon": size - 2 * T3 * T3 - b3 - steady,
            "energy": E, "momentum squared": p * p, "mass squared": (E + p) * (E - p), "speed squared": (p / E) ** 2,
            "delta": QUARTER * (1 - (p / E) ** 2)}


LANGUAGES = {"ticks": in_ticks, "polygons": in_polygons, "charges": in_charges}


def tried() -> int:
    return len(TC._all())


def disagreements() -> dict[str, int]:
    """quantity -> on how many roots and bodies the languages differ, where they do"""
    out: collections.Counter[str] = collections.Counter()
    for v in TC._all():
        said = [language(v) for language in LANGUAGES.values()]
        out.update(q for q in QUANTITIES if len({s[q] for s in said}) != 1)
    return dict(out)


# ------------------------------------------------------------------------------------------------ the table

NAMES = {1: "quark doublet", 2: "right down quark", 3: "lepton doublet", 4: "right up quark", 5: "X", 6: "right electron"}
OF_THE_DAY = {"pentagon": "generation swap", "triangle": "gluon", "two-gon": "W"}


def _name(v: Vec) -> str:
    """a root's: by its number, and with number nought by the one polygon it is on"""
    said = in_polygons(v)
    if said["number"]:
        return NAMES[int(said["number"])]
    (on,) = (name for name in POLYGONS if said[name])
    return OF_THE_DAY[on]


@mass_cache()
def _by_name() -> Mapping[str, tuple[Vec, ...]]:
    out: dict[str, list[Vec]] = collections.defaultdict(list)
    for r in FP._lm()._roots():
        out[_name(r)].append(r)
    return {name: tuple(rs) for name, rs in out.items()}


def table() -> dict[str, tuple]:
    """name -> (n, two-gon, triangle, pentagon, E, |p|, m^2, how many roots)"""
    out = {}
    for name, rs in _by_name().items():
        rows = {(*(in_polygons(r)[q] for q in ("number", *POLYGONS, "energy")), abs(OF.momentum(r)),
                 in_polygons(r)["mass squared"]) for r in rs}
        (row,) = rows
        out[name] = (*row, len(rs))
    return out


# ------------------------------------------------------------------------------------------------ what it teaches

def speeds_of_halves() -> dict[str, Fraction]:
    """p/E of the five kinds of matter"""
    rows = table()
    return {name: Fraction(rows[name][5]) / rows[name][4] for n, name in NAMES.items() if name != "X"}


def body_number(sector: str) -> int:
    return FP.body(sector)[0]


def speed(sector: str) -> Fraction:
    _, E, p = FP.body(sector)
    return Fraction(p, E)


def _bodies(sector: str) -> list[Vec]:
    return [tuple(int(x) for x in b) for b in TC._pt().own_bodies(sector)]


def _least_energy(n: int) -> Fraction:
    return FP._energy_of({clock: FP.length(n, p) for clock, p in FP.CLOCKS.items()}, n)


def _taken_off(v: Vec) -> tuple[Vec, tuple[str, ...]]:
    """take off roots of the day's own that stand at right angles to what is left, as long as there are any"""
    form, off = FP._lm()._tl()._form(), []
    for name in sorted(OF_THE_DAY.values()):
        for r in _by_name()[name]:
            rest = tuple(int(a - b) for a, b in zip(v, r))
            if not int(np.array(rest) @ form @ np.array(r)):
                v, off = rest, [*off, name]
                break
    return v, tuple(off)


def made_of(sector: str) -> tuple[int, tuple[str, ...]]:
    """(the energy of the least state of its number, the roots of the day's own beside it), one for all bodies of a sector"""
    found = set()
    for b in _bodies(sector):
        rest, off = _taken_off(b)
        E = FP.energy(rest)
        assert E == _least_energy(FP._number(b)) and FP.energy(b) == E + sum(table()[name][4] for name in off)
        found.add((int(E), off))
    (one,) = found
    return one


def same_energy_and_momentum() -> dict[tuple[int, int], tuple[str, ...]]:
    """(E, |p|) that more than one kind of root has"""
    kinds: dict[tuple[int, int], list[str]] = collections.defaultdict(list)
    for name, row in table().items():
        kinds[int(row[4]), int(row[5])].append(name)
    return {key: tuple(sorted(names)) for key, names in kinds.items() if len(names) > 1}


def report() -> str:
    lines = [f"{'':18}" + "".join(f"{h:>9}" for h in ("n", "two-gon", "triangle", "pentagon", "E", "p", "m^2", "roots"))]
    rows = sorted(table().items(), key=lambda item: item[1])
    lines += [f"{name:18}" + "".join(f"{str(x):>9}" for x in row) for name, row in rows]
    return "\n".join(lines)

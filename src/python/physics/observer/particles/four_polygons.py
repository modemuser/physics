"""Four polygons and one whole number: where energy, momentum and mass come from (run 2960).

The day has a clock of two, one of three, one of five and a part that stands still. A clock of p is a polygon of p
corners, and a state sits on k of them. The length of that is

    k (p - k)/p:    two-gon 1/2,    triangle 2/3,    pentagon 4/5 for one corner and 6/5 for a pair,

and the steady part's is n^2/30, n a whole number, six times the hypercharge.

ONE NUMBER. The corners are n's rests by two, three and five, k_p = n mod p. So n alone says what a state is:

    n    two-gon  triangle  pentagon  steady    E
    1    1/2      2/3       4/5        1/30    19    quark doublet
    2    0        2/3       6/5        4/30    14    right down quark
    3    1/2      0         6/5        9/30    15    lepton doublet, and the mirror that makes mass
    4    0        2/3       4/5       16/30    12    right up quark
    5    1/2      2/3       0         25/30    15    X
    6    0        0         4/5       36/30     6    right electron

Every row adds up to two, a root's length, and no other n does: from seven on it is four and more. So the mirrors
outside the day are of six kinds (least_moved.py).

ENERGY, MOMENTUM, MASS. In a frame of thirty ticks a clock of p goes round 30/p times, the steady part once. Counted so,

    E = 30 ( two-gon/2 + triangle/3 + pentagon/5 + steady/30 ),    p^2 = 2 (two-gon) n^2,    m^2 = E^2 - p^2,

on every root and body; beyond the shortest a polygon's length grows by whole twos. On a corner of the two-gon the
momentum is n itself: the electron's body has n = 9 and E = 27, the down quark's 1 and 51, the up quark's 5 and 35, and
delta = (E^2 - n^2)/4 E^2 = 2/9, 650/2601, 12/49.

THREE GENERATIONS. The mirror that makes mass has n = 3 and stands on a pair of the pentagon's corners. By itself it
joins the halves of the electrons and the down quarks on the other corners, 5 - 2 = 3 of them, whichever pair it is.
That is a second way to three, beside the charges that have to cancel (three_places.py). It is none for the up quarks:
the two it joins stand on its own two corners.
"""
from __future__ import annotations

import math
from fractions import Fraction

import numpy as np

from collections.abc import Mapping

from physics.observer.particles.mass_choices import mass_cache

PUT_IN: tuple[str, ...] = ()
BORROWED_LAWS: tuple[str, ...] = ()
Vec = tuple[int, ...]
CLOCKS = {"weak": 2, "colour": 3, "ring": 5}                                # number: the corners of the three polygons


def _lm():
    from physics.observer.particles import least_moved as LM
    return LM


def _ticks() -> int:
    """a frame: the three clocks are back together"""
    return math.lcm(*CLOCKS.values())


# ------------------------------------------------------------------------------------------------ by the number alone

def length(k: int, p: int) -> Fraction:
    """of a state on k corners of a p-gon"""
    k %= p
    return Fraction(k * (p - k), p)


def _shortest(n: int) -> Fraction:
    return sum((length(n, p) for p in CLOCKS.values()), Fraction(n * n, _ticks()))


def _energy_of(lengths: dict[str, Fraction], n: int) -> Fraction:
    """every polygon's length as often as its clock goes round, the steady part once"""
    return sum((Fraction(_ticks(), p) * lengths[name] for name, p in CLOCKS.items()), Fraction(n * n, _ticks()))


def numbers_of_length(size: int, up_to: int) -> tuple[int, ...]:
    return tuple(n for n in range(1, up_to + 1) if _shortest(n) == size)


def kinds_by_number() -> dict[int, str]:
    """in words, by the rests of n alone"""
    out = {}
    for n in numbers_of_length(2, 2 * _ticks()):
        on = {name: n % p for name, p in CLOCKS.items()}
        words = [word for name, word in (("weak", "a weak pair"), ("colour", "coloured")) if on[name]]
        if on["ring"]:
            words.append("on one corner" if on["ring"] in (1, CLOCKS["ring"] - 1) else "on a pair")
        out[n] = ", ".join(words)
    return out


# ------------------------------------------------------------------------------------------------ on states

@mass_cache()
def _polygon(name: str) -> tuple[np.ndarray, np.ndarray]:
    """a clock's simple roots, and p times the inverse of their form, whole numbers"""
    roots = np.array([r for k, r in _lm()._oe()._seven() if k == name], dtype=int)
    gram = roots @ _lm()._tl()._form() @ roots.T
    return roots, np.rint(CLOCKS[name] * np.linalg.inv(gram)).astype(int)


def _length_on(name: str, v: Vec) -> Fraction:
    """the length squared of v's part in a clock's directions"""
    roots, inverse = _polygon(name)
    met = roots @ _lm()._tl()._form() @ np.array(v)
    return Fraction(int(met @ inverse @ met), CLOCKS[name])


def _number(v: Vec) -> int:
    """six times the hypercharge, with its sign"""
    form, Y = _lm()._tl()._form(), _lm()._tl()._charge_vector("Y")
    n = 6 * sum((Fraction(int(c)) * y for c, y in zip(np.array(v) @ form, Y)), Fraction(0))
    assert n.denominator == 1
    return int(n)


def energy(v: Vec) -> Fraction:
    return _energy_of({name: _length_on(name, v) for name in CLOCKS}, _number(v))


def momentum_squared(v: Vec) -> Fraction:
    return 2 * _length_on("weak", v) * _number(v) ** 2


def roots_that_follow() -> tuple[int, int]:
    """(how many of the roots outside the day have the lengths and the energy their number says, how many there are)"""
    from physics.observer.particles import one_formula as F
    outside = [r for r in _lm()._roots() if _number(r)]
    follow = sum(all(_length_on(name, r) == length(_number(r), p) for name, p in CLOCKS.items())
                 and F.energy(r) == _energy_of({name: length(_number(r), p) for name, p in CLOCKS.items()}, _number(r))
                 for r in outside)
    return follow, len(outside)


def _all() -> tuple[Vec, ...]:
    from physics.observer.particles import ticks_and_charges as TC
    return TC._all()


def energy_off() -> int:
    """on how many roots and bodies the polygons do not give the ticks' energy"""
    from physics.observer.particles import one_formula as F
    return sum(energy(v) != F.energy(v) for v in _all())


def momentum_off() -> int:
    from physics.observer.particles import one_formula as F
    return sum(momentum_squared(v) != F.momentum(v) ** 2 for v in _all())


def body(sector: str) -> tuple[int, int, int]:
    """(n, E, the momentum's size)"""
    from physics.observer.particles import pairs_of_ticks as PT
    v = tuple(int(x) for x in PT.own_bodies(sector)[0])
    E, p2 = energy(v), momentum_squared(v)
    assert E.denominator == p2.denominator == 1
    return abs(_number(v)), int(E), math.isqrt(int(p2))


def delta(sector: str) -> Fraction:
    _, E, p = body(sector)
    return Fraction(E * E - p * p, 4 * E * E)


# ------------------------------------------------------------------------------------------------ three generations

@mass_cache()
def _corners() -> Mapping[Vec, frozenset[int]]:
    """which of the pentagon's corners a matter state or a mirror of the picked kind stands on"""
    form, (roots, inverse) = _lm()._tl()._form(), _polygon("ring")
    met = {r: roots @ form @ np.array(r) for r in _lm()._roots()}
    single = sorted({tuple(int(x) for x in met[r]) for r in met if _number(r) == 1})
    p, out = CLOCKS["ring"], {}
    for r, m in met.items():
        on = {int(np.array(c) @ inverse @ m) for c in single}               # p times the product with each corner
        if on == {0} or len(on) != 2:
            continue
        inside = max(on, key=abs)
        out[r] = frozenset(i for i, c in enumerate(single) if int(np.array(c) @ inverse @ m) == inside)
    assert len(single) == p
    return out


def mirrors_stand_on() -> set[int]:
    """how many corners, for the ten neutral mirrors of the picked kind"""
    return {len(_corners()[h]) for h in _lm()._neutral()}


def _colour_of(r: Vec) -> tuple[int, ...]:
    return tuple(int(x) for x in _polygon("colour")[0] @ _lm()._tl()._form() @ np.array(r))


def joined_alone(sector: str) -> list[tuple[int, bool]]:
    """for each of the ten mirrors by itself: (how many of the sector's left halves of a colour it takes to a right half, do
    they stand on no corner of the mirror's); every colour alike"""
    from physics.observer.particles import all_mirrors as AM
    LM = _lm()
    left = {"leptons": (-3, 1), "down": (1, Fraction(1, 3)), "up": (1, Fraction(2, 3))}[sector]     # number: n and |Q|
    here = [r for r in LM._left() if (_number(r), abs(AM._particle(r).charge)) == left]
    right, out = {LM._reflect(r, r) for r in LM._left()}, []
    for h in LM._neutral():
        joined = [(x, y) for x in here if (y := LM._reflect(x, h)) != x and y in right]
        counts = {sum(_colour_of(x) == c for x, _ in joined) for c in map(_colour_of, here)}
        (count,) = counts
        out.append((count, all(not _corners()[h] & (_corners()[x] | _corners()[y]) for x, y in joined)))
    return out

"""The boost without a loop: the part of a body along the charge's direction (run 2971).

FOUR SPACES at right angles are all eight directions of E8: the electric charge's one, the gluons' two, the four of the
swaps of generations, and one more. A body's part in the first is its CHARGE PART. On the second loop it is the steady
part, the same at every tick (steady_and_turning.py). The last two spaces together, five directions, hold what is left
of a body, its generation.

LENGTHS, squared, in E8's own form, as charge, colour, the others: electron 3, 0, 3; down quark 1/3, 8/3, 3; up quark
4/3, 8/3, 0. The electron's and the down quark's 3 is 14/5 along the swaps and 1/5 along the last direction.

THE BOOST is the electron's charge part over the body's own, k = 1, 3 and 3/2 for electron, down and up quark. All
charge parts lie on one line, so any loop that counts them gives this ratio, the day as well as the second loop, and
none is needed.

NO COMMON UNIT. For one unit of length squared the day counts 25/4 along the charge, 10 in colour and 25/4 in the
others, the second loop 8, 8 and 6. So a count of the one is no measure for the other; it changes no boost.
"""
from __future__ import annotations

from fractions import Fraction

import numpy as np
import sympy as sp

from collections.abc import Mapping
from physics.observer.particles.mass_choices import mass_cache
from physics.observer.particles import part_of_a_whole as PW
from physics.observer.particles import steady_and_turning as SAT

PUT_IN: tuple[str, ...] = ()
BORROWED_LAWS: tuple[str, ...] = ()
PARTS = ("charge", "colour", "others")                                  # others: the swaps' four directions and the last one
ELECTRON = "leptons"
SIZE = 8                                                                # number: E8's directions
Vec = tuple[int, ...]


def _fraction(x) -> Fraction:
    r = sp.Rational(x)
    return Fraction(int(r.p), int(r.q))


@mass_cache()
def _form() -> sp.ImmutableMatrix:
    from physics.observer.particles import least_moved as LM
    return sp.Matrix(np.array(LM._tl()._form(), dtype=int).tolist())


def _charge_line() -> sp.Matrix:
    """the vector whose product with any other is that one's electric charge"""
    from physics.observer.particles import ticks_and_charges as TC
    read = [TC.from_the_ticks(tuple(int(i == j) for j in range(SIZE)))["Q"] for i in range(SIZE)]
    return _form().LUsolve(sp.Matrix([sp.Rational(q.numerator, q.denominator) for q in map(Fraction, read)]))


def _independent(vectors) -> sp.Matrix:
    m = sp.Matrix([[int(x) for x in v] for v in vectors]).T
    return m[:, list(m.rref()[1])]


@mass_cache()
def _spaces() -> Mapping[str, sp.ImmutableMatrix]:
    """a basis of each of the four, as columns"""
    from physics.observer.particles import one_dictionary as OD
    kinds = OD._by_name()
    out = {"charge": _charge_line(), "colour": _independent(kinds["gluon"]),
           "swaps": _independent(kinds["generation swap"])}
    three = sp.Matrix.hstack(*out.values())
    out["last"] = sp.Matrix.hstack(*(three.T * _form()).nullspace())
    return out


@mass_cache()
def _projections() -> Mapping[str, sp.ImmutableMatrix]:
    out = {name: b * (b.T * _form() * b).inv() * b.T * _form() for name, b in _spaces().items()}
    out["others"] = out["swaps"] + out["last"]
    return out


@mass_cache()
def _loop(name: str) -> sp.ImmutableMatrix:
    """the loop's numbers as a matrix on a vector"""
    read = {"day": PW._day, "second loop": SAT._loop}[name]
    return sp.Matrix([[int(x) for x in read(tuple(int(i == j) for j in range(SIZE)))] for i in range(SIZE)]).T


def _bodies(sector: str) -> list[sp.Matrix]:
    return sorted({tuple(int(x) for x in np.sum(halves, axis=0)) for halves in PW._halves(sector)})


def _measure(how: str, v: sp.Matrix) -> Fraction:
    """length squared in the form, or a loop's squares"""
    if how == "form":
        return _fraction((v.T * _form() * v)[0])
    ticks = _loop(how) * v
    return _fraction(ticks.dot(ticks))


# ------------------------------------------------------------------------------------------------ the parts

def directions() -> dict[str, int]:
    return {name: b.shape[1] for name, b in _spaces().items()}


def at_right_angles() -> bool:
    spaces = list(_spaces().values())
    return all((a.T * _form() * b).is_zero_matrix for i, a in enumerate(spaces) for b in spaces[:i])


def lengths(sector: str) -> set[tuple[Fraction, ...]]:
    """squared, of a body's parts in the order of PARTS, over colours and generations"""
    return {tuple(_measure("form", _projections()[p] * sp.Matrix(b)) for p in PARTS) for b in _bodies(sector)}


def swaps_and_last(sector: str) -> set[tuple[Fraction, ...]]:
    """squared, of a body's part along the swaps of generations and along the last direction"""
    return {tuple(_measure("form", _projections()[p] * sp.Matrix(b)) for p in ("swaps", "last")) for b in _bodies(sector)}


def is_the_steady_part(sector: str) -> bool:
    """does the charge part give, tick by tick, the second loop's steady part"""
    return all([_fraction(x) for x in _loop("second loop") * _projections()["charge"] * sp.Matrix(b)]
               == list(SAT._parts(SAT._loop(b))[0]) for b in _bodies(sector))


# ------------------------------------------------------------------------------------------------ the comparison

def charge_part(sector: str, how: str = "form") -> Fraction:
    """squared, the same for all colours and generations"""
    (one,) = {_measure(how, _projections()["charge"] * sp.Matrix(b)) for b in _bodies(sector)}
    return one


def electron_over(how: str, sector: str) -> Fraction:
    return charge_part(ELECTRON, how) / charge_part(sector, how)


def over_the_electrons(sector: str) -> Fraction:
    """by length: the body's charge part over the electron's, 1/k"""
    square = 1 / electron_over("form", sector)
    root = Fraction(sp.integer_nthroot(square.numerator, 2)[0], sp.integer_nthroot(square.denominator, 2)[0])
    assert root ** 2 == square
    return root


def units(loop: str) -> dict[str, Fraction]:
    """a loop's squares for one unit of length squared, in each part the bodies have"""
    out: dict[str, set[Fraction]] = {}
    for sector in ("leptons", "down", "up"):
        for b in _bodies(sector):
            for p in PARTS:
                v = _projections()[p] * sp.Matrix(b)
                if not v.is_zero_matrix:
                    out.setdefault(p, set()).add(_measure(loop, v) / _measure("form", v))
    assert all(len(u) == 1 for u in out.values())
    return {p: next(iter(u)) for p, u in out.items()}

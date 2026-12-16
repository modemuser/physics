"""The copies' frame: the old labels (reading B, CRY-213), brought back as the observer's frame (run 2406).

The package's labels (physics.math.kind) are the tick's own frame: there the tick keeps every root's name over a day,
and a step of space (a carrier hop) changes it (CRY-NEW-194). The copies' frame is the mirror: a carrier takes a member
to its namesake in another copy with all labels kept (Lean CRY-254), and the tick changes the labels tick by tick
(CRY-961). An observer who moves and keeps the same particle reads in this frame (a reading).

    label(root)  ->  Label(kind, copy, colour, T3, Y, charge)

Colour is (p_1, p_3), the pairings with nodes 1 and 3; T3 = p_2/2; Y = c_5 - (5/6) c_4; charge = T3 + Y; the copy
(generation) is read from the node counts (c_6, c_7, c_8): copy 1 = (1,0,0), 2 = (1,1,0), 3 = (1,1,1), 4 = (-3,-2,-1),
antiparticles -k. Matter kinds come from the sixteen of copy 1 by five signs, carried to the other copies by their
carriers; 128 matter roots. The other 112 get a class name. Put in: the naming of the sixteen (a textbook naming, as in
physics.math.kind), the numbering of the copies. Restored from the module removed on 12 Dec (git a1ba8d73^).
"""
from __future__ import annotations

from collections.abc import Mapping
from dataclasses import dataclass
from fractions import Fraction
from functools import lru_cache

from physics.math import e8
from physics.cache import freeze
from physics.math.e8 import Root

COPYLAB: dict[int, tuple[int, int, int]] = {1: (1, 0, 0), 2: (1, 1, 0), 3: (1, 1, 1), 4: (-3, -2, -1)}


@dataclass(frozen=True)
class Label:
    kind: str
    copy: int | None
    colour: tuple[int, int]
    T3: Fraction
    Y: Fraction
    charge: Fraction


def _roots() -> list[Root]:
    return [tuple(int(x) for x in r) for r in e8.ROOTS]


def copy_of(r: Root) -> int | None:
    t = (r[5], r[6], r[7])
    for k, lab in COPYLAB.items():
        if t == lab:
            return k
        if t == -Root(lab):
            return -k
    return None


def _five_signs(v: Root) -> tuple[int, ...]:
    return (2 * v[0] - v[5], -2 * v[0] + 2 * v[2] - v[5], -2 * v[2] + 2 * v[3] - v[5],
            2 * v[1] - 2 * v[3] + 2 * v[4] - v[5], -2 * v[1] + 2 * v[4] - v[5])


def _name_of(plus: frozenset[int]) -> str:
    col = sorted(a for a in plus if a < 3)
    if len(plus) == 0:
        return "nu^c"
    if len(plus) == 2:
        if len(col) == 2:
            return "u^c"
        if len(col) == 1:
            return "u" if 3 in plus else "d"
        return "e^c"
    if len(col) == 2:
        return "d^c"
    return "nu" if 3 in plus else "e"


@lru_cache(maxsize=1)
def _matter_table() -> Mapping[Root, tuple[str, int]]:
    roots = _roots()
    copies = {k: [r for r in roots if copy_of(r) == k] for k in COPYLAB}
    carrier: dict[int, Root] = {}
    for j in (2, 3, 4):
        cand = [c for c in roots if all(Root(v) + c in set(copies[j]) for v in copies[1])]
        assert len(cand) == 1
        carrier[j] = cand[0]
    table: dict[Root, tuple[str, int]] = {}
    for v in copies[1]:
        name = _name_of(frozenset(i for i, s in enumerate(_five_signs(v)) if s == 1))
        for j in (1, 2, 3, 4):
            w = v if j == 1 else Root(v) + carrier[j]
            table[w] = (name, j)
            table[-Root(w)] = ("-" + name, -j)
    return freeze(table)


def label(root: Root) -> Label:
    """The copies' frame label of a root."""
    r = tuple(int(x) for x in root)
    p = tuple(int(x) for x in (e8.CARTAN @ __import__("numpy").asarray(r)))
    col, t2 = (p[0], p[2]), p[1]
    Y = Fraction(r[4]) - Fraction(5, 6) * Fraction(r[3])
    T3 = Fraction(t2, 2)
    m = _matter_table().get(r)
    if m:
        kind, cp = m
    else:
        cp = None
        if col == (0, 0) and t2 == 0 and Y == 0:
            kind = "room_carrier"
        elif col != (0, 0) and t2 == 0 and Y == 0:
            kind = "gluon"
        elif col == (0, 0) and abs(t2) == 2 and Y == 0:
            kind = "W"
        elif col == (0, 0) and abs(t2) == 1 and abs(Y) == Fraction(1, 2):
            kind = "Higgs-shaped"
        elif col != (0, 0) and abs(t2) == 1 and abs(Y) == Fraction(5, 6):
            kind = "leptoquark"
        else:
            kind = "other"
    return Label(kind, cp, col, T3, Y, T3 + Y)

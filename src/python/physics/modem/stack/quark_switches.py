"""The quarks' switches (run 2869).

As for the electron (modem.stack.both_hands): left frames of the quark doublet and right frames of the up-type or
down-type right-handed quark, of one charge (3Q = +2 or -1; electrons -3), joined where the difference b - a is a root.
Each frame read on the pentagon of family SO(10)s (modem.stack.axes_and_clocks.families_of: the families in whose
sixteens it lies, by place on the pentagon): two families make an edge or a diagonal, four make a corner (the one
missed).
Put in: nothing here.
"""
from __future__ import annotations

from collections import Counter

from physics.cache import tick_cache
from physics.modem.stack import halves_charge as h

PUT_IN: tuple[str, ...] = ()
BORROWED_LAWS: tuple[str, ...] = ()

# by three times the charge: the sort of the left frames and the sort of the right ones
SIDES = {-3: (h.S101_OFF, h.S202), 2: (h.S211, h.S220), -1: (h.S211, h.S110)}


def _frames(sort: str, c: int) -> tuple:
    q = h.charge_thrice()
    return tuple(r for r in h.of_sorts(sort) if h.product(q, r) == c)


@tick_cache()
def joins(charge: int) -> tuple:
    have = set(h.roots())
    left, right = SIDES[charge]
    return tuple((a, b) for a in _frames(left, charge) for b in _frames(right, charge) if tuple(y - x for x, y in zip(a, b)) in have)


def partners_per_left(charge: int) -> set[int]:
    return set(Counter(a for a, _ in joins(charge)).values())


def joining_sorts(charge: int) -> set[str]:
    return {h.sort_of(tuple(y - x for x, y in zip(a, b))) for a, b in joins(charge)}


def _piece(r) -> tuple:
    """a frame on the pentagon: ('corner', the missed place) for four families, ('edge' or 'diagonal', the two)"""
    from physics.modem.stack import axes_and_clocks as AC
    f = AC.families_of(r)
    if len(f) == 4:
        return ("corner", next(i for i in range(5) if i not in f))
    if len(f) == 2:
        return ("edge" if (f[0] - f[1]) % 5 in (1, 4) else "diagonal", f)
    return ("other", f)


def _relation(a, b) -> str:
    """how the right frame's piece sits against the left frame's"""
    pa, pb = _piece(a), _piece(b)
    if pa[0] == "corner" and pb[0] == "corner":
        d = (pa[1] - pb[1]) % 5
        return "neighbour corner" if d in (1, 4) else "far corner"
    if pa[0] == "corner":
        return f"{pb[0]} away from the corner" if pa[1] not in pb[1] else f"{pb[0]} through the corner"
    if pb[0] == "corner":
        tri = tuple(sorted(pa[1] + (pb[1],)))
        sides = sum(1 for i in range(3) for j in range(i + 1, 3) if (tri[i] - tri[j]) % 5 in (1, 4))
        return "corner, three in a row" if sides == 2 else "corner, spread"
    return "other"


def shape(charge: int) -> tuple:
    """(the left frames' pieces, the right frames' pieces, and per left frame the counted relations of its partners)"""
    left = Counter(_piece(a)[0] for a in {a for a, _ in joins(charge)})
    right = Counter(_piece(b)[0] for b in {b for _, b in joins(charge)})
    per = Counter()
    for a in {a for a, _ in joins(charge)}:
        rel = Counter(_relation(a, b) for x, b in joins(charge) if x == a)
        per[tuple(sorted(rel.items()))] += 1
    return (tuple(sorted(left.items())), tuple(sorted(right.items())), tuple(sorted(per)))


def why_not() -> str:
    return ("partners per left frame: electron 3, up 4, down 6; the electron's left frame is an edge or diagonal of the "
            "pentagon and its partner a corner (2 + 1 triangles); an up quark's left frame is a corner and its partners "
            "the other four corners (2 neighbours + 2 far); a down quark's left frame is a corner and its partners the "
            "pieces away from it (3 edges + 3 diagonals)")

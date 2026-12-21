"""The chord (run 2870).

The owner's picture: a chord {i, i+2} of the pentagon cuts it into the triangle {i, i+1, i+2} (apex i+1) and the
quadrilateral {i+2, i+3, i+4, i}, sharing the chord; the side {i+3, i+4} of the quadrilateral, far from the chord, runs
parallel to it. Read on the pentagon of family SO(10)s (places 0..4 in the tick's turn, modem.stack.axes_and_clocks):
an electron's frame is an edge or a diagonal (modem.stack.quark_switches._piece), its partner a corner; a down quark is
a corner, its partners edges and diagonals.
Put in: nothing here.
"""
from __future__ import annotations

from collections import Counter

PUT_IN: tuple[str, ...] = ()
BORROWED_LAWS: tuple[str, ...] = ()


def chord_start(pair) -> int:
    """the chord {i, i+2} as i"""
    p, q = pair
    return p if (q - p) % 5 == 2 else q


def apex(i: int) -> int:
    return (i + 1) % 5


def triangle(i: int) -> set[int]:
    return {i % 5, (i + 1) % 5, (i + 2) % 5}


def quadrilateral(i: int) -> set[int]:
    return {(i + 2) % 5, (i + 3) % 5, (i + 4) % 5, i % 5}


def chord_of_electron(a) -> int:
    """a diagonal electron's chord is itself; an edge electron {x, x+1} is the far side of the chord {x+2, x+4}"""
    from physics.modem.stack import quark_switches as Q
    kind, pair = Q._piece(a)
    if kind == "diagonal":
        return chord_start(pair)
    x = pair[0] if (pair[1] - pair[0]) % 5 == 1 else pair[1]
    return (x + 2) % 5


def electrons_by_chord() -> dict[int, list[str]]:
    from physics.modem.stack import both_hands as BH
    from physics.modem.stack import quark_switches as Q
    out: dict = {}
    for a in BH.left():
        out.setdefault(chord_of_electron(a), []).append(Q._piece(a)[0])
    return out


def _switches(a) -> dict[str, int]:
    """odd, ahead, behind -> the partner's corner"""
    from physics.modem.stack import axes_and_clocks as AC
    from physics.modem.stack import both_hands as BH
    from physics.modem.stack import handed_angle as HA
    return {HA.place(a, b): AC.right_corner(b) for b in BH.partners(a)}


def odd_switch_at_the_apex() -> bool:
    from physics.modem.stack import both_hands as BH
    return all(_switches(a)["odd"] == apex(chord_of_electron(a)) for a in BH.left())


def alike_pair_in_the_quadrilateral() -> bool:
    from physics.modem.stack import both_hands as BH
    from physics.modem.stack import quark_switches as Q
    for a in BH.left():
        i = chord_of_electron(a)
        s = _switches(a)
        pair = {s["ahead"], s["behind"]}
        want = {(i + 3) % 5, (i + 4) % 5} if Q._piece(a)[0] == "diagonal" else {i % 5, (i + 2) % 5}
        if pair != want:
            return False
    return True


def down_baskets() -> set[tuple]:
    from physics.modem.stack import quark_switches as Q
    out = set()
    lefts = {a for a, _ in Q.joins("down")}
    for a in lefts:
        m = Q._piece(a)[1]
        chords, edges = Counter(), Counter()
        for x, b in Q.joins("down"):
            if x != a:
                continue
            kind, pair = Q._piece(b)
            if kind == "diagonal":
                i = chord_start(pair)
                chords["apex" if apex(i) == m else "quadrilateral"] += 1
            else:
                lo = pair[0] if (pair[1] - pair[0]) % 5 == 1 else pair[1]
                edges["apex" if (lo + 3) % 5 == m else "neighbour"] += 1
        out.add(tuple(sorted(chords.items())))
        out.add(tuple(sorted(edges.items())))
    return out


def _reading(i: int, c: int) -> tuple:
    """what the chord's figure says of a corner: in the triangle, in the quadrilateral, a chord end, steps to the apex"""
    d = min((c - apex(i)) % 5, (apex(i) - c) % 5)
    return (c in triangle(i), c in quadrilateral(i), c in {i % 5, (i + 2) % 5}, d)


def chord_splits_the_pair() -> bool:
    from physics.modem.stack import both_hands as BH
    for a in BH.left():
        i = chord_of_electron(a)
        s = _switches(a)
        if _reading(i, s["ahead"]) == _reading(i, s["behind"]):
            return False
    return True


def why_not_split() -> str:
    return ("the chord's figure (triangle, quadrilateral, the chord's ends, steps to the apex) is kept by the mirror "
            "through the apex and the chord's middle, which swaps the two members of every alike pair: both read "
            "alike; the 1 is the triangle's apex, the 2 sit mirror to mirror in the quadrilateral")

"""Light's two states looked for in the map: the clock of two, the eight directions, the two halves (run 2839).

Three places where a pair of states could sit, each computed on E8's roots with the tick's own parts:

1. The clock of two. The tick carries the direction that reads charge, q (here always 3 q, a whole vector), to a
   partner q' and back at the next tick:

       <3q, 3q> = <3q', 3q'> = 12,   <3q, 3q'> = 3,   3q + 3q' = -b,   3q - 3q' = 3 u2,

   b the day vector (kept) and u2 the reversed vector. On the plane of the two the tick is the mirror in u2, so
   <q', r> = <q, s r> with s the reflection in u2: the partner reads the charge of a root's weak partner.

2. The eight directions the stack's null direction can carry, sorted by the tick's clocks: one kept, one reversed,
   two turned by a third, four turned by fifths. A direction's push on a root is its product with it.

3. Two halves: a root a at one level of the stack and its opposite at another. As a set of two (root, level) the
   pair has two orders when the levels differ, exchanged by a -> -a; over a day one order opens and the other closes.

Conventions: 3 q is two_fives.charge_vector_thrice(); levels are the stack's (modem.stack.levels). Nothing is put in.

Side: the modem (reads the machine's tick and E8; the kinds only to count).
"""
from __future__ import annotations

from fractions import Fraction
from functools import lru_cache
from typing import Iterable, Sequence

from physics.math import e8
from physics.modem import kind
from physics.modem.stack import levels, ring_five, still_five, two_fives

Vec = tuple
Half = tuple[tuple[int, ...], int]                       # (root, level on the stack)

GLUON, RING = (0, 2, 0), (0, 0, 0)


@lru_cache(maxsize=None)
def roots() -> tuple[tuple[int, ...], ...]:
    return tuple(tuple(int(x) for x in r) for r in e8.ROOTS)


def push(v: Sequence, r: Sequence) -> Fraction:
    """what a direction does to a root: its product with it"""
    return still_five._inner(v, r)


# ---- 1. the clock of two ----------------------------------------------------------------------------------------------

def charge_direction() -> tuple[int, ...]:
    """3 q: its product with a root is three times the root's charge"""
    return two_fives.charge_vector_thrice()


def partner() -> tuple[int, ...]:
    """3 q': the tick on 3 q (reads three times Y - T_3)"""
    return tuple(int(x) for x in ring_five.stepped(charge_direction()))


def weak_partner(r: Sequence) -> Vec:
    """the reflection in the reversed vector u2 on a vector: r - <r, u2> u2"""
    u2 = still_five.reversed_vector()
    c = still_five._inner(r, u2)
    return tuple(Fraction(x) - c * y for x, y in zip(r, u2))


def clock_lengths(v: Sequence) -> tuple[Fraction, Fraction, Fraction, Fraction]:
    """a vector's length^2 on the kept direction, the reversed one, the plane of thirds and the ring's four"""
    p1, p2, p3 = still_five.parts(v)
    ring = ring_five.ring_part(v)
    inner = still_five._inner
    return inner(p1, p1), inner(p2, p2), inner(p3, p3), inner(ring, ring)


# ---- 2. the eight directions ------------------------------------------------------------------------------------------

def rank(vectors: Iterable[Sequence]) -> int:
    """how many independent directions the vectors span"""
    import sympy as sp
    rows = [list(v) for v in vectors]
    return int(sp.Matrix(rows).rank()) if rows else 0


def directions_pushing_on_none_of(some_roots: Iterable[Sequence]) -> int:
    """how many independent directions of the eight have product 0 with every one of the given roots"""
    return 8 - rank(some_roots)


def reads_charge_alone(v: Sequence) -> bool:
    """the direction's push on every root is in proportion to the root's charge, and not all zero"""
    q = charge_direction()
    scale = still_five._inner(v, q)                      # v = c 3q gives <v, 3q> = 12 c
    return scale != 0 and all(12 * push(v, r) == scale * push(q, r) for r in roots())


def same_line(u: Sequence, v: Sequence) -> bool:
    """u and v are multiples of one another"""
    return rank([u, v]) < 2


def neutral_roots() -> list[tuple[int, ...]]:
    return [r for r in roots() if push(charge_direction(), r) == 0]


def roots_of_kind(k: tuple) -> list[tuple[int, ...]]:
    return [r for r in roots() if kind.particle(r).kind == k]


def other_direction_of_the_plane() -> tuple[int, ...]:
    """b + 5 u2: the direction of the plane of b and u2 at right angles to q"""
    b, u2 = still_five.day_vector(), still_five.reversed_vector()
    return tuple(int(x + 5 * y) for x, y in zip(b, u2))


# ---- 3. two halves ----------------------------------------------------------------------------------------------------

def opposite(r: Sequence[int]) -> tuple[int, ...]:
    return tuple(-int(x) for x in r)


def two_halves(a: Sequence[int], level: int, other_level: int) -> frozenset:
    """a at one level of the stack and its opposite at another, as a set of two halves"""
    return frozenset({(tuple(int(x) for x in a), level), (opposite(a), other_level)})


def exchanged(pair: frozenset) -> frozenset:
    """the mirror a -> -a on a pair: each half's root replaced by its opposite, the levels left"""
    return frozenset({(opposite(r), n) for r, n in pair})


def orders(a: Sequence[int], level: int, other_level: int) -> set:
    """every pair of halves on the line of a at these two levels"""
    return {two_halves(a, level, other_level), two_halves(a, other_level, level)}


def together(pair: frozenset) -> tuple[tuple[int, ...], int]:
    """the pair's sum: (the roots added, the levels added)"""
    return tuple(sum(x) for x in zip(*(r for r, _ in pair))), sum(n for _, n in pair)


def gap(pair: frozenset) -> int:
    """the higher half's level less the lower's"""
    low, high = sorted(n for _, n in pair)
    return high - low


def after_a_day(pair: frozenset) -> frozenset:
    """each half carried by thirty ticks: its level moved by levels.level_after_a_day"""
    return frozenset({(r, n + levels.level_after_a_day(r)) for r, n in pair})


def lower_less_upper(pair: frozenset) -> tuple[int, ...]:
    """the root of the half at the lower level less the root of the half above it (nothing at equal levels)"""
    (r1, n1), (r2, n2) = sorted(pair, key=lambda h: (h[1], h[0]))
    if n1 == n2:
        return (0,) * 8
    return tuple(x - y for x, y in zip(r1, r2))


def frames_of_the_charge_direction() -> tuple[tuple[int, ...], ...]:
    """the one set of three roots that add to 3 q (run 2834)"""
    (frames,) = two_fives.frames_adding_to(charge_direction(), 3)
    return frames


# ---- the candidates for light's two states ----------------------------------------------------------------------------

def candidates() -> dict[str, tuple[Vec, Vec]]:
    """every pair of states this run found in the map, each as the two directions it pushes with:
    the clock of two (q and its partner); the two signs of q; the two orders of the three pairs of halves on the
    frames of 3 q (as sums: nothing; as lower less upper: plus and minus 2 . 3 q)"""
    q, qp = charge_direction(), partner()
    frames = frames_of_the_charge_direction()
    up = [two_halves(a, 0, 1) for a in frames]
    down = [exchanged(p) for p in up]
    add = lambda vs: tuple(sum(x) for x in zip(*vs))
    return {
        "the clock of two": (q, qp),
        "the two signs": (q, opposite(q)),
        "the two orders, as sums": (add([together(p)[0] for p in up]), add([together(p)[0] for p in down])),
        "the two orders, lower less upper": (add([lower_less_upper(p) for p in up]),
                                             add([lower_less_upper(p) for p in down])),
    }


def is_two_states_of_light(pair: tuple[Vec, Vec]) -> bool:
    """two states that are not one line, both pushing on charge alone"""
    u, v = pair
    return reads_charge_alone(u) and reads_charge_alone(v) and not same_line(u, v)

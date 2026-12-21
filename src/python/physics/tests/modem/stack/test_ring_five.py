"""Every root on the ring's five places (run 2826; modem.stack.ring_five): the other half of the map of run 2816.

The tick keeps one direction of E8, flips one and turns a plane by a third: those four dimensions carry the links
(modem.stack.still_five). The other four it turns by fifths: the ring. This file states the ring's own map, the way
test_still_five states the links': five places, a root's whole coordinates on them, what the tick does there, and how
the two halves fit. No measured number is a target here: the run is the map.
"""
from __future__ import annotations

import sys
from collections import Counter
from fractions import Fraction

from physics.machine import tick
from physics.math import e8
from physics.modem import kind as P
from physics.modem.stack import ring_five as RF
from physics.modem.stack import still_five as S
from physics.observer.particles import composites as C
from physics.observer.particles import hand_pairing as H
from physics.tests.targets import run_module

ROOTS = [tuple(int(x) for x in r) for r in e8.ROOTS]


def test_the_ring_has_five_places_and_the_tick_steps_them_round() -> None:
    """Five vectors of the ring, the ring parts of the five right-handed charged leptons: each of length^2 4/5, any
    two with product -1/5, adding to nothing (a pentagon's corners in four dimensions), at right angles to all of
    the links' part. The tick carries place k to place k + 1."""
    p = RF.places()
    assert len(p) == 5 and all(sum(x) == 0 for x in zip(*p))
    for i in range(5):
        for j in range(5):
            assert S._inner(p[i], p[j]) == (Fraction(4, 5) if i == j else Fraction(-1, 5))
        assert all(not any(part) for part in S.parts(p[i]))
        assert RF.stepped(p[i]) == p[(i + 1) % 5]


def test_every_root_sits_on_whole_places_and_the_tick_moves_it_one_on() -> None:
    """A root's ring part is a whole sum of places, y = (y_0, .., y_4), fixed up to adding one to all five; taken
    with the least entry 0. One tick later every coordinate has moved one place on. The count of places, mod 5, is
    E8's grade by its two fives."""
    w = tick.tick_matrix()
    for r in ROOTS:
        y = RF.ring_of(r)
        assert min(y) == 0 and all(isinstance(v, int) for v in y)
        assert RF.ring_of(tuple(int(x) for x in w @ list(r))) == tuple(y[(k - 1) % 5] for k in range(5))
        assert (sum(y) - P.particle(r).grade) % 5 == 0, (r, y)


def test_the_two_halves_twenty_on_the_links_alone_twenty_on_the_ring_alone() -> None:
    """Of the 240 roots, 20 have no ring part (the W, the gluons and the twelve X-like: on the links alone) and 20 no
    link part (the neutral ring roots: one place up, one down, the moves between places). The other 200 are on both:
    50 each on one, two, three and four places. Every place holds ten roots alone, every pair of places five. A
    root on n places has ring length^2 n (5 - n)/5 and the rest of its 2 on the links."""
    shapes = Counter(tuple(sorted(RF.ring_of(r))) for r in ROOTS)
    assert shapes == {(0, 0, 0, 0, 0): 20, (0, 1, 1, 1, 2): 20, (0, 0, 0, 0, 1): 50, (0, 0, 0, 1, 1): 50,
                      (0, 0, 1, 1, 1): 50, (0, 1, 1, 1, 1): 50}
    for r in ROOTS:
        y = RF.ring_of(r)
        on_links = any(S.links_of(r))
        assert on_links == (tuple(sorted(y)) != (0, 1, 1, 1, 2))
        if max(y) == 1 or not any(y):
            n = sum(y)
            assert RF.ring_length_squared(r) == Fraction(n * (5 - n), 5)
    assert set(Counter(RF.ring_of(r) for r in ROOTS if sum(RF.ring_of(r)) == 1).values()) == {10}
    assert set(Counter(RF.ring_of(r) for r in ROOTS if sum(RF.ring_of(r)) == 2).values()) == {5}


def test_what_sits_on_how_many_places() -> None:
    """One place: a right-handed charged lepton, the up-type right-handed quarks and the left-handed quarks' ten
    (per place: 1 + 3 + 6). Two places: the conjugate lepton doublet and three quarks of charge -1/3 (per pair:
    2 + 3). Three and four places: their opposites. So a right-handed electron is one corner of the pentagon and a
    left-handed lepton three corners."""
    by_count = {n: Counter() for n in range(5)}
    for r in ROOTS:
        y = RF.ring_of(r)
        if max(y) <= 1:
            by_count[sum(y)][P.particle(r).kind] += 1
    assert by_count[1] == {(-2, 0, 2): 5, (-2, 1, 1): 30, (-2, 2, 0): 15}
    assert by_count[2] == {(1, 0, 1): 20, (1, 1, 0): 30}
    assert by_count[3] == {(-1, 0, 1): 20, (-1, 1, 0): 30}
    assert by_count[4] == {(2, 0, 2): 5, (2, 1, 1): 30, (2, 2, 0): 15}


def test_the_three_sectors_are_three_shapes_on_the_pentagon() -> None:
    """A left and a right root joined (hand_pairing.joined_pairs): the right root's places lie inside the left
    root's. Leptons: left on three places, right on one of them: two corners empty, two single, one double. Up type:
    left on four, right on one: one corner empty. Down type: left on four, right on two: one empty, two double."""
    shapes = {"leptons": ((3, 1), (0, 0, 1, 1, 2)), "up": ((4, 1), (0, 1, 1, 1, 2)), "down": ((4, 2), (0, 1, 1, 2, 2))}
    for sector, (counts, total) in shapes.items():
        for a, b in H.joined_pairs(sector):
            ya, yb = RF.ring_of(a), RF.ring_of(b)
            assert (sum(ya), sum(yb)) == counts and all(u >= v for u, v in zip(ya, yb))
            assert tuple(sorted(u + v for u, v in zip(ya, yb))) == total


# ------------------------------------------------------------------------------------------------ run 2827
# what the observer reads of the clocks: the energy

def test_the_energy_is_every_clocks_turns_a_day_times_the_length_on_it() -> None:
    """The energy the package reads off a vector (composites.energy_momentum: the day's squared bits) is, on every
    root and on every sum tried, E = 1 |part on the day vector|^2 + 15 |part on the reversed vector|^2
    + 10 |part in the plane of thirds|^2 + 6 |part in the ring|^2: each clock's part weighed by how often the clock
    turns in a day of thirty ticks (30/2, 30/3, 30/5; the day itself once)."""
    assert RF.TURNS_A_DAY == {"day": 1, "two": 15, "three": 10, "five": 6}
    assert all(n == 30 // period for n, period in ((15, 2), (10, 3), (6, 5)))
    for r in ROOTS:
        assert RF.energy_by_clocks(r) == C.energy_momentum(C.sides(r))[0], r
    for sector in ("leptons", "up", "down"):
        for a, b in H.joined_pairs(sector):
            v = C.vsum((a, b))
            assert RF.energy_by_clocks(v) == C.energy_momentum(C.sides(v))[0]


def test_the_energy_in_the_observers_numbers() -> None:
    """The same in what the observer reads: E = (6/5) Y^2 + 30 T_3^2 + 10 |colour|^2 + (6/5) n (5 - n) for a root on
    n corners of the pentagon (n counted up to 4; the twenty neutral ring roots have 12, all of it the ring's).
    A right-handed charged lepton: 6/5 + 24/5 = 6; a left-handed lepton: 3/10 + 15/2 + 36/5 = 15; the W: 30, all of
    it the clock of two; a gluon: 20, all of it the clock of three."""
    for r in ROOTS:
        p, y = P.particle(r), RF.ring_of(r)
        colour = S.parts(r)[2]
        n = sum(y) if max(y) <= 1 else None
        ring = Fraction(6 * n * (5 - n), 5) if n is not None else 6 * RF.ring_length_squared(r)
        assert RF.energy_by_clocks(r) == Fraction(6, 5) * p.Y ** 2 + 30 * p.T3 ** 2 + 10 * S._inner(colour, colour) + ring
    shares = {kind: RF.energy_shares(next(r for r in ROOTS if P.particle(r).kind == kind))
              for kind in ((-2, 0, 2), (0, 0, 2), (0, 2, 0), (0, 0, 0))}
    assert shares[(-2, 0, 2)] == {"day": Fraction(6, 5), "two": 0, "three": 0, "five": Fraction(24, 5)}
    assert shares[(0, 0, 2)] == {"day": 0, "two": 30, "three": 0, "five": 0}
    assert shares[(0, 2, 0)] == {"day": 0, "two": 0, "three": 20, "five": 0}
    assert shares[(0, 0, 0)] == {"day": 0, "two": 0, "three": 0, "five": 12}


def test_the_energy_counts_corners_and_does_not_see_which() -> None:
    """The ring is two planes, in one the five places are a pentagon's corners in order, in the other a pentagram's;
    the tick turns the one by a fifth and the other by two fifths, and the energy weighs both alike (6). So two
    corners side by side and two corners across weigh the same: the energy reads how many corners a frame is on, not
    which. What the tick keeps and the energy does not see: whether two corners are neighbours (5 pairs) or across
    (5 pairs), and for a move between corners whether it is one step or two."""
    pairs = Counter()
    for r in ROOTS:
        y = RF.ring_of(r)
        if tuple(sorted(y)) == (0, 0, 0, 1, 1):
            i, j = (k for k in range(5) if y[k])
            pairs[(P.particle(r).kind, "neighbours" if (j - i) % 5 in (1, 4) else "across", RF.energy_by_clocks(r))] += 1
    assert pairs == {((1, 0, 1), "neighbours", 15): 10, ((1, 0, 1), "across", 15): 10,
                     ((1, 1, 0), "neighbours", 14): 15, ((1, 1, 0), "across", 14): 15}
    steps = Counter()
    for r in ROOTS:
        y = RF.ring_of(r)
        if tuple(sorted(y)) == (0, 1, 1, 1, 2):
            steps[(y.index(2) - y.index(0)) % 5, RF.energy_by_clocks(r)] += 1
    assert steps == {(1, 12): 5, (2, 12): 5, (3, 12): 5, (4, 12): 5}


def main() -> int:
    return run_module(globals())


if __name__ == "__main__":
    sys.exit(main())

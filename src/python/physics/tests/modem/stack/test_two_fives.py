"""Two pentagons and the photon's direction (run 2834; modem.stack.two_fives).

The links' side is a five of its own: three colour places and two weak places. A root of E8 is a shape on that
first five and a shape on the second (the corners of run 2826), and only pairs that click are roots. The photon is
pinned by what it pushes on: charge alone. Targets are established observation, without a number.
"""
from __future__ import annotations

import sys
from collections import Counter
from fractions import Fraction
from itertools import combinations

from physics.machine import tick
from physics.math import e8
from physics.modem import kind as P
from physics.modem.stack import ring_five as RF
from physics.modem.stack import still_five as S
from physics.modem.stack import two_fives as TF
from physics.tests.targets import expected_failure, run_module

ROOTS = [tuple(int(x) for x in r) for r in e8.ROOTS]
GLUON, W_BOSON, TWELVE = (0, 2, 0), (0, 0, 2), (0, 1, 1)
sub = lambda a, b: tuple(x - y for x, y in zip(a, b))


def _charge(r) -> Fraction:
    a = RF.address(r)
    return Fraction(-(a[0] + a[1] + a[2]), 3) - a[3]


# ---- two pentagons ----------------------------------------------------------------------------------------------------

def test_the_first_five_three_colour_places_and_two_weak() -> None:
    """Five vectors on the links' side with <q, q> = 4/5, <q, q'> = -1/5, adding to nothing, as the corners of the
    second five. The twenty roots that live on the links alone are the moves between them: the six gluons between
    two colour places, the W's two between the two weak places, the X-like twelve between a colour place and a
    weak one."""
    q = TF.first_places()
    assert all(S._inner(q[i], q[j]) == (Fraction(4, 5) if i == j else Fraction(-1, 5)) for i in range(5) for j in range(5))
    assert all(sum(x) == 0 for x in zip(*q))
    moves = {tuple(int(x) for x in sub(q[i], q[j])): (i, j) for i in range(5) for j in range(5) if i != j}
    kinds = Counter()
    for v, (i, j) in moves.items():
        kinds[(P.particle(v).kind, (i < 3) + (j < 3))] += 1
    assert kinds == {(GLUON, 2): 6, (W_BOSON, 0): 2, (TWELVE, 1): 12}


def test_a_root_is_a_shape_on_each_five_and_the_two_must_click() -> None:
    """Every root is on n whole places of the first five and m of the second. Either it is a move on one five and
    nothing on the other (20 and 20), or m = 3 n modulo five: (n, m) = (1, 3), (2, 1), (3, 4), (4, 2), fifty roots
    each. A shape on one five with nothing on the other is no particle."""
    counts = Counter((sum(TF.first_of(r)) % 5, sum(RF.ring_of(r)) % 5) for r in ROOTS)
    assert counts == {(0, 0): 40, (1, 3): 50, (2, 1): 50, (3, 4): 50, (4, 2): 50}
    assert Counter((any(TF.first_of(r)), any(RF.ring_of(r))) for r in ROOTS) == {
        (True, False): 20, (False, True): 20, (True, True): 200}


def test_every_pair_of_shapes_that_clicks_is_a_root_exactly_once() -> None:
    """For each of the four clicks, every choice of n places among the first five with every choice of m among the
    second is one root: 5 x 10 = 50 each time, 200 in all. With the two times twenty moves: the 240."""
    seen = Counter((TF.first_of(r), RF.ring_of(r)) for r in ROOTS if any(TF.first_of(r)) and any(RF.ring_of(r)))
    assert set(seen.values()) == {1}
    expected = set()
    for n, m in ((1, 3), (2, 1), (3, 4), (4, 2)):
        for a in combinations(range(5), n):
            for b in combinations(range(5), m):
                expected.add((tuple(int(i in a) for i in range(5)), tuple(int(i in b) for i in range(5))))
    assert set(seen) == expected and len(expected) == 200


def test_what_sits_on_which_shape() -> None:
    """Two places of the first five and one corner of the second: both weak places a right-handed charged lepton,
    two colour places an up-type right-handed quark, one of each a quark doublet. One place of the first and three
    corners: a weak place a lepton doublet, a colour place a down-type right-handed quark. (Three and four places:
    their opposites.)"""
    found = Counter()
    for r in ROOTS:
        f = TF.first_of(r)
        if sum(f) in (1, 2) and any(RF.ring_of(r)):
            found[(sum(f), sum(f[:3]), abs(P.particle(r).kind[0]), P.particle(r).kind[1:])] += 1
    assert found == {(2, 0, 2, (0, 2)): 5, (2, 2, 2, (2, 0)): 15, (2, 1, 2, (1, 1)): 30,
                     (1, 0, 1, (0, 1)): 20, (1, 1, 1, (1, 0)): 30}


# ---- the photon's direction ---------------------------------------------------------------------------------------------

def test_target_what_light_pushes_on_is_charge_alone() -> None:
    """Target (established: light couples to electric charge and to nothing else): one vector whose product with
    every root is three times its charge. On the links it is (-1, -1, -1, -3); on the corners -3 on each of the
    five: the pentagon evenly, so it does not tell the corners apart."""
    q3 = TF.charge_vector_thrice()
    assert all(e8.inner(q3, r) == 3 * _charge(r) for r in ROOTS)
    assert RF.address(q3) == (-1, -1, -1, -3, -3, -3, -3, -3, -3) and e8.inner(q3, q3) == 12


def test_a_neutral_ring_root_pushes_on_the_corners_and_not_on_charge() -> None:
    """The two half-lights of run 2833 that add to a ring root: its product with a root is that root's number on
    one corner less its number on another. It pushes on twelve neutral roots and leaves charged ones alone: it is
    what changes a corner, not light."""
    corners = RF.corners()
    move = sub(corners[1], corners[0])
    pushed = Counter()
    for r in ROOTS:
        a = RF.address(r)
        assert e8.inner(move, r) == a[5] - a[4]
        pushed[(_charge(r) == 0, e8.inner(move, r) != 0)] += 1
    assert pushed[(True, True)] > 0 and pushed[(False, False)] > 0


def test_the_tick_swaps_charge_with_its_partner() -> None:
    """The tick carries the charge direction to the one that reads Y - T_3 and back at the next tick: the two
    directions of run 2824 (one charged, one neutral), as vectors of E8."""
    w = tick.tick_matrix()
    once = tuple(int(x) for x in S._apply(w, TF.charge_vector_thrice()))
    twice = tuple(int(x) for x in S._apply(w, once))
    for r in ROOTS:
        a = RF.address(r)
        assert e8.inner(once, r) == 3 * (Fraction(-sum(a[4:]), 6) + Fraction(a[3], 2))
    assert twice == TF.charge_vector_thrice()


def test_the_charge_direction_is_three_of_the_twelve_one_of_each_colour() -> None:
    """Found, not looked for: the vector that reads charge is the sum of three roots in exactly one way: three of
    the X-like twelve, one on each colour place, all to the same weak place. No two roots add to it."""
    ways = TF.frames_adding_to(TF.charge_vector_thrice(), 3)
    assert len(ways) == 1 and TF.frames_adding_to(TF.charge_vector_thrice(), 2) == []
    assert all(P.particle(r).kind == TWELVE for r in ways[0])
    assert sorted(TF.first_of(r)[:3].index(min(TF.first_of(r)[:3])) if sum(TF.first_of(r)[:3]) == 2
                  else TF.first_of(r)[:3].index(max(TF.first_of(r)[:3])) for r in ways[0]) == [0, 1, 2]


def _photon_frames() -> str:
    return ("no two frames add to the direction that reads charge (length^2 12; two roots reach 8); a frame and its "
            "own opposite add to nothing; two half-lights add to a ring root, which pushes on the corners")


@expected_failure(_photon_frames)
def test_target_light_is_two_frames_whose_sum_pushes_on_charge_alone() -> None:
    """Target (the owner's picture: one light frame is half a light, a photon is two): two frames of the map whose
    sum has a product with every root in proportion to its charge, not all zero."""
    q3 = TF.charge_vector_thrice()
    for i, a in enumerate(ROOTS):
        for b in ROOTS[i:]:
            s = tuple(x + y for x, y in zip(a, b))
            if any(s) and 12 * e8.inner(s, s) == e8.inner(s, q3) ** 2:
                return
    raise AssertionError(_photon_frames())


def main() -> int:
    return run_module(globals())


if __name__ == "__main__":
    sys.exit(main())

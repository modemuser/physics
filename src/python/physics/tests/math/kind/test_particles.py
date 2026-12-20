"""Tests for physics.math.kind: the two weights reproduce the tick's frame, the counts, charges and the drift.

Since 18 Dec (math reads nothing of physics, tests/test_sides.py) the tests of this chapter that read the modem or the
observer stand in tests/modem/test_particles_modem.py and tests/observer/particles/test_particles_observer.py; here
stays what is math alone.
"""
from __future__ import annotations

import sys
from collections import Counter

from physics.math import kind as P
from physics.math.e8 import ROOTS
from physics.tests.targets import run_module


def test_pauli_by_structure() -> None:
    """Run 2319: every root with a hand occupies five modes at most once each (its weight's representative in {0,1}^5);
    left = 2 or 4 modes, right = 1 or 3: hand = (-1)^N. Two roots in the same mode state (same occupation, same hand,
    at any ring places) never add to a root: no meeting puts two in one state. (Occupations are representatives
    modulo (1,1,1,1,1): overlapping representatives, as Q + d^c -> Lbar, are not a double occupation.)"""
    from collections import Counter
    from physics.math import kind as P
    from physics.math.e8 import ROOTS
    from physics.math.kind import invariants as I
    ps = [p for p in P.all_particles() if p.hand != 0]
    for p in ps:
        I.check_pauli(p)
    assert Counter(sum(I.occupation(p)) for p in ps if p.hand == 1) == {2: 50, 4: 50}
    assert Counter(sum(I.occupation(p)) for p in ps if p.hand == -1) == {1: 50, 3: 50}
    rootset = set(ROOTS)
    for a in ps:
        for b in ps:
            if a is not b and a.hand == b.hand and I.occupation(a) == I.occupation(b):
                assert tuple(x + y for x, y in zip(a.root, b.root)) not in rootset


def test_statistics_is_not_a_grading_of_the_bracket() -> None:
    """Run 2322: no nonzero Z2 grading g(a) = <c, a> mod 2 of E8's roots is even on all 40 handless roots (gluons, W, X,
    ring), so none makes the fermions odd: the handless roots span A4 + A4, of odd index 5 in E8. The hand is a Z5
    grading; the swap sign cannot come from it alone."""
    import itertools
    roots = [P.particle(r) for r in ROOTS]
    for c in itertools.product((0, 1), repeat=8):
        if any(c):
            g = [sum(ci * ai for ci, ai in zip(c, p.root)) % 2 for p in roots]
            assert any(gi for gi, p in zip(g, roots) if p.hand == 0)


# ---------------------------------------------------------------- the frames follow the order they are given (run 2796)

_ORDERS = ((4, 2, 3, 5, 1, 6, 7, 8, 0), (0, 1, 2, 3, 4, 5, 6, 7, 8), (8, 7, 6, 5, 4, 3, 2, 1, 0))


def test_the_written_frames_are_the_frames_of_the_order_they_were_written_in() -> None:
    """CS5 and CSB5 as written are frames(WRITTEN_ORDER), and a root's particle with no order given is its particle
    in that order: the default results stay what they were"""
    assert P.WRITTEN_ORDER == _ORDERS[0] and P.frames(P.WRITTEN_ORDER) == (P.CS5, P.CSB5)
    assert all(P.particle(r) == P.particle(r, P.WRITTEN_ORDER) for r in ROOTS)


def test_the_frames_charges_are_what_the_given_orders_tick_reads() -> None:
    """Run 2796 (the pair reflection_order + ring_place_set_aside): the weights read off the frames of an order give
    the charges that order's own tick reads off its thirty bits, Y = -(E + O)/6, T3 = (E - O)/30, Q = T3 + Y
    (math.e8.orders.reading), on all 240 roots: in the written order, in (0, 1, .., 8) and in (8, 7, .., 0)"""
    from physics.math.e8 import orders as O
    for o in _ORDERS:
        for r in ROOTS:
            p, x = P.particle(r, o), O.reading(r, o)
            assert (p.Y, p.T3, p.charge) == (x.hypercharge, x.weak_isospin, x.charge), (o, r)


def test_the_frames_kinds_are_the_given_orders_own_kinds() -> None:
    """the kind read off the frames of an order is the kind the order's own tick names the root by (Y, |T3|, colour:
    orders.order_kinds, no carrying by g), root by root, and the ring weights are a 10's place or a 5b's pair"""
    from physics.math.e8 import orders as O
    for o in _ORDERS:
        assert tuple(P.particle(r, o).kind for r in ROOTS) == O.order_kinds(o), o
        assert Counter(p.kind for p in P.all_particles(o)) == Counter(p.kind for p in P.all_particles())
        assert Counter(p.places for p in P.all_particles(o)) == Counter(p.places for p in P.all_particles())


def test_conjugate_and_b_minus_l_follow_the_order() -> None:
    """a root's conjugate is its negation's particle in the same order; B - L (a Cartan charge on the families that
    leave out a ring place) is linear in the root in every order's frames, with the same values counted"""
    for o in _ORDERS:
        ps = P.all_particles(o)
        assert all(p.conjugate() == P.particle(tuple(-x for x in p.root), o) for p in ps)
        for k0 in range(5):
            assert Counter(P.b_minus_l(p, k0, o) for p in ps) == Counter(P.b_minus_l(p, k0) for p in P.all_particles())


def main() -> int:
    return run_module(globals())


if __name__ == "__main__":
    sys.exit(main())

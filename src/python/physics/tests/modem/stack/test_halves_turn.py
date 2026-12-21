"""Light's two states looked for in the map (run 2839).

Established: light has exactly two polarisations (two helicities), not one and not three, and a mirror turns one
into the other. Three places in the map are asked for the pair: the clock of two (the tick swaps the direction that
reads charge with a partner), the eight directions the stack's null direction can carry (CRY-1930), and the two
halves of a light (a root at one level, its opposite at another). Targets are established observation, without a
number.
"""
from __future__ import annotations

import sys
from collections import Counter
from fractions import Fraction

from physics.modem import kind as P
from physics.modem.stack import halves_turn as HT
from physics.modem.stack import levels
from physics.modem.stack import ring_five as RF
from physics.modem.stack import still_five as SF
from physics.tests.targets import expected_failure, run_module

ROOTS = HT.roots()


def test_the_tick_swaps_the_charge_direction_with_a_partner_a_quarter_off() -> None:
    """With 3q the whole vector reading three times the charge and 3q' the tick on it: the tick on 3q' is 3q again
    (period two); <3q, 3q> = <3q', 3q'> = 12 and <3q, 3q'> = 3, so the cosine between the two is 1/4 = 1 - 2 (3/8);
    their sum is minus the day vector (the direction the tick keeps) and their difference three times u2 (the one
    it reverses). The two are not at right angles."""
    q, qp = HT.charge_direction(), HT.partner()
    assert tuple(int(x) for x in RF.stepped(qp)) == q and qp != q
    assert (SF._inner(q, q), SF._inner(q, qp), SF._inner(qp, qp)) == (12, 3, 12)
    assert SF._inner(q, qp) / SF._inner(q, q) == Fraction(1, 4) == 1 - 2 * Fraction(3, 8)
    assert tuple(x + y for x, y in zip(q, qp)) == tuple(-x for x in SF.day_vector())
    assert tuple(x - y for x, y in zip(q, qp)) == tuple(3 * x for x in SF.reversed_vector())
    assert HT.clock_lengths(q) == HT.clock_lengths(qp) == (Fraction(15, 2), Fraction(9, 2), 0, 0)


def test_the_partner_reads_the_charge_of_the_weak_partner() -> None:
    """On every root r, <q', r> = <q, s r>, s the reflection in u2: the partner reads the charge the root's weak
    partner has. It agrees with the charge on 126 roots and differs on 114. It pushes on 20 roots without charge
    (the neutral members of the lepton doublets) and on none of 20 with charge (their charged members): it does
    not push on charge alone."""
    q, qp = HT.charge_direction(), HT.partner()
    assert all(HT.push(qp, r) == HT.push(q, HT.weak_partner(r)) for r in ROOTS)
    assert Counter(HT.push(qp, r) == HT.push(q, r) for r in ROOTS) == {True: 126, False: 114}
    dark_pushed = Counter(P.particle(r).kind for r in ROOTS if HT.push(q, r) == 0 and HT.push(qp, r) != 0)
    charged_left = Counter(P.particle(r).kind for r in ROOTS if HT.push(q, r) != 0 and HT.push(qp, r) == 0)
    assert dark_pushed == charged_left == {(1, 0, 1): 10, (-1, 0, 1): 10}
    assert not HT.reads_charge_alone(qp) and HT.reads_charge_alone(q)


def test_of_the_eight_directions_only_the_kept_and_the_reversed_push_on_charge() -> None:
    """The eight directions by the tick's clocks: one kept (b), one reversed (u2), two turned by a third, four by
    fifths. The charge direction has nothing in the last six (its length^2 there is 0), so every direction of the
    plane of thirds and of the ring has product 0 with q: of the eight, two see charge at all."""
    q = HT.charge_direction()
    b, u2, thirds = SF._still()
    assert SF._inner(b, q) != 0 and SF._inner(u2, q) != 0
    assert HT.rank(thirds) == 2 and HT.rank(RF.places()) == 4
    assert all(SF._inner(w, q) == 0 for w in thirds) and all(SF._inner(p, q) == 0 for p in RF.places())
    assert HT.rank([b, u2, *thirds, *RF.places()]) == 8


def test_one_direction_pushes_on_charge_alone_and_two_on_nothing_of_colour_or_the_corners() -> None:
    """The 46 roots without charge span seven of the eight directions: a direction that pushes on nothing without
    charge is q's line, ONE direction. Asked only to push on no gluon (6 roots, 2 directions) and no neutral ring
    root (20 roots, 4 directions), TWO are left: the plane of b and u2. Its second direction, b + 5 u2 at right
    angles to q, pushes on the 20 neutral members of the lepton doublets."""
    assert len(HT.neutral_roots()) == 46 and HT.directions_pushing_on_none_of(HT.neutral_roots()) == 1
    gluons, ring = HT.roots_of_kind(HT.GLUON), HT.roots_of_kind(HT.RING)
    assert (len(gluons), HT.rank(gluons), len(ring), HT.rank(ring)) == (6, 2, 20, 4)
    assert HT.directions_pushing_on_none_of(gluons + ring) == 2
    z, q = HT.other_direction_of_the_plane(), HT.charge_direction()
    assert SF._inner(z, q) == 0 and SF._inner(z, z) == 80
    assert all(HT.push(z, r) == 0 for r in gluons + ring) and not HT.reads_charge_alone(z)
    assert Counter(P.particle(r).kind for r in HT.neutral_roots() if HT.push(z, r) != 0) == {(1, 0, 1): 10,
                                                                                           (-1, 0, 1): 10}


def test_two_halves_apart_have_exactly_two_orders_and_together_one() -> None:
    """A root and its opposite at two different levels of the stack: exactly two pairs, the root below or the root
    above, turned into each other by a -> -a with the levels left. At one level: one pair, which the mirror
    leaves. Both orders add to the same thing: no root, the levels' sum (CRY-1930's k steps of the null
    direction)."""
    for a in ROOTS:
        for m, n in ((0, 1), (0, 7), (-3, 4)):
            both = HT.orders(a, m, n)
            first, second = HT.two_halves(a, m, n), HT.two_halves(a, n, m)
            assert len(both) == 2 and HT.exchanged(first) == second and HT.exchanged(second) == first
            assert HT.together(first) == HT.together(second) == ((0,) * 8, m + n)
        assert len(HT.orders(a, 2, 2)) == 1 and HT.exchanged(HT.two_halves(a, 2, 2)) == HT.two_halves(a, 2, 2)


def test_of_the_two_orders_one_opens_and_one_closes() -> None:
    """Over a day a half moves along the stack by its time part and its opposite as far the other way, so the two
    levels' sum is kept and the distance between the halves changes by twice the time part: one order opens, the
    exchanged one closes by the same count. Halves 0 levels a day apart further: 28 roots (the W, the gluons, the
    neutral ring roots: they keep any distance); 2: 60, 4: 60, 6: 40, 8: 30, 10: 12, 12: 10."""
    drift = Counter()
    for a in ROOTS:
        move = levels.level_after_a_day(a)
        far = HT.two_halves(a, 0, 100)
        assert HT.together(HT.after_a_day(far)) == HT.together(far)
        assert HT.gap(HT.after_a_day(far)) - 100 == -2 * move
        assert HT.gap(HT.after_a_day(HT.exchanged(far))) - 100 == 2 * move
        drift[abs(2 * move)] += 1
    assert drift == {0: 28, 2: 60, 4: 60, 6: 40, 8: 30, 10: 12, 12: 10}


def test_the_halves_on_the_charge_direction_are_one_line_with_two_signs() -> None:
    """No root lies on q's line, so no single pair of halves has the charge direction. The one set of three roots
    adding to 3q (three of the X-like twelve) as three pairs of halves, all in one order: the sums push on nothing;
    lower less upper is 2 . 3q in one order and -2 . 3q in the other. Each reads charge alone, and the two are one
    line: they push with opposite signs. Each of these halves moves 5 levels a day."""
    q = HT.charge_direction()
    assert not any(HT.same_line(r, q) for r in ROOTS)
    frames = HT.frames_of_the_charge_direction()
    assert [P.particle(r).kind for r in frames] == [(0, 1, 1)] * 3
    assert [abs(levels.level_after_a_day(r)) for r in frames] == [5, 5, 5]
    found = HT.candidates()
    assert found["the two orders, as sums"] == ((0,) * 8, (0,) * 8)
    up, down = found["the two orders, lower less upper"]
    assert up == tuple(2 * x for x in q) and down == tuple(-2 * x for x in q)
    assert HT.reads_charge_alone(up) and HT.reads_charge_alone(down) and HT.same_line(up, down)


def test_a_left_handed_charged_lepton_with_the_opposite_of_a_right_handed_one_is_not_nothing() -> None:
    """The pair the older record's helicity state is built from (CRY-650: a left-handed walker with the antiparticle
    of a right-handed one) on the map: the root of a left-handed charged lepton less the root of a right-handed
    one of the same charge is a root in 60 cases, always a neutral member of a lepton doublet. It has weak isospin
    and hypercharge: that pair is not a day of nothing."""
    have = set(ROOTS)
    right = [r for r in ROOTS if SF.links_of(r) in ((1, 1, 1, 0), (-1, -1, -1, 0))]
    left = [r for r in ROOTS if P.particle(r).kind in ((1, 0, 1), (-1, 0, 1)) and abs(P.particle(r).charge) == 1]
    assert (len(right), len(left)) == (10, 20)
    found = Counter()
    for a in left:
        for r in right:
            d = tuple(x - y for x, y in zip(a, r))
            if P.particle(a).charge == P.particle(r).charge and d in have:
                found[P.particle(d).kind, P.particle(d).charge] += 1
    assert found == {((1, 0, 1), 0): 30, ((-1, 0, 1), 0): 30}


def _one_line_not_two() -> str:
    return ("no pair of states in the map is two that both push on charge alone: the clock of two's partner reads "
            "the charge of the weak partner (it pushes on 20 neutral roots); the direction that pushes on charge "
            "alone is one line of the eight (the neutral roots span the other seven), so a second state cannot "
            "differ in what it pushes on; the two orders of the halves are exactly two and a mirror exchanges them, "
            "but as sums they push on nothing and as lower less upper they are the one line with two signs. Missing: "
            "what tells the two orders apart for a root they meet, with the same push on charge in both")


@expected_failure(_one_line_not_two)
def test_target_light_has_exactly_two_states_exchanged_by_a_mirror_both_pushing_on_charge_alone() -> None:
    """Target (established: light has two polarisations, turned into each other by a mirror, and couples to
    electric charge and nothing else): among the pairs of states found in the map there is one whose two states
    are not one line and both push on every root in proportion to its charge."""
    assert any(HT.is_two_states_of_light(pair) for pair in HT.candidates().values()), _one_line_not_two()


def main() -> int:
    return run_module(globals())


if __name__ == "__main__":
    sys.exit(main())

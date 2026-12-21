"""Where E8's roots land on the four links by the tick's own still part (run 2816; modem.stack.still_five).

The map is CRY-1836's (run 2155): the part of E8 the tick keeps still or turns as a clock is spanned by the day vector
b (kept), u2 (reversed) and the plane of thirds (turned by a third); five weights there are light-like for the one form
the tick keeps that makes them so, and four of them have the four links' products. A root's part in that space is
then a whole-number sum of links. The targets first: the map's own properties as CRY-1836 states them; then what this
run asks: where the leptons land, where the colour and the charge sit, and what a joined pair and its neutrino are.
"""
from __future__ import annotations

import sys
from collections import Counter
from fractions import Fraction

from physics.math import e8
from physics.modem import kind as P
from physics.modem.stack import still_five as S
from physics.observer.particles import hand_pairing as H
from physics.observer.spacetime import higher as HI
from physics.tests.targets import run_module

ROOTS = [tuple(int(x) for x in r) for r in e8.ROOTS]
THREE, FOURTH, THREE_LESS_FOURTH = (1, 1, 1, 0), (0, 0, 0, 1), (1, 1, 1, -1)


def _neg(c):
    return tuple(-x for x in c)


def test_the_five_weights_are_light_like_and_four_have_the_links_products() -> None:
    """CRY-1836 (run 2155), rebuilt in the package: for the form -5|P1|^2 + 3|P2|^2 + |P3|^2 on the still space the
    five weights b/15 - w_k (k = 1, 2, 3) and -b/10 +- u2/2 have length 0; the first three and minus the fourth have
    products -1 with each other, the four links' Gram."""
    c = S.weights()
    assert all(S.form(x, x) == 0 for x in c)
    four = [c[0], c[1], c[2], tuple(-x for x in c[3])]
    assert all(S.form(four[i], four[j]) == -1 for i in range(4) for j in range(i))


def test_every_root_lands_on_whole_links_and_the_tick_turns_three_and_reflects_the_fourth() -> None:
    """All 240 roots have whole link coordinates. The tick carries a root's links by g: n_1 -> n_2 -> n_3 -> n_1,
    n_4 -> n_1 + n_2 + n_3 - n_4 (three links turned, the fourth exchanged with the fifth weight)."""
    from physics.machine import tick
    w = tick.tick_matrix()
    for r in ROOTS:
        c = S.links_of(r)
        assert all(x.denominator == 1 for x in c), (r, c)
        moved = S.links_of(tuple(int(x) for x in w @ list(r)))
        assert moved == S.turned(c), (r, c, moved)


def test_the_right_handed_charged_lepton_is_the_sum_of_three_links() -> None:
    """The five right-handed charged leptons (and minus their conjugates) land on n_1 + n_2 + n_3: the three links
    the tick turns, all alike, none of the fourth. In our rest frame that sum has speed^2 1/9, mass over twice the
    energy squared 2/9 and clock 1/2 (higher.link_sum_reading(3)): Koide's phase and squared amplitude (ONE-545)."""
    right = {b for _, b in H.joined_pairs("leptons")}
    assert len(right) == 5 and {S.links_of(b) for b in right} == {THREE}
    assert {S.links_of(tuple(-x for x in b)) for b in right} == {_neg(THREE)}
    assert H.link_speed_squared(THREE) == HI.link_sum_reading(3)["speed squared"] == Fraction(1, 9)
    assert HI.link_sum_reading(3)["mass over twice the energy, squared"] == Fraction(2, 9)
    assert HI.link_sum_reading(3)["clock"] == Fraction(1, 2)


def test_the_left_handed_leptons_are_the_two_light_like_directions_and_the_tick_swaps_them() -> None:
    """The ten charged members of the lepton doublet land on the fourth link n_4, the ten neutral ones on
    n_1 + n_2 + n_3 - n_4: both light-like, and the two light-like directions in the plane of the three-link sum and
    our time (higher.light_like_parts_of_three_links). One tick later each is the other. Their conjugates are the
    negatives. The W lands on +-(n_1 + n_2 + n_3 - 2 n_4), space-like; the twenty neutral ring roots on nothing."""
    left = {a for a, _ in H.joined_pairs("leptons")}
    assert len(left) == 10 and {S.links_of(a) for a in left} == {FOURTH}
    assert {S.links_of(nu) for nu in H.neutral_doublet_roots()} == {THREE_LESS_FOURTH}
    assert S.link_form(FOURTH, FOURTH) == 0 == S.link_form(THREE_LESS_FOURTH, THREE_LESS_FOURTH)
    assert S.turned(FOURTH) == THREE_LESS_FOURTH and S.turned(THREE_LESS_FOURTH) == FOURTH
    census = Counter(S.links_of(r) for r in ROOTS if P.particle(r).colour == (0, 0, 0))
    assert census == {FOURTH: 10, _neg(FOURTH): 10, THREE_LESS_FOURTH: 10, _neg(THREE_LESS_FOURTH): 10,
                      THREE: 5, _neg(THREE): 5, (1, 1, 1, -2): 1, (-1, -1, -1, 2): 1, (0, 0, 0, 0): 20}, census
    assert S.link_form((1, 1, 1, -2), (1, 1, 1, -2)) > 0


def test_colour_is_which_of_the_three_links_and_the_charge_is_counted_on_the_links() -> None:
    """A root has no colour exactly when its first three link coordinates are equal. The electric charge is linear on
    the links: Q = -(x_1 + x_2 + x_3)/3 - x_4 on all 240 roots: a third of a charge on each of the three links, a
    whole one on the fourth. So the right-handed electron's -1 is three thirds, one a link."""
    for r in ROOTS:
        p, c = P.particle(r), S.links_of(r)
        assert (p.colour == (0, 0, 0)) == (c[0] == c[1] == c[2]), (r, c)
        assert p.charge == -(c[0] + c[1] + c[2]) / 3 - c[3], (r, c, p.charge)


def test_a_joined_pair_is_our_time_and_with_its_neutrino_twice_three_links() -> None:
    """On the links a charged lepton's left and right roots add to n_1 + n_2 + n_3 + n_4, the body of all four links,
    at rest (and one tick later, the left root turned, to 2(n_1 + n_2 + n_3) - n_4, speed^2 9/25). With a neutral
    member of the doublet the three add to 2(n_1 + n_2 + n_3): twice the three links, speed^2 1/9, at every tick."""
    for a, b in H.joined_pairs("leptons"):
        pair = tuple(x + y for x, y in zip(S.links_of(a), S.links_of(b)))
        assert pair == (1, 1, 1, 1) and H.link_speed_squared(pair) == 0
        later = tuple(x + y for x, y in zip(S.turned(S.links_of(a)), S.turned(S.links_of(b))))
        assert later == (2, 2, 2, -1) and H.link_speed_squared(later) == Fraction(9, 25)
        for nu in H.neutral_doublet_roots():
            three = tuple(x + y for x, y in zip(pair, S.links_of(nu)))
            assert three == (2, 2, 2, 0) and H.link_speed_squared(three) == Fraction(1, 9)
            assert tuple(x + y for x, y in zip(later, S.turned(S.links_of(nu)))) == (2, 2, 2, 0)


def main() -> int:
    return run_module(globals())


if __name__ == "__main__":
    sys.exit(main())

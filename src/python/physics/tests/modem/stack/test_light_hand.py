"""The machine's one handedness, as a number on a set of light's halves (run 2842; modem.stack.light_hand).

Run 2840 found two mirror states of light's least sets on the pentagon, run 2841 the two directions across light's
ray (the colour plane). Here: every symmetry that respects the tick turns both clocks or reflects both; and the hand
of a set of halves is a number, +1, -1 or 0, in each of the pentagon's two planes. The target is established: a
photon has one of two polarisations, a sense of turning across its way, reversed by a mirror.
"""
from __future__ import annotations

import sys
from collections import Counter

import numpy as np

from physics.machine import tick
from physics.modem.stack import halves_charge as HC
from physics.modem.stack import halves_mirror as HM
from physics.modem.stack import light_hand as LH
from physics.tests.targets import expected_failure, run_module

RINGS = HM.rings_of_fives()


def _own_image(i: int) -> bool:
    return HM.ring_index(HM.mirror_set(HM.keeping()[0], RINGS[i][0])) == i


def test_one_handedness_every_symmetry_turns_both_clocks_or_reflects_both() -> None:
    """The thirty powers of the tick turn the pentagon's five places and the three colour weights round (no
    reflection of either). The sixty mirrors that carry the tick to its reverse reflect both. None of the ninety
    reflects the one and turns the other: the sense of the pentagon and the sense of the plane across light's ray
    are one."""
    w = np.array(tick.tick_matrix(), dtype=np.int64)
    senses = Counter()
    for t in range(30):
        senses[("tick",) + LH.senses(np.linalg.matrix_power(w, t))] += 1
    for g in HM.mirrors():
        senses[("mirror",) + LH.senses(g)] += 1
    assert senses == {("tick", 1, 1): 30, ("mirror", -1, -1): 60}


def test_the_hand_of_a_set_in_each_plane_of_the_pentagon() -> None:
    """For each of the two planes (turned by a fifth, by two fifths): the hand of a least set of five half-lights
    is the same round its ring of five (two ticks keep it), is turned round by every one of the fifteen mirrors,
    is 0 exactly on the eight rings that are their own image, and +1 on one and -1 on the other of each of the six
    mirror pairs."""
    for plane in (1, 2):
        of_ring = []
        for i, ring in enumerate(RINGS):
            hands = {LH.hand(s, plane) for s in ring}
            assert len(hands) == 1
            h = hands.pop()
            assert (h == 0) == _own_image(i)
            for g in HM.keeping():
                assert LH.hand(HM.mirror_set(g, ring[0]), plane) == -h
            of_ring.append(h)
        assert Counter(of_ring) == {0: 8, 1: 6, -1: 6}


def test_the_hand_shows_only_when_the_neutrino_is_told_from_the_four() -> None:
    """Counted with all five halves alike the same quantity is 0 on every one of the hundred sets: the hand is
    which way round the one neutrino half sits to the four charged ones."""
    assert all(LH.hand_all_alike(s) == 0 for s in HC.half_light_fives())


def test_target_a_set_of_halves_has_a_sense_of_turning_across_the_ray() -> None:
    """Target (established: a photon has one of two polarisations, a sense of turning across its way, reversed by
    a mirror): for every mirror g and every set, hand(g set) = (what g does to the plane across the ray) x
    hand(set), in both planes; on the sixty sets that are not their own image the hand is +1 or -1. So a handed
    set turns with the tick or against it, and its mirror image the other way."""
    handed = 0
    for s in HC.half_light_fives():
        for plane in (1, 2):
            for g in HM.keeping()[::4]:
                assert LH.hand(HM.mirror_set(g, s), plane) == LH.senses(g)[1] * LH.hand(s, plane)
        handed += LH.hand(s, 1) != 0
    assert handed == 60


def _two_planes() -> str:
    split = Counter(LH.hand(ring[0], 1) * LH.hand(ring[0], 2) for ring in RINGS if LH.hand(ring[0], 1))
    return ("the hand in the plane turned by a fifth and the hand in the plane turned by two fifths agree on %d of "
            "the twelve handed rings and are opposite on %d: two labels, not one" % (split[1], split[-1]))


@expected_failure(_two_planes)
def test_target_light_has_one_label_for_its_hand() -> None:
    """Target (established: polarisation is one two-valued thing): the hand of a set is the same in both planes of
    the pentagon."""
    assert all(LH.hand(ring[0], 1) == LH.hand(ring[0], 2) for ring in RINGS), _two_planes()


def test_the_two_hands_split_the_handed_rings_six_and_six() -> None:
    """The product of the two hands does not change under a mirror: it sorts the twelve handed rings into
    six and six, mirror partners together (three mirror pairs each)."""
    products = Counter(LH.hand(ring[0], 1) * LH.hand(ring[0], 2) for ring in RINGS if LH.hand(ring[0], 1))
    assert sorted(products.values()) == [6, 6]
    for i, ring in enumerate(RINGS):
        j = HM.ring_index(HM.mirror_set(HM.keeping()[0], ring[0]))
        assert LH.hand(ring[0], 1) * LH.hand(ring[0], 2) == LH.hand(RINGS[j][0], 1) * LH.hand(RINGS[j][0], 2)


def main() -> int:
    return run_module(globals())


if __name__ == "__main__":
    sys.exit(main())

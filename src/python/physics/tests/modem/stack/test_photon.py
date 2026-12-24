"""The photon, whole: the six things light must do, each a test (run 2843; modem.stack.photon).

The photon of one hand is every least set of five half-lights with that hand (run 2842), each half a pair: a frame
given off and its opposite taken in. Targets are established physics: light has no charge and no colour; it carries
a whole quantum from one body to another; it has no mass and no time of its own; it couples to electric charge and
nothing else; it has two polarisations, across its way, exchanged by a mirror; it is its own antiparticle.
"""
from __future__ import annotations

import sys
from collections import Counter

import numpy as np

from physics.machine import tick
from physics.math import e8
from physics.modem.stack import halves_apart as HA
from physics.modem.stack import halves_charge as HC
from physics.modem.stack import halves_mirror as HM
from physics.modem.stack import light_hand as LH
from physics.modem.stack import light_in_space as LS
from physics.modem.stack import photon as PH
from physics.modem.stack import ring_five as RF
from physics.modem.stack import still_five as S
from physics.tests.targets import run_module

ZERO = (0,) * 8


def test_the_photon_is_every_set_of_one_hand_thirty_sets() -> None:
    """Nothing is picked: photon(+1) and photon(-1) are all the least sets with that hand in the tick's own plane,
    thirty sets of five each (six rings of five); the forty sets left are their own mirror image."""
    for hand in (1, -1):
        sets = PH.photon(hand)
        assert len(sets) == 30 and all(len(s) == 5 and LH.hand(s) == hand for s in sets)
    assert not set(PH.photon(1)) & set(PH.photon(-1))
    assert len(HC.half_light_fives()) - 60 == 40


def test_target_1_no_charge_no_colour() -> None:
    """Target: light has no charge and no colour. Every half is a pair, a frame and its opposite; the pair adds to
    nothing, so what it leaves behind at one end it brings to the other, and every frame of it is colourless."""
    for hand in (1, -1):
        for given_off, taken_in in PH.pairs(hand):
            assert HC.total((given_off, taken_in)) == ZERO
            a = RF.address(given_off)
            assert a[0] == a[1] == a[2]


def test_target_2_a_whole_quantum_carried_unchanged() -> None:
    """Target: light carries a whole quantum from one body to another. The two halves of a pair k levels apart add
    to k levels and nothing else, the same k at every tick, however far apart they are (CRY-1930, run 2838)."""
    given_off, taken_in = PH.pairs(1)[0]
    for k in (1, 7, 240):
        for ticks in (0, 1, 13, 30, 77, 3000):
            a, m = HA.frame_after(given_off, 0, ticks)
            b, n = HA.frame_after(taken_in, k, ticks)
            assert HC.total((a, b)) == ZERO and m + n == k


def test_target_3_no_mass_no_time_of_its_own() -> None:
    """Target: light has no mass and no proper time. A pair has no time part (its corners add to nothing), no
    landing on the links (so no mass there), and its day is thirty zeros."""
    from physics.modem.readout import bits
    for given_off, taken_in in PH.pairs(1)[::7]:
        a, b = RF.address(given_off), RF.address(taken_in)
        assert all(x + y == 0 for x, y in zip(a, b))
        assert all(x + y == 0 for x, y in zip(bits(given_off), bits(taken_in)))


def test_target_4_it_pushes_on_charge_alone() -> None:
    """Target: light couples to electric charge and to nothing else. The halves given off add, in every one of
    the photon's sets, to the one direction whose product with a frame is three times its charge; on the links
    that product is the product with a light-like vector, the neutrino's ray (run 2841)."""
    for hand in (1, -1):
        for s in PH.photon(hand):
            assert HC.total(s) == HC.charge_thrice() and HC.reads_charge(HC.total(s)) == 1
    k = LS.ray()
    assert S.link_form(k, k) == 0
    for r in HC.roots():
        assert S.link_form(k, RF.address(r)[:4]) == HC.product(HC.charge_thrice(), r)


def test_target_5_two_polarisations_exchanged_by_a_mirror() -> None:
    """Target: light has exactly two polarisations, across its way, exchanged by a mirror. Two directions lie
    across the ray. Every one of the fifteen mirrors (the day read backwards) carries photon(+1) to photon(-1) and
    back, reflecting the plane across; two ticks, which keep the ray, carry each photon to itself. There is no
    third: a set with a hand is in one of the two."""
    assert LS.polarisations_dimension() == 2
    plus, minus = set(PH.photon(1)), set(PH.photon(-1))
    for g in HM.keeping():
        assert {HM.mirror_set(g, s) for s in plus} == minus and {HM.mirror_set(g, s) for s in minus} == plus
        assert LH.senses(g) == (-1, -1)
    twice = np.linalg.matrix_power(np.array(tick.tick_matrix(), dtype=np.int64), 2)
    assert {HM.mirror_set(twice, s) for s in plus} == plus
    assert {tuple(sorted(s)) for s in HC.half_light_fives() if LH.hand(s)} == plus | minus


def test_target_5_one_label_the_other_plane_is_the_machine_stepped_seven_at_a_time() -> None:
    """Target: polarisation is one two-valued thing. The pentagon's second plane gives a second hand (run 2842);
    it is no second label. Fifteen symmetries keep every kind and the charge and carry the tick to its seventh
    power; the second hand of a set is the first hand of its image under any of them. And each photon holds as
    many sets of the one second hand as of the other: its second hand is nothing."""
    sevens = HM.keeping(7)
    assert len(sevens) == 15
    for g in sevens[::5]:
        for s in HC.half_light_fives():
            assert LH.hand(HM.mirror_set(g, s), 1) == LH.hand(s, 2)
    for hand in (1, -1):
        assert Counter(LH.hand(s, 2) for s in PH.photon(hand)) == {1: 15, -1: 15}


def test_target_6_its_own_antiparticle() -> None:
    """Target: light is its own antiparticle. Every frame to its opposite makes of each pair the same pair read
    from the other end (given off and taken in change places), and of the photon the same photon."""
    for hand in (1, -1):
        pairs = PH.pairs(hand)
        turned = [(tuple(-x for x in t), tuple(-x for x in g)) for g, t in pairs]
        assert sorted(turned) == sorted(pairs)


def test_the_hand_is_in_how_the_halves_are_grouped_not_in_which_halves() -> None:
    """Both photons hold every half the same number of times: each of the ten charged halves twelve times and
    each of the ten neutrino halves three times. What tells them apart is which halves go together in a set: the
    observer who counts halves sees a magnitude; the hand is across it."""
    counts = [Counter(a for s in PH.photon(hand) for a in s) for hand in (1, -1)]
    assert counts[0] == counts[1]
    assert sorted(Counter(counts[0].values()).items()) == [(3, 10), (12, 10)]


def main() -> int:
    return run_module(globals())


if __name__ == "__main__":
    sys.exit(main())

"""The shape twice: a mirror-even split and a mirror-odd hand on a left electron's three partners (run 2849;
modem.stack.both_hands).

Run 2848 split every left electron's three switches two and one by a count that the mirrors leave alone. Here the
mirrors that fix a left electron, and a count they turn round. Targets are established: the three generations are
three distinct states; their masses differ, and a mass is the same in a mirror.
"""
from __future__ import annotations

import sys
from collections import Counter

import numpy as np

from physics.machine import tick
from physics.modem.stack import both_hands as BH
from physics.modem.stack import halves_mirror as HM
from physics.tests.targets import expected_failure, run_module


def test_three_mirrors_fix_each_left_electron_and_swap_two_of_its_partners() -> None:
    """For every left electron exactly three of the fifteen mirrors (the day read backwards, ONE-573) leave it as
    it is; each swaps two of its partners and keeps the third: first and last of a row, the two of a pair. So any
    count the mirrors leave alone tells at most two of the three apart."""
    for a in BH.left():
        fixing = BH.fixing_mirrors(a)
        assert len(fixing) == 3
        kept = {"row": "middle", "split": "lone"}[BH.role(a, BH.partners(a)[0])[0]]
        for g in fixing:
            for b in BH.partners(a):
                image = HM.apply(g, b)
                assert image in BH.partners(a)
                assert (image == b) == (BH.role(a, b)[1] == kept)


def test_the_partner_s_hand_is_minus_one_nought_plus_one() -> None:
    """Which way round a partner's corner sits from its left frame's centre, in the tick's order (the sign of
    Im[z(b) conj z(a)], z the corner numbers on the fifth roots of one, as light's hand, run 2842): -1, 0, +1 over
    a left electron's three partners; 0 for the one the mirrors keep; every fixing mirror turns it round; six
    ticks keep it."""
    six = np.linalg.matrix_power(np.array(tick.tick_matrix(), dtype=np.int64), 6)
    for a in BH.left():
        hands = {BH.role(a, b)[1]: BH.partner_hand(a, b) for b in BH.partners(a)}
        assert sorted(hands.values()) == [-1, 0, 1]
        assert hands.get("middle", hands.get("lone")) == 0
        for g in BH.fixing_mirrors(a):
            for b in BH.partners(a):
                assert BH.partner_hand(a, HM.apply(g, b)) == -BH.partner_hand(a, b)
        for b in BH.partners(a):
            assert BH.partner_hand(HM.apply(six, a), HM.apply(six, b)) == BH.partner_hand(a, b)


def test_target_the_three_switches_are_three_states() -> None:
    """Target (established: the three generations are three distinct states). The even count (ticks the right
    hand runs ahead, run 2848) and the odd one (the partner's hand) together tell a left electron's three
    switches apart in all ten left frames. They cross: in a row the even count singles out the middle and the
    hand is 0 there; in a pair and one apart the even count singles out the lone one and the hand is 0 there.
    The ten frames carry each of the six pairs of (2 or 4, -1 or 0 or +1) five times."""
    labels = Counter()
    for a in BH.left():
        mine = {(BH.ticks_ahead(a, b), BH.partner_hand(a, b)) for b in BH.partners(a)}
        assert len(mine) == 3
        labels.update(mine)
    assert labels == {(t, h): 5 for t in (2, 4) for h in (-1, 0, 1)}


def _mirror_keeps_the_mass() -> str:
    return ("a mass is the same in a mirror, and for every left electron three of the machine's mirrors swap two of "
            "its partners: with the day read backwards a symmetry, those two weigh the same. Three masses need "
            "something that tells the day's two directions apart: an arrow")


@expected_failure(_mirror_keeps_the_mass)
def test_target_three_different_masses() -> None:
    """Target (established: the three charged leptons have three different masses, and a mass is unchanged by a
    mirror): a count that every fixing mirror leaves alone tells a left electron's three switches apart."""
    for a in BH.left():
        even = {BH.ticks_ahead(a, b) * 10 + abs(BH.partner_hand(a, b)) for b in BH.partners(a)}
        assert len(even) == 3, _mirror_keeps_the_mass()


def main() -> int:
    return run_module(globals())


if __name__ == "__main__":
    sys.exit(main())

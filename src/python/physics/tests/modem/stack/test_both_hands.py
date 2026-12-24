"""The electron with both hands on the stack (run 2847; modem.stack.both_hands).

The left-handed and right-handed electron frames, what joins them, and what a switch between the hands does on
the stack. Targets are established: the electron's mass joins its left and right hands through a field with the
charges of the lepton doublet (colourless, no electric charge, |Y| = 1/2: the Higgs, conjugated); a quantum's size
is its frequency (E = h nu); the three generations' masses differ.
"""
from __future__ import annotations

import sys
from collections import Counter

import numpy as np

from physics.machine import tick
from physics.observer.dictionary import sorts
from physics.modem.stack import both_hands as BH
from physics.modem.stack import halves_charge as HC
from physics.modem.stack import halves_mirror as HM
from physics.modem.stack import own_turn as OT
from physics.modem.stack import ring_five as RF
from physics.tests.targets import expected_failure, run_module

ROOTS = set(HC.roots())


def test_the_two_hands_on_the_pentagon() -> None:
    """Ten left-handed electron frames, each on three of the five corners (one for every choice of three); five
    right-handed ones, each on one corner (the corner counted twice). Left: energy 15, own period 10, -3 levels a
    day. Right: energy 6, own period 5, -6 levels a day."""
    left, right = BH.left(), BH.right()
    assert len(left) == 10 and len(right) == 5
    assert {BH.corners_of(a) for a in left} == {frozenset(c) for c in __import__("itertools").combinations(range(5), 3)}
    assert sorted(min(BH.corners_of(b)) for b in right) == [0, 1, 2, 3, 4] and all(len(BH.corners_of(b)) == 1 for b in right)
    for a in left:
        assert RF.two_readings(a)["energy by the clocks"] == 15 and OT.period(a) == 10 and OT.levels_a_day(a) == -3
    for b in right:
        assert RF.two_readings(b)["energy by the clocks"] == 6 and OT.period(b) == 5 and OT.levels_a_day(b) == -6


def test_target_what_joins_the_hands_has_the_lepton_doublet_s_charges() -> None:
    """Target (established: the electron's mass joins its two hands through the Higgs, a colourless weak doublet
    of |Y| = 1/2 whose neutral member gives the mass; conjugated, the neutrino's charges). For 30 pairs the right
    frame less the left is a root, and every one is a neutrino frame: charge 0, colourless, -3 levels a day, own
    period 10 (ONE-375, ONE-142, on the stack). To switch to the right hand the electron takes one in; to switch
    back it gives one off."""
    joins = BH.joins()
    assert len(joins) == 30
    for a, b in joins:
        h = BH.joining_frame(a, b)
        assert h in ROOTS and HC.sort_of(h) == sorts.sort("neutrino") and HC.product(HC.charge_thrice(), h) == 0
        assert OT.levels_a_day(h) == -3 and OT.period(h) == 10
        assert OT.levels_a_day(b) == OT.levels_a_day(a) + OT.levels_a_day(h)


def test_each_left_electron_has_three_right_partners_one_on_each_of_its_corners() -> None:
    """A right frame joins a left one exactly when its corner is one of the left one's three. So every left
    electron has three right partners, every right one six left partners."""
    joins = BH.joins()
    assert Counter(Counter(a for a, _ in joins).values()) == {3: 10}
    assert Counter(Counter(b for _, b in joins).values()) == {6: 5}
    for a, b in joins:
        assert BH.corners_of(b) <= BH.corners_of(a)
    for a in BH.left():
        assert {min(BH.corners_of(b)) for b in BH.partners(a)} == set(BH.corners_of(a))


def test_target_the_two_hands_give_off_quanta_of_two_sizes() -> None:
    """Target (established: a quantum's energy is its frequency, E = h nu). A level is one turn of a frame's own
    clock (run 2845): the right hand turns every 5 ticks, the left every 10. A level given off by the right hand is
    a quantum of twice the frequency of one given off by the left: an electron with both hands gives off two
    sizes. In turns a day the sizes are 6 and 3."""
    for a, b in BH.joins():
        assert BH.quantum_a_level(b) == 2 * BH.quantum_a_level(a)
        assert (BH.quantum_a_level(a), BH.quantum_a_level(b)) == (3, 6)


def test_a_switching_electron_goes_between_three_and_six_levels_a_day() -> None:
    """An electron that is right-handed for a share f of its days goes 3 + 3 f levels a day down the stack."""
    from fractions import Fraction
    for f in (Fraction(0), Fraction(1, 3), Fraction(1, 2), Fraction(1)):
        assert BH.levels_a_day_switching(f) == -(3 + 3 * f)


def _corners_alike() -> str:
    return ("six ticks (the links back, the pentagon one corner on) carry every join to the next corner's: each right electron has the same six partners up "
            "to the turn of the pentagon, each left one the same three, and the joining neutrino frames are alike; "
            "nothing in the switch tells one corner from another")


@expected_failure(_corners_alike)
def test_target_the_switch_tells_the_corners_apart() -> None:
    """Target (established: the three generations of charged leptons have different masses): the switch between
    the hands differs from corner to corner."""
    six = np.linalg.matrix_power(np.array(tick.tick_matrix(), dtype=np.int64), 6)
    assert {HM.apply(six, a) for a in BH.left()} == set(BH.left())
    assert {min(BH.corners_of(HM.apply(six, b))) for b in BH.right()} == {0, 1, 2, 3, 4}
    pairs = set(BH.joins())
    turned = {(HM.apply(six, a), HM.apply(six, b)) for a, b in pairs}
    assert turned != pairs, _corners_alike()


def main() -> int:
    return run_module(globals())


if __name__ == "__main__":
    sys.exit(main())

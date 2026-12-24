"""One level of the stack is one turn of a frame's own clock (run 2845; modem.stack.own_turn).

Run 2844: a photon passed between two bodies is k levels, and no rung moves. Here: what a level is. Target
(established): a quantum of light is one whole turn of phase of what gives it off (energy times period is one
quantum of action).
"""
from __future__ import annotations

import sys
from collections import Counter
from fractions import Fraction

from physics.observer.dictionary import sorts
from physics.modem.stack import halves_apart as HA
from physics.modem.stack import halves_charge as HC
from physics.modem.stack import own_turn as OT
from physics.modem.stack import photon_passed as PP
from physics.modem.stack import ring_five as RF
from physics.tests.targets import run_module

ROOTS = HC.roots()


def test_every_frame_comes_back_after_its_own_period() -> None:
    """Each root has a least number of ticks after which the tick has turned it into itself: 2 the W, 3 the
    gluons, 5 the ring roots and the right-handed charged leptons, 6 the twelve, 10 the left-handed leptons, 15
    the right-handed quarks, 30 the quark doublets."""
    periods = Counter((sorts.NAMES[HC.sort_of(r)], OT.period(r)) for r in ROOTS)
    assert {k for k in periods} == {
        ("W", 2), ("gluon", 3), ("neutral ring root", 5), ("right-handed charged lepton", 5),
        ("X-like twelve", 6), ("left-handed charged lepton", 10), ("neutrino", 10),
        ("down-type right-handed quark", 15), ("up-type right-handed quark", 15), ("quark doublet", 30)}


def test_target_one_level_is_one_turn_of_the_frames_own_clock() -> None:
    """Target (established: a quantum of light is one whole turn of the phase of what gives it off). After its
    own period a frame with a time part is itself again and exactly one level on (the right-handed up quark, two
    levels: its period holds two of its turns); a frame without a time part is at its level. So levels a day
    are thirty over the period, and that is six times the hypercharge."""
    for r in ROOTS:
        again, level = HA.frame_after(r, 0, OT.period(r))
        assert again == r
        y = Fraction(-sum(RF.address(r)[4:]), 6)
        if HC.sort_of(r) == sorts.sort("up-type right-handed quark"):
            assert abs(level) == 2
        else:
            assert abs(level) == (1 if y else 0)
        assert level * (30 // OT.period(r)) == 6 * y == OT.levels_a_day(r)


def test_a_photon_of_k_levels_is_k_whole_turns_and_a_different_time_for_each_body() -> None:
    """A body that gives off a photon of k levels is where it will be k of its own turns on (or was, k turns
    back): the same root at every such level. In ticks that is 5 k for a right-handed charged lepton, 10 k for a
    left-handed lepton, 30 k for a quark doublet: one quantum, a different time for each."""
    for sort, ticks_a_level in (("right-handed charged lepton", 5), ("left-handed charged lepton", 10),
                                ("neutrino", 10), ("quark doublet", 30)):
        a = HC.of_sorts(sorts.sort(sort))[0]
        one = HA.frame_after(a, 0, ticks_a_level)[1]
        for k in (1, 3, 8):
            (after, level), _ = PP.passed((a, 0), (a, 99), k * abs(one))
            assert after == a and OT.ticks_for(a, k) == ticks_a_level * k
            assert HA.frame_after(a, 0, OT.ticks_for(a, k)) == (a, k * one)


def test_a_level_is_not_a_corner_on_the_failed_prediction() -> None:
    """Predicted before the run and wrong: that a frame put a level down shows as the frame a corner on, so that
    the photon would change a rung. A frame a level on is the same root, with the same address, at every level."""
    for r in ROOTS[::5]:
        if OT.levels_a_day(r):
            assert RF.address(HA.frame_after(r, 0, OT.period(r))[0]) == RF.address(r)


def main() -> int:
    return run_module(globals())


if __name__ == "__main__":
    sys.exit(main())

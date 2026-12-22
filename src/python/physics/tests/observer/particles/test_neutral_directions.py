"""Every neutral, colourless direction of E8 as a mass join (run 2898): the chapter, written first.

ONE-633 read the masses from two joins only. A mass join must commute with colour and electric charge; the complete
table is ad(Phi) for every Phi in E8 that does, on every state of one charge and colour.

Facts: what commutes with colour and charge is SO(10) x U(1), the U(1) electric charge itself; the down-type states of
one colour and the charged leptons are 16 each, the same 16 of that SO(10). The owner's question, whether the second
Higgs is what was found in the neutrinos' slot: the second join's three roots are the three generations' left-handed
neutrinos, the first Higgs is the slot of the fourth L.
Target: the down quarks' mode apart at the measured f^2 and the charged leptons' at 1 from one neutral colourless join;
only the charge direction can tell the two apart, so it is added to E_h + S in any amount.
"""
from __future__ import annotations

import importlib
import sys
from fractions import Fraction

from physics.tests.targets import expected_failure, run_module


def _m():
    return importlib.import_module("physics.observer.particles.neutral_directions")


def test_what_commutes_with_colour_and_charge() -> None:
    """dimension 46: a centre of 1, and 45 with Killing form 8/30 of E8's: Coxeter number 8, 45 = 5 x 9: SO(10)"""
    assert _m().algebra() == {"dimension": 46, "centre": 1, "rest": 45, "killing_ratio": Fraction(8, 30)}


def test_the_centre_is_the_electric_charge() -> None:
    m = _m()
    assert m.centre_on("down") / m.centre_on("lepton") == Fraction(1, 3)
    assert m.centre_is_the_charge()


def test_sixteen_down_states_and_sixteen_leptons() -> None:
    m = _m()
    assert m.states("down") == {"Q": 5, "d": 10, "X": 1}
    assert m.states("lepton") == {"L": 10, "e": 5, "W": 1}


def test_the_second_higgs_sits_in_the_neutrinos_slot() -> None:
    m = _m()
    assert m.second_join_roots_are_the_generations_neutrinos()
    assert m.first_higgs_is_the_fourth_l()


def test_every_join_of_the_forty_five_treats_them_alike() -> None:
    """the squared strengths on the 16 down states and on the 16 leptons agree for every basis join and random sums"""
    assert _m().largest_difference() < 1e-8


@expected_failure(lambda: _m().report())
def test_target_down_quarks_and_leptons_with_the_charge_direction() -> None:
    """E_h + S with any amount b of the one direction that tells the two apart, the charge: the down quarks' f^2 in
    its window and the leptons' at 1"""
    m = _m()
    assert m.amounts_that_serve_both(), m.report()


def main() -> int:
    return run_module(globals())


if __name__ == "__main__":
    sys.exit(main())

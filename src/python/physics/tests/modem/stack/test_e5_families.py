"""E5 and the families (run 2863): the chapter, written first.

The mixed clock group <W^15, H^6> (the tick's clock of two, the hub-less turn's clock of five) is W(D5), order 1920,
with orbits on the 240 roots 40, 8 x 16, 6 x 10, 12 x 1 (ONE-486). Targets: one family of the standard model is the 16
of SO(10) (Georgi 1975; Fritzsch and Minkowski 1975); E8 contains SO(10) x SU(4) with the matter as (16, 4) plus its
conjugate, four copies of the family; and, for the generations, a left electron's three switches (ONE-580) in three
different families.
"""
from __future__ import annotations

import importlib
import sys
from fractions import Fraction

from physics.tests.targets import expected_failure, run_module


def _module():
    return importlib.import_module("physics.modem.stack.e5_families")


FAMILY_CHARGES = sorted([Fraction(2, 3)] * 3 + [Fraction(-1, 3)] * 3 + [Fraction(-2, 3)] * 3 + [Fraction(1, 3)] * 3
                        + [Fraction(0)] * 2 + [Fraction(-1), Fraction(1)])


def _not_families() -> str:
    m = _module()
    return (f"the sixteens of <W^15, H^6> have mean electric charges {m.mean_charges_of_copies()} set by set (a family's is "
            f"0), those of the tower's own E5 storey {m.storey_sixteens_mean_charges()}: in the machine's labels the "
            "electric charge is not inside either SO(10); part of it lies along the SU(4) beside, so the copies differ in "
            "charge; the family SO(10) is another D5 of E8")


@expected_failure(_not_families)
def test_target_each_sixteen_is_one_family() -> None:
    """Each of the eight orbits of sixteen holds one family's electric charges: up and down quarks in three colours,
    their antiquarks, two neutral leptons, the electron and the positron."""
    m = _module()
    sixteens = m.sixteens()
    assert len(sixteens) == 8
    assert all(sorted(m.charges(o)) == FAMILY_CHARGES for o in sixteens), _not_families()


def test_target_the_eight_sixteens_are_four_copies_and_their_conjugates() -> None:
    """The eight sixteens fall into two sets of four, each the other's opposite (16 and its conjugate), the four of a
    set carried into one another by the turns' clocks that commute with the group (the SU(4)): four copies."""
    m = _module()
    assert m.opposite_pairs() == 4
    assert m.copies() == (4, 4)


def test_the_four_copies_differ_in_charge_by_thirds() -> None:
    """In each set of four copies the sixteens' mean electric charges are 1/2, 1/6, -1/6, -1/2 (one third apart, adding
    to 0): the SU(4) beside SO(10) carries part of the charge."""
    m = _module()
    third = (Fraction(-1, 2), Fraction(-1, 6), Fraction(1, 6), Fraction(1, 2))
    assert m.mean_charges_of_copies() == [third, third]


def _scattered() -> str:
    m = _module()
    return (f"the left electrons themselves sit in orbits of sizes {m.left_electrons_by_orbit_size()} (the D5's 40, "
            "sixteens, tens), and their partners in sixteens, tens and fixed roots: the switches do not follow the "
            "copies of this D5")


@expected_failure(_scattered)
def test_target_a_left_electrons_three_switches_sit_in_three_different_families() -> None:
    """For every left electron (ONE-580) its three right partners lie in three different sixteens."""
    m = _module()
    assert m.partners_in_distinct_sixteens(), _scattered()


def main() -> int:
    return run_module(globals())


if __name__ == "__main__":
    sys.exit(main())

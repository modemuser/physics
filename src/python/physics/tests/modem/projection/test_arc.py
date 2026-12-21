"""How a count becomes an arc (run 2810): the family phase 2/9 radian.

Koide's form adds delta = 2/9, in radians, to k thirds of a turn. A radian is a length: the arc over the radius.
"""
from __future__ import annotations

import math
import sys
from fractions import Fraction

from physics.modem.projection import arc as ARC
from physics.tests.targets import expected_failure, run_module

TWO_NINTHS = Fraction(2, 9)


def test_a_length_along_the_maps_equator_is_its_longitude_in_radians() -> None:
    """on Mercator's map of a sphere of radius one the horizontal coordinate is the longitude; a length laid along
    the circle of latitude at u = sin(latitude) covers the longitude length/sqrt(1 - u^2): the length itself on the
    equator, and 1/(3 sqrt 2) for 2/9 at the family's shares (u = 1/3)"""
    assert ARC.longitude_of_a_length(TWO_NINTHS, 0) == float(TWO_NINTHS)
    assert math.isclose(ARC.longitude_of_a_length(TWO_NINTHS, Fraction(1, 3)), 1 / (3 * math.sqrt(2)), rel_tol=1e-15)


def test_straight_pushes_turn_a_count_into_an_arc_from_below() -> None:
    """a count x dealt as n equal pushes across the radius turns the pointer by n atan(x/n): atan x for one push,
    x in the limit, short of x by x^3/(3 n^2) to leading order"""
    x = float(TWO_NINTHS)
    assert ARC.straight_pushes(x, 1) == math.atan(x)
    got = [ARC.straight_pushes(x, n) for n in (1, 4, 30, 120, 3600)]
    assert got == sorted(got) and got[-1] < x
    assert math.isclose(x - ARC.straight_pushes(x, 120), x ** 3 / (3 * 120 ** 2), rel_tol=1e-4)


def test_the_measured_phase_is_two_ninths_of_a_radian_within_the_taus_error() -> None:
    """the three measured masses alone (data.pdg; no Q put in) give Brannen's phase with the tau's error"""
    delta, error = ARC.measured_phase()
    assert error < 2e-5 and abs(delta - float(TWO_NINTHS)) < error
    assert abs(delta - float(TWO_NINTHS) / math.tau) > 1000 * error          # and not 2/9 of a turn's radian measure
    assert abs(delta - math.tau * float(TWO_NINTHS)) > 1000 * error


@expected_failure("run 2810: every 2/9 the machine has is a squared length (the family helix's squared radius, "
                  "CRY-706; a vector at E12, CRY-1513; the product of the shares 1/3 and 2/3), none a length along "
                  "the map; laid along the equator a length of 2/9 would be 2/9 radian with no factor, but nothing "
                  "in the package lays it there")
def test_target_the_family_phase_comes_from_the_machine_as_an_arc() -> None:
    """Target (PDG, data.pdg): Brannen's phase of the charged leptons, 2/9 radian within the tau's error, from a
    length the package computes and lays along the map, with nothing put in"""
    delta, error = ARC.measured_phase()
    assert abs(ARC.family_phase_from_the_machine() - delta) < error


def main() -> int:
    return run_module(globals())


if __name__ == "__main__":
    sys.exit(main())

"""The family's copies on the links (run 2865): the chapter, written first.

CRY-948 (run 1804; Lean CRY-985; observer.spacetime.modem_links) carries the storey's four copies onto E12's four null
links: g(tau_j - tau_k) = n_(5-j) - n_(5-k). The family SO(10)s (ONE-598, modem.stack.family_d5) have their own four
copies, a left electron in copy j switching to the three other copies with its neutrino frame on the edge {j, k}.
Here a Weyl element w of E8 carries a family's A3 onto the storey's, and g w reads the family on the links. Targets: the
family's carriers are the steps of space (CRY-948's statement for the family's copies); the owner's picture, a switch's
neutrino is the edge it travels: it lands on the two links of its two copies and on no other.
"""
from __future__ import annotations

import importlib
import sys
from fractions import Fraction

from physics.tests.targets import expected_failure, run_module


def _module():
    return importlib.import_module("physics.observer.spacetime.family_links")


def test_a_weyl_element_carries_each_family_a3_onto_the_storeys() -> None:
    """For each of the five family SO(10)s an element w of W(E8) (a product of reflections) carries its A3 onto the
    storey's A3 (the roots perpendicular to nodes 1 to 5) and its electrons' copies onto the storey's copies tau_1..tau_4."""
    m = _module()
    assert all(m.carries_onto_the_storey(n) for n in range(5))


def test_target_the_familys_carriers_are_the_steps_of_space() -> None:
    """g w (tau'_j - tau'_k) = n_(5-j) - n_(5-k) for the twelve carriers between a family's copies, all five families."""
    m = _module()
    assert all(m.carriers_are_steps(n) for n in range(5))


def _other_links() -> str:
    return _module().own_links_reason()


@expected_failure(_other_links)
def test_target_a_switchs_neutrino_lands_on_the_two_links_of_its_copies() -> None:
    """For every switch of a left electron in copy j to copy k, the link part of g w (nu) lies on n_(5-j) and n_(5-k)
    only: the neutrino is the edge between the two links."""
    m = _module()
    assert all(m.neutrinos_on_their_links(n) for n in range(5)), _other_links()


def test_the_neutrinos_space_part_is_the_axis_from_its_edge_to_the_opposite_edge() -> None:
    """With the time w = n_1 + n_2 + n_3 + n_4 taken out, every switch's neutrino on the links is
    (n_l + n_m - n_j - n_k)/2, {j, k} its copies' links and {l, m} the other two: the axis joining the edge of its two
    copies to the opposite edge. The time part is +w/2 in four families and -w/2 in the fifth."""
    m = _module()
    assert all(m.neutrinos_point_along_the_axis(n) for n in range(5))
    assert [m.time_parts(n) for n in range(5)] == [{Fraction(1, 2)}] * 4 + [{Fraction(-1, 2)}]


def test_an_electrons_three_switches_point_along_three_perpendicular_axes() -> None:
    """For every left electron in a family copy, the space parts of its three switches' neutrinos are unit vectors,
    mutually perpendicular: the three axes through the pairs of opposite edges of the links' tetrahedron."""
    m = _module()
    assert all(m.three_switches_are_three_perpendicular_axes(n) for n in range(5))


def main() -> int:
    return run_module(globals())


if __name__ == "__main__":
    sys.exit(main())

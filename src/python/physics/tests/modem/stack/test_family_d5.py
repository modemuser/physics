"""The family's SO(10) among E8's D5s (run 2864): the chapter, written first.

A D5 in E8 is the set of roots perpendicular to an A3; its span is that A3's perpendicular space, so it holds the charge
(light's charge, observer.light) and the standard model's eight roots (the gluons and the W's, the roots meeting none of
the five chronons, CRY-1675) exactly when its A3 is perpendicular to them and to the hypercharge. Targets: one family is
the 16 of SO(10) (Georgi 1975; Fritzsch and Minkowski 1975); E8 > SO(10) x SU(4) with matter (16, 4) + (16bar, 4bar);
the four copies laid out as the four links of spacetime, a regular tetrahedron under the A3's Weyl group S4 (the links'
tetrahedron: CRY-645, CRY-948); for the generations, a left electron's three switches in three different copies.
"""
from __future__ import annotations

import importlib
import sys
from fractions import Fraction

from physics.tests.targets import expected_failure, run_module


def _module():
    return importlib.import_module("physics.modem.stack.family_d5")


FAMILY_CHARGES = sorted([Fraction(2, 3)] * 3 + [Fraction(-1, 3)] * 3 + [Fraction(-2, 3)] * 3 + [Fraction(1, 3)] * 3
                        + [Fraction(0)] * 2 + [Fraction(-1), Fraction(1)])


def test_target_a_d5_of_e8_holds_the_standard_model_and_one_family_in_each_sixteen() -> None:
    """Some D5 of E8 holds the gluons, the W's and the hypercharge, and each of its eight sixteens carries one family's
    charges (quarks in three colours, antiquarks, two neutral leptons, electron and positron)."""
    m = _module()
    found = m.family_d5s()
    assert found
    assert all(m.holds_the_standard_model(d) for d in found)
    assert all(sorted(m.charges(o)) == FAMILY_CHARGES for d in found for o in m.sixteens(d))


def test_target_its_sixteens_are_four_copies_of_a_family_and_four_of_its_opposite() -> None:
    m = _module()
    for d in m.family_d5s():
        assert m.copies(d) == (4, 4)


def test_target_the_four_copies_are_laid_out_as_the_four_links() -> None:
    """The four copies' places in the A3's three dimensions are the corners of a regular tetrahedron with its centre at
    nought, as the four links' spatial parts are."""
    m = _module()
    for d in m.family_d5s():
        assert m.copies_form_a_regular_tetrahedron(d)


def test_the_standard_models_so10s_are_five_one_for_each_a3_of_an_a4() -> None:
    """The roots perpendicular to the gluons, the W's and the hypercharge are twenty, an A4 (the SU(5) beside the
    standard model's), not the fifth rung's still A4; its five A3s give the five D5s holding the standard model."""
    m = _module()
    assert len(m.pool()) == 20 and len(m.a3s()) == 5 and len(m.family_d5s()) == 5
    assert not m.pool_is_the_fifth_rungs_still_a4()


def test_a_left_electron_in_one_copy_switches_to_the_three_other_copies() -> None:
    """In every family SO(10), a left electron lying in copy j (four of the ten do) has its three right partners in the
    three other copies k != j, as the right electron of each (in the opposite of copy k): four copies, one its own,
    three to switch to."""
    m = _module()
    for d in m.family_d5s():
        assert len(m.switch_reach(d)) == 4
        assert m.switches_reach_the_three_other_copies(d)


def test_each_switchs_neutrino_sits_on_the_edge_joining_the_two_copies() -> None:
    """The neutrino frame nu = b - a of a switch from copy j to copy k lies in the (10, 6), in the ten belonging to the
    pair {j, k}: six pairs, six tens, the six edges of the copies' tetrahedron."""
    m = _module()
    assert all(m.neutrinos_sit_on_the_edges(d) for d in m.family_d5s())


def test_the_ten_left_electrons_are_the_ten_pairs_of_the_five_so10s() -> None:
    """Each left electron lies in the copies of exactly two of the five family SO(10)s, and the ten left electrons give
    the ten pairs, each once: 10 = C(5, 2)."""
    from itertools import combinations
    m = _module()
    assert m.left_electron_pairs() == list(combinations(range(5), 2))


def _not_all_ten() -> str:
    m = _module()
    from collections import Counter
    return (f"in each family SO(10) four of the ten left electrons lie in its copies; each left electron lies in the "
            f"copies of {dict(Counter(m.left_electrons_in_copies().values()))} of the five (in how many: how many "
            "electrons): no one SO(10) holds all ten")


@expected_failure(_not_all_ten)
def test_target_a_left_electrons_three_switches_go_to_three_different_copies() -> None:
    """In one family SO(10), every left electron (ONE-580) lies in a copy and its three right partners lie in three
    different copies: three generations for all ten."""
    m = _module()
    assert any(m.switches_in_three_copies(d) for d in m.family_d5s()), _not_all_ten()


def main() -> int:
    return run_module(globals())


if __name__ == "__main__":
    sys.exit(main())

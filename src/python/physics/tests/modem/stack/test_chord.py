"""The chord (run 2870): the chapter, written first.

The owner's picture (21 Dec): a chord {i, i+2} of the pentagon cuts it into a triangle {i, i+1, i+2} and a quadrilateral
{i+2, i+3, i+4, i} sharing the chord. On the pentagon of family SO(10)s (ONE-600, ONE-603): every left electron belongs
to one chord, as the chord itself (a diagonal electron) or as the quadrilateral's far side parallel to it (an edge
electron); the odd switch of both lies at the triangle's apex i+1; the alike pair lies in the quadrilateral; a down
quark's six switches are the 2 + 1 twice. Target: three generations (measured), so the chord tells the alike pair apart.
"""
from __future__ import annotations

import importlib
import sys

from physics.tests.targets import expected_failure, run_module


def _module():
    return importlib.import_module("physics.modem.stack.chord")


def test_each_chord_holds_two_electrons_the_chord_and_the_far_side() -> None:
    m = _module()
    held = m.electrons_by_chord()
    assert len(held) == 5
    assert all(sorted(kinds) == ["diagonal", "edge"] for kinds in held.values())


def test_both_electrons_of_a_chord_switch_odd_to_the_triangles_apex() -> None:
    m = _module()
    assert m.odd_switch_at_the_apex()


def test_the_alike_pair_lies_in_the_quadrilateral() -> None:
    """The diagonal electron's alike pair is the far side's two corners; the edge electron's the chord's two ends."""
    m = _module()
    assert m.alike_pair_in_the_quadrilateral()


def test_a_down_quarks_six_switches_are_two_baskets_of_two_and_one() -> None:
    """A down quark at corner m: of its three chord switches, m is the triangle's apex for one and in the quadrilateral
    for two; of its three edge switches, m is the apex for one and a neighbour for two."""
    m = _module()
    assert m.down_baskets() == {(("apex", 1), ("quadrilateral", 2)), (("apex", 1), ("neighbour", 2))}


def _why() -> str:
    return _module().why_not_split()


@expected_failure(_why)
def test_target_the_chord_tells_the_alike_pair_apart() -> None:
    """For every chord the two members of each electron's alike pair read differently under the chord's own figure."""
    m = _module()
    assert m.chord_splits_the_pair(), _why()


def main() -> int:
    return run_module(globals())


if __name__ == "__main__":
    sys.exit(main())

"""The handed angle (run 2867): the chapter, written first.

The clock of five A = w^6 turns each of its two planes (frequency 1 and 2, modem.stack.fifth_rung) one way: by 2 pi/5
and 4 pi/5. That orientation gives a signed angle in each plane, from a left electron's turning part to its right
partner's. On the pentagon of family SO(10)s (ONE-600) a switch is a triangle: the odd one of its electron's three
(apex of an edge, corner between of a diagonal), or one of the two alike ones, ahead of the electron in the tick's turn
of the pentagon or behind it. Target: the three generations (measured), three switches reading three different values.
"""
from __future__ import annotations

import importlib
import sys

from physics.tests.targets import run_module


def _module():
    return importlib.import_module("physics.modem.stack.handed_angle")


def test_every_switch_has_its_place_odd_ahead_or_behind() -> None:
    """Each left electron's three switches are one odd, one ahead and one behind on the pentagon."""
    m = _module()
    assert all(sorted(p) == ["ahead", "behind", "odd"] for p in m.places_by_electron().values())


def test_target_the_three_switches_read_three_different_handed_angles() -> None:
    """For every left electron the signed angles (in both planes together) of its three switches are three different
    values."""
    m = _module()
    assert m.distinct_per_electron() == {3}


def test_the_handed_angles_are_fifths_of_a_half_turn() -> None:
    """In units of pi (plane 1, plane 2): an edge's switches read ahead (-2/5, 1/5), behind (2/5, -1/5), odd (0, 1); a
    diagonal's ahead (-1/5, -2/5), behind (1/5, 2/5), odd (1, 0)."""
    m = _module()
    assert m.by_place_and_shape() == {
        ("edge", "ahead"): {(-0.4, 0.2)}, ("edge", "behind"): {(0.4, -0.2)}, ("edge", "odd"): {(0.0, 1.0)},
        ("diagonal", "ahead"): {(-0.2, -0.4)}, ("diagonal", "behind"): {(0.2, 0.4)}, ("diagonal", "odd"): {(1.0, 0.0)},
    }


def test_ahead_and_behind_are_mirror_images_and_the_odd_one_is_its_own() -> None:
    """Ahead and behind read opposite angles in both planes; the odd switch reads 0 or pi, unchanged by the mirror:
    three different values, two of them a mirror pair, so a reading blind to the hand still sees 2 + 1."""
    m = _module()
    assert m.ahead_and_behind_are_mirror_images()


def main() -> int:
    return run_module(globals())


if __name__ == "__main__":
    sys.exit(main())

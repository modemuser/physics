"""The quarks' switches (run 2869): the chapter, written first.

A left electron switches to a right electron wherever their difference is a root (modem.stack.both_hands, ONE-580); on
the pentagon of family SO(10)s it is an edge or a diagonal, its partner a corner, the switch a triangle, 2 + 1
(ONE-600). The same definition for quarks: left frames of the quark doublet and right frames of the up-type or
down-type right-handed quark, of one charge (+2/3 or -1/3), joined where the difference is a root. Targets: three
generations of up and down quarks (measured), so three right partners for every left quark; and the owner's claim,
the quarks switch in the electron's shape.
"""
from __future__ import annotations

import importlib
import sys

from physics.observer.dictionary import sorts
from physics.tests.targets import expected_failure, run_module


THRICE = {"electron": -3, "up": 2, "down": -1}         # three times the charge


def _module():
    return importlib.import_module("physics.modem.stack.quark_switches")


def _why() -> str:
    return _module().why_not()


def test_every_switch_is_joined_by_a_neutrino() -> None:
    """For electrons, up and down quarks alike the joining frame b - a is a neutrino root."""
    m = _module()
    assert all(m.joining_sorts(k) == {sorts.sort("neutrino")} for k in THRICE.values())


def test_the_three_kinds_on_the_pentagon() -> None:
    """Electron: left an edge or diagonal (5 + 5), right a corner, its three switches 2 + 1 triangles. Up: left a corner,
    right a corner, its four switches the two neighbouring and the two far corners. Down: left a corner, right an edge
    or diagonal, its six switches the three edges and three diagonals away from its corner."""
    m = _module()
    assert m.shape(THRICE["electron"]) == (
        (("diagonal", 5), ("edge", 5)), (("corner", 5),),
        ((("corner, spread", 1), ("corner, three in a row", 2)), (("corner, spread", 2), ("corner, three in a row", 1))))
    assert m.shape(THRICE["up"]) == ((("corner", 15),), (("corner", 15),), ((("far corner", 2), ("neighbour corner", 2)),))
    assert m.shape(THRICE["down"]) == ((("corner", 15),), (("diagonal", 15), ("edge", 15)),
                               ((("diagonal away from the corner", 3), ("edge away from the corner", 3)),))


@expected_failure(_why)
def test_target_every_left_quark_has_three_right_partners() -> None:
    m = _module()
    assert all(m.partners_per_left(k) == {3} for k in (THRICE["up"], THRICE["down"])), _why()


@expected_failure(_why)
def test_target_the_quarks_switch_in_the_electrons_shape() -> None:
    """Left frame an edge or diagonal of the pentagon, right frame a corner, three switches, two triangles of one shape
    and one of the other, as for the electron."""
    m = _module()
    assert all(m.shape(k) == m.shape(THRICE["electron"]) for k in (THRICE["up"], THRICE["down"])), _why()


def main() -> int:
    return run_module(globals())


if __name__ == "__main__":
    sys.exit(main())

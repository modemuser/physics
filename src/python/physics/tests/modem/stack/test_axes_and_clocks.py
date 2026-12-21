"""The three axes and the tick's clocks (run 2866): the chapter, written first.

An electron's three switches go from its own copy to the three other copies of a family SO(10) and point, on the links,
along three mutually perpendicular axes (ONE-598, ONE-599). The tick W (order 30) and its clocks W^15, W^10, W^6
(CRY-1014) act on E8. Targets: the three generations (measured) are three, alike in their charges and different in
mass, so something of the machine must tell the three switches apart or put them in an order; the lead read here: the
clock of three keeps a family and an electron's copy and cycles its three switches, the three axes in a fixed order.
"""
from __future__ import annotations

import importlib
import sys

from physics.tests.targets import expected_failure, run_module


def _module():
    return importlib.import_module("physics.modem.stack.axes_and_clocks")


def test_the_tick_keeps_the_standard_model_and_permutes_the_five_family_so10s() -> None:
    """W carries the gluons, the W's and the hypercharge into themselves, so it permutes the five family SO(10)s."""
    m = _module()
    assert m.tick_keeps_the_standard_model()
    assert sorted(m.family_permutation(1)) == list(range(5))


def test_the_clocks_of_two_and_three_keep_every_copy() -> None:
    """W^15, W^10 and W^5 keep all five family SO(10)s and every one of their copies."""
    m = _module()
    assert all(m.clocks_keep_every_copy(p) for p in (5, 10, 15))


def test_the_clock_of_five_carries_the_families_round_a_pentagon() -> None:
    """W and W^6 move the five families alike, in one cycle of five."""
    m = _module()
    assert m.family_permutation(1) == m.family_permutation(6)
    assert len(m.pentagon()) == 5


def test_left_electrons_are_edges_and_diagonals_right_electrons_corners() -> None:
    """A left electron lies in two families: the five row electrons are the pentagon's edges, the five split ones its
    diagonals (ONE-584). A right electron lies in four families and misses one: a corner."""
    from physics.modem.stack import both_hands as BH
    m = _module()
    assert m.rows_are_edges()
    assert sorted(m.right_corner(b) for b in BH.right()) == [0, 1, 2, 3, 4]


def test_a_switch_is_a_triangle_and_its_lead_is_the_triangles_shape() -> None:
    """The switch a -> b is the triangle of a's two corners and b's missing one; the thirty switches give the ten
    triangles three times each. Its mean lead is 2/5 for three corners in a row (two sides of the pentagon, the golden
    gnomon) and 1/5 for spread corners (one side, the golden triangle): the 2 + 1 of every electron is the pentagon's two
    shapes of triangle on its edge or diagonal."""
    m = _module()
    assert m.switches_are_the_triangles()
    assert m.lead_is_the_triangles_shape()


def _not_cycled() -> str:
    return _module().why_not_cycled()


@expected_failure(_not_cycled)
def test_target_the_clock_of_three_cycles_an_electrons_three_switches() -> None:
    """W^10 keeps some family SO(10) and, for every left electron in one of its copies, keeps the electron's copy and
    carries its three switches round in a cycle of three."""
    m = _module()
    assert m.clock_cycles_the_switches(10), _not_cycled()


def main() -> int:
    return run_module(globals())


if __name__ == "__main__":
    sys.exit(main())

"""The ladder of resolution (run 2861): the chapter, written first.

The day of thirty ticks is three commuting clocks, of two, three and five (CRY-1014, CRY-973). Read in groups of 30/p
ticks, only the clock of p moves: in halves of a day (15) the electron and the neutrino swap, in thirds (10) the
colour links cycle, in fifths (6) the pentagon steps one corner. Target: what each clock keeps still, with its own
turning part, is one of E8's three maximal subalgebras E7 x SU(2), E6 x SU(3), SU(5) x SU(5) (Dynkin 1952); E8's
fourth, SO(10) x SU(4), needs a clock of four, which the day has not.
"""
from __future__ import annotations

import importlib
import sys

from physics.tests.targets import run_module


def _module():
    return importlib.import_module("physics.modem.stack.resolution_ladder")


def test_the_links_follow_the_tick() -> None:
    """On every root the links of the turned root are the turned links (still_five.turned), and the tick has order 6
    on the links: the day is the identity there."""
    m = _module()
    assert m.links_follow_the_tick()
    assert m.order_on_links() == 6


def test_target_each_grouping_moves_one_clock_alone() -> None:
    """In groups of 15 ticks the links swap the electron's and the neutrino's landings and the pentagon stays; in
    groups of 10 the three colour links cycle, link four and the pentagon stay; in groups of 6 the links stay and the
    pentagon steps one corner."""
    m = _module()
    assert m.what_moves(15) == {"links": "electron and neutrino swap", "pentagon": 0}
    assert m.what_moves(10) == {"links": "colour links cycle", "pentagon": 0}
    assert m.what_moves(6) == {"links": "still", "pentagon": 1}


def test_target_each_clock_keeps_a_storey_and_with_its_turn_makes_a_maximal_subalgebra() -> None:
    """The roots kept still by the clocks of 2, 3, 5 (W^15, W^10, W^6) are E7, E6 and A4 = E4 (126 rank 7, 72 rank 6,
    20 rank 4); the roots at right angles to all a clock keeps are its turning part, A1, A2, A4 (2 rank 1, 6 rank 2,
    20 rank 4), and the clock moves every one of them, with order p: E7 x A1, E6 x A2, A4 x A4, Dynkin's three
    maximal subalgebras of E8 of these kinds."""
    m = _module()
    assert m.kept(15) == (126, 7) and m.kept(10) == (72, 6) and m.kept(6) == (20, 4)
    assert m.turning(2) == (2, 1) and m.turning(3) == (6, 2) and m.turning(5) == (20, 4)
    assert all(m.clock_moves_all_its_turning_roots(p) for p in (2, 3, 5))


def test_the_fourth_stands_apart() -> None:
    """No power of the tick keeps a D5 (40 roots, rank 5): E8's fourth maximal subalgebra of this family, SO(10) x
    SU(4), would need a clock of four, and four does not divide the day of thirty."""
    m = _module()
    kept = {g: m.kept(g) for g in range(1, 31) if 30 % g == 0}
    assert (40, 5) not in kept.values()
    assert 30 % 4 != 0


def main() -> int:
    return run_module(globals())


if __name__ == "__main__":
    sys.exit(main())

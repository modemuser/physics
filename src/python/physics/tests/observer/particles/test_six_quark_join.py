"""The one join of quarks in which everything seen cancels: all six at once (run 2968). An EQUATION chapter, written first;
the owner's: look for the join, build it in.

Targets: 't Hooft 1976, an instanton turns every kind of quark from one hand to the other at once; the Higgs's charges, one
half and one half, on every turn of a quark.
"""
from __future__ import annotations

import importlib
import math
import sys
from fractions import Fraction

from physics.tests.targets import run_module

HALF = Fraction(1, 2)


def _m():
    return importlib.import_module("physics.observer.particles.six_quark_join")


def test_target_a_quarks_turn_has_the_higgs_charges() -> None:
    """right half in, left half out: no colour, no electric charge, (Y, T3) a half each, up types against down types"""
    m = _m()
    assert m.charges_of_a_turn("down") == {(HALF, HALF, 0)} and m.charges_of_a_turn("up") == {(-HALF, -HALF, 0)}
    assert not m.a_turn_has_colour()


def test_a_turn_on_the_five_places() -> None:
    """three generations and the ring's two spare places: an up type counts two on its own, a down type and an electron
    one on each of the three"""
    m = _m()
    assert m.own_turns("up") == {(2, 0, 0, 0, 0), (0, 2, 0, 0, 0), (0, 0, 2, 0, 0)}
    assert m.own_turns("down") == m.own_turns("leptons") == {(1, 1, 1, 0, 0)}


def test_up_down_and_strange_alone_do_not_cancel() -> None:
    assert _m().cancels(1, 2) == (False, False)


def test_pairs_cancel_charges_and_not_generations() -> None:
    assert _m().cancels(1, 1) == _m().cancels(2, 2) == (True, False)


def test_target_only_all_six_cancel() -> None:
    """of every join of up to three up types and up to three down types, whatever generation each half has"""
    assert _m().joins_that_cancel() == ((3, 3),)


def test_what_is_left_over_only_the_spare_places_see() -> None:
    assert _m().left_over() == {(5, 5, 5, 0, 0)}


def test_the_boost_does_not_change_it() -> None:
    """the join goes as the product of the six masses, and a boost keeps the product of a kind's three"""
    boost = importlib.import_module("physics.observer.particles.boost_of_the_wheel")
    assert all(abs(math.prod(boost.stretched(s, k)) - 1) < 1e-6 for s in ("down", "up") for k in (1.5, 3.0))


def main() -> int:
    return run_module(globals())


if __name__ == "__main__":
    sys.exit(main())

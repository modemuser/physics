"""The weak bracket's plane and the coil's plane are one (run 2929). An EQUATION chapter, written first.

The body matrix stands on the two ends of the weak bracket, where half a day is the quarter turn J. The shift stands on
the coil's plane (q, p) of E9. Here half a day on the coil, R, is not taken from J: it is worked out from what a state
must do, and then the maps between the two planes that fit J and R are counted.

Targets, established physics: an electron left alone stays an electron (it does not decay: Borexino 2015), so a state
that comes back comes back with its shift; half a day takes a state to its weak partner; Weyl's relation (Weyl 1927).
"""
from __future__ import annotations

import importlib
import sys

from physics.tests.targets import run_module

SECTORS = ("leptons", "down", "up")


def _m():
    return importlib.import_module("physics.observer.particles.one_plane")


def _f():
    return importlib.import_module("physics.observer.particles.one_formula")


def test_target_a_state_comes_back_with_its_shift() -> None:
    """of all maps of the coil's plane that keep areas, turns or not, those that bring the shift back after two days have
    R^2 = -1; with equal ends others do too, so it is the unequal ends that ask for it"""
    m = _m()
    assert all(m.return_forces_a_quarter(*m.ends(s)) for s in SECTORS) and not m.return_forces_a_quarter(1, 1)


def test_target_the_weak_partner_comes_with_its_shift() -> None:
    """asked on its own, without the return: one map that takes every body's shift to its partner's, signs left free; it
    is the same R^2 = -1"""
    assert _m().traces_that_carry_to_the_partner() == {0}


def test_e9_has_such_a_motion() -> None:
    """going along the coil, t to e^(i phi) t, keeps E9's centre; a quarter of the way it is such a map. The day's mirrors
    alone are not: half a day of them leaves the generations' step where it is"""
    m = _m()
    assert m.along_the_coil_keeps_areas() and m.places_with_square_minus_one() == {1, 3}
    assert m.mirrors_alone_leave_the_step() and not m.returns(m.mirrors_alone(), *m.ends("leptons"))


def test_the_states_go_round_at_this_rate() -> None:
    """worked out from the lifted day only: in one tick the weak doublets turn by odd sixtieths of a round, everything
    else by even ones; the coil needs an odd number of sixtieths a tick"""
    m = _m()
    needed = m.rates_that_return()
    assert m.sixtieths_a_tick("doublets") <= needed and not m.sixtieths_a_tick("others") & needed


def test_one_map_fits_between_the_planes() -> None:
    """phi J = R phi: the maps are one map, times a size, turned; any of them gives delta,
    and minus delta if the coil goes round the other way. A map that does not fit takes
    half a day on the one plane to something else on the other"""
    m, f = _m(), _f()
    assert m.free_numbers_of_the_map() == 2 and m.they_are_turns_and_sizes()
    assert all(m.turns_through_every_map(s) == {f.phase(s)} for s in SECTORS)
    assert all(m.turns_through_every_map(s, hand=-1) == {-f.phase(s)} for s in SECTORS)
    assert not m.fits(m.a_skew_map())


def test_the_equation_uses_this_map() -> None:
    """the places and shares of a day on the coil are the body matrix carried over by one of these maps"""
    assert all(_m().is_the_equations_shift(s) for s in SECTORS)


def main() -> int:
    return run_module(globals())


if __name__ == "__main__":
    sys.exit(main())

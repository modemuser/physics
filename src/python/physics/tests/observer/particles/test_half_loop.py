"""The generation step picks the second loop's mirror, and half that loop joins the up quarks (run 2936).
An EQUATION chapter, written first.

The second loop is the day with its weak mirror exchanged. Five mirrors do it alike (test_one_exchange), and the package
took the first of them. The equation's second put-in says that what acts leaves the generation step still. It is asked here
of the mirror that comes in.

Targets, established physics: a mass takes a left state to its own right state with colour and charge kept (Dirac 1928);
every quark has a mass, the up quark 2.16 MeV (Particle Data Group). No ratio is judged here.
"""
from __future__ import annotations

import importlib
import sys

from physics.tests.targets import expected_failure, run_module

SECTORS = ("leptons", "down", "up")


def _m():
    return importlib.import_module("physics.observer.particles.half_loop")


def test_the_step_leaves_one_of_the_five_still() -> None:
    """and it is the mirror that joins an electron's own halves"""
    m = _m()
    assert m.left_still_by_the_step() == 1 and m.is_the_electrons_own()


def test_it_sits_on_the_two_places_without_a_generation() -> None:
    m = _m()
    assert m.places_of_the_mirror() == m.places_without_a_generation() and len(m.places_without_a_generation()) == 2


def test_the_two_places_are_neighbours_in_half_the_orders() -> None:
    """the mirror that comes in joins neighbours of the ring's walk (test_mirror_order): four of the eight orders, the
    package's among them"""
    m = _m()
    assert m.orders_that_allow_it() == (4, 8) and m.the_packages_order_allows_it()


def test_every_module_has_the_same_second_loop() -> None:
    assert _m().one_loop_everywhere()


def test_target_half_the_loop_takes_every_up_quark_to_its_own_right_half() -> None:
    """after twelve of its twenty-four ticks, colour home, charge kept; the electron and the down quark have no tick at
    which all three generations are on their own halves"""
    m = _m()
    assert m.all_on_their_own_halves("up") == {12}
    assert m.all_on_their_own_halves("leptons") == set() == m.all_on_their_own_halves("down")
    assert m.colour_is_home_at_the_half()


def test_target_all_three_modes_go_over_whole() -> None:
    """the still one too, which no turn of the equation reaches (test_still_turns: 0, 1, 1); the half loop leaves the
    generation step still"""
    m = _m()
    assert m.shares_at_the_half("up") == (1, 1, 1)
    assert m.shares_at_the_half("leptons") == (0, 0, 0) == m.shares_at_the_half("down")
    assert m.half_leaves_the_step_still()


def test_electron_and_down_quark_leave_the_generations_at_the_half() -> None:
    """their left halves land on states of the same charge that are in none of the three generations"""
    m = _m()
    assert m.lands_in_a_generation("up") and not m.lands_in_a_generation("leptons")
    assert not m.lands_in_a_generation("down") and all(m.charge_is_kept(s) for s in SECTORS)


def test_after_sixty_ticks_the_day_is_home_and_the_loop_at_its_half() -> None:
    m = _m()
    assert m.after_sixty() == {"day": 0, "second": 12}


@expected_failure("the equation does not say how a turn counts that comes once in a loop, so the lightest up quark has no "
                  "mass in it; measured 2.16 MeV")
def test_target_every_up_quark_has_a_mass() -> None:
    from physics.observer.particles import one_formula as F
    assert min(F.masses("up")) > 1e-9


def main() -> int:
    return run_module(globals())


if __name__ == "__main__":
    sys.exit(main())

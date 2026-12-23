"""Between two swaps a body is light: the wait is a flight along the stack (run 2937). An EQUATION chapter, written first.

Light is two chronons far apart that meet only where it starts and where it ends. A body is the same with the meetings
repeated: its left half flies, swaps for its right half, flies back. Run 1744 dealt the swaps at a fixed distance and did
not find Dirac's motion. Here a flight may take any number of frames, as light's does.

Targets, established physics: Dirac's walk on a line, cos w = cos(mu) cos(k), and on the four links (Bisio, D'Ariano, Tosini
2015); E^2 = m^2 + p^2 as the step closes (Dirac 1928); a mass is a sum over ways with a corner wherever the particle turns
back (Feynman and Hibbs 1965), with about m t corners in a time t (Jacobson and Schulman 1984); light goes one link a step.
No ratio of masses is judged here.
"""
from __future__ import annotations

import importlib
import sys
from fractions import Fraction

from physics.tests.targets import run_module

SECTORS = ("leptons", "down", "up")
MOMENTA = (0.0, 0.1, 0.4, 1.3, 2.9)
FRAMES = range(-6, 7)


def _m():
    return importlib.import_module("physics.observer.particles.flight")


# ---- the wait, on E9 ----------------------------------------------------------------------------------------------------

def test_one_mirror_for_every_wait() -> None:
    """from the left half in one frame to its own right half n frames on: one mirror of E9 for each n, on the electron and
    the down quark; none for any n on the up quark"""
    m = _m()
    for n in FRAMES:
        assert m.mirrors_to_the_right_half("leptons", n) == {1} == m.mirrors_to_the_right_half("down", n)
        assert m.mirrors_to_the_right_half("up", n) == {0}


def test_the_angle_between_the_halves_says_how_many_mirrors() -> None:
    """sixty degrees, one mirror; ninety, two, of the equation's twenty and of all 120"""
    m = _m()
    assert {s: m.angle_between_the_halves(s) for s in SECTORS} == {"leptons": {60}, "down": {60}, "up": {90}}
    for all_of_them in (False, True):
        assert {s: m.mirrors_needed(s, all_of_them) for s in SECTORS} == {"leptons": {1}, "down": {1}, "up": {2}}


def test_no_frame_is_told_from_another() -> None:
    """a frame up commutes with every mirror and with the tick: the swap is the same wherever the flight has got to"""
    m = _m()
    assert m.a_frame_up_commutes_with_the_mirrors() and m.a_frame_up_commutes_with_the_tick()


def test_a_mirror_goes_along_one_link() -> None:
    assert _m().links_a_mirror_may_use() == {0, 1}


# ---- all waits, added up ------------------------------------------------------------------------------------------------

def test_the_chance_to_swap_does_not_depend_on_the_wait() -> None:
    """of a flight not yet ended the same part swaps at every step, and nothing is lost; were all waits up to twenty alike,
    or the n-th one n times less, the chronon would have to know how long it has flown"""
    m = _m()
    assert m.spread_of_the_chance(m.flights(0.3, 400)) < 1e-9 and abs(m.total(m.flights(0.3, 400)) - 1) < 1e-9
    assert abs(m.spread_of_the_chance([1.0] * 20) - (1 / 14 - 1 / 20)) < 1e-9       # one of 20 left, .., one of 14 left
    assert m.spread_of_the_chance([1.0 / n for n in range(1, 400)]) > 0.1


def test_target_the_sum_over_all_flights_is_diracs_walk() -> None:
    m = _m()
    for k in MOMENTA:
        assert m.flights_against_the_walk(0.3, k, 11) < 1e-12
        assert m.walk_against_dirac(0.3, k) < 1e-9


def test_target_the_same_on_the_four_links() -> None:
    m = _m()
    for k in ((0.1, 0.2, 0.3), (0.5, -0.2, 0.9), (1.0, 0.4, -0.7)):
        assert m.four_links_against_dirac(0.3, k) < 1e-9


def test_target_energy_mass_and_momentum_as_the_step_closes() -> None:
    """E^2 = m^2 + p^2; the miss falls as the step squared"""
    m = _m()
    coarse, fine = m.miss_of_the_mass_shell(0.3, 0.4, 1.0), m.miss_of_the_mass_shell(0.3, 0.4, 0.1)
    assert fine < 1e-3 and 80 < coarse / fine < 120


def test_target_light_goes_one_link_a_step() -> None:
    m = _m()
    assert all(m.walk_against_dirac(0.0, k) < 1e-9 and abs(m.phase(0.0, k) - k) < 1e-9 for k in MOMENTA)


def test_a_fixed_wait_stands_still() -> None:
    """each flight is undone by the next: the phase is the same at every momentum, on a line and on the four links"""
    m = _m()
    for wait in (1, 5, 8):
        assert m.fixed_wait_moves(wait) < 1e-9 and m.fixed_wait_moves_on_four_links(wait) < 1e-6


# ---- how far -----------------------------------------------------------------------------------------------------------

def test_target_about_m_t_corners_in_a_time_t() -> None:
    """so a flight is about 1/mu links, the Compton length; m t = 10.5, since at a whole number two counts weigh the same"""
    m = _m()
    assert m.corners_that_weigh_most(0.0105, 1000) == 10 == m.corners_that_weigh_most(0.0021, 5000)


def test_the_days_two_kinds_of_ticks_are_flights_out_and_back() -> None:
    """a walker at the body's speed p/E flies out longer than back by its even ticks over its odd ones"""
    m = _m()
    assert {s: m.out_over_back_by_the_day(s) for s in SECTORS} == {"leptons": 2, "down": Fraction(26, 25),
                                                                "up": Fraction(4, 3)}
    assert all(m.out_over_back_misses(s) < 1e-9 for s in SECTORS)


# ---- the up quark -------------------------------------------------------------------------------------------------------

def test_there_are_five_up_quarks_a_colour_not_three() -> None:
    """what the twenty mirrors make of them: five left, five right; two of each on the ring's places without a generation"""
    assert _m().ups_of_a_colour() == (5, 5)


def test_the_still_up_is_light_only_if_it_may_not_fly_on_from_there() -> None:
    """two turns in one step join the still mode's halves by the angle squared; one of them alone, if the chronon may fly on
    from the empty place, gives the still mode a mass of the angle itself"""
    m = _m()
    for angle in (0.1, 0.01):
        assert m.pairs_that_join_the_still_mode() == 2
        assert all(abs(x - m.squared_sine(angle)) < 1e-9 for x in m.joined_in_one_step(angle))
        assert all(abs(x - angle) < 1e-9 for x in m.mass_if_it_flies_on(angle))


def main() -> int:
    return run_module(globals())


if __name__ == "__main__":
    sys.exit(main())

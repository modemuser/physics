"""Each tick at its own place on the coil: the ticks' squares add by E9's own form (run 2955). An EQUATION chapter, written first.

Targets: Parseval 1799, a sum of squares is the same over the places and over the frames; the equation's energy, E = 15 w^2 +
10 c^2 + 6 r^2 + s^2, and its momentum p, on every root and every body.
"""
from __future__ import annotations

import importlib
import sys

from physics.tests.targets import run_module


def _m():
    return importlib.import_module("physics.observer.particles.ticks_on_the_coil")


def test_target_energy_is_the_size_of_one_state_of_e9() -> None:
    """the day's hub, each tick at its place, is one element of E9; what it makes of a state has the size E, frame by frame"""
    assert _m().size_off_the_energy() < 1e-9


def test_target_the_four_clocks_are_the_frames_reached() -> None:
    """in a day of sixty ticks: no frame on for the steady part, 30 for weak, 20 and 40 for colour, 12, 24, 36, 48 for the ring"""
    m = _m()
    assert m.frames_reached() == {"steady": (0,), "weak": (30,), "colour": (20, 40), "ring": (12, 24, 36, 48)}
    assert m.sizes_off_the_clocks() < 1e-9


def test_target_momentum_is_a_frame_against_the_one_half_a_coil_on() -> None:
    """up to one sign for all; only the steady part and the weak clock stand so"""
    assert _m().overlap_off_the_momentum() < 1e-9


def test_the_places_must_all_be_different() -> None:
    """and with a right angle from tick to tick the rates are those without a common part with 60: E8's exponents"""
    m = _m()
    assert m.rates_with_all_apart_and_a_right_angle() == m.rates_prime_to_the_day()
    assert {j % 30 for j in m.rates_prime_to_the_day()} == set(m.exponents_of_e8())


def test_the_frame_reached_so_far_does_not_do_it() -> None:
    """the other way a tick might have had a frame of its own: a state comes back to frames it has been on"""
    assert _m().vectors_that_fail_by_the_frame_reached() > 200


def test_the_body_matrix_is_what_the_plane_sees_of_that_state() -> None:
    """the places summed over; so delta is read off one state"""
    assert _m().matrix_is_the_states_own()


def main() -> int:
    return run_module(globals())


if __name__ == "__main__":
    sys.exit(main())

"""The generations' angle delta as the order of two shifts (run 2919). An EQUATION chapter, written first.

E9 has a centre: a shift up a frame and a shift down do not commute, and their order leaves a turn, in radians, the
product of their sizes. A state stands shifted by its own root, one way by its even share, the other way by its odd one.

Targets, established physics: Heisenberg's and Weyl's relation (Weyl 1927); photon and gluons take no part; every
charged fermion and every neutrino has a mass; a particle and its antiparticle have one.
"""
from __future__ import annotations

import importlib
import sys
from fractions import Fraction

from physics.tests.targets import run_module

SECTORS = ("leptons", "down", "up")
NEUTRINO_ANGLES = (Fraction(42, 169), Fraction(6, 25))


def _m():
    return importlib.import_module("physics.observer.particles.shift_order")


def test_e9_has_a_centre_and_e8_has_not() -> None:
    """the bracket [x t^m, y t^n] = [x, y] t^(m+n) + m (x, y) c on E8's own bracket and form: Jacobi holds"""
    m = _m()
    assert m.jacobi_error() < 1e-9 and m.centre_between(1, -1) == 2 and m.centre_between(0, 0) == 0


def test_target_weyls_relation() -> None:
    """the shifts as matrices on two oscillators: the order of a shift by a and one by b leaves the turn a b <r, r>"""
    assert _m().weyl_error() < 1e-9


def test_a_step_turns_by_delta() -> None:
    """half the order's turn each way, a root's length squared being two: m^2/4E^2, no factor free"""
    m = _m()
    f = importlib.import_module("physics.observer.particles.one_formula")
    for s in SECTORS:
        assert m.step_angle(s) == f.phase(s) and m.step_angle(s, back=True) == -f.phase(s)


def test_the_right_half_steps_with_the_left_or_against_it() -> None:
    """with it in the leptons and the down quarks, against it in the up quarks; the turn is the same either way"""
    m = _m()
    assert {s: m.right_half_steps(s) for s in SECTORS} == {"leptons": "with", "down": "with", "up": "against"}


def test_once_round_the_shifts_close_and_the_turn_stays() -> None:
    m = _m()
    assert all(m.once_round(s) == (True, 3 * m.step_angle(s)) for s in SECTORS)


def test_every_allowed_mirror_carries_the_shifted_states_along() -> None:
    assert _m().mirrors_carry_the_shift()


def test_how_far_each_state_steps() -> None:
    """length squared of the step: matter 2, the neutrinos' partners 6, what the generations share nought"""
    assert _m().step_lengths() == {"L": {2}, "e": {2}, "Q_up": {2}, "Q_down": {2}, "u": {2}, "d": {2},
                                   "neutrino": {2}, "partner": {6}, "W": {0}, "gluon": {0}}


def test_the_charged_masses_are_the_equations() -> None:
    m = _m()
    assert all(m.against_the_equation(s) < 1e-9 for s in SECTORS)


def test_target_particle_and_antiparticle() -> None:
    m = _m()
    assert all(abs(a - b) < 1e-9 for s in SECTORS for a, b in zip(m.masses_squared(s), m.masses_squared(s, True)))


def test_target_the_neutrinos() -> None:
    m = _m()
    for d in NEUTRINO_ANGLES:
        a, b = m.neutrinos_squared(d), m.neutrinos_squared(d, True)
        assert min(a) > 1e-9 and max(abs(x - y) for x, y in zip(a, b)) < 1e-9


def main() -> int:
    return run_module(globals())


if __name__ == "__main__":
    sys.exit(main())

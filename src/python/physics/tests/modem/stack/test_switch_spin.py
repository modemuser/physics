"""The switches as spin (run 2873): the chapter, written first.

A left electron a has three switches a -> b_k (modem.stack.both_hands), three perpendicular axes of space by the
dictionary (ONE-599). Measured: the electron has spin one half (Uhlenbeck and Goudsmit 1925; Stern and Gerlach 1922),
J^2 = 3/4, a full turn gives -1 (Rauch et al. 1975, neutron interferometry), and spin and statistics go together
(Pauli 1940): the full turn is -1 on every fermion and +1 on every boson. Here the rotations are the ones that turn the
three switches into each other: J_1, J_2, J_3 on the electron's four states (a, b_1, b_2, b_3) with
[J_i, X_j] = i eps_ijk X_k, X_k = |b_k><a| + |a><b_k| the switch. The machine's own full turn of a switch is its lift
to E8's group done twice, exp(i pi H_nu), acting as (-1)^<r, nu> on the root r.
"""
from __future__ import annotations

import importlib
import sys

from physics.tests.targets import expected_failure, run_module


def _module():
    return importlib.import_module("physics.modem.stack.switch_spin")


def test_the_switches_neutrinos_are_roots_at_sixty_degrees_and_each_switch_is_its_reflection() -> None:
    m = _module()
    for a in m.electrons():
        assert m.gram(a) == ((2, 1, 1), (1, 2, 1), (1, 1, 2))
        assert m.switch_is_the_reflection(a)


def test_in_the_electrons_two_families_a_switch_is_sixteen_plus_ten_to_sixteen() -> None:
    """In both family SO(10)s holding the electron, the three neutrinos are (10, 6) roots and the partners'
    differences copy SU(4) roots: a + nu = b is 16 + 10 -> 16 (the shape of SO(10)'s mass coupling, Georgi 1975,
    Fritzsch and Minkowski 1975)."""
    m = _module()
    assert all(m.switches_are_the_mass_coupling(a) for a in m.electrons())


def test_each_switch_lifted_and_done_twice_is_minus_one_on_both_hands_plus_one_on_the_neutrino() -> None:
    m = _module()
    for a in m.electrons():
        for v in m.full_turn_of_a_switch(a).values():
            assert v == {"electron": -1, "partner": -1, "neutrino": 1, "flipped": 112}


def test_the_rotations_of_the_switches_are_one_so3() -> None:
    """[J_i, X_j] = i eps_ijk X_k has one solution, and the J close: [J_1, J_2] = i J_3."""
    m = _module()
    for a in m.electrons():
        assert m.rotation_solution_dimension(a) == 0
        assert m.rotations_close(a)


def _why_spin() -> str:
    return _module().why_not_spin()


def _why_sign() -> str:
    return _module().why_no_fermion_sign()


@expected_failure(_why_spin)
def test_target_the_electron_has_spin_one_half() -> None:
    m = _module()
    assert all(m.spin_of_the_electron(a) == 0.75 for a in m.electrons()), _why_spin()


@expected_failure(_why_spin)
def test_target_a_full_turn_is_minus_one_on_the_electron() -> None:
    m = _module()
    assert all(m.full_turn_on_the_electron(a) == -1 for a in m.electrons()), _why_spin()


@expected_failure(_why_sign)
def test_target_a_full_turn_from_the_switches_is_the_fermion_sign() -> None:
    """Some product of the switches' lifted full turns is -1 on exactly the 128 fermion roots of a family SO(10)
    holding the electron, +1 on the 112 bosons."""
    m = _module()
    assert all(m.fermion_sign_from_switches(a) for a in m.electrons()), _why_sign()


def main() -> int:
    return run_module(globals())


if __name__ == "__main__":
    sys.exit(main())

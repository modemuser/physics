"""Kramers on the day's electron (run 2875): the chapter, written first.

The day's electron masses (ONE-042, ONE-608) pair ring mode k with -k. Kramers (1930): an antiunitary T commuting with
the masses with T^2 = -1 pairs every level with an orthogonal partner T psi; for half-integer spin T^2 = -1 (Wigner
1932). The machine's time reversal: a mirror g of the fifteen (g W = W^-1 g, kinds and charge kept; ONE-573) lifted to
E8's signs, sigma(E_a) = eta(a) E_(ga), with complex conjugation K: T = sigma K, T^2 E_a = eta(a) eta(ga) E_a. Every
choice of signs on the simple roots gives a lift; the lifts' squares are chi_0(a) (-1)^((a + ga) . y), y in (Z/2)^8.
"""
from __future__ import annotations

import importlib
import sys

from physics.tests.targets import expected_failure, run_module


def _module():
    return importlib.import_module("physics.observer.particles.kramers")


def test_a_mirror_lift_is_an_automorphism() -> None:
    m = _module()
    assert all(m.lift_is_an_automorphism(i) for i in range(len(m.mirrors())))


def test_the_pairing_of_k_and_minus_k_is_complex_conjugation() -> None:
    """The day is real on the electron's block, so K maps each ring mode k onto -k and keeps every mass; K^2 = +1."""
    m = _module()
    assert m.day_is_real() and m.conjugation_pairs_the_modes()


def test_every_lift_keeps_the_five_right_electrons() -> None:
    m = _module()
    assert m.every_lift_keeps_the_five_e()


def test_the_lifts_that_keep_the_masses_square_to_plus_one() -> None:
    """120 of the 15 x 256 lifts keep the electron's day masses; on every electron state their T^2 is +1."""
    m = _module()
    assert len(m.keeping_lifts()) == 120 and m.keeping_lifts_square_to_plus_one()


def test_a_keeping_mirror_lift_pairs_k_with_minus_k_unitarily() -> None:
    """The unitary sigma (not sigma K) carries ring mode k to -k on the e states, for every keeping lift."""
    m = _module()
    assert all(all(v == -k for k, v in m.maps_mode(i, y, False).items()) for i, y in m.keeping_lifts())


def _why() -> str:
    return _module().why_not()


@expected_failure(_why)
def test_target_a_time_reversal_squaring_to_minus_one_on_the_electron() -> None:
    """Some lifted time-reversing mirror T = sigma K keeps the electron's day masses and has T^2 = -1 on every state
    of the electron (e and L(-1))."""
    m = _module()
    assert m.kramers_time_reversals(), _why()


@expected_failure(_why)
def test_target_its_partners_are_k_and_minus_k() -> None:
    m = _module()
    assert any(m.pairs_k_with_minus_k(t) for t in m.kramers_time_reversals()), _why()


def main() -> int:
    return run_module(globals())


if __name__ == "__main__":
    sys.exit(main())

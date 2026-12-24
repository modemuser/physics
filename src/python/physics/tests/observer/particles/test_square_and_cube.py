"""A square and a cube (run 2882): the chapter, written first.

The masses of a sector as one polynomial in its wheel's value: m_k = lambda_k^2 + kappa lambda_k^3, with lambda_k =
1 + r sqrt2 cos(delta + k turn/3). The square is the two halves of the electron (ONE-616), the clock of two; the cube
is colour's triple (epsilon_abc, a baryon), the clock of three. The cube's weight is colour's charge on the clock of
three: kappa = triality^2, zero for every lepton, one for every quark. Koide's form is the polynomial with no colour.

Targets: for the leptons, PDG's m_mu/m_e and m_tau/m_mu within 1e-4 (Koide's form survives); for the down and the up
quarks (PDG via quark_angle at one scale, within two errors as koide_table's T5 and T6), the triple's r and delta
from the sector's own wheel (the switch's side product as delta, the half share as r, ONE-617) with the counted
kappa = 1.
"""
from __future__ import annotations

import importlib
import sys

from physics.tests.targets import expected_failure, run_module


def _m():
    return importlib.import_module("physics.observer.particles.square_and_cube")


def test_triality_is_zero_on_every_lepton_and_one_on_every_quark() -> None:
    m = _m()
    assert m.triality_squares() == {"lepton": {0}, "quark": {1}}


def test_the_cube_weight_is_zero_without_colour() -> None:
    m = _m()
    assert m.cube_weight("leptons") == 0 and m.cube_weight("down") == 1 and m.cube_weight("up") == 1


def test_with_the_cube_off_the_polynomial_is_koides_form() -> None:
    """kappa = 0: the masses are the wheel's squares, Q = 2/3 at r = 1."""
    m = _m()
    ms = m.masses(1.0, 2 / 9, 0)
    assert abs(m.koide_q(ms) - 2 / 3) < 1e-12


def test_a_cube_moves_the_masses_off_two_thirds() -> None:
    m = _m()
    assert abs(m.koide_q(m.masses(1.0, 2 / 9, 1)) - 2 / 3) > 1e-3


def test_target_the_leptons_keep_koides_form() -> None:
    """Target (PDG): m_mu/m_e and m_tau/m_mu within 1e-4 from the polynomial with the leptons' cube weight."""
    m = _m()
    assert m.lepton_ratio_miss() < 1e-4


def _down() -> str:
    return _m().report("down")


def _up() -> str:
    return _m().report("up")


@expected_failure(_down)
def test_target_the_down_quarks_from_a_square_and_a_cube() -> None:
    m = _m()
    assert m.hits("down"), m.report("down")


@expected_failure(_up)
def test_target_the_up_quarks_from_a_square_and_a_cube() -> None:
    m = _m()
    assert m.hits("up"), m.report("up")


def main() -> int:
    return run_module(globals())


if __name__ == "__main__":
    sys.exit(main())

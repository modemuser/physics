"""The cube's own phase (run 2884): the chapter, written first.

One wheel for every sector, the electron's: lambda_k(delta) = 1 + r sqrt2 cos(delta + k turn/3) with r = 1 (the half
share) and the square's phase delta_2 = 2/9 (the switch's side product). The masses

    m_k = A (lambda_k(delta_2)^2 + kappa lambda_k(delta_3)^3),   kappa = triality^2,

with the cube's phase delta_3 counted, not fitted. A single wheel is blind to the tick's sense (delta -> -delta only
renames the generations); a sense shows only where two terms carry different phases. The variants:
  power        the phase goes with the power: delta_3 = (3/2) delta_2 = 1/3 (a phase per factor, 1/9 each);
  sense        the cube turns the other way (the down three runs P where the electron's runs P^-1, ONE-617):
               delta_3 = -delta_2, and with the power, -(3/2) delta_2;
  colour turn  the colour triple's turn shifts the cube by a third of a turn: delta_3 = delta_2 +- turn/3, and
               with the power, (3/2) delta_2 +- turn/3.
Only the scale A is free, so each variant predicts both mass ratios of both quark sectors.
Two wheels: the electron's for every sector ('electron'; both quark sectors then get one prediction, since kappa = 1
on both), and each sector's own ('own', added after the first run showed that): the square's phase the sector's
switch side product (2/9 leptons, 650/2601 down, 546/2209 up; ONE-617), r = 1, the cube's phase from it by the same
rules.

Targets: the leptons keep PDG's ratios within 1e-4 in every variant; the down and the up quarks' ratios m_2/m_1 and
m_3/m_2 (PDG via quark_angle), inside the window from the quoted to the one-scale value widened by two errors, for
one variant on both sectors.
"""
from __future__ import annotations

import importlib
import sys

from physics.tests.targets import expected_failure, run_module


def _m():
    return importlib.import_module("physics.observer.particles.phase_power")


def test_target_the_leptons_keep_their_ratios_in_every_variant() -> None:
    """Target (PDG): m_mu/m_e and m_tau/m_mu within 1e-4, the cube off for the leptons."""
    m = _m()
    for v in m._variants():
        for wheel in ("electron", "own"):
            assert m.lepton_ratio_miss(v, wheel) < 1e-4, (v, wheel)


def test_a_single_wheel_is_blind_to_the_sense() -> None:
    m = _m()
    assert m.masses_one_wheel(2 / 9) == m.masses_one_wheel(-2 / 9)


def _report(family: str, wheel: str = "electron"):
    return lambda: _m().report(family, wheel)


@expected_failure(_report("power"))
def test_target_the_quarks_with_the_phase_going_with_the_power() -> None:
    m = _m()
    assert m.family_hits("power"), m.report("power")


@expected_failure(_report("sense"))
def test_target_the_quarks_with_the_cube_turning_the_other_way() -> None:
    m = _m()
    assert m.family_hits("sense"), m.report("sense")


@expected_failure(_report("colour turn"))
def test_target_the_quarks_with_the_colour_turn_on_the_cube() -> None:
    m = _m()
    assert m.family_hits("colour turn"), m.report("colour turn")


@expected_failure(_report("power", "own"))
def test_target_the_quarks_on_their_own_wheels_with_the_phase_going_with_the_power() -> None:
    m = _m()
    assert m.family_hits("power", "own"), m.report("power", "own")


@expected_failure(_report("sense", "own"))
def test_target_the_quarks_on_their_own_wheels_with_the_cube_turning_the_other_way() -> None:
    m = _m()
    assert m.family_hits("sense", "own"), m.report("sense", "own")


@expected_failure(_report("colour turn", "own"))
def test_target_the_quarks_on_their_own_wheels_with_the_colour_turn_on_the_cube() -> None:
    m = _m()
    assert m.family_hits("colour turn", "own"), m.report("colour turn", "own")


def main() -> int:
    return run_module(globals())


if __name__ == "__main__":
    sys.exit(main())

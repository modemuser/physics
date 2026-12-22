"""Two phases, and what separates up from down (run 2885): the chapter, written first.

The polynomial m_k = A (lambda_k(delta_2)^2 + kappa lambda_k(delta_3)^3), lambda_k(delta) = 1 + r sqrt2 cos(delta +
k turn/3), r = 1, kappa = triality^2, has room for two phases, the square's and the cube's (ONE-620). Read first, as
a guide: the down quarks' two ratios are met by two phases, one pair near (the down switch's side product, 0); no
pair meets the up quarks' m_3/m_2 at r = 1. What separates the sectors in the structure: in the generation basis the
down quarks join their left partners one to one (I) and the up quarks every other generation (J - I) (ONE-614).
J - I is a wheel itself, 2 on the democratic mode (k = 0) and -1 on the other two, so the up quark's wheel is the
electron's times (2, -1, -1), mode by mode.

Targets (PDG via quark_angle; the window from the quoted to the one-scale ratio, two errors; ONE-620's windows):
  T1  the down quarks from two counted phases: the square the down switch's side product, the cube none;
  T2  the up quarks from two phases at r = 1 (any pair; the attempt is a scan);
  T3  the up quarks from the up joining J - I on the wheel: the electron's or the up's own phase, the square alone
      or with the cube.
Facts (not targets): the joining matrices are I (down, electron) and J - I (up), and J - I's values are (2, -1, -1)
on the modes (1, 1, 1), and the other two.
"""
from __future__ import annotations

import importlib
import sys

from physics.tests.targets import expected_failure, run_module


def _m():
    return importlib.import_module("physics.observer.particles.two_phases")


def test_the_down_quarks_join_one_to_one_and_the_up_quarks_every_other_generation() -> None:
    m = _m()
    assert m.joining("down") == ((1, 0, 0), (0, 1, 0), (0, 0, 1))
    assert m.joining("up") == ((0, 1, 1), (1, 0, 1), (1, 1, 0))


def test_the_up_joining_is_a_wheel_two_on_the_democratic_mode() -> None:
    m = _m()
    assert m.mode_values("up") == (2, -1, -1) and m.mode_values("down") == (1, 1, 1)


def _r(which: str):
    return lambda: _m().report(which)


@expected_failure(_r("down"))
def test_target_the_down_quarks_from_two_counted_phases() -> None:
    m = _m()
    assert m.down_hits(), m.report("down")


@expected_failure(_r("up phases"))
def test_target_the_up_quarks_from_two_phases() -> None:
    m = _m()
    assert m.up_two_phase_hits(), m.report("up phases")


@expected_failure(_r("up joining"))
def test_target_the_up_quarks_from_their_joining_on_the_wheel() -> None:
    m = _m()
    assert m.up_joining_hits(), m.report("up joining")


def main() -> int:
    return run_module(globals())


if __name__ == "__main__":
    sys.exit(main())

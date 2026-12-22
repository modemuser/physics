"""The phase inside the polynomial (run 2883): the chapter, written first.

Run 2882 (ONE-618) wrote a sector's masses as m_k = A (lambda_k^2 + kappa lambda_k^3), lambda_k = 1 + r sqrt2
cos(delta + k turn/3), kappa = triality^2. Brannen's (r, delta) of a quark triple are read with the cube off; with
the counted cube on, the same measured masses ask for a different wheel. The polynomial's own (A, r, delta) of a
measured triple are the targets here: three masses, three numbers, solved exactly.

Targets (quark masses from PDG via quark_angle at one scale, errors propagated; the window two errors, or the
scheme spread where wider, as angle_guesses):
  T1  the switch's side product (650/2601 down, 546/2209 up; ONE-617) is the polynomial's delta;
  T2  the electron's amplitude r = 1 (the half share) is the polynomial's r on the down quarks;
  T3  one rule of the structure's vocabulary (angle_guesses' uniform delta forms, the leptons' 2/9 their filter)
      gives the polynomial's delta for an up and a down branch at once, more often than chance gives.
Checks of the reading itself (not targets): with the cube off the polynomial's (r, delta) are Brannen's; the
polynomial's parameters give the measured masses back.
"""
from __future__ import annotations

import importlib
import sys

from physics.tests.targets import expected_failure, run_module


def _m():
    return importlib.import_module("physics.observer.particles.polynomial_phase")


def test_with_the_cube_off_the_reading_is_brannens() -> None:
    from physics.observer.particles import quark_angle as QA
    m = _m()
    for branch in ("down", "minus_down", "up", "minus_up"):
        t, p = QA.triple(branch, "common"), m.wheel_of(branch, "common", kappa=0)
        assert abs(p.r - t.r) < 1e-9 and abs(p.delta - t.delta) < 1e-9, (branch, p, t)


def test_the_polynomials_wheel_gives_the_masses_back() -> None:
    m = _m()
    for branch in ("down", "minus_down", "up", "minus_up"):
        for scale in ("common", "quoted"):
            assert m.mass_miss(branch, scale) < 1e-9, (branch, scale)


def test_colours_triple_has_equal_sides() -> None:
    """A fact of the structure (not a target): the right quarks of one ring place, one of each colour, summed, have
    equal sides: their side product is a quarter, the side-product law's largest value."""
    m = _m()
    for sector in ("down", "up"):
        (lo, hi), = m.bundles(sector)["colour triple"]
        assert lo == hi and m.side_product((lo, hi)) == 0.25


def _t1() -> str:
    return _m().report("switch")


@expected_failure(_t1)
def test_target_the_switchs_side_product_is_the_polynomials_phase() -> None:
    m = _m()
    assert m.switch_hits("down") and m.switch_hits("up"), m.report("switch")


def _t2() -> str:
    return _m().report("amplitude")


@expected_failure(_t2)
def test_target_the_electrons_amplitude_on_the_down_quarks() -> None:
    m = _m()
    assert m.unit_amplitude_hits("down"), m.report("amplitude")


def _t3() -> str:
    return _m().report("uniform")


@expected_failure(_t3)
def test_target_one_rule_gives_the_polynomials_phase_on_both_quark_sectors() -> None:
    m = _m()
    c = m.uniform_count()
    assert c["double_wide"] > max(1.0, 2 * c["expected_wide"]), m.report("uniform")


def main() -> int:
    return run_module(globals())


if __name__ == "__main__":
    sys.exit(main())

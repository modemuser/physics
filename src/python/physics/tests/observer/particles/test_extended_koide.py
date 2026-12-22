"""The extended Koide formula (run 2893): the chapter, written first.

On the lifted wheel any real cycle-invariant block scales the cycle-fixed mode alone (ONE-627); so every sector's
masses take one form, sqrt(m_k) = A f_k (1 + sqrt2 cos(delta + 2 pi k / 3)), f_0 = f, f_1 = f_2 = 1: three numbers a
sector (A, delta, f). Three numbers fit any three masses; the content is where delta and f come from. Here: the
formula, the fit of (delta, f^2) to each measured triple (a guide, not a result), the forward-and-back walk on the
circle (the owner, 22 Dec: steps forward, a bit back, forward, tending to an angle: a - a q + a q^2 - ... = a/(1+q)),
and every measured table the formula speaks to as a target, each with the (delta, f) the machine has built so far.

Facts: the formula at (2/9, 1) is Koide's; the fit returns each triple; the walk tends to a/(1+q).
Targets (the machine's values: leptons 2/9 and 1, ONE-623; up quarks 2/9 by the sum join, ONE-624, f = 0 from E8's
up Yukawa; down quarks 650/2601, ONE-624, and f^2 of exp(ad Phi), ONE-627):
  the down quarks' m_s/m_d and m_b/m_s (PDG at one scale, windows of phase_power);
  the up quarks' m_c/m_u and m_t/m_c;
  the neutrinos' Delta m^2_32 / Delta m^2_21 (PDG S067, normal ordering), at the doublet's values (2/9, 1);
  the Cabibbo element |V_us| (PDG CKM review, global fit), from E8's up and down blocks on the wheel.
"""
from __future__ import annotations

import importlib
import math
import sys

from physics.tests.targets import expected_failure, run_module


def _m():
    return importlib.import_module("physics.observer.particles.extended_koide")


def test_the_formula_at_two_ninths_and_one_is_koides() -> None:
    assert _m().lepton_ratio_miss() < 1e-4


def test_the_fit_returns_each_triple() -> None:
    m = _m()
    for sector in ("leptons", "down", "up"):
        assert m.fit_miss(sector) < 1e-6, sector


def test_the_w_pairs_whole_modes() -> None:
    """corrected 22 Dec (run 2896): the up and the down generations are compared through the W's own bracket, which the
    cycle keeps; the first version compared bare basis signs and gave 1/3 and 2/3"""
    m = _m()
    assert m.w_commutes_with_the_cycle()
    assert m.mixing_is_a_permutation()


def test_the_walk_tends_to_a_over_one_plus_q() -> None:
    m = _m()
    sums = m.walk(2 / 9, math.sqrt(2) - 1, 60)
    assert abs(sums[-1] - (2 / 9) / math.sqrt(2)) < 1e-12
    assert sums[0] > sums[-1] > sums[1]


@expected_failure(lambda: _m().report("down"))
def test_target_the_down_quarks_from_the_machines_values() -> None:
    m = _m()
    assert m.hits("down"), m.report("down")


@expected_failure(lambda: _m().report("up"))
def test_target_the_up_quarks_from_the_machines_values() -> None:
    m = _m()
    assert m.hits("up"), m.report("up")


@expected_failure(lambda: _m().report_neutrinos())
def test_target_the_neutrinos_splittings_ratio() -> None:
    m = _m()
    assert m.neutrinos_hit(), m.report_neutrinos()


@expected_failure(lambda: _m().report_cabibbo())
def test_target_the_cabibbo_element() -> None:
    m = _m()
    assert m.cabibbo_hits(), m.report_cabibbo()


@expected_failure(lambda: _m().report_pairing())
def test_target_the_w_pairs_the_generations_in_order() -> None:
    """|V_ud|, |V_cs| and |V_tb| are the largest of their rows (PDG CKM review, global fit)"""
    m = _m()
    assert m.pairing() == m.measured_pairing(), m.report_pairing()


def main() -> int:
    return run_module(globals())


if __name__ == "__main__":
    sys.exit(main())

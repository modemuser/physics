"""The electric charge on the generation wheel (run 2899): the chapter, written first.

ONE-634: of all neutral, colourless directions of E8 only the charge tells the down quarks (-1/3) from the charged
leptons (-1). Where can it enter the masses, and does it fall on one generation?

Facts: the charge commutes with the cycle, with both Higgs joins and with everything neutral, so any number of charge
factors in a product is one number for all three modes. The direction that reads the modes differently is the circle
J the cycle leaves beside E7 (ONE-632): 0 on the kept mode, +1 and -1 on the two others, in every family; the wheel's
phase is the amount of J in it. Georgi and Jarlskog's relation (1979; m_b = m_tau, m_s = m_mu / 3, m_d = 3 m_e) is the
charge ratio 3 to the power J on the leptons' masses.
Targets: the down quarks' two ratios from the leptons' by the charge ratio to the power J; the heavier member of each
generation by its charge.
"""
from __future__ import annotations

import importlib
import sys

from physics.tests.targets import expected_failure, run_module


def _m():
    return importlib.import_module("physics.observer.particles.charge_on_the_wheel")


def test_the_charge_is_blind_to_generations() -> None:
    m = _m()
    assert m.charge_commutes_with(("cycle", "higgs", "second"))
    for name in ("L", "e", "Q_down", "d", "Q_up", "u"):
        assert m.charge_on_modes_is_one_number(name), name


def test_the_cycles_circle_reads_nought_plus_minus() -> None:
    m = _m()
    for name in ("L", "e", "Q_down", "d", "Q_up", "u"):
        assert m.circle_on_modes(name) in ((0, 1, -1), (0, -1, 1)), name
        assert m.circle_on_modes(name) == m.circle_on_modes("L"), name


def test_the_phase_is_the_amount_of_the_circle() -> None:
    """1 + c P + conj(c) P^-1 = 1 + sqrt2 cos(delta) C - sqrt2 sin(delta) (sqrt3/2) J', C = (P + P^-1)/2 and J' the
    circle on the modes, at any delta"""
    assert _m().phase_identity_error() < 1e-10


def test_three_to_the_power_of_the_circle_is_georgi_jarlskog() -> None:
    m = _m()
    tau, e, mu = m.georgi_jarlskog_factors()
    assert (round(tau, 9), round(e, 9), round(mu * 3, 9)) == (1, 3, 1)


@expected_failure(lambda: _m().report())
def test_target_the_down_quarks_from_the_leptons() -> None:
    m = _m()
    assert m.down_hits(), m.report()


@expected_failure(lambda: _m().report_order())
def test_target_less_charge_is_heavier() -> None:
    """the owner's remark as a rule: in every generation the member with the smaller |charge| is the heavier"""
    m = _m()
    assert not m.exceptions_to_less_charge_is_heavier(), m.report_order()


def main() -> int:
    return run_module(globals())


if __name__ == "__main__":
    sys.exit(main())

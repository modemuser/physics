"""The central equation as it stands against the measured mass ratios (runs 2901, 2907, 2935). A RATIO chapter: it judges no
term of the equation (test_one_formula and its neighbours do that)."""
from __future__ import annotations

import importlib
import sys

from physics.tests.targets import expected_failure, run_module


def _m():
    return importlib.import_module("physics.observer.particles.one_formula")


def test_target_the_charged_leptons() -> None:
    """m_mu/m_e and m_tau/m_mu from Y and T3 alone, within 1e-4"""
    m = _m()
    assert m.miss("leptons") < 1e-4, m.report()


@expected_failure(lambda: _m().report())
def test_target_the_up_quarks() -> None:
    m = _m()
    assert m.hits("up"), m.report()


@expected_failure(lambda: _m().report())
def test_target_the_down_quarks() -> None:
    m = _m()
    assert m.hits("down"), m.report()


def test_target_down_quarks_and_leptons_are_balanced() -> None:
    """Georgi and Jarlskog 1979: m_d m_s/m_b^2 = m_e m_mu/m_tau^2; measured 1.016 +- 0.015 of it, within two
    errors"""
    m, dh = _m(), importlib.import_module("physics.observer.particles.day_and_height")
    (d, s, b), (e, mu, tau) = m.masses("down"), m.masses("leptons")
    value, error = dh.balance_measured("down")
    assert abs(d * s / b ** 2 / (e * mu / tau ** 2) - value) < 2 * error, m.report()


@expected_failure(lambda: _m().report_scales())
def test_target_the_sectors_scales() -> None:
    """A^2 of the down and of the up quarks over the leptons' as the bodies' m"""
    m = _m()
    assert m.scales_hit(), m.report_scales()


@expected_failure(lambda: _m().report_neutrinos())
def test_target_every_neutrino_is_lighter_than_the_electron() -> None:
    """PDG, neutrino masses; with one A for all leptons, at every angle tried"""
    m = _m()
    assert m.neutrinos_lighter_than_the_electron(), m.report_neutrinos()


@expected_failure(lambda: _m().report_carriers())
def test_target_x_is_heavier_than_the_w() -> None:
    """PDG, leptoquark searches and the proton's life: no such carrier near the W"""
    c = _m().carrier_masses()
    assert c["X"] > c["W"], _m().report_carriers()


@expected_failure(lambda: _m().report_top())
def test_target_the_top_is_heavier_than_the_w() -> None:
    """PDG: 172.6 against 80.4 GeV, and heavier at every scale"""
    m = _m()
    assert m.masses("up")[-1] > m.carrier_masses()["W"], m.report_top()


def main() -> int:
    return run_module(globals())


if __name__ == "__main__":
    sys.exit(main())

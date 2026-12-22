"""The central equation as it stands against the measured mass ratios (runs 2901, 2907). A RATIO chapter: it judges no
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


@expected_failure(lambda: _m().report_scales())
def test_target_the_sectors_scales() -> None:
    """A^2 of the down and of the up quarks over the leptons' as the bodies' m"""
    m = _m()
    assert m.scales_hit(), m.report_scales()


@expected_failure(lambda: importlib.import_module("physics.observer.particles.neutrino_mirror").report_light())
def test_target_every_neutrino_is_lighter_than_the_electron() -> None:
    """PDG, neutrino masses; with one A for all leptons, at every angle tried"""
    n = importlib.import_module("physics.observer.particles.neutrino_mirror")
    assert n.lighter_than_the_electron(), n.report_light()


@expected_failure(lambda: importlib.import_module("physics.observer.particles.charge_turn").report())
def test_target_x_is_heavier_than_the_w() -> None:
    """PDG, leptoquark searches and the proton's life: no such carrier near the W"""
    c = importlib.import_module("physics.observer.particles.charge_turn")
    assert c.carriers_squared()["X"] > c.carriers_squared()["W"], c.report()


def main() -> int:
    return run_module(globals())


if __name__ == "__main__":
    sys.exit(main())

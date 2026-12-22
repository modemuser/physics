"""One formula for mass, energy, charge and the generations (run 2901): the chapter, written first.

ONE-636 has the charges and no generation; the wheel (ONE-629) has the generations and three free numbers a sector.
The owner: make them one. Joined through the body, left and right halves fused into one vector v of E8's lattice:
    E = 6 |v|^2 - 6 Y^2 + 18 T3^2 + 4 b_3,   p = -12 Y T3,   m^2 = E^2 - p^2,
    delta = m^2 / (4 E^2),   sqrt(m_k) = A (1 + sqrt2 cos(delta + 2 pi k / 3)).
Facts: the first line for every vector of the lattice, not the roots alone; the phases of ONE-624 are the last line's;
the modem's Mercator is inside (u = p/E = tanh phi); what the first line cannot see.
Targets: each sector's mass ratios from its charges (PDG), and the sectors' scales A^2 from the body's m.
"""
from __future__ import annotations

import importlib
import sys
from fractions import Fraction

from physics.tests.targets import expected_failure, run_module


def _m():
    return importlib.import_module("physics.observer.particles.one_formula")


def test_the_charges_give_energy_and_momentum_for_every_vector() -> None:
    """both sides are quadratic forms on eight dimensions: agreeing on the 8 simple roots and their 28 sums of two they
    agree everywhere"""
    m = _m()
    assert len(m.probes()) == 36
    assert all(m.energy(v) == m.energy_from_charges(v) and m.momentum(v) == m.momentum_from_charges(v)
               for v in m.probes())


def test_the_formula_cannot_see_the_generation() -> None:
    """the ring of five enters by its length alone: the three generations of each name share E and p"""
    m = _m()
    for name in ("L", "e", "Q_down", "d", "Q_up", "u"):
        assert len(m.generation_values(name)) == 1, name


def test_left_and_right_have_different_masses_alone() -> None:
    m = _m()
    assert m.generation_values("L") == {(15, 216)} and m.generation_values("e") == {(6, 36)}


def test_the_phase_is_the_bodys_mass_over_twice_its_energy_squared() -> None:
    m = _m()
    assert {s: m.phase(s) for s in ("leptons", "down", "up")} == {
        "leptons": Fraction(2, 9), "down": Fraction(650, 2601), "up": Fraction(2, 9)}
    assert all(m.phase(s) == m.earlier_phase(s) for s in ("leptons", "down", "up"))


def test_the_modem_is_inside() -> None:
    """u = tanh phi: E = m cosh phi, p = m sinh phi, delta = 1 / (4 cosh^2 phi)"""
    assert _m().modem_error() < 1e-12


def test_target_the_charged_leptons() -> None:
    """m_mu/m_e and m_tau/m_mu from Y and T3 alone, within 1e-4"""
    m = _m()
    assert m.miss("leptons") < 1e-4, m.report()


@expected_failure(lambda: _m().report_carriers())
def test_target_the_gluon_is_massless() -> None:
    """the photon is no root; the gluon is, and carries colour, so the first line gives it a mass"""
    m = _m()
    assert m.carrier_masses()["gluon"] == 0, m.report_carriers()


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


def main() -> int:
    return run_module(globals())


if __name__ == "__main__":
    sys.exit(main())

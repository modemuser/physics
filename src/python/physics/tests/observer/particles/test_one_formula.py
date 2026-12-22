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


def test_the_circle_and_the_wheel_stand_in_the_equation() -> None:
    """sqrt(m) = A H (1 + sqrt2 (cos(delta) K/2 - sin(delta) (sqrt3/2) J)), K and J read off the generation cycle in E8:
    2, -1, -1 and 0, 1, -1 on every family; one angle sets both amounts"""
    m = _m()
    for s in m.SECTORS:
        assert m.turn(s) == ((2, -1, -1), (0, 1, -1)), s
        assert m.operator_error(s) < 1e-12, s


def test_the_higgs_factor_is_nought_or_one() -> None:
    """H^2 on (kept, omega, conj omega), what both halves have"""
    m = _m()
    assert {s: m.higgs_squared(s) for s in m.SECTORS} == {"leptons": (1, 1, 1), "down": (1, 1, 1), "up": (0, 1, 1)}


def test_the_second_higgs_reaches_only_states_outside_the_three_generations() -> None:
    """on the kept mode the other Higgs adds one from one half only: for the leptons from the right (a fourth L), for
    the down quarks from the left (a fourth right-handed d); from the other half it lands on a W and on an X"""
    m = _m()
    assert (m.from_one_half("leptons", 0), m.from_one_half("leptons", 1)) == ((1, 1, 1), (2, 1, 1))
    assert (m.from_one_half("down", 0), m.from_one_half("down", 1)) == ((2, 1, 1), (1, 1, 1))
    assert m.higgs_lands("leptons", 0)[1][0] == "W" and m.higgs_lands("down", 1)[1][0] == "X"


def test_target_no_higgs_no_mass() -> None:
    """H = 0: the gluons and the photon; H not 0: the W and the Z"""
    m = _m()
    assert m.higgs_on_carriers() == {"gluon": False, "photon": False, "W": True, "Z": True}


def test_a_field_of_e8_would_turn_the_wheel_round_on_the_down_and_the_up_doublet() -> None:
    m = _m()
    assert {s: m.field_sign(s) for s in m.SECTORS} == {"leptons": 1, "down": -1, "up": -1}


def test_target_the_top_over_the_charm_chooses_the_turn() -> None:
    """the turn within a twentieth of the measured window, the field off by more than a factor fifty"""
    m = _m()
    assert m.top_over_charm_miss(field=False) < 1.05 and m.top_over_charm_miss(field=True) > 50, m.report()


def test_target_the_charged_leptons() -> None:
    """m_mu/m_e and m_tau/m_mu from Y and T3 alone, within 1e-4"""
    m = _m()
    assert m.miss("leptons") < 1e-4, m.report()


def test_target_the_gluon_is_massless() -> None:
    """the charges alone give a gluon root 20; H is nought on it (put in: a state no Higgs moves has no mass)"""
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

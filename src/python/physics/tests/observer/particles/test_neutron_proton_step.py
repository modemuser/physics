"""The neutron-proton step and its two pieces against the measured step, the lattice split and the Cottingham estimate
(run 2787; since run 2974 the quarks' piece is the central equation's; physics.observer.particles.neutron_proton_step).
LEVEL 1.

The TARGETS, each with its source (physics.data.codata, physics.data.pdg, physics.data.published):
  1. m_n - m_p = 1.29333251(38) MeV (CODATA 2022), within two CODATA errors;
  2. its split (Borsanyi et al., BMW, Science 347 (2015) 1452, Table 1): the QCD part (m_d - m_u) +2.52(29) MeV and
     the QED part -1.00(16) MeV, each within two errors; their ratio, with the measured step, -2.49(37);
  3. the QED part by the Cottingham formula, -0.58(16) MeV (Gasser, Leutwyler, Rusetsky, EPJC 80 (2020) 1121);
  4. m_u = 2.16(7), m_d = 4.70(7) MeV and their step 2.54(10) MeV, MS-bar at 2 GeV (PDG);
  5. the free neutron decays: m_n - m_p > m_e, Q_beta = m_n - m_p - m_e = 0.78233 MeV (CODATA), within two CODATA errors.
Laws (green): the older mass table by ring mode; the quarks' piece is the equation's ratio times the measured heaviest.
The cascade into the freeze-out (n/p, Y_p) is tests/observer/nuclei/test_bbn_targets.py.

Run: PYTHONPATH=src/python python -m physics.tests.observer.particles.test_neutron_proton_step
"""
from __future__ import annotations

import math

from physics.data import codata
from physics.data import pdg as PM
from physics.data import published as PB
from physics.math import alphabet
from physics.observer.particles import neutron_proton_step as N
from physics.tests.targets import expected_failure, run_module

SIGMAS = 2


def _pdg_down_up() -> tuple[float, float]:
    """(m_d - m_u, its error) at 2 GeV in MeV, errors in quadrature"""
    d, u = PM.mass("Q001"), PM.mass("Q002")
    return d.value - u.value, math.hypot(d.error_positive, u.error_positive)


def _within(x: float, key: str) -> bool:
    r = PB.row(key)
    return abs(x - r.value) < SIGMAS * r.err_plus


# ---- laws -----------------------------------------------------------------------------------------------------------

def test_the_ring_modes_give_e_d_and_u_one_mass_each_and_u_none_at_mode_zero() -> None:
    """Under the standing doublets the electron and the down quark have the same mass at every ring mode, and the up
    quark the same except at k = 0, where it has none. In day units m_0 = 15 sqrt10 and m_(+-2)^2, m_(+-1)^2 =
    2250 (1/2 +- 1/sqrt5): the two pairs' squares add to m_0^2, and m_(+-2)/m_(+-1) = phi^3."""
    mm = N.mode_masses()
    phi = alphabet.phi()
    for k in N.MODES:
        assert abs(mm["e"][k] - mm["d"][k]) < 1e-9
        assert abs(mm["u"][k] - (0.0 if k == 0 else mm["e"][k])) < 1e-9
    m0 = 15 * math.sqrt(10)
    assert abs(mm["e"][0] - m0) < 1e-9
    for k, sign in ((2, 1), (1, -1)):
        assert mm["e"][k] == mm["e"][-k]
        assert abs(mm["e"][k] ** 2 - m0 ** 2 * (1 / 2 + sign / math.sqrt(5))) < 1e-8
    assert abs(mm["e"][2] / mm["e"][1] - phi ** 3) < 1e-12


def test_in_the_older_table_the_down_up_step_is_one_electron_at_mode_zero_and_none_at_the_others() -> None:
    """Read with e, d and u at one ring mode, m_d - m_u is m_e at k = 0 and zero at k = +-1, +-2 (ONE-168)."""
    for k in N.MODES:
        assert abs(N.down_up_step_in_electrons(k, k, k) - (1 if k == 0 else 0)) < 1e-12


def test_the_quark_piece_is_the_equations_ratio_times_the_measured_heaviest() -> None:
    """m_d = m_b (d/b), m_u = m_t (u/t), the ratios the central equation's with its boost, m_b and m_t measured and
    carried to 2 GeV like with like: b by the lattice's b/s, t by t/b at the Z's mass."""
    from physics.data import quark_masses as QM
    from physics.observer.particles import boost_of_the_wheel as BW
    b = QM.entry("b/s").value * QM.entry("s at 2 GeV").value
    heaviest = {"down": b, "up": b * QM.entry("t").value / QM.entry("b").value}
    for sector, m in heaviest.items():
        top, light, _ = BW.masses(sector)
        assert abs(N.light_quark(sector) / (m * light / top) - 1) < 1e-12
    assert abs(N.quark_part() - (N.light_quark("down") - N.light_quark("up"))) < 1e-12


def test_the_down_quark_is_the_heavier_one_whatever_the_heaviest_masses_do() -> None:
    """as long as the up family's scale is less than ten times the down family's; measured it is four and a half"""
    assert N.scale_up_over_down() < 5 and N.scale_at_which_the_sign_turns() > 10


# ---- targets ----------------------------------------------------------------------------------------------------------

@expected_failure(lambda: f"the package's step is {N.quark_part():.2f} - {-N.light_part():.2f} = {N.step():.2f} MeV against "
                          "1.293: the quarks' piece is in its place, the light's is about four times too small")
def test_the_neutron_proton_step_is_codatas() -> None:
    """Target: m_n - m_p = 1.29333251(38) MeV (CODATA 2022) from the package, within two CODATA errors.
    tolerance: 2 sigma CODATA 2022 standard uncertainty (3.8e-7 MeV)."""
    meas, err, _ = codata.value("neutron-proton mass difference energy equivalent in MeV")
    assert abs(N.step() - meas) <= SIGMAS * err, N.step()


def test_the_quark_piece_is_bmws_qcd_part() -> None:
    """Target: the QCD part of m_n - m_p, +2.52(17)(24) MeV (BMW 2015, Table 1), within two errors."""
    assert _within(N.quark_part(), "bmw15_np_qcd"), N.quark_part()


def test_the_down_up_step_is_the_pdgs() -> None:
    """Target: m_d - m_u = 2.54(10) MeV (PDG, MS-bar at 2 GeV), within two errors."""
    step, err = _pdg_down_up()
    assert abs(N.quark_part() - step) < SIGMAS * err, N.quark_part()


@expected_failure(lambda: f"m_d = {N.light_quark('down'):.2f} and m_u = {N.light_quark('up'):.2f} MeV against 4.70(7) and "
                          "2.16(7): both too light, as the equation's quark ratios say (test_boost_of_the_wheel_ratios)")
def test_the_down_and_the_up_quark_are_the_pdgs() -> None:
    """Target: m_d = 4.70(7), m_u = 2.16(7) MeV (PDG, MS-bar at 2 GeV), each within two errors."""
    for sector, pid in (("down", "Q001"), ("up", "Q002")):
        m = PM.mass(pid)
        assert abs(N.light_quark(sector) - m.value) < SIGMAS * m.error_positive, (sector, N.light_quark(sector))


@expected_failure("the quarks' light at one raster step is -0.241 MeV against BMW's -1.00(16): 4.8 errors short")
def test_the_light_piece_is_bmws_qed_part() -> None:
    """Target: the QED part of m_n - m_p, -1.00(07)(14) MeV (BMW 2015, Table 1), within two errors."""
    assert _within(N.light_part(), "bmw15_np_qed"), N.light_part()


@expected_failure("the quarks' light at one raster step is -0.241 MeV against the Cottingham -0.58(16): 2.1 errors short")
def test_the_light_piece_is_the_cottingham_estimate() -> None:
    """Target: the electromagnetic part of m_n - m_p by the Cottingham formula, -0.58(16) MeV (Gasser, Leutwyler,
    Rusetsky 2020), within two errors."""
    assert _within(N.light_part(), "glr20_np_qed"), N.light_part()


@expected_failure(lambda: f"the two stand at {N.quark_part() / N.light_part():.1f}, since the light's piece is too small; until "
                          "run 2973 they stood at -2.12, both four to five times too small")
def test_the_two_pieces_stand_in_bmws_ratio() -> None:
    """Target: (m_n - m_p)_QCD/(m_n - m_p)_QED = -2.49(37) (BMW 2015, with the measured step), within two errors."""
    assert _within(N.quark_part() / N.light_part(), "bmw15_np_qcd_over_qed"), N.quark_part() / N.light_part()


def test_target_the_free_neutron_decays() -> None:
    """Target: m_n - m_p > m_e (Chadwick and Goldhaber 1935; CODATA 2022: 1.293 against 0.511 MeV)."""
    assert N.beta_q(N.step()) > 0, N.beta_q(N.step())


@expected_failure(lambda: f"Q_beta = {N.beta_q(N.step()):.2f} MeV against 0.782: the light's piece is too small")
def test_the_free_neutron_decays_with_codatas_q_value() -> None:
    """Target: Q_beta = m_n - m_p - m_e = 0.78233 MeV (CODATA 2022), within two CODATA errors.
    tolerance: 2 sigma propagated from CODATA 2022 uncertainties on m_n - m_p and m_e."""
    step, s_step, _ = codata.value("neutron-proton mass difference energy equivalent in MeV")
    me, s_me, _ = codata.value("electron mass energy equivalent in MeV")
    q_measured, q_err = step - me, math.hypot(s_step, s_me)
    q = N.beta_q(N.step())
    assert abs(q - q_measured) <= SIGMAS * q_err, (q, q_measured)


def main() -> int:
    return run_module(globals())


if __name__ == "__main__":
    raise SystemExit(main())

"""The neutron-proton step and its two pieces against the measured step, the lattice split and the Cottingham estimate
(run 2787; physics.observer.particles.neutron_proton_step). LEVEL 1.

The TARGETS, each with its source (physics.data.codata, physics.data.pdg, physics.data.published):
  1. m_n - m_p = 1.29333251(38) MeV (CODATA 2022), within two CODATA errors;
  2. its split (Borsanyi et al., BMW, Science 347 (2015) 1452, Table 1): the QCD part (m_d - m_u) +2.52(29) MeV and
     the QED part -1.00(16) MeV, each within two errors; their ratio, with the measured step, -2.49(37);
  3. the QED part by the Cottingham formula, -0.58(16) MeV (Gasser, Leutwyler, Rusetsky, EPJC 80 (2020) 1121);
  4. m_d - m_u = 2.54(10) MeV, MS-bar at 2 GeV (PDG: m_u = 2.16(7), m_d = 4.70(7)), 4.97(19) electron masses: from a
     reading of the ring of five, or from the machine's step run from a package scale to 2 GeV;
  5. the free neutron decays: m_n - m_p > m_e, Q_beta = m_n - m_p - m_e = 0.78233 MeV (CODATA), within two CODATA errors.
Laws (green): the mass table by ring mode, and the down-up step one electron at k = 0 and none at the other modes.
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


def test_the_down_up_step_is_one_electron_at_mode_zero_and_none_at_the_others() -> None:
    """Read with e, d and u at one ring mode, m_d - m_u is m_e at k = 0 and zero at k = +-1, +-2; the package's quark
    piece is the k = 0 reading, one electron mass."""
    for k in N.MODES:
        assert abs(N.down_up_step_in_electrons(k, k, k) - (1 if k == 0 else 0)) < 1e-12
    assert abs(N.quark_part() - PM.mass("S003").value) < 1e-12
    assert N.light_part() < 0


def test_the_two_pieces_stand_in_bmws_ratio() -> None:
    """Target: (m_n - m_p)_QCD/(m_n - m_p)_QED = -2.49(37) (BMW 2015, with the measured step), within two errors. The
    package's pieces, m_e over -alpha hbar c/(3 sqrt2 u), stand at -2.12."""
    assert _within(N.quark_part() / N.light_part(), "bmw15_np_qcd_over_qed"), N.quark_part() / N.light_part()


# ---- targets ----------------------------------------------------------------------------------------------------------

@expected_failure("the package's step is m_e - alpha hbar c/(3 sqrt2 u) = 0.511 - 0.241 = 0.270 MeV against 1.293: "
                  "both pieces are about four to five times too small")
def test_the_neutron_proton_step_is_codatas() -> None:
    """Target: m_n - m_p = 1.29333251(38) MeV (CODATA 2022) from the package, within two CODATA errors.
    tolerance: 2 sigma CODATA 2022 standard uncertainty (3.8e-7 MeV)."""
    meas, err, _ = codata.value("neutron-proton mass difference energy equivalent in MeV")
    assert abs(N.step() - meas) <= SIGMAS * err, N.step()


@expected_failure("the quark piece is one electron mass, 0.511 MeV, against BMW's 2.52(29): 6.8 errors short")
def test_the_quark_piece_is_bmws_qcd_part() -> None:
    """Target: the QCD part of m_n - m_p, +2.52(17)(24) MeV (BMW 2015, Table 1), within two errors."""
    assert _within(N.quark_part(), "bmw15_np_qcd"), N.quark_part()


@expected_failure("the quarks' light at one raster step is -0.241 MeV against BMW's -1.00(16): 4.8 errors short")
def test_the_light_piece_is_bmws_qed_part() -> None:
    """Target: the QED part of m_n - m_p, -1.00(07)(14) MeV (BMW 2015, Table 1), within two errors."""
    assert _within(N.light_part(), "bmw15_np_qed"), N.light_part()


@expected_failure("the quarks' light at one raster step is -0.241 MeV against the Cottingham -0.58(16): 2.1 errors short")
def test_the_light_piece_is_the_cottingham_estimate() -> None:
    """Target: the electromagnetic part of m_n - m_p by the Cottingham formula, -0.58(16) MeV (Gasser, Leutwyler,
    Rusetsky 2020), within two errors."""
    assert _within(N.light_part(), "glr20_np_qed"), N.light_part()


@expected_failure("no reading of the ring modes gives five electrons: the readings (m_d(k_d) - m_u(k_u))/m_e(k_e) reach "
                  "at most 4.353 (e at k = +-1, d at k = 0, u at k = 0), phi^3 = 4.236 next; PDG's step is 4.97(19)")
def test_a_ring_mode_reading_gives_the_pdgs_down_up_step() -> None:
    """Target: m_d - m_u = 2.54(10) MeV (PDG, MS-bar at 2 GeV), 4.97(19) electron masses, from a reading of the ring
    of five: some (k_e, k_d, k_u) within two errors."""
    step, err = _pdg_down_up()
    me = PM.mass("S003").value
    assert any(abs(x * me - step) < SIGMAS * err for x in N.mode_readings().values()), max(N.mode_readings().values())


@expected_failure("the machine's step m_d - m_u = m_e run as a quark mass to 2 GeV grows by 1.39 from the Z, 2.96 to "
                  "3.33 from the couplings' meetings and 3.63 from the Planck mass: 1.85 MeV at most against 2.54(10)")
def test_the_machines_step_run_to_two_gev_is_the_pdgs() -> None:
    """Target: m_d - m_u = 2.54(10) MeV (PDG, MS-bar at 2 GeV) from the machine's step m_e read at one of the
    package's scales (quark_colour.package_scales above 2 GeV) and run down at the package's one loop."""
    from physics.observer.particles import quark_angle as K, quark_colour as C
    step, err = _pdg_down_up()
    runs = {s: N.quark_part_run_from(s) for s, mu in C.package_scales().items() if mu >= K.LIGHT_SCALE}
    assert any(abs(x - step) < SIGMAS * err for x in runs.values()), runs


@expected_failure("the package's step, 0.270 MeV, is below m_e = 0.511: Q_beta = -0.241 MeV, the free neutron is stable")
def test_the_free_neutron_decays_with_codatas_q_value() -> None:
    """Target: the free neutron decays, m_n - m_p > m_e, with Q_beta = m_n - m_p - m_e = 0.78233 MeV (CODATA 2022),
    within two CODATA errors.
    tolerance: 2 sigma propagated from CODATA 2022 uncertainties on m_n - m_p and m_e."""
    step, s_step, _ = codata.value("neutron-proton mass difference energy equivalent in MeV")
    me, s_me, _ = codata.value("electron mass energy equivalent in MeV")
    q_measured, q_err = step - me, math.hypot(s_step, s_me)
    q = N.beta_q(N.step())
    assert q > 0, q
    assert abs(q - q_measured) <= SIGMAS * q_err, (q, q_measured)


def main() -> int:
    return run_module(globals())


if __name__ == "__main__":
    raise SystemExit(main())

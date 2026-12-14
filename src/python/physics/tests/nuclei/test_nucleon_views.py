"""Nucleon in the projection, lens, relativistic, quantum, statistical and Newtonian views (run 2473)."""
from __future__ import annotations

import math
import sys
from fractions import Fraction

from physics.nuclei import nucleon_views as NV
from physics.particles import measured as PM


def test_CRY_NEW_288_nucleon_projection() -> None:
    """Holds: all 10 proton roots have (E_e, E_o) = (6, 9), B = 15, p = -3, u = -1/5, N = 3/2, psi^2 = 16/25, m^2 = 216;
    all 10 neutron roots have (9, 6), B = 15, p = +3, u = +1/5, N = 2/3, psi^2 = 36/25, m^2 = 216. All 90 proton
    and 84 neutron quark triples sum to the nucleon root."""
    pr = NV.nucleon_projection()
    assert pr["proton"]["count"] == 10 and pr["proton"]["sides"] == {(6, 9)}
    assert pr["proton"]["u"] == {Fraction(-1, 5)} and pr["proton"]["N"] == {Fraction(3, 2)}
    assert pr["proton"]["psi2"] == {Fraction(16, 25)} and pr["proton"]["m2"] == {216}
    assert pr["neutron"]["count"] == 10 and pr["neutron"]["sides"] == {(9, 6)}
    assert pr["neutron"]["u"] == {Fraction(1, 5)} and pr["neutron"]["N"] == {Fraction(2, 3)}
    assert pr["neutron"]["psi2"] == {Fraction(36, 25)} and pr["neutron"]["m2"] == {216}
    assert pr["proton_triples_count"] == 90 and pr["neutron_triples_count"] == 84
    assert pr["triples_sum_to_root"] is True


def test_CRY_NEW_289_nucleon_lens() -> None:
    """Holds: proton depth y = artanh(-1/5) = -(1/2) ln(3/2), neutron y = +artanh(1/5), both with sech^2 y = 24/25
    and identical focus_weight(d, y); every nucleon root is colourless (b_3 = 0) while each constituent quark has b_3 = 2/3."""
    ln = NV.nucleon_lens()
    assert abs(ln["y_proton"] + math.atanh(0.2)) < 1e-14
    assert abs(ln["y_neutron"] - math.atanh(0.2)) < 1e-14
    assert abs(ln["sech2_y"] - 24.0 / 25.0) < 1e-14
    assert ln["focus_weights_equal"] is True
    assert ln["nucleon_b3"] == {Fraction(0)}
    assert ln["quark_b3"] == {Fraction(2, 3)}


def test_CRY_NEW_290_nucleon_relativistic() -> None:
    """Holds: bare holon E^2 - p^2 = m^2 = 216 for both p and n; against PDG (particles.measured),
    m_p / (2 m_u + m_d) > 50 (binding dominates), m_n - m_p > m_e (beta decay Q > 0), and quark-root EM self-energy
    lifts proton over neutron by +1/(3 sqrt 2) in alpha hbar c / u."""
    rel = NV.nucleon_relativistic_vs_pdg()
    assert rel["holon_m2"] == 216
    assert rel["pdg_binding_ratio_mp_over_3q"] > 50.0
    assert rel["pdg_beta_q_mev"] > 0.0
    assert abs(rel["em_proton_minus_neutron_unit"] - 1.0 / (3.0 * math.sqrt(2.0))) < 1e-14


def test_CRY_NEW_291_nucleon_quantum() -> None:
    """Holds: colourless 3-quark baryons (hadrons.baryon) have charges 1 (uud) and 0 (udd) matching light.light_charge
    on all 20 nucleon roots; isospin root w() trades p <-> n with loop_sign = {-1}; pi0_count() == 1;
    walk_scale(m_N) = (m_N/30, sqrt(45)) with m_N from CODATA, which is the PDG's mean within the PDG's errors."""
    q = NV.nucleon_quantum()
    assert q["charges_match_light"] is True
    assert q["w_trades_all_slots"] is True
    assert q["loop_sign"] == {-1}
    assert q["pi0_count"] == Fraction(1)
    assert abs(q["kappa_mev"] - q["mN_mev"] / 30.0) < 1e-12
    p, n = (PM.mass(i) for i in ("S016", "S017"))
    assert abs(q["mN_mev"] - (p.value + n.value) / 2) <= (p.error_positive + n.error_positive) / 2
    assert abs(q["u_over_compton"] - math.sqrt(45.0)) < 1e-12


def test_CRY_NEW_292_nucleon_statistical() -> None:
    """Holds: 10 slots each (log2 10 bits), 90 proton and 84 neutron quark triples; thermal Jaynes ensemble
    (e^{-E/T} put in) at PDG dm = m_n - m_p reproduces n/p = exp(-dm/T)."""
    st = NV.nucleon_statistical((0.5, 1.0, 2.0))
    assert st["slot_count"] == 10
    assert st["triple_counts"] == (90, 84)
    assert abs(st["slot_entropy_bits"] - math.log2(10)) < 1e-14
    for T_val, ratio, target in st["thermal_np_ratios"]:
        assert T_val > 0.0
        assert abs(ratio - target) < 1e-13


def test_CRY_NEW_293_nucleon_newtonian() -> None:
    """Holds: SymPy slow limit E = m_N + p^2/(2 m_N) with PDG m_p, m_n and reduced mass mu_np; on the FCC raster,
    pn binds at x_d = 0.88 > x_c = 0.706 (scattering length ~4.30 u) while spin-0 pp and nn stay below threshold
    and pp repels via light.exchange.interaction(+1, +1) > 0."""
    nw = NV.nucleon_newtonian()
    assert nw["sympy_slow_ok"] is True
    assert nw["pdg_reduced_mass_mev"] < 0.51 * nw["pdg_mp_mev"]
    assert nw["pn_bound"] is True
    assert abs(nw["pn_scattering_length_u"] - 4.301) < 0.005
    assert nw["pp_nn_below_threshold"] is True
    assert nw["pp_exchange_sign"] > 0.0


def test_owed_nucleon_mass_and_splitting_vs_pdg() -> None:
    """Owed (CRY-NEW-294): bare holon gives m_n - m_p = 0 (both m = 6 sqrt 6) and m_p / m_e_L = 1 (both E = 15),
    whereas PDG (particles.measured) gives m_n - m_p > 0 and m_p / m_e > 1800."""
    from physics.particles import pdg_views
    rel = NV.nucleon_relativistic_vs_pdg()
    assert rel["holon_mn_minus_mp"] == 0.0
    assert rel["holon_mp_over_meL"] == Fraction(1)
    split, ratio = pdg_views.row("neutron_proton_bare"), pdg_views.row("proton_electron_bare")    # against the PDG
    assert split.off and ratio.off and split.measured > 1.0 and ratio.measured > 1800.0


def main() -> int:
    for k, t in list(globals().items()):
        if k.startswith("test_"):
            t()
            print("ok", k, flush=True)
    return 0


if __name__ == "__main__":
    sys.exit(main())

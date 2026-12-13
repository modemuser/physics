"""Tests for physics.atoms.walkers.feynman_kac (Run 2263) [CRY-NEW-26, CRY-NEW-27, CRY-NEW-28].

Run directly: .venv/bin/python -m physics.tests.atoms.test_feynman_kac
"""
from __future__ import annotations

import math
from typing import Any

import numpy as np

from physics import config
from physics.atoms import on_the_net
from physics.atoms.walkers import feynman_kac

SLOW: list[str] = []

# the ledger's own values (config fk_alpha, fk_dtau), so the tests and the ledger agree
ALPHA = float(config.get("fk_alpha"))
DTAU = float(config.get("fk_dtau"))


def test_CRY_NEW_26_walk_green_function_matches_kernel() -> None:
    """Four-link walk summed over steps converges to G(x) = pi K(r) ~ 1/r with q_e * q_p = -1."""
    res: dict[str, Any] = feynman_kac.analyze_potential_from_structure(L=32, alpha=ALPHA)
    charges: dict[str, Any] = res["charges"]
    assert abs(float(charges["q_e"]) + 1.0) < 1e-12
    assert abs(float(charges["q_p"]) - 1.0) < 1e-12
    assert abs(float(charges["q_e_q_p"]) + 1.0) < 1e-12

    assert float(res["real_vs_spectral_diff_n30"]) < 1e-13
    assert float(res["max_abs_diff_vs_pi_K"]) < 1e-13
    assert float(res["max_rel_diff_vs_pi_K"]) < 1e-13
    assert abs(float(res["G_origin"]) - float(res["watson_pi_over_2"])) < 1e-4

    # Symmetric 8-link preserves x -> -x; forward 4-link breaks inversion near core
    assert abs(float(res["sym_inversion_111"]) - float(res["sym_inversion_m111"])) < 1e-14
    assert bool(res["fwd_breaks_inversion"]) is True

    # Far-field r * G(x) -> 1
    far: list[dict[str, float]] = res["far_field_rG"]
    assert abs(float(far[-1]["mean_rG"]) - 1.0) < 0.01


def test_CRY_NEW_26_feynman_kac_1s_and_dmc() -> None:
    """Feynman-Kac on four links converges to 1s (independent of dtau -> 0 and init) and matches DMC."""
    L_val = 24
    alpha_val = ALPHA
    pot = feynman_kac.coulomb_potential(L_val, Z=1, alpha=alpha_val)
    v_pot = pot["V"]
    evals, evecs = feynman_kac.solve_fk_hamiltonian(L_val, v_pot, k=4)
    e0_exact = float(evals[0])
    psi0_exact = evecs[:, 0]

    net_states = on_the_net.net_atom_states(L=L_val, a_B=1.0 / alpha_val, k=5, potential="coulomb", Z=1)
    psi_net_1s = np.asarray(net_states["psi_1s"], dtype=np.float64)

    r_lazy = feynman_kac.fk_propagate_exact(L_val, v_pot, dtau=DTAU, n_steps=1600, kinetic_mode="lazy_single_link", init="uniform")
    r_orig = feynman_kac.fk_propagate_exact(L_val, v_pot, dtau=DTAU, n_steps=1600, kinetic_mode="lazy_single_link", init="origin")
    r_pois = feynman_kac.fk_propagate_exact(L_val, v_pot, dtau=DTAU, n_steps=1600, kinetic_mode="poisson_links", init="uniform")

    assert float(r_lazy["l1_stationarity_diff"]) < 1e-5
    assert feynman_kac.amplitude_overlap(r_lazy["psi_fk"], psi0_exact) > 0.995
    assert feynman_kac.amplitude_overlap(r_pois["psi_fk"], psi0_exact) > 0.9999
    assert feynman_kac.amplitude_overlap(r_lazy["psi_fk"], r_orig["psi_fk"]) > 0.9999
    assert feynman_kac.amplitude_overlap(r_lazy["psi_fk"], psi_net_1s) > 0.95

    # dtau -> 0 convergence check (0.5 -> 0.125 shrinks error)
    r_dt05 = feynman_kac.fk_propagate_exact(L_val, v_pot, dtau=0.5, n_steps=800, kinetic_mode="lazy_single_link", init="origin")
    r_dt0125 = feynman_kac.fk_propagate_exact(L_val, v_pot, dtau=0.125, n_steps=3200, kinetic_mode="lazy_single_link", init="origin")
    assert abs(float(r_dt0125["energy"]) - e0_exact) < abs(float(r_dt05["energy"]) - e0_exact)

    # Stochastic branching DMC agrees with exact FK energy within Monte Carlo fluctuations
    dmc = feynman_kac.stochastic_dmc_1s(L=24, alpha=ALPHA, dtau=DTAU, n_walkers=3000, n_burn=250, n_meas=300, seed=42)
    z_diff = abs(float(dmc["E_dmc"]) - e0_exact) / max(float(dmc["E_dmc_se"]), 1e-6)
    assert z_diff < 3.5, (dmc["E_dmc"], e0_exact, dmc["E_dmc_se"])
    assert feynman_kac.amplitude_overlap(dmc["psi_dmc"], psi0_exact) > 0.95


def test_CRY_NEW_26_wick_rotation_quarter_turn() -> None:
    """Unitary real-time walk U(dt) matches Step 2's imaginary-time 1s and 5 bound-state energies."""
    res: dict[str, Any] = feynman_kac.wick_rotation_check(L=24, alpha=ALPHA, dt=0.25, n_steps=160)
    assert float(res["max_norm_drift"]) < 1e-12
    assert float(res["max_density_l1_drift"]) < 0.02
    assert float(res["abs_diff_phase_vs_fk"]) < 2e-4
    checks: list[dict[str, Any]] = res["state_checks"]
    assert len(checks) == 5
    for row in checks:
        assert float(row["abs_diff"]) < 2e-4
        assert float(row["eigenstate_residual"]) < 2e-4


def test_CRY_NEW_27_signed_2p_and_u2_comparison() -> None:
    """Chronon pair {a, -a} (-1 in W(E8)) produces 3-fold 2p dumbbells; period-2 u2 flip gives 1s, not 2p."""
    # alpha and dtau are left to the ledger's defaults (fk_alpha, fk_dtau); the box side is set through fk_box_L
    with config.override(fk_box_L=32):
        res: dict[str, Any] = feynman_kac.signed_2p_and_u2_test()
    assert res["weyl_minus_one_in_E8"] is True
    assert res["Pi5_neg_is_minus_Pi5"] is True
    assert res["W_u2_equals_minus_u2"] is True
    assert res["bcc_inversion_preserves_parity"] is True

    c2p: dict[str, Any] = res["chronon_pair_2p"]
    assert c2p["gives_2p"] is True
    assert float(c2p["threefold_splitting"]) < 1e-10
    assert float(c2p["max_orthogonality_err"]) < 1e-12
    axes: list[dict[str, Any]] = c2p["axes"]
    for ax in axes:
        assert float(ax["parity"]) < -0.9999
        assert abs(float(ax["origin_amp"])) < 1e-6
        assert float(ax["overlap_H_FK_2p"]) > 0.99

    # u2 period-2 flips fail to produce 2p (remain spatially even)
    u2p: dict[str, Any] = res["u2_period2_flip"]
    assert u2p["global_tick"]["gives_2p"] is False
    assert float(u2p["global_tick"]["parity"]) > 0.999
    assert float(u2p["global_tick"]["overlap_1s"]) > 0.99
    assert float(u2p["global_tick"]["max_overlap_2p"]) < 1e-6
    assert u2p["per_hop"]["gives_2p"] is False
    assert float(u2p["per_hop"]["parity"]) > 0.999
    assert float(u2p["per_hop"]["overlap_staggered_1s"]) > 0.99
    assert float(u2p["per_hop"]["max_overlap_2p"]) < 1e-6


def test_CRY_NEW_28_helium_singlet_only_1s2() -> None:
    """Helium binds 1s^2 only in the symmetric singlet; antisymmetrized 1s^2 vanishes identically."""
    nist = feynman_kac.nist_helium_reference()
    assert abs(float(nist["IE_He_I_eV"]) - 24.587389011) < 1e-6
    assert abs(float(nist["IE_He_II_eV"]) - 54.4177655282) < 1e-6
    assert abs(float(nist["ratio_Btot_to_H1"]) - 5.8098713) < 1e-4

    he12 = feynman_kac.helium_exact_grid(L=12, alpha=ALPHA, dtau=DTAU, n_steps=180)
    assert float(he12["E_He_singlet"]) < float(he12["E_He_plus_1s"])
    assert float(he12["repulsion_shift_above_2Hep"]) > 0.0
    assert float(he12["coulomb_hole_ratio"]) < 0.8
    assert float(he12["antisym_1s2_norm"]) < 1e-14
    assert float(he12["triplet_max_diagonal"]) < 1e-14
    assert float(he12["triplet_overlap_1s2"]) < 1e-14
    assert float(he12["E_He_triplet"]) > float(he12["E_He_singlet"])

    tbl = feynman_kac.claims_table()
    assert len(tbl) >= 6
    assert {row["status"] for row in tbl} == {"computed", "reading"}
    for row in tbl:
        claim_txt = row["claim"]
        put_ins_list: list[str] = list(row["put_ins"])
        assert isinstance(claim_txt, str) and len(claim_txt) > 10
        assert len(put_ins_list) >= 1
    assert math.isfinite(float(he12["ratio_Btot_to_H1"]))


if __name__ == "__main__":
    for name in sorted(n for n in globals() if n.startswith("test_")):
        globals()[name]()
        print(f"ok  {name}")

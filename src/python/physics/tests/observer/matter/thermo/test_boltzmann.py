"""Tests for physics.observer.matter.thermo.boltzmann (run 2262) [CRY-NEW-24, CRY-NEW-25].

Run directly: .venv/bin/python -m physics.tests.observer.matter.thermo.test_boltzmann
"""
from __future__ import annotations

from physics.observer.matter.thermo import boltzmann
from physics import config

SLOW: list[str] = []


def test_CRY_NEW_24_link_walk_constructions() -> None:
    """Plain link-walk counts reproduce exact combinatorics and give diffusive/Green packets, not 1s."""
    res = boltzmann.link_walk_counts(L=40, n_steps=30, a_B=4.0)
    assert abs(res["exact_fwd_return_n4"] - 24.0 / 256.0) < 1e-14
    assert res["sym_binomial_n6_exact_match"] is True
    summaries = res["summaries"]
    # Forward 30-step variance is 3*n = 90 -> rms_r = sqrt(90) ~ 9.4868 on L=40 (before wrapping distortion)
    assert abs(summaries["fwd_step_n"]["mean_r2"] - 90.0) < 0.05
    assert abs(summaries["sym_step_n"]["mean_r2"] - 90.0) < 0.05
    # High overlap with 3D Gaussian of variance 90 on supported parity / symmetric sites
    assert summaries["sym_step_n"]["overlap_gaussian"] > 0.99
    # Day-summed Green packet has higher overlap with 1s than fixed n=30 Gaussian, yet stays well below Jaynes
    assert summaries["sym_day_avg"]["overlap_1s"] < 0.92
    assert summaries["fwd_step_n"]["overlap_1s"] < summaries["sym_day_avg"]["overlap_1s"]


def test_CRY_NEW_24_jaynes_1s_and_measures() -> None:
    """Jaynes <r> max-entropy gives exp(-lam r), <1/r> diverges as L^3, and config overrides cascade."""
    j_res = boltzmann.jaynes_1s_comparison(L=40, a_B=4.0)
    matched = j_res["2a_fixed_r"]["matched_1s"]
    assert matched["overlap_1s"] > 0.95
    assert matched["entropy_bits"] > matched["entropy_1s_bits"]
    # Lattice core at r = 0 is deeper in net 1s than pure exponential exp(-lam r)
    assert matched["p_1s_origin"] > matched["p_origin"]

    # (2b) <1/r> / kernel alone is not normalizable in infinite 3D (Z(L)/N_sites -> 1)
    invr = j_res["2b_fixed_invr"]
    assert invr["infinite_3d_normalizable"] is False
    scan = invr["finite_box_scan"]
    assert scan[-1]["fixed_beta1_Z_over_N"] > 1.0 and scan[-1]["fixed_beta1_Z_over_N"] < 1.05
    assert scan[-1]["fixed_beta1_prob_outside_aB"] > 0.95
    assert scan[-1]["target_K_beta"] > scan[0]["target_K_beta"]

    # (2c) Semiclassical spatial marginal unchanged; quantum H_lin rounds off r=0
    c_res = j_res["2c_walk_energy_plus_r"]
    assert c_res["semiclassical_spatial_diff_from_2a"] == 0.0
    qlin = c_res["quantum_linear_hamiltonian"]
    assert qlin["p_origin"] < matched["p_1s_origin"]
    assert qlin["overlap_1s"] > 0.90

    # (2d) Check all measures evaluated cleanly
    measures = j_res["2d_measures"]
    assert set(measures.keys()) == {"uniform", "walk_day_fwd", "walk_day_sym", "walk_30_fwd", "walk_30_sym"}
    # the day-length measures read config boltzmann_day_period: pinned (a day of 31 moves this lambda by 6e-3; tolerance 1e-5)
    assert abs(measures["walk_day_sym"]["resolved_lam"]["lambda"] - 0.3272380963043904) < 1e-5
    assert abs(measures["walk_day_fwd"]["resolved_lam"]["lambda"] - 0.3396467468493971) < 1e-5
    assert abs(measures["walk_30_sym"]["resolved_lam"]["lambda"] - 0.6281921446631669) < 1e-5

    # Config cascade test
    with config.override(jaynes_1s_target="bohr_ruler", boltzmann_measure="walk_day_sym"):
        j_ovr = boltzmann.jaynes_1s_comparison(L=40, a_B=4.0)
    assert j_ovr["config_target_mode"] == "bohr_ruler"
    assert j_ovr["config_measure"] == "walk_day_sym"
    assert abs(j_ovr["active_selected"]["resolved_lam"]["mean_r"] - 6.0) < 1e-6


def test_CRY_NEW_24_modem_ensemble_and_cosets() -> None:
    """Every discrete member holds across all 5 layers and (0,0) coset excess vanishes as a_B grows."""
    mod = boltzmann.modem_ensemble_audit(L=40, a_B_list=(2.0, 4.0, 6.0, 8.0))
    assert mod["all_8_null_links_realized"] is True
    assert mod["member_audit"]["all_layers_hold_member_by_member"] is True

    scaling = mod["coset_scaling_with_a_B"]
    ex_full = [row["excess_1s_00_over_avg_other"] for row in scaling]
    ex_no0 = [row["excess_1s_no0_00_over_avg_other"] for row in scaling]
    # Strictly decreasing with a_B
    assert ex_full[0] > ex_full[1] > ex_full[2] > ex_full[3] > 0.0
    # Removing (0,0,0) removes most of the coset-(0,0) excess at a_B = 4.0
    ab4 = scaling[1]
    assert abs(ab4["a_B"] - 4.0) < 1e-9
    assert abs(ex_no0[1]) < 0.25 * abs(ex_full[1])
    # And 2p average (vanishing at origin) has ~0.25 across all 4 cosets
    for val in ab4["cosets_2p_avg"].values():
        assert abs(val - 0.25) < 0.01


def test_CRY_NEW_25_2p_candidates() -> None:
    """Angular momentum / odd parity yields 3-fold 2p dumbbells; screen phase, tick sense, and dipole fail."""
    res = boltzmann.jaynes_2p_candidates(L=40, a_B=4.0)
    cands = res["candidates"]

    assert cands["dipole"]["gives_2p_shape"] is False
    assert cands["screen_phase"]["phase_count"] == 5
    assert cands["screen_phase"]["distinct_spacetime_points"] == 1
    assert cands["screen_phase"]["gives_2p_shape"] is False

    assert cands["tick_sense"]["D_on_lepton_axis_norm"] < 1e-12
    assert cands["tick_sense"]["P3_on_electron_norm"] < 1e-12
    assert cands["tick_sense"]["V5_sense_multiplicity"] == 2

    quad = cands["quadrupole"]
    assert quad["has_nodal_sign_flip"] is False
    assert quad["gives_1_3_degeneracy"] is False
    assert quad["three_constraint_r_lnr_cos2"]["overlap_2px_density"] > 0.90

    ang = cands["angular_momentum"]
    assert ang["degeneracy"] == 3
    assert ang["gives_2p_shape"] is True
    assert ang["has_nodal_sign_flip"] is True
    assert ang["threefold_splitting"] < 1e-9
    assert ang["min_subspace_overlap"] > 0.95
    assert ang["gives_1_3_degeneracy"] is False


def test_CRY_NEW_25_claims_table() -> None:
    """Claims table distinguishes 9 computed claims from 1 reading and maps every cited put-in to physics.config."""
    tbl = boltzmann.claims_table()
    assert len(tbl) == 10
    statuses = [row["status"] for row in tbl]
    assert statuses.count("computed") == 9 and statuses.count("reading") == 1
    for row in tbl:
        assert isinstance(row["claim"], str) and len(row["claim"]) > 10
        assert isinstance(row["put_ins"], list) and len(row["put_ins"]) >= 3
        for p in row["put_ins"]:
            assert p in config.DEFAULTS, f"unknown config put-in {p!r}"
    reading = [row for row in tbl if row["status"] == "reading"][0]
    assert "observer-side ensembles" in reading["claim"]
    assert {"boltzmann_measure", "jaynes_1s_target", "jaynes_2p_constraint"} <= set(reading["put_ins"])
    assert any("not normalizable" in row["claim"].lower() for row in tbl if row["status"] == "computed")
    assert any("reflection_order" in row["put_ins"] for row in tbl if row["status"] == "computed")


if __name__ == "__main__":
    for name in sorted(n for n in globals() if n.startswith("test_")):
        globals()[name]()
        print(f"ok  {name}")

"""Tests for physics.observer.atoms.walkers.feynman_kac (Run 2263) [CRY-NEW-26, CRY-NEW-27, CRY-NEW-28].

Run directly: .venv/bin/python -m physics.tests.observer.atoms.test_feynman_kac
"""
from __future__ import annotations

import functools
from typing import Any

import numpy as np

from physics import config
from physics.observer.atoms import on_the_net
from physics.observer.atoms.walkers import feynman_kac
from physics.tests.targets import expected_failure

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


@functools.lru_cache(maxsize=None)
def _fk_1s() -> dict[str, Any]:
    """Run 2263's step 2 (`run_feynman_kac_1s`) on a box of 16 links, with a small dtau scan and box scan."""
    return feynman_kac.run_feynman_kac_1s(L=16, alpha=ALPHA, dtau=DTAU, dtaus=(1.0, 0.5), boxes=(12, 16))


def test_CRY_NEW_26_feynman_kac_1s_and_dmc() -> None:
    """Feynman-Kac on four links converges to the walk's own 1s (independent of dtau -> 0, of the start and of the box)
    and matches DMC."""
    res = _fk_1s()
    e0_exact = float(res["E_0_exact_H_FK"])
    assert float(res["l1_diff_uniform"]) < 1e-5
    assert float(res["overlap_fk_exact"]) > 0.995
    assert float(res["overlap_poisson_exact"]) > 0.9999
    assert float(res["overlap_origin_vs_uniform"]) > 0.9999
    assert float(res["overlap_fk_net_1s"]) > 0.95

    # dtau -> 0 convergence check (1 -> 0.5 shrinks the lazy walk's error; the Poisson walk has none)
    dt1, dt05 = res["dtau_scan"]
    assert dt05["err_lazy"] < dt1["err_lazy"]
    assert abs(float(dt05["E_poisson"]) - e0_exact) < 1e-9

    # the box scan: the 1s overlaps the net's 1s in every box
    assert [row["L"] for row in res["box_scan"]] == [12, 16]
    for row in res["box_scan"]:
        assert float(row["overlap_net_1s"]) > 0.95

    # Stochastic branching DMC agrees with the exact FK energy within Monte Carlo fluctuations
    dmc = res["stochastic_dmc"]
    assert float(dmc["z_diff"]) < 3.5, dmc
    assert float(dmc["overlap_exact_fk"]) > 0.95


@expected_failure("run 2263 (CRY-NEW-26) at alpha = 0.25: E_1s / (-alpha^2 / 2) = 1.50, 1.23, 1.17, 1.165 in boxes of "
                  "16, 24, 32, 40 links; the lattice core at this coupling deepens the 1s")
def test_the_walks_1s_is_bohrs_ground_energy() -> None:
    """Target: Bohr's ground energy E_1s = -alpha^2 / 2 (in units of the mass), reached by the Feynman-Kac 1s on the
    four links within two per cent, in every box of the scan (here 12 and 16 links).
    tolerance: 0.02 (2 per cent) covers finite-box (L = 12, 16) and lattice-core residuals at alpha = 0.25."""
    for row in _fk_1s()["box_scan"]:
        assert abs(float(row["E_fk_over_E1c"]) - 1.0) < 0.02, row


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
    # alpha, dtau, and box side are all left to the ledger's defaults (fk_alpha, fk_dtau, fk_box_L=40)
    res: dict[str, Any] = feynman_kac.signed_2p_and_u2_test()
    assert res["weyl_minus_one_in_E8"] is True
    assert res["Pi5_neg_is_minus_Pi5"] is True
    assert res["w_u2_equals_minus_u2"] is True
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
    """Helium binds 1s^2 only in the symmetric singlet; antisymmetrized 1s^2 vanishes identically.
    NIST ASD ver. 5.12 (physics.data.nist) reference values match feynman_kac.nist_helium_reference().
    tolerance: 1e-12 verifies exact float identity with physics.data.nist."""
    from physics.data import nist as nist_data
    ie0, ie1 = nist_data.ionization_energies(0), nist_data.ionization_energies(1)
    nist = feynman_kac.nist_helium_reference()
    # NIST ASD ver. 5.12 (Kramida et al. 2024): independent published values
    assert abs(float(nist["IE_He_I_eV"]) - 24.587389011) < 1e-6
    assert abs(float(nist["IE_He_II_eV"]) - 54.4177655282) < 1e-6
    assert abs(float(nist["ratio_Btot_to_H1"]) - 5.8098713) < 1e-4
    assert abs(float(nist["IE_He_I_eV"]) - ie0[2][1].x) < 1e-12
    assert abs(float(nist["IE_He_II_eV"]) - ie1[2][1].x) < 1e-12
    assert abs(float(nist["ratio_Btot_to_H1"]) - (ie0[2][1].x + ie1[2][1].x) / ie0[1][1].x) < 1e-12

    he12 = feynman_kac.helium_exact_grid(L=12, alpha=ALPHA, dtau=DTAU, n_steps=180)
    assert float(he12["E_He_singlet"]) < float(he12["E_He_plus_1s"])
    assert float(he12["repulsion_shift_above_2Hep"]) > 0.0
    assert float(he12["coulomb_hole_ratio"]) < 0.8
    assert float(he12["antisym_1s2_norm"]) < 1e-14
    assert float(he12["triplet_max_diagonal"]) < 1e-14
    assert float(he12["triplet_overlap_1s2"]) < 1e-14
    assert float(he12["E_He_triplet"]) > float(he12["E_He_singlet"])


@functools.lru_cache(maxsize=None)
def _he_two_walker() -> dict[str, Any]:
    """Run 2263's step 5 (`helium_two_walker`) cached for both exact-grid and NIST DMC ratio tests."""
    return feynman_kac.helium_two_walker(alphas=(ALPHA, ALPHA / 2), L_exact=(8,), L_dmc=16, dtau=DTAU,
                                         n_walkers=600, n_burn=100, n_meas=100)


def test_CRY_NEW_28_two_walkers_bind_helium_below_its_ion() -> None:
    """Run 2263's step 5 (`helium_two_walker`) on small boxes: at each coupling the two signed walkers (exact grid and
    branching DMC) bind helium below He+ and the ion below hydrogen, as in NIST's He I, He II and H I."""
    he = _he_two_walker()
    assert len(he["exact_grid_runs"]) == 2 and len(he["dmc"]) == 2
    for run in he["exact_grid_runs"]:
        assert float(run["E_He_singlet"]) < float(run["E_He_plus_1s"]) < 0.0
    for d in he["dmc"]:
        assert float(d["IE_He_I"]) > 0.0
        assert float(d["IE_He_II"]) > float(d["IE_He_I"])


@expected_failure("run 2263 (CRY-NEW-28): branching DMC in a box of 32 links gives B_tot / B_1(H) = 8.25 and "
                  "IE(He I) / IE(He II) = 0.084 at alpha = 0.25, and 5.41 and 0.558 at alpha = 0.125, against NIST's "
                  "5.810 and 0.4518: the lattice core at Z = 2")
def test_two_walkers_reach_nists_helium_ratios() -> None:
    """Target: NIST's helium, B_tot / B_1(H) = 5.810 and IE(He I) / IE(He II) = 0.4518, reached by the two signed
    walkers' DMC within five per cent at every coupling of the run.
    tolerance: 0.05 (5 per cent) covers finite-box (L_dmc = 16), branching DMC Monte Carlo sampling error (n_walkers = 600), and infinite-nuclear-mass recoil omission."""
    he = _he_two_walker()
    nist = he["nist"]
    for d in he["dmc"]:
        for key in ("ratio_Btot_to_H1", "ratio_HeI_to_HeII"):
            assert abs(float(d[key]) / float(nist[key]) - 1.0) < 0.05, (key, d[key], nist[key])


if __name__ == "__main__":
    for name in sorted(n for n in globals() if n.startswith("test_")):
        globals()[name]()
        print(f"ok  {name}")

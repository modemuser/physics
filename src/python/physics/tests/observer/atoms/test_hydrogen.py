"""Tests for physics.observer.atoms.hydrogen (minimal viable hydrogen top-down carry-down and scale-ratio audit, CRY-NEW-22..23).

Run: .venv/bin/python -m physics.tests.observer.atoms.test_hydrogen
"""
from __future__ import annotations

from fractions import Fraction
import math
from typing import Any

import numpy as np
from numpy.typing import NDArray

from physics.observer.atoms import on_the_net
from physics import config
from physics.data import codata
from physics.observer.atoms import hydrogen
from physics.tests.targets import expected_failure, run_module


SLOW: list[str] = []

_MVA_CACHE: list[hydrogen.MinimalAtom] = []


def _mva() -> hydrogen.MinimalAtom:
    if not _MVA_CACHE:
        _MVA_CACHE.append(hydrogen.build_minimal_atom(L=40))
    return _MVA_CACHE[0]


def test_CRY_NEW_22_proton_singlet_tick_and_gluon_exchange() -> None:
    """Proton three-quark colour singlets close on the lepton axis and stay singlets under tick w and gluon bracket exchange."""
    counts = hydrogen.Proton.all_singlet_counts()
    assert counts["ubar(u)+ubar(u)+Q(-1/3)"]["ordered_count"] == 750
    assert counts["ubar(u)+ubar(u)+dbar"]["ordered_count"] == 1500
    assert counts["Q(2/3)+Q(2/3)+Q(-1/3)"]["ordered_count"] == 750
    assert counts["Q(2/3)+Q(2/3)+dbar"]["ordered_count"] == 1500
    assert counts["ubar(u)+ubar(u)+Q(-1/3)"]["round_m"] == [(-2, -2, -2, 1)]
    assert counts["ubar(u)+ubar(u)+dbar"]["round_m"] == [(-1, -1, -1, 0)]
    assert all(bool(row["all_on_lepton_axis"]) for row in counts.values())

    for combo in ("ubar+ubar+Q", "ubar+ubar+dbar", "Q+Q+Q", "Q+Q+dbar"):   # the proton's charge +1, colourless, each way
        q = hydrogen.Proton.canonical(combo)
        assert q.total_charge() == Fraction(1) and q.is_colour_singlet() is True, combo
    p = hydrogen.Proton.canonical("ubar+ubar+Q")
    assert p.round_m() == (-2, -2, -2, 1)
    assert p.total_charge() == Fraction(1)
    assert p.is_colour_singlet() is True
    assert p.s_perp() == 0.0

    # Tick rotates the three V3 quark colours by 120 deg (order 3 on P3) while preserving singlet & charge
    p1 = p.tick_step(1)
    p3 = p.tick_step(3)
    assert p1.is_colour_singlet() is True
    assert p1.total_charge() == Fraction(1)
    assert p1.total_hypercharge() == p.total_hypercharge() == Fraction(3, 2)
    assert p1.s_perp() == 0.0
    assert p1.colour_vectors() != p.colour_vectors()
    assert p3.colour_vectors() == p.colour_vectors()

    # Gluon bracket exchanges preserve sum, charges, and colour singlet
    exchanges = p.allowed_gluon_exchanges()
    assert len(exchanges) == 3
    for i, j, g in exchanges:
        p_ex = p.gluon_exchange(i, j, g)
        assert p_ex.is_colour_singlet() is True
        assert p_ex.sum_root_vector() == p.sum_root_vector()
        assert p_ex.kinds() == p.kinds()
        assert p_ex.charges() == p.charges()
        c_old = p.colour_vectors()
        c_new = p_ex.colour_vectors()
        assert c_new[i] == c_old[j] and c_new[j] == c_old[i]


def test_CRY_NEW_22_minimal_atom_states_and_config_list() -> None:
    """Minimal viable hydrogen reads alpha_em, m_p/m_e, a_B, and textbook Coulomb from config; 1s, 2s, 3x 2p normalized."""
    assert config.setting("alpha_em").kind == "given"            # measured, read from physics.data.codata (16 Dec)
    assert config.setting("mass_ratio_mp_me").kind == "given"
    assert config.setting("coulomb_attraction").kind == "put in"
    assert config.setting("coulomb_attraction").value["reduced_mass"] is True

    mva = _mva()
    st = mva.states
    assert int(st["L"]) == 40
    e_e1c: list[float] = st["energies_E1c"]
    assert len(e_e1c) >= 5
    # 1s (mult 1), 2s (mult 1), three degenerate 2p (mult 3), all bound (> 0)
    assert all(e > 0.1 for e in e_e1c[:5])
    assert e_e1c[0] > e_e1c[1] > e_e1c[2] + 1e-4
    assert max(abs(e_e1c[j] - e_e1c[2]) for j in (2, 3, 4)) < 1e-7

    psi_1s: NDArray[np.float64] = st["psi_1s"]
    psi_2s: NDArray[np.float64] = st["psi_2s"]
    psi_2p: NDArray[np.float64] = st["psi_2p"]
    assert abs(float((psi_1s * psi_1s).sum()) - 1.0) < 1e-12
    assert abs(float((psi_2s * psi_2s).sum()) - 1.0) < 1e-12
    gram_2p = psi_2p @ psi_2p.T
    assert bool((np.abs(gram_2p - np.eye(3)) < 1e-12).all())
    assert abs(float((psi_1s * psi_2s).sum())) < 1e-12
    for idx in range(3):
        assert abs(float((psi_1s * psi_2p[idx]).sum())) < 1e-12

    for req in ("alpha_em", "mass_ratio_mp_me", "coulomb_attraction", "a_B", "electron_screen", "proton_screen"):
        assert req in mva.config_used

    # Config cascade check: moving mass_ratio_mp_me changes reduced mass and shifts Coulomb levels
    e_def = on_the_net.net_atom(L=16, a_B=4.0, k=2, potential="coulomb")[0][0]
    with config.override(mass_ratio_mp_me=10.0):
        e_heavy_e = on_the_net.net_atom(L=16, a_B=4.0, k=2, potential="coulomb")[0][0]
    assert abs(e_def - e_heavy_e) > 1e-3


def test_CRY_NEW_22_top_down_carry_down_breaks_and_roundtrip() -> None:
    """Carry-down stops first at lens^-1 for 1s/2p states while discrete 4-holon core holds; check 1-day round-trip."""
    mva = _mva()
    audit: dict[str, Any] = hydrogen.carry_down_audit(mva)
    layers: list[dict[str, Any]] = audit["layers"]
    assert [l["layer"] for l in layers] == ["lens^-1", "screen", "projection^-1", "demodulation", "machine"]
    assert audit["first_break_layer"] == "lens^-1"
    assert audit["discrete_4holon_holds_all_the_way"] is True

    by_name = {l["layer"]: l for l in layers}
    assert by_name["lens^-1"]["quantum_1s_2p"] == "breaks"
    assert by_name["screen"]["quantum_1s_2p"] == "breaks"
    assert str(by_name["projection^-1"]["quantum_1s_2p"]).startswith("holds")
    assert by_name["demodulation"]["quantum_1s_2p"] == "breaks"
    assert by_name["machine"]["quantum_1s_2p"] == "breaks"

    assert len(by_name["lens^-1"]["details"]["coset_counts"]) == 4
    assert by_name["lens^-1"]["smallest_example"]["bcc_site"] == (1, 1, 1)
    assert by_name["screen"]["details"]["prob_1s_in_window"] < 0.5
    assert by_name["screen"]["details"]["prob_1s_in_root_ball"] < 0.6
    assert by_name["screen"]["details"]["prob_2p_in_root_ball"] < 0.02
    assert 0.0 < by_name["machine"]["details"]["psi_1s_origin_prob"] < 1.0
    assert by_name["machine"]["details"]["psi_2p0_negative_sites"] > 0

    rt = hydrogen.tick_one_day_roundtrip(mva)
    core = rt["discrete_4holon_core"]
    assert core["roots_preserved"] is True
    assert core["singlet_preserved"] is True
    assert core["atom_u_u_dbar_net_drift_f"] == 0

    q_rt = rt["quantum_1s_2p"]
    assert abs(float(q_rt["coulomb_overlap_1s"]) - 1.0) < 1e-12
    assert abs(float(q_rt["coulomb_overlap_2p"]) - 1.0) < 1e-12
    assert float(q_rt["free_walk_overlap_1s"]) < 0.99


def test_CRY_NEW_23_scale_ratio_audit_counts_and_triangle_scaling() -> None:
    """Exact look-elsewhere regression counts for single-k Lambda/Sigma spectral ratios (how many whole numbers
    1..10000 lie within 1 per cent of a candidate for k in -30..30: 878 of 10000 for Lambda, 1655 of 10000 for
    Lambda+Sigma) and the exact triangle scaling over the lens steps (facts of the package; whether a candidate is
    alpha^-1 or m_p/m_e is the target below)."""
    sa: dict[str, Any] = hydrogen.scale_ratio_audit()
    le = sa["look_elsewhere_1_to_10000_within_1pct"]
    assert le["lambda_only"]["hits"] == 878
    assert le["lambda_plus_sigma"]["hits"] == 1655

    for row in sa["triangle_vs_electron_axis_by_k"]:
        k = float(row["lens_steps"])
        assert abs(float(row["radius_over_electron"]) - (math.sqrt(5.0) / 3.0) * (2.0 ** k)) < 1e-12
        assert abs(float(row["side_over_electron"]) - math.sqrt(5.0 / 3.0) * (2.0 ** k)) < 1e-12


_CODATA = {"alpha_inv_comparison": "inverse fine-structure constant", "mp_me_comparison": "proton-electron mass ratio"}


def _lens_step_today() -> str:
    sa = hydrogen.scale_ratio_audit()
    parts = []
    for key, name in _CODATA.items():
        best, want = sa[key]["lambda_plus_sigma_best"], codata.value(name)[0]
        parts.append(f"{name} {want}: the closest single-k ratio {best['form']} at k = {best['k']}, {best['value']:.6g}, "
                     f"{100 * (best['value'] / want - 1):+.4f} per cent")
    shared = sa["shared_k_best"]
    return "; ".join(parts) + f"; one k for both: {100 * shared['abs_rel_error']:.2f} per cent at best"


@expected_failure(_lens_step_today())
def test_target_alpha_inverse_and_the_mass_ratio_come_from_one_lens_step() -> None:
    """Target (CODATA 2022, CRY-NEW-23): alpha^-1 and m_p/m_e each come from a single-k ratio of the Lambda and Sigma
    spectra (one lens step, no rounded exponent) within CODATA's standard uncertainty."""
    sa = hydrogen.scale_ratio_audit()
    for key, name in _CODATA.items():
        want, s, _ = codata.value(name)
        assert abs(sa[key]["lambda_plus_sigma_best"]["value"] - want) <= s, name


def main() -> int:
    return run_module(globals())


if __name__ == "__main__":
    import sys
    sys.exit(main())

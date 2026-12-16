"""Tests for physics.observer.pipeline, C/P/T flips, Weyl -1 chirality storeys, gravity vs electric force (CRY-NEW-19..21).

Run: .venv/bin/python -m physics.tests.observer.test_pipeline
"""
from __future__ import annotations

import math
from fractions import Fraction
from typing import Any

from physics.observer.atoms import on_the_net
from physics.observer.atoms import targets
from physics.math import alphabet
from physics import config
from physics.math import e8
from physics.observer.matter.thermo import information
from physics.observer import pipeline
from physics.modem import screen


SLOW: list[str] = ["test_CRY_NEW_19_electric_atom_score_slow"]


def test_CRY_NEW_19_pipeline_types_and_bitstream_120_vs_240() -> None:
    """Three-signature types (positive/degenerate/Lorentzian), no atom in Machine, 120 plain vs 240 signed bits, E9 delta killed."""
    assert pipeline.Machine.SIGNATURE_TYPE == "positive"
    assert pipeline.Machine.STOREY == "E8"
    assert pipeline.Modem.SIGNATURE_TYPE == "degenerate"
    assert pipeline.Modem.STOREY == "E9"
    assert pipeline.View.SIGNATURE_TYPE == "lorentzian"
    assert pipeline.View.STOREY == "E12"
    assert pipeline.View.SIGNATURE == (3, 1)

    mach = pipeline.Machine(roots=e8.ROOTS)
    stream = mach.emit(30)
    assert len(stream.channels) == 240

    # Nothing inside Machine or BitStream is called an atom
    for cls_or_obj in (pipeline.Machine, mach, pipeline.BitStream, stream):
        for attr in dir(cls_or_obj):
            if not attr.startswith("__"):
                assert "atom" not in attr.lower(), attr

    # Plain 0/1 day takes exactly 120 values, each shared by a root and its opposite {r, -r}
    buckets_bits: dict[tuple[int, ...], list[int]] = {}
    keys_signed: set[tuple[tuple[int, ...], tuple[int, ...]]] = set()
    for i, ch in enumerate(stream.channels):
        assert len(ch.bits) == 30 and len(ch.signs) == 30
        assert set(ch.bits) <= {0, 1}
        assert set(ch.signs) <= {-1, 0, 1}
        a, w = ch.shares()
        assert a + w == 1
        assert a == Fraction(ch.bits.count(0), 30)
        assert w == Fraction(ch.bits.count(1), 30)
        buckets_bits.setdefault(ch.bits, []).append(i)
        keys_signed.add((ch.bits, ch.signs))

    assert len(buckets_bits) == 120
    assert all(len(idxs) == 2 for idxs in buckets_bits.values())
    for idxs in buckets_bits.values():
        r0 = e8.ROOTS[idxs[0]]
        r1 = e8.ROOTS[idxs[1]]
        assert r1 == e8.neg(r0)
    assert len(keys_signed) == 240

    # Degenerate E9 form and null direction delta projection check
    c9 = pipeline.Modem.e9_cartan()
    c9_frac = [[Fraction(v) for v in row] for row in c9]
    assert screen.matrix_det(c9_frac) == Fraction(0)
    delta = pipeline.Modem.delta_vector()
    assert len(delta) == 9
    for row in c9:
        assert sum(row[k] * delta[k] for k in range(9)) == 0
    v_test = (1, -2, 3, 0, 1, 2, -1, 0, 0)
    for k in (-3, -1, 0, 2, 5):
        shifted = tuple(v_test[i] + k * delta[i] for i in range(9))
        assert pipeline.Modem.project_e9_to_e8(shifted) == pipeline.Modem.project_e9_to_e8(v_test)
    assert pipeline.Modem.project_e9_to_e8(delta) == (0,) * 8

    # Modem hidden state is private; View and Event expose zero hidden fields
    modem = pipeline.Modem()
    view = modem.read(stream)
    for ev in view.events:
        for hidden_name in ("root", "signs", "bits", "phase_s", "coset_c", "g_seq", "delta"):
            assert not hasattr(ev, hidden_name), hidden_name


def test_CRY_NEW_19_census_and_3d_atom_through_pipeline() -> None:
    """Run 2255 census through Machine -> BitStream -> Modem -> View matches exact counts and builds 3D atom purely from View."""
    view = pipeline.run_2255_census_via_pipeline()
    summary = view.census_summary()
    assert summary["total"] == 240
    assert summary["causal"] == {"null": 82, "space-like": 128, "time-like": 10, "zero": 20}
    assert summary["norms"] == {-6: 10, 0: 102, 2: 60, 4: 60, 6: 2, 8: 6}
    assert len(summary["shells"]) == 6

    obs_atom = pipeline.ViewRecognizer().recognize_atom(view)
    assert obs_atom is not None
    assert obs_atom.electron_m == (1, 1, 1, 0)
    assert obs_atom.proton_m == (-1, -1, -1, 0)
    assert abs(obs_atom.separation_3d - math.sqrt(3.0)) < 1e-12
    assert obs_atom.electron_charge == Fraction(-1)
    assert obs_atom.proton_charge == Fraction(1)
    assert obs_atom.charge_product == Fraction(-1)
    assert obs_atom.attractive is True


def test_CRY_NEW_19_bell_chsh_and_tsirelson_through_pipeline() -> None:
    """Bell CHSH (H-010) reaches 2 sqrt 2 through pre-spacetime pipeline and drops to <= 2 under local factorization."""
    nl = pipeline.pipeline_bell_chsh(local_factor=False)
    assert nl["interval_ab"] > 0
    assert abs(float(nl["chsh"]) - 2.0 * math.sqrt(2.0)) < 1e-12
    assert float(nl["chsh"]) <= float(nl["tsirelson_bound"]) + 1e-12

    loc = pipeline.pipeline_bell_chsh(local_factor=True)
    assert loc["interval_ab"] == nl["interval_ab"]
    assert abs(float(loc["effective_max"]) - 2.0) < 1e-12
    assert abs(float(loc["chsh"])) <= 2.0 + 1e-12


def test_CRY_NEW_19_gravity_base_layer_and_electric_bitstream_force() -> None:
    """Gravity base-layer config (unsigned, machine vs observer split) vs signed BitStream electric force (Q = -dc/6 + p2/30)."""
    # Part B: gravity_base_field naming and unsigned machine/observer separation
    g_set = config.setting("gravity_base_field")
    assert g_set.value["force"] == "gravity"
    assert g_set.value["unsigned"] is True
    assert config.get("base_field") == config.get("gravity_base_field")

    st0: dict[str, Any] = information.base_layer_statistics(r=[10.0, 20.0], eps=1.0, profile="harmonic_continuum", source_strength=0.2)
    with config.override(eps=4.2):
        st1: dict[str, Any] = information.base_layer_statistics(r=[10.0, 20.0], eps=4.2, profile="harmonic_continuum", source_strength=0.2)
    assert st1["machine"]["inv_T_stream"][0] == st0["machine"]["inv_T_stream"][0]
    assert abs(float(st1["observer"]["eps_loc"][0]) - 4.2 * float(st0["observer"]["eps_loc"][0])) < 1e-13

    # Part E: signed BitStream carriers give exact charges on all 240 roots and sin^2 theta_W = 3/8
    pa = pipeline.pipeline_pair_sign_analysis()
    assert pa["matches_240"] == 240
    assert pa["t3_carrier_norm_sq"] == Fraction(1, 2)
    assert pa["y_carrier_norm_sq"] == Fraction(5, 6)
    assert pa["weinberg_sin2_theta_W"] == Fraction(3, 8)
    assert pa["pair_products"]["e-_vs_proton"]["product"] == Fraction(-1)
    assert pa["pair_products"]["e-_vs_e+"]["product"] == Fraction(-1)
    assert pa["pair_products"]["e-_vs_e-"]["product"] == Fraction(1)
    assert pa["pair_products"]["W+_vs_W-"]["product"] == Fraction(-1)
    assert pa["pair_products"]["W+_vs_W+"]["product"] == Fraction(1)
    assert pa["pair_products"]["e-_vs_nu"]["product"] == Fraction(0)

    # Opposite charges attract (bind), like charges repel on a small L=16 BCC net box
    lv_att = on_the_net.net_atom(L=16, a_B=4.0, k=4, potential="electric", Z=1)
    lv_rep = on_the_net.net_atom(L=16, a_B=4.0, k=4, potential="electric", Z=-1)
    assert lv_att[0][0] > 0.5
    # pinned to the ledger's electric_coupling: 1 per cent on it moves this level by 4e-3 and V_em(-1, 1, 1) by 8e-3; tolerance 1e-6
    assert abs(lv_att[0][0] - 1.717667160071139) < 1e-6
    v_em = information.electric_potential(1.0, -1.0, 1.0)["V_em"]
    assert abs(v_em + alphabet.turn() / 8) < 1e-9                  # the electric coupling, an eighth of the turn
    assert lv_rep[0][0] <= 0.0


def test_CRY_NEW_19_electric_atom_score_slow() -> None:
    """Run targets.score(potential='electric') on L=64 and confirm finite known-gap predictions (SLOW)."""
    rows = targets.score(potential="electric")
    assert len(rows) == 7
    row_map = {r[0]: r for r in rows}
    for tid in ("A-01", "A-02", "A-04", "A-05"):
        pred = row_map[tid][4]
        pull = row_map[tid][5]
        assert pred is not None and math.isfinite(pred)
        assert pull is not None and math.isfinite(pull)
        assert abs(pull) > 1e5


def test_CRY_NEW_20_cpt_three_binary_flips() -> None:
    """C (a->-a), P (W->w^-1), T (delta->-delta) individual actions and exact CPT invariance including D4 bound state."""
    ca = pipeline.cpt_audit()
    assert ca["C_antiparticle_matches"] == 240
    assert ca["P_swaps_n2_n3"] is True
    assert ca["P_mirrors_3d_space"] is True
    assert ca["T_flips_time"] is True
    assert ca["CPT_restores_time_and_proper_3d_rot"] is True
    assert ca["census_invariant_under_C"] is True
    assert ca["census_invariant_under_P"] is True
    assert ca["census_invariant_under_T"] is True
    assert ca["census_invariant_under_CPT"] is True
    assert ca["shells_invariant_under_CPT"] is True
    assert abs(float(ca["D4_overlap_C"]) - 1.0) < 1e-12
    assert abs(float(ca["D4_overlap_P"]) - 1.0) < 1e-12
    assert abs(float(ca["D4_overlap_T_edge_rev"]) + 1.0) < 1e-12
    assert abs(float(ca["D4_overlap_CPT_e8"]) - 1.0) < 1e-12
    assert ca["D4_eigenspace_preserved_under_all"] is True


def test_CRY_NEW_21_weyl_minus_one_chirality_storeys() -> None:
    """-1 belongs to W(E_n) iff n in {1, 2, 7, 8}; chirality lives in the middle storeys E_3..E_6."""
    cs = e8.chiral_storeys()
    assert cs == {1: True, 2: True, 3: False, 4: False, 5: False, 6: False, 7: True, 8: True}
    for n in range(1, 9):
        inv = e8.dynkin_involution(n)
        assert len(inv) == n
        assert all(inv[inv[i] - 1] == i + 1 for i in range(n))
        is_id = inv == tuple(range(1, n + 1))
        assert is_id == (n in (1, 2, 7, 8))


def test_the_pipeline_runs_in_the_game_loop() -> None:
    """Machine is a loop engine and the modem a loop reader (pipeline.ModemReader): run through modem.modulation.loop.Loop for
    two days, the loop gives one View a day, and each is the View the modem reads off the machine's day directly"""
    roots = e8.ROOTS[:12]
    views = pipeline.run_through_loop(roots, days=2)
    assert [t for t, _ in views] == [30, 60]
    direct = pipeline.Modem().read(pipeline.Machine(roots).emit(30))
    for _, v in views:
        assert [(ev.charge, ev.m, ev.alpha) for ev in v.events] == [(ev.charge, ev.m, ev.alpha) for ev in direct.events]
    mach = pipeline.Machine(roots)
    mach.step(7)
    assert mach.t == 7

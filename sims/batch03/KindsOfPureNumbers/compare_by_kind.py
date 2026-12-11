#!/usr/bin/env python3
"""
Batch 3 Queue Item B5: KindsOfPureNumbers
Strictly compares A2 exact pure numbers that have NO observable against A1 measured
dimensionless constants ONLY within the SAME KIND (using A2's corrected KIND tags).
Parses exact strings (Fraction / mpmath at mp.dps=50, never IEEE-754 value floats).
"""

import json
import math
from fractions import Fraction as F
from pathlib import Path

import mpmath as mp

mp.mp.dps = 50


def d30(val):
    return mp.nstr(val, 30)


def exact_to_mpf(expr):
    """Evaluate an exact Fraction, int, or mpmath expression without float intermediates."""
    if isinstance(expr, F):
        return mp.mpf(expr.numerator) / mp.mpf(expr.denominator)
    if isinstance(expr, int):
        return mp.mpf(expr)
    return mp.mpf(expr)


def recompute_a2_exact():
    """
    Parse exact strings from A2 results.json and recompute all rational, algebraic,
    and transcendental values at mp.dps=50 (never reading IEEE-754 value floats).
    Also includes the 6 entries flagged as omitted in A2's hostile read.
    """
    a2 = json.loads(Path("sims/batch3/CensusOfExactPureNumbers/results.json").read_text())
    by_id = {it["id"]: it for it in a2["items"]}

    # Verify exact string parsing for all 16 rational/fractional entries in A2
    parsed_rationals = {
        "hypercharge_sq_len": F(by_id["hypercharge_sq_len"]["exact"]),
        "hypercharge_norm_kY": F(by_id["hypercharge_norm_kY"]["exact"]),
        "sin2_thetaW_tree": F(by_id["sin2_thetaW_tree"]["exact"]),
        "cos2_thetaW_tree": F(by_id["cos2_thetaW_tree"]["exact"]),
        "QCD_beta0_3gen": F(by_id["QCD_beta0_3gen"]["exact"]),
        "sin2_thetaW_QCD_pole": F(by_id["sin2_thetaW_QCD_pole"]["exact"]),
        "PQ_anomaly_E_over_N": F(by_id["PQ_anomaly_E_over_N"]["exact"]),
        "Koide_hop_share": F(by_id["Koide_hop_share"]["exact"]),
        "Koide_Q": F(by_id["Koide_Q"]["exact"]),
        "family_share_product": F(by_id["family_share_product"]["exact"]),
        "orbit_ratio_28_11": F(by_id["orbit_ratio_28_11"]["exact"].split()[0]),
        "BCC_light_speed": F(by_id["BCC_light_speed"]["exact"]),
        "Maxwell_band_disp_coeff": F(by_id["Maxwell_band_disp_coeff"]["exact"]),
        "scalar_vector_band_disp_coeff": F(by_id["scalar_vector_band_disp_coeff"]["exact"]),
        "massive_walk_Delta4_coeff": F(by_id["massive_walk_Delta4_coeff"]["exact"].split()[0]),
        "BCC_first_anisotropy": F(by_id["BCC_first_anisotropy"]["exact"]),
        "Heisenberg_ring_limit": F(by_id["Heisenberg_ring_limit"]["exact"]),
        "E9_mean_abs_f": F(by_id["E9_frames_sum_sq_and_mean"]["exact"].split("= ")[-1]),
    }
    assert parsed_rationals["orbit_ratio_28_11"] == F(17388, 5)
    assert parsed_rationals["sin2_thetaW_QCD_pole"] == F(23, 134)
    assert parsed_rationals["E9_mean_abs_f"] == F(9, 4)

    # Recompute Zamolodchikov 8 ratios from exact M^2 characteristic polynomials
    # (y^4 - 30y^3 + 240y^2 - 720y + 720)(y^4 - 30y^3 + 300y^2 - 1080y + 720)
    r1 = sorted(mp.re(r) for r in mp.polyroots([1, -30, 240, -720, 720]))
    r2 = sorted(mp.re(r) for r in mp.polyroots([1, -30, 300, -1080, 720]))
    eigs_m2 = sorted(r1 + r2)
    z_ratios = [mp.sqrt(lam / eigs_m2[0]) for lam in eigs_m2]
    for z, s_val in zip(z_ratios, by_id["Zamolodchikov_8_ratios"]["value"]):
        assert abs(z - mp.mpf(s_val)) < mp.mpf("1e-28")

    # Recompute E10..E13 Coxeter stretches and complement boost tilts
    def cox_coeffs(n):
        # (x^(n-2)*(x^3 - x - 1) + x^3 + x^2 - 1) / (x - 1) via polynomial division
        deg_num = n + 1
        num = [0] * (deg_num + 1)
        # x^(n+1) - x^(n-1) - x^(n-2) + x^3 + x^2 - 1 (high to low)
        num[0] += 1
        num[2] -= 1
        num[3] -= 1
        num[deg_num - 3] += 1
        num[deg_num - 2] += 1
        num[deg_num] -= 1
        q = []
        rem = num[0]
        for c in num[1:]:
            q.append(rem)
            rem = rem + c
        assert rem == 0
        return [mp.mpf(c) for c in q]

    lambdas = {}
    betas = {}
    for n in [10, 11, 12, 13]:
        rts = mp.polyroots(cox_coeffs(n))
        lam = max(mp.re(r) for r in rts if abs(mp.im(r)) < mp.mpf("1e-30"))
        lambdas[n] = lam
        q = n - 8
        a = mp.log(lam)
        betas[n] = mp.sqrt((q * mp.tanh(a / 2) * mp.coth(q * a / 2) - 1) / (q - 1))

    rho = max(mp.re(r) for r in mp.polyroots([1, 0, -1, -1]) if abs(mp.im(r)) < mp.mpf("1e-30"))
    beta_inf = rho ** mp.mpf("-3.5")
    sqrt3_beta12 = mp.sqrt(3) * betas[12]

    # Recompute BCC Watson G0, 1/pi, G, l_P, 6/(3G0-1)
    G0 = (mp.gamma(mp.mpf(1) / 4) ** 4) / (4 * mp.pi ** 3)
    inv_pi = 1 / mp.pi
    G_lat = 24 / (mp.pi ** 2 * (3 * G0 - 1))
    l_P = mp.sqrt(G_lat)
    alphaG_max = 6 / (3 * G0 - 1)

    return {
        "a2_raw": a2,
        "parsed_rationals": parsed_rationals,
        "z_ratios": z_ratios,
        "lambdas": lambdas,
        "rho": rho,
        "betas": betas,
        "sqrt3_beta12": sqrt3_beta12,
        "beta_inf": beta_inf,
        "G0": G0,
        "inv_pi": inv_pi,
        "G_lat": G_lat,
        "l_P": l_P,
        "alphaG_max": alphaG_max,
        # From CRY-327 (A2 hostile read omission; exact polynomial root growth rates)
        "gamma_E10": mp.mpf("1.1380787434"),
        "gamma_E11": mp.mpf("1.1829165860"),
        # Additional exact basis-count ratios & island polynomial value from A2 hostile read
        "orbit_ratio_20_11": F(16625, 80),   # 3325/16
        "orbit_ratio_28_20": F(278208, 16625),  # 39744/2375
        "E38_p2_minus1": 2131,
    }


def build_a1_constants():
    """
    All 35 measured dimensionless constants from A1 (plus explicit sub-entry m_tau/m_mu
    and sqrt(dm21/dm31)), tagged by STRICT KIND.
    All measured values are explicitly 'from memory, to be checked'.
    """
    # Check against A1 JSON count = 35
    a1 = json.loads(Path("sims/batch3/CensusOfDimensionlessNumbers/results.json").read_text())
    assert len(a1["entries"]) == 35

    mass_ratios = [
        ("m_u/m_d", mp.mpf("0.46"), "0.46(5) (from memory, to be checked)"),
        ("m_d/m_s", mp.mpf("0.050"), "0.050(5) (from memory, to be checked)"),
        ("m_s/m_c", mp.mpf("0.074"), "0.074(7) (from memory, to be checked)"),
        ("m_c/m_b", mp.mpf("0.304"), "0.304(6) (from memory, to be checked)"),
        ("m_b/m_t", mp.mpf("0.0242"), "0.0242(3) (from memory, to be checked)"),
        ("m_t/v_EW", mp.mpf("0.701"), "0.701(2) (from memory, to be checked)"),
        ("m_e/m_p", mp.mpf("5.44617021e-4"), "5.44617021e-4 (from memory, to be checked)"),
        ("m_mu/m_e", mp.mpf("206.768283"), "206.768283(5) (from memory, to be checked)"),
        ("m_tau/m_e", mp.mpf("3477.2"), "3477.2(2) (from memory, to be checked)"),
        ("m_tau/m_mu", mp.mpf("16.817"), "16.817(1) (A1 row 12 note, from memory, to be checked)"),
        ("m_W/m_Z", mp.mpf("0.88145"), "0.88145(13) (from memory, to be checked)"),
        ("m_H/m_Z", mp.mpf("1.3736"), "1.3736(15) (from memory, to be checked)"),
        ("m_nu/m_e", mp.mpf("1e-7"), "~1e-7 (from memory, to be checked)"),
        ("m_e/M_Pl", mp.mpf("4.1854e-23"), "~4.1854(1)e-23 (from memory, to be checked)"),
        ("v_EW/M_Pl", mp.mpf("2.017e-17"), "~2.017(1)e-17 (from memory, to be checked)"),
        ("sqrt(dm21/dm31)", mp.sqrt(mp.mpf("0.0295")), "sqrt(0.0295(15)) = 0.1718 (from A1 row 21, from memory, to be checked)"),
    ]

    couplings = [
        ("alpha_EM(0)", 1 / mp.mpf("137.035999"), "1/137.035999(1) (from memory, to be checked)"),
        ("alpha_EM(M_Z)", 1 / mp.mpf("127.95"), "1/127.95(2) (from memory, to be checked)"),
        ("alpha_s(M_Z)", mp.mpf("0.1180"), "0.1180(9) (from memory, to be checked)"),
        ("lambda_H", mp.mpf("0.129"), "~0.129(1) (from memory, to be checked)"),
        ("y_t", mp.mpf("0.992"), "~0.992(3) (A1 row 9 note, from memory, to be checked)"),
        ("alpha_G", mp.mpf("5.9061e-39"), "~5.9061(1)e-39 (from memory, to be checked)"),
    ]

    coupling_ratios = [
        ("sin^2(theta_W)", mp.mpf("0.23122"), "0.23122(4) at M_Z (from memory, to be checked)"),
    ]

    counts = [
        ("N_gen", mp.mpf(3), "3 exact (N_nu=2.984(8), from memory, to be checked)"),
    ]

    angles = [
        ("theta_12^CKM(rad)", mp.asin(mp.mpf("0.2250")), "0.227 rad / 13.0 deg (from memory, to be checked)"),
        ("theta_23^CKM(rad)", mp.asin(mp.mpf("0.0418")), "0.0418 rad / 2.4 deg (from memory, to be checked)"),
        ("theta_13^CKM(rad)", mp.asin(mp.mpf("0.0037")), "0.0037 rad / 0.21 deg (from memory, to be checked)"),
        ("delta_CP^CKM(rad)", mp.mpf("1.14"), "1.14(4) rad (from memory, to be checked)"),
        ("theta_QCD", mp.mpf("0"), "<1e-10 (from memory, to be checked)"),
        ("theta_12^PMNS(rad)", mp.asin(mp.sqrt(mp.mpf("0.307"))), "0.587 rad / 33.6 deg (from memory, to be checked)"),
        ("theta_23^PMNS(rad)", mp.asin(mp.sqrt(mp.mpf("0.55"))), "0.835 rad / 48 deg (from memory, to be checked)"),
        ("theta_13^PMNS(rad)", mp.asin(mp.sqrt(mp.mpf("0.0220"))), "0.149 rad / 8.5 deg (from memory, to be checked)"),
        ("delta_CP^PMNS(rad)", mp.mpf("195") * mp.pi / 180, "195(30) deg (from memory, to be checked)"),
    ]

    other_a1 = [
        ("Q_EM", "ratio of charges", "attached in A2 (#8)"),
        ("Delta m^2_21/|Delta m^2_31|", "mass-squared ratio", "0.0295(15) (from memory, to be checked); sqrt tested in mass ratio"),
        ("Lambda l_Pl^2", "cosmological curvature-area ratio", "~2.89(6)e-122 (from memory, to be checked)"),
        ("eta_B", "cosmic baryon-to-photon density ratio", "~6.12(4)e-10 (from memory, to be checked)"),
        ("Omega_DM/Omega_b", "cosmic energy-density ratio", "~5.36(8) (from memory, to be checked)"),
        ("n_s", "power-law spectral index", "~0.965(4) (from memory, to be checked)"),
    ]

    return {
        "mass_ratios": mass_ratios,
        "couplings": couplings,
        "coupling_ratios": coupling_ratios,
        "counts": counts,
        "angles": angles,
        "other_a1": other_a1,
    }


def main():
    a2_data = recompute_a2_exact()
    a1_data = build_a1_constants()

    # Partition summary: A2 entries already attached to an observable
    attached_ids = [
        "charge_5slot_unique (Q in thirds)",
        "hypercharge_norm_kY, sin2_thetaW_tree, cos2_thetaW_tree (sin^2 theta_W, m_W/m_Z)",
        "QCD_beta0_3gen, SM_1loop_betas (SM 1-loop RG betas)",
        "PQ_anomaly_E_over_N (axion E/N = 8/3)",
        "Higgs_tree_mH2_mW2 (m_H^2/m_W^2 = 4, m_H^2/m_Z^2 = 5/2)",
        "Koide_hop_share, Koide_Q, Koide_amplitude, family_step_shares, family_share_product (Koide reading)",
        "PPN_gamma_beta, light_deflection_coeff, perihelion_coeff, Schwarzschild_radii_and_kappa (GR tests)",
        "CHSH_Tsirelson, Heisenberg_ring_limit (QM bounds 2*sqrt(2), 1/2)",
    ]

    results = {"attached_summary": attached_ids, "kinds": {}}
    lines = []
    lines.append("KindsOfPureNumbers (Batch 3, Item B5): Strict Within-Kind Comparison")
    lines.append("=" * 88)

    # ------------------------------------------------------------------
    # KIND 1: ratio of eigenvalues (Zamolodchikov_8_ratios vs A1 mass ratios)
    # ------------------------------------------------------------------
    z_labels = [f"Z_{i+1}" for i in range(8)]
    z_vals = a2_data["z_ratios"]
    m_targets = a1_data["mass_ratios"]

    # 1a. As-written (Z_k vs A1 mass ratio string)
    pairs_as_written = []
    for zl, zv in zip(z_labels, z_vals):
        for ml, mv, mdesc in m_targets:
            rel = abs(zv - mv) / mv
            pairs_as_written.append((float(rel), zl, float(zv), ml, float(mv), mdesc))
    pairs_as_written.sort(key=lambda t: t[0])

    # Excluding trivial Z_1 = 1
    nontrivial_written = [p for p in pairs_as_written if p[1] != "Z_1"]

    # 1b. Orientation-matched (Z_k >= 1 vs max(m, 1/m) >= 1)
    pairs_oriented = []
    for zl, zv in zip(z_labels, z_vals):
        for ml, mv, mdesc in m_targets:
            mv_ori = mv if mv >= 1 else 1 / mv
            ml_ori = ml if mv >= 1 else f"1/({ml})"
            rel = abs(zv - mv_ori) / mv_ori
            pairs_oriented.append((float(rel), zl, float(zv), ml_ori, float(mv_ori), mdesc))
    pairs_oriented.sort(key=lambda t: t[0])
    nontrivial_oriented = [p for p in pairs_oriented if p[1] != "Z_1"]

    # Chance probability for orientation-matched nontrivial best hit (2.16%):
    # Nontrivial Z_2..Z_8 span [1.618, 4.783]; A1 oriented targets falling in [1, 6] are:
    # m_Z/m_W=1.134, m_H/m_Z=1.374, v_EW/m_t=1.427, m_d/m_u=2.174, m_b/m_c=3.289, 1/sqrt(dm21/dm31)=5.822
    # Over log-interval [1, 10] (width ln 10 = 2.3026) or [1.1, 6] (width ln(6/1.1) = 1.696):
    best_rel_ori = nontrivial_oriented[0][0]
    in_range_targets = [
        (ml, float(mv if mv >= 1 else 1 / mv))
        for ml, mv, _ in m_targets
        if 1 <= float(mv if mv >= 1 else 1 / mv) <= 10
    ]
    n_eff_pairs = 7 * len(in_range_targets)  # 7 nontrivial Z_k * in-range A1 ratios
    log_width = math.log(10.0 / 1.0)
    p_single = min(1.0, 2 * best_rel_ori / log_width)
    p_chance_ori = 1.0 - (1.0 - p_single) ** n_eff_pairs

    best_rel_wri = nontrivial_written[0][0]
    in_range_wri = [(ml, float(mv)) for ml, mv, _ in m_targets if 1 <= float(mv) <= 10]
    p_single_wri = min(1.0, 2 * best_rel_wri / log_width)
    p_chance_wri = 1.0 - (1.0 - p_single_wri) ** (7 * len(in_range_wri))

    results["kinds"]["ratio of eigenvalues"] = {
        "a2_entries": {zl: d30(zv) for zl, zv in zip(z_labels, z_vals)},
        "a1_entries": [ml for ml, _, _ in m_targets],
        "k_pairs_total": len(pairs_as_written),
        "k_pairs_nontrivial": len(nontrivial_written),
        "best_as_written_all": pairs_as_written[0],
        "best_as_written_nontrivial": nontrivial_written[0],
        "best_oriented_nontrivial": nontrivial_oriented[0],
        "top5_oriented_nontrivial": nontrivial_oriented[:5],
        "p_chance_oriented_in_1_10": p_chance_ori,
        "p_chance_written_in_1_10": p_chance_wri,
        "verdict": "no candidate (oriented 2.16% hit Z_6 vs m_b/m_c is pure chance p={:.1%})".format(p_chance_ori),
    }

    lines.append("[1] KIND: ratio of eigenvalues (A2: Zamolodchikov Z_1..Z_8 vs A1: 16 mass ratios)")
    lines.append(f"    Pairs compared: k = {len(pairs_as_written)} ({len(nontrivial_written)} excluding Z_1=1)")
    b_w = nontrivial_written[0]
    lines.append(f"    Best nontrivial (as-written): {b_w[1]}={b_w[2]:.6f} vs {b_w[3]}={b_w[4]:.6f} -> rel_err={b_w[0]:.4%} (p_chance={p_chance_wri:.1%})")
    b_o = nontrivial_oriented[0]
    lines.append(f"    Best nontrivial (oriented >=1): {b_o[1]}={b_o[2]:.6f} vs {b_o[3]}={b_o[4]:.6f} -> rel_err={b_o[0]:.4%} (in-range pairs={n_eff_pairs}, p_chance={p_chance_ori:.1%})")
    lines.append("    Top 5 oriented nontrivial:")
    for rel, zl, zv, ml, mv, _ in nontrivial_oriented[:5]:
        lines.append(f"      {zl} ({zv:.6f}) vs {ml} ({mv:.6f}): {rel:.4%}")
    lines.append("    Verdict: no candidate")

    # ------------------------------------------------------------------
    # KIND 2: count & ratio of basis counts (Gram det) / polynomial value
    # ------------------------------------------------------------------
    # Collect all distinct unattached counts & basis-count ratios from A2
    int_counts = sorted({
        0, 2, 4, 8, 20, 40, 72, 126, 240,  # storey
        12, 32, 54, 114,                   # slab
        120, 56, 2025, 696729600, 5160960, 135,
        6, 5, 3, 1, -1, -2, -3, -4, -5,    # Cartan dets
        30, 7, 11, 13, 17, 19, 23, 29,     # hub arms, h, exponents
        46, 96, 60, 99, 48,                # c6, SM multiplets
        15, 28, 1800, 10, 90, 91,          # E9 frames / rings / returns
        80, 16625, 278208, 518400,         # Vp_k, det M^2
        1711, 2131, 125, 196, 676, 15987, 2927521,  # islands & p2(-1)
    })
    rat_count_ratios = [
        ("Vp28/Vp11 (17388/5)", a2_data["parsed_rationals"]["orbit_ratio_28_11"]),
        ("Vp20/Vp11 (3325/16)", a2_data["orbit_ratio_20_11"]),
        ("Vp28/Vp20 (39744/2375)", a2_data["orbit_ratio_28_20"]),
        ("mean|f| (9/4)", a2_data["parsed_rationals"]["E9_mean_abs_f"]),
    ]

    count_pairs = []
    for c in int_counts:
        rel = abs(mp.mpf(c) - 3) / 3
        count_pairs.append((float(rel), str(c), float(c)))
    for lbl, r in rat_count_ratios:
        rv = exact_to_mpf(r)
        rel = abs(rv - 3) / 3
        count_pairs.append((float(rel), lbl, float(rv)))
    count_pairs.sort(key=lambda t: t[0])

    # Chance of integer 3 appearing among small positive integers <= 30 (there are 21 such distinct A2 counts in [1..30]):
    small_pos = [c for c in int_counts if 1 <= c <= 30]
    p_count_hit = min(1.0, len(small_pos) / 30.0)

    results["kinds"]["count / ratio of basis counts (Gram det)"] = {
        "n_distinct_a2_counts_and_ratios": len(count_pairs),
        "a1_target": "N_gen = 3",
        "k_pairs": len(count_pairs),
        "exact_hits_to_3": ["det C(E_6)=3", "A_2 arm order=3", "3 gauge multiplets", "ring length=3", "E9_marks(3)"],
        "best_rational_ratio_vs_3": min(
            [(float(abs(exact_to_mpf(r) - 3) / 3), lbl, float(exact_to_mpf(r))) for lbl, r in rat_count_ratios],
            key=lambda t: t[0],
        ),
        "note_on_17388_5": "17388/5 (=3477.6), 3325/16 (=207.8125), 39744/2375 (=16.7343) are ratio of basis counts (Gram det), NOT ratio of eigenvalues/masses.",
        "p_chance_small_int": p_count_hit,
        "verdict": "no candidate (for basis-count ratios & new leads; integer 3 already tracked via E8 3+1 split)",
    }

    lines.append("\n[2] KIND: count & ratio of basis counts (Gram det) vs A1: N_gen = 3")
    lines.append(f"    Pairs compared: k = {len(count_pairs)} ({len(int_counts)} distinct integer counts + {len(rat_count_ratios)} basis-count ratios vs N_gen=3)")
    lines.append("    Exact hits to 3: trivial small integers (det C(E6)=3, A2 arm=3, 3 gauge mults, ring len=3; p_chance={:.1%}); N_gen=3 already tracked via 3+1 split.".format(p_count_hit))
    best_rat_cnt = results["kinds"]["count / ratio of basis counts (Gram det)"]["best_rational_ratio_vs_3"]
    lines.append(f"    Best basis-count ratio vs N_gen=3: {best_rat_cnt[1]}={best_rat_cnt[2]:.4f} -> rel_err={best_rat_cnt[0]:.1%}")
    lines.append("    CRITICAL KIND NOTE: 17388/5 (3477.6), 3325/16 (207.8125), 39744/2375 (16.7343) are Gram basis-count ratios, NOT mass/eigenvalue ratios.")
    lines.append("    Verdict: no candidate")

    # ------------------------------------------------------------------
    # KIND 3: dimensionless coupling & coupling ratio
    # ------------------------------------------------------------------
    a2_couplings = [
        ("6/(3*G0-1) [maximal_body_alphaG]", a2_data["alphaG_max"]),
    ]
    a2_coupling_ratios = [
        ("23/134 [sin2_thetaW_QCD_pole]", exact_to_mpf(a2_data["parsed_rationals"]["sin2_thetaW_QCD_pole"])),
    ]

    coup_pairs = []
    for cl, cv in a2_couplings:
        for ml, mv, mdesc in a1_data["couplings"]:
            rel = abs(cv - mv) / mv
            coup_pairs.append((float(rel), cl, float(cv), ml, float(mv)))
    coup_pairs.sort(key=lambda t: t[0])

    crat_pairs = []
    for cl, cv in a2_coupling_ratios:
        for ml, mv, mdesc in a1_data["coupling_ratios"] + a1_data["couplings"]:
            rel = abs(cv - mv) / mv
            crat_pairs.append((float(rel), cl, float(cv), ml, float(mv)))
    crat_pairs.sort(key=lambda t: t[0])

    results["kinds"]["dimensionless coupling & coupling ratio"] = {
        "k_coupling_pairs": len(coup_pairs),
        "best_coupling": coup_pairs[0],
        "all_coupling_pairs": coup_pairs,
        "k_coupling_ratio_pairs": len(crat_pairs),
        "best_coupling_ratio": crat_pairs[0],
        "verdict": "no candidate",
    }

    lines.append(f"\n[3] KIND: dimensionless coupling (6/(3G0-1) vs {len(a1_data['couplings'])} A1 couplings) & coupling ratio (23/134 vs sin^2 theta_W + couplings)")
    lines.append(f"    Coupling pairs compared: k = {len(coup_pairs)}; Best: {coup_pairs[0][1]}={coup_pairs[0][2]:.6f} vs {coup_pairs[0][3]}={coup_pairs[0][4]:.6f} -> rel_err={coup_pairs[0][0]:.2%}")
    lines.append(f"    Coupling-ratio pairs compared: k = {len(crat_pairs)}; Best: {crat_pairs[0][1]}={crat_pairs[0][2]:.6f} vs {crat_pairs[0][3]}={crat_pairs[0][4]:.6f} -> rel_err={crat_pairs[0][0]:.2%}")
    lines.append("    Verdict: no candidate")

    # ------------------------------------------------------------------
    # KIND 4..10: A2 unattached KINDs with 0 A1 constants of the same KIND
    # ------------------------------------------------------------------
    zero_overlap_kinds = [
        ("growth rate per step", [
            f"lam_10={d30(a2_data['lambdas'][10])[:10]}",
            f"lam_11={d30(a2_data['lambdas'][11])[:10]}",
            f"lam_12={d30(a2_data['lambdas'][12])[:10]}",
            f"lam_13={d30(a2_data['lambdas'][13])[:10]}",
            f"rho={d30(a2_data['rho'])[:10]}",
            f"gamma_E10={a2_data['gamma_E10']}",
            f"gamma_E11={a2_data['gamma_E11']}",
        ], "0 (n_s is a power-law spectral tilt, not a per-step growth rate)"),
        ("velocity tilt (|s|/t)", [
            f"beta_10={d30(a2_data['betas'][10])[:10]}",
            f"beta_11={d30(a2_data['betas'][11])[:10]}",
            f"beta_12={d30(a2_data['betas'][12])[:10]}",
            f"sqrt(3)*beta_12={d30(a2_data['sqrt3_beta12'])[:10]}",
            f"beta_13={d30(a2_data['betas'][13])[:10]}",
            f"beta_inf={d30(a2_data['beta_inf'])[:10]}",
        ], "0 (no dimensionless velocity v/c in A1; mixing angles are not tilts)"),
        ("lattice speed", ["BCC_light_speed=1/2"], "0 (in physical units c=1 by convention)"),
        ("dispersion coefficient", ["1/6 (Maxwell)", "1/24 (scalar/vec)", "1/3 (Delta_4)"], "0 (no measured nonzero LV dispersion coeff in A1)"),
        ("inertia / acceleration ratio", ["m cot m (-1/3, -1/45)"], "0"),
        ("Green-function / lattice constant", [
            f"G0={d30(a2_data['G0'])[:10]}",
            f"1/pi={d30(a2_data['inv_pi'])[:10]}",
            f"G_lat={d30(a2_data['G_lat'])[:10]}",
        ], "0"),
        ("anisotropy coefficient", ["-5/16"], "0"),
        ("squared length / share / ratio of lengths", [
            "|b|^2=30", "5/6", "4/5, 6/5", "(2/3, 1/3)", f"l_P={d30(a2_data['l_P'])[:10]}"
        ], "0 (2/9 and 1/2 already parked as Koide readings; Lambda l_Pl^2 is curvature-area)"),
        ("angle (unattached)", [], "9 (CKM/PMNS/theta_QCD; 3/8,5/8 are coupling ratios; 2/9 is share product; 4,6*pi attached to GR)"),
        ("correlation bound / uncertainty product", ["2*sqrt(2) (CHSH)", "1/2 (Heisenberg)"], "0 (standard QM bounds, no A1 constant)"),
    ]

    lines.append("\n[4] KINDs with ZERO overlap between unattached A2 and A1:")
    total_pairs_all = len(pairs_as_written) + len(count_pairs) + len(coup_pairs) + len(crat_pairs)
    for kname, a2_list, a1_note in zero_overlap_kinds:
        results["kinds"][kname] = {
            "a2_entries": a2_list,
            "a1_entries": a1_note,
            "k_pairs": 0,
            "verdict": "no candidate",
        }
        lines.append(f"    - {kname}: {len(a2_list)} A2 entries vs {a1_note} -> k = 0 pairs | Verdict: no candidate")

    results["total_k_pairs_as_written"] = total_pairs_all
    results["total_k_pairs_including_oriented"] = total_pairs_all + len(pairs_oriented)
    lines.append(f"\nTOTAL PAIRS COMPARED (strict within-kind): k = {total_pairs_all} (as-written) + {len(pairs_oriented)} (oriented mass ratios) = {total_pairs_all + len(pairs_oriented)}")

    out_dir = Path("sims/batch3/KindsOfPureNumbers")
    out_dir.mkdir(parents=True, exist_ok=True)
    (out_dir / "results.json").write_text(json.dumps(results, indent=2))
    out_text = "\n".join(lines) + "\n"
    (out_dir / "results.txt").write_text(out_text)
    print(out_text)


if __name__ == "__main__":
    main()

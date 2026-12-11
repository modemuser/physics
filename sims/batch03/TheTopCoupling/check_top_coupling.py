"""Batch 3, Item B2: TheTopCoupling.

Audits all candidate origins for alpha_top in the crystal/tower records,
verifies exact algebraic cancellations (Higgs quartic m_H^2/m_W^2 = 4,
WeinbergAngle.RG_scaling_degeneracy), extracts the required alpha_top^{-1}
from B1 (sims/batch3/RunningFromThreeEighths/results.json), and runs the
pre-registered scan over k = 33 distinct numerical candidates from the
18 framework numbers in C01_SM and C15_SM_nH6.

Uses exact Fractions where rational, and mpmath at mp.dps = 30 otherwise.
Measured PDG values are read from B1's results.json and marked
'from memory, to be checked'.
"""
import json
from fractions import Fraction as F
from pathlib import Path
import mpmath as mp

mp.mp.dps = 30

ROOT = Path(__file__).resolve().parents[3]
B1_JSON = ROOT / "sims" / "batch3" / "RunningFromThreeEighths" / "results.json"
OUT_DIR = Path(__file__).resolve().parent


def parse_frac(s: str) -> F:
    if "/" in s:
        a, b = s.split("/")
        return F(int(a), int(b))
    return F(int(s), 1)


def f_to_mp(x: F) -> mp.mpf:
    return mp.mpf(x.numerator) / mp.mpf(x.denominator)


def main() -> None:
    b1_data = json.loads(B1_JSON.read_text())
    pdg = b1_data["pdg_memory"]
    assert "from memory" in pdg["note"]

    aem_inv_obs = mp.mpf(pdg["alpha_em_inv_MZ"])
    aem_inv_unc = mp.mpf(pdg["alpha_em_inv_MZ_unc"])
    s2_obs = mp.mpf(pdg["sin2_thetaW_MZ"])
    as_obs = mp.mpf(pdg["alpha_s_MZ"])
    mz_gev = mp.mpf(pdg["M_Z_GeV"])

    # 1. Exact algebraic checks (Fractions + mpmath dps=30)
    # (a) E8 Cartan/Killing norms
    root_sq = F(2, 1)
    h_vee = F(30, 1)
    killing_norm = 2 * h_vee  # 60
    y_sq = F(5, 6)
    t3l_sq = F(1, 2)
    q_sq = t3l_sq + y_sq  # 4/3
    sin2_tree = t3l_sq / q_sq  # 3/8
    k_Y = y_sq / t3l_sq  # 5/3
    assert q_sq == F(4, 3)
    assert sin2_tree == F(3, 8)
    assert k_Y == F(5, 3)

    # (c) Higgs quartic ratio from HiggsAndPhoton.lean:
    # V_YM_1plane = (1/2) g^2 |H|^4 => lam_E8 = g^2 / 2
    # m_W^2 = g^2 v^2 / 4, m_Z^2 = (8/5) m_W^2, m_H^2 = 2 lam v^2 = g^2 v^2
    # Ratio cancels g and v identically for any nonzero g, v.
    lam_over_g2_e8 = F(1, 2)
    mH2_over_mW2_e8 = 2 * lam_over_g2_e8 / F(1, 4)
    mH2_over_mZ2_e8 = mH2_over_mW2_e8 / F(8, 5)
    assert mH2_over_mW2_e8 == F(4, 1)
    assert mH2_over_mZ2_e8 == F(5, 2)

    # (e) Lattice Newton's constant G from CRY-582 (mp.dps = 30)
    G0 = mp.gamma(mp.mpf(1) / 4) ** 4 / (4 * mp.pi ** 3)
    G_lat = mp.mpf(24) / (mp.pi ** 2 * (3 * G0 - 1))
    T_min_crypt604 = 2 * (3 * G0 - 1)

    # 2. Required alpha_top across B1 perturbative models
    b1_models_summary = []
    a1_inv_obs = mp.mpf(3) / 5 * (1 - s2_obs) * aem_inv_obs
    a2_inv_obs = s2_obs * aem_inv_obs
    a3_inv_obs = 1 / as_obs

    for entry in b1_data["catalogue"]:
        if entry["type"] == "threshold_free":
            lp = entry["1loop"]
            if not lp.get("perturbative_unif"):
                continue
            b1 = parse_frac(lp["b"][0])
            b2 = parse_frac(lp["b"][1])
            b3 = parse_frac(lp["b"][2])
            b_em = F(5, 3) * b1 + b2
            b1_mp, b2_mp, b3_mp, bem_mp = map(f_to_mp, (b1, b2, b3, b_em))
            D_mp = 5 * b1_mp + 3 * b2_mp - 8 * b3_mp

            # B1 unification point from (alpha_EM, alpha_s)
            t_U = (3 * aem_inv_obs - 8 * a3_inv_obs) / D_mp
            aU_inv = a3_inv_obs - b3_mp * t_U
            aU = 1 / aU_inv
            gU = mp.sqrt(4 * mp.pi * aU)

            # Electroweak M_12 intersection from (alpha_EM, sin^2 theta_W)
            t_12 = (a1_inv_obs - a2_inv_obs) / (b1_mp - b2_mp)
            a12_inv = a2_inv_obs - b2_mp * t_12

            # Dimensionless x_* = alpha_top * t_U fixed by sin^2 theta_W(M_Z) alone:
            # sin^2(x) = (3 + 3 b2 x) / (8 + (5 b1 + 3 b2) x) = s2_obs
            # => x_* = (3 - 8 s2_obs) / ((5 b1 + 3 b2) s2_obs - 3 b2)
            x_star = (3 - 8 * s2_obs) / ((5 * b1_mp + 3 * b2_mp) * s2_obs - 3 * b2_mp)
            # With x_* fixed, alpha_EM^{-1}(M_Z) = (8/3 + b_EM * x_*) * alpha_top^{-1}
            factor_sin2_method = mp.mpf(8) / 3 + bem_mp * x_star
            a_top_inv_from_sin2_aem = aem_inv_obs / factor_sin2_method

            # Also check RG_scaling_degeneracy numerically for c = 2.5
            c_scale = mp.mpf("2.5")
            mu_U = mz_gev * mp.exp(2 * mp.pi * t_U)
            mu_Z_prime = mu_U * (mz_gev / mu_U) ** (1 / c_scale)
            aU_prime = c_scale * aU
            t_U_prime = mp.log(mu_U / mu_Z_prime) / (2 * mp.pi)
            assert abs(aU_prime * t_U_prime - aU * t_U) < mp.mpf("1e-28")

            b1_models_summary.append({
                "id": entry["id"],
                "b": [str(b1), str(b2), str(b3)],
                "b_EM": str(b_em),
                "t_U": str(mp.nstr(t_U, 15)),
                "log10_MU_GeV": str(mp.nstr(mp.log10(mu_U), 15)),
                "alpha_U_inv_from_aEM_as": str(mp.nstr(aU_inv, 15)),
                "alpha_U_from_aEM_as": str(mp.nstr(aU, 15)),
                "g_U_from_aEM_as": str(mp.nstr(gU, 15)),
                "alpha_12_inv_from_aEM_sin2": str(mp.nstr(a12_inv, 15)),
                "x_star_from_sin2": str(mp.nstr(x_star, 15)),
                "alpha_top_inv_from_sin2_aEM": str(mp.nstr(a_top_inv_from_sin2_aem, 15)),
            })

    # 3. Pre-registered scan of 18 framework numbers -> k = 33 distinct alpha_top^{-1} values
    # Ordered list of 18 framework numbers from the candidate audit
    base_numbers = [
        ("1", "det(E8) = 1; unit coupling", mp.mpf(1), True),
        ("1/2", "hop share p = 1/2 (CRY-725/731); ||h_T3L||^2", mp.mpf(1) / 2, False),
        ("2", "|alpha|^2 = 2 (E8 root sq); T_i(copy1)", mp.mpf(2), False),
        ("4*pi", "g_top = 1 => alpha_top^{-1} = 4*pi", 4 * mp.pi, False),
        ("30", "h^v(E8) = 30; dynkinT(e8Roots) = 30", mp.mpf(30), False),
        ("60", "2*h^v(E8) = 60 Killing norm (CRY-632)", mp.mpf(60), False),
        ("24", "|D4 roots| = |higgs24| = 24", mp.mpf(24), False),
        ("240", "|Phi(E8)| = 240 roots", mp.mpf(240), False),
        ("248", "dim(E8) = 248", mp.mpf(248), False),
        ("128", "|M+ union M-| = 128 (CRY-402)", mp.mpf(128), False),
        ("133", "dim(E7) = 133 (CRY-402)", mp.mpf(133), False),
        ("G_lat", "CRY-582 G = 24/(pi^2(3 G0 - 1))", G_lat, False),
        ("G0", "CRY-582 Watson integral G0", G0, False),
        ("2/9", "family phase delta = 2/9", mp.mpf(2) / 9, False),
        ("5/6", "|Y|^2 = det E4/det E3 = 5/6 (CRY-624)", mp.mpf(5) / 6, False),
        ("3/8", "tree sin^2(theta_W) = 3/8 (CRY-010)", mp.mpf(3) / 8, False),
        ("4", "m_H^2/m_W^2 = 4 (CRY-457)", mp.mpf(4), False),
        ("8", "rank(E8) = 8; T=8 lead (CRY-604)", mp.mpf(8), False),
    ]

    # Build deduplicated k = 33 candidates for alpha_top^{-1}
    candidates = []
    seen_vals = []
    for name, src, val, self_recip in base_numbers:
        if name == "1":
            candidates.append({"label": "alpha_top^{-1} = 1 (and alpha_top = 1)", "base": name, "source": src, "alpha_top_inv": val})
            seen_vals.append(val)
        elif name == "1/2":
            candidates.append({"label": "alpha_top^{-1} = 1/2 (i.e. alpha_top = 2)", "base": name, "source": src, "alpha_top_inv": val})
            seen_vals.append(val)
        elif name == "2":
            candidates.append({"label": "alpha_top^{-1} = 2 (i.e. alpha_top = 1/2)", "base": name, "source": src, "alpha_top_inv": val})
            seen_vals.append(val)
        else:
            candidates.append({"label": f"alpha_top^{{-1}} = {name}", "base": name, "source": src, "alpha_top_inv": val})
            seen_vals.append(val)
            inv_val = 1 / val
            candidates.append({"label": f"alpha_top = {name} (alpha_top^{{-1}} = 1/{name})", "base": name, "source": src, "alpha_top_inv": inv_val})
            seen_vals.append(inv_val)

    assert len(candidates) == 33, f"Expected 33 candidates, got {len(candidates)}"
    # Verify all 33 values are strictly distinct
    for i in range(len(seen_vals)):
        for j in range(i + 1, len(seen_vals)):
            assert abs(seen_vals[i] - seen_vals[j]) > mp.mpf("1e-20")

    # Evaluate through C01_SM and C15_SM_nH6
    target_models = {m["id"]: m for m in b1_models_summary if m["id"] in {"C01_SM", "C15_SM_nH6"}}
    assert len(target_models) == 2

    scan_results = {}
    for mid, m in target_models.items():
        b_em = f_to_mp(parse_frac(m["b_EM"]))
        t_U = mp.mpf(m["t_U"])
        x_star = mp.mpf(m["x_star_from_sin2"])
        factor_s2 = mp.mpf(8) / 3 + b_em * x_star

        rows = []
        for cand in candidates:
            a_inv = cand["alpha_top_inv"]
            # Method A: using B1's unification scale t_U
            aem_inv_A = (mp.mpf(8) / 3) * a_inv + b_em * t_U
            rel_err_A_pct = 100 * (aem_inv_A - aem_inv_obs) / aem_inv_obs
            # Method B: using sin^2(theta_W) at M_Z to eliminate t_U
            aem_inv_B = factor_s2 * a_inv
            rel_err_B_pct = 100 * (aem_inv_B - aem_inv_obs) / aem_inv_obs
            rows.append({
                "label": cand["label"],
                "alpha_top_inv": float(a_inv),
                "alpha_top": float(1 / a_inv),
                "alpha_em_inv_MZ_B1_tU": float(aem_inv_A),
                "rel_err_B1_tU_pct": float(rel_err_A_pct),
                "alpha_em_inv_MZ_sin2_pinned": float(aem_inv_B),
                "rel_err_sin2_pinned_pct": float(rel_err_B_pct),
            })

        hits_15_A = [r for r in rows if abs(r["rel_err_B1_tU_pct"]) <= 15.0]
        hits_15_B = [r for r in rows if abs(r["rel_err_sin2_pinned_pct"]) <= 15.0]
        best_A = min(rows, key=lambda r: abs(r["rel_err_B1_tU_pct"]))
        best_B = min(rows, key=lambda r: abs(r["rel_err_sin2_pinned_pct"]))
        scan_results[mid] = {
            "t_U": float(t_U),
            "b_EM": m["b_EM"],
            "b_EM_t_U": float(b_em * t_U),
            "x_star": float(x_star),
            "factor_sin2_pinned": float(factor_s2),
            "k_candidates": len(rows),
            "hits_within_1pct_A": sum(1 for r in rows if abs(r["rel_err_B1_tU_pct"]) <= 1.0),
            "hits_within_5pct_A": sum(1 for r in rows if abs(r["rel_err_B1_tU_pct"]) <= 5.0),
            "hits_within_15pct_A": len(hits_15_A),
            "hits_within_1pct_B": sum(1 for r in rows if abs(r["rel_err_sin2_pinned_pct"]) <= 1.0),
            "hits_within_5pct_B": sum(1 for r in rows if abs(r["rel_err_sin2_pinned_pct"]) <= 5.0),
            "hits_within_15pct_B": len(hits_15_B),
            "best_A": best_A,
            "best_B": best_B,
            "rows": rows,
        }

    # Check T28_2WeylDoub_ML from B1 results.json for completeness
    t28_entry = next(e for e in b1_data["catalogue"] if e["id"] == "T28_2WeylDoub_ML")
    t28_req_aU_inv = mp.mpf(str(t28_entry["1loop_threshold"]["req_alpha_U_inv"]))
    t28_req_aU = 1 / t28_req_aU_inv
    t28_req_gU = mp.sqrt(4 * mp.pi * t28_req_aU)

    out_json = {
        "pdg_memory": pdg,
        "exact_constants": {
            "G0": mp.nstr(G0, 30),
            "G_lattice_CRY582": mp.nstr(G_lat, 30),
            "T_min_CRY604": mp.nstr(T_min_crypt604, 30),
            "mH2_over_mW2_E8": str(mH2_over_mW2_e8),
            "mH2_over_mZ2_E8": str(mH2_over_mZ2_e8),
            "sin2_tree": str(sin2_tree),
            "k_Y": str(k_Y),
        },
        "b1_required_top_coupling": b1_models_summary,
        "t28_required_top_coupling": {
            "id": "T28_2WeylDoub_ML",
            "req_log10_MI_GeV": t28_entry["1loop_threshold"]["req_log10_MI_GeV"],
            "req_log10_MU_GeV": t28_entry["1loop_threshold"]["req_log10_MU_GeV"],
            "req_alpha_U_inv": mp.nstr(t28_req_aU_inv, 15),
            "req_alpha_U": mp.nstr(t28_req_aU, 15),
            "req_g_U": mp.nstr(t28_req_gU, 15),
        },
        "k_total_distinct_candidates": len(candidates),
        "total_model_evaluations": len(candidates) * len(target_models),
        "scan_results": scan_results,
    }

    (OUT_DIR / "results.json").write_text(json.dumps(out_json, indent=2) + "\n")

    # Build human-readable results.txt
    lines = []
    lines.append("=== Batch 3, Item B2: TheTopCoupling ===")
    lines.append(f"Precision: Fractions (exact) + mpmath (mp.dps = {mp.mp.dps})")
    lines.append(
        f"PDG targets ('from memory, to be checked'): "
        f"alpha_EM^-1(M_Z) = {pdg['alpha_em_inv_MZ']} +/- {pdg['alpha_em_inv_MZ_unc']}, "
        f"sin^2 theta_W = {pdg['sin2_thetaW_MZ']} +/- {pdg['sin2_thetaW_MZ_unc']}, "
        f"alpha_s = {pdg['alpha_s_MZ']} +/- {pdg['alpha_s_MZ_unc']}"
    )
    lines.append("")
    lines.append("Exact lattice / Lie checks:")
    lines.append(f"  G0 = Gamma(1/4)^4 / (4 pi^3) = {mp.nstr(G0, 18)}")
    lines.append(f"  G (CRY-582) = 24 / (pi^2 (3 G0 - 1)) = {mp.nstr(G_lat, 18)} axis-steps^2")
    lines.append(f"  T_min (CRY-604) = 2 (3 G0 - 1) = {mp.nstr(T_min_crypt604, 15)}")
    lines.append(f"  Higgs YM quartic (CRY-457): m_H^2/m_W^2 = {mH2_over_mW2_e8}, m_H^2/m_Z^2 = {mH2_over_mZ2_e8} (g cancels identically)")
    lines.append("")
    lines.append("Required alpha_top^{-1} across perturbative B1 models:")
    lines.append(f"{'Model':<24} {'b_EM':>6} {'t_U':>8} {'aU^-1(aEM,as)':>14} {'aU':>10} {'gU':>8} {'a12^-1':>10} {'a_top^-1(s2,aEM)':>16}")
    for m in b1_models_summary:
        lines.append(
            f"{m['id']:<24} {m['b_EM']:>6} {float(m['t_U']):8.4f} "
            f"{float(m['alpha_U_inv_from_aEM_as']):14.4f} {float(m['alpha_U_from_aEM_as']):10.5f} "
            f"{float(m['g_U_from_aEM_as']):8.4f} {float(m['alpha_12_inv_from_aEM_sin2']):10.4f} "
            f"{float(m['alpha_top_inv_from_sin2_aEM']):16.4f}"
        )
    lines.append(
        f"T28_2WeylDoub_ML (1-threshold PDG match): req_alpha_U^-1 = {float(t28_req_aU_inv):.4f}, "
        f"alpha_U = {float(t28_req_aU):.5f}, g_U = {float(t28_req_gU):.4f}"
    )
    lines.append("")
    lines.append(f"Pre-registered scan: k = {len(candidates)} distinct alpha_top^-1 values x 2 models = {len(candidates)*2} evaluations")
    for mid in ["C01_SM", "C15_SM_nH6"]:
        sr = scan_results[mid]
        lines.append(f"\n--- Model {mid}: b_EM = {sr['b_EM']}, t_U = {sr['t_U']:.4f} (b_EM*t_U = {sr['b_EM_t_U']:.4f}), x_* = {sr['x_star']:.6f} ---")
        lines.append(
            f"Hits (B1 t_U): <=1%: {sr['hits_within_1pct_A']}/33, <=5%: {sr['hits_within_5pct_A']}/33, <=15%: {sr['hits_within_15pct_A']}/33 | "
            f"Best: {sr['best_A']['label']} -> {sr['best_A']['alpha_em_inv_MZ_B1_tU']:.3f} ({sr['best_A']['rel_err_B1_tU_pct']:+.2f}%)"
        )
        lines.append(
            f"Hits (sin2-pinned): <=1%: {sr['hits_within_1pct_B']}/33, <=5%: {sr['hits_within_5pct_B']}/33, <=15%: {sr['hits_within_15pct_B']}/33 | "
            f"Best: {sr['best_B']['label']} -> {sr['best_B']['alpha_em_inv_MZ_sin2_pinned']:.3f} ({sr['best_B']['rel_err_sin2_pinned_pct']:+.2f}%)"
        )
        lines.append(f"{'Candidate':<48} {'a_top^-1':>10} {'aEM^-1(tU)':>12} {'err%(tU)':>10} {'aEM^-1(s2)':>12} {'err%(s2)':>10}")
        for r in sr["rows"]:
            lines.append(
                f"{r['label']:<48} {r['alpha_top_inv']:10.4f} {r['alpha_em_inv_MZ_B1_tU']:12.3f} {r['rel_err_B1_tU_pct']:+10.2f}% "
                f"{r['alpha_em_inv_MZ_sin2_pinned']:12.3f} {r['rel_err_sin2_pinned_pct']:+10.2f}%"
            )

    txt = "\n".join(lines) + "\n"
    (OUT_DIR / "results.txt").write_text(txt)
    print(txt)


if __name__ == "__main__":
    main()

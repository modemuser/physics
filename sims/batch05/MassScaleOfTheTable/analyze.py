"""C3 MassScaleOfTheTable: 1-loop QCD common-scale scan (1 GeV .. 1e16 GeV) with fixed c_a = (1 - e^{-i tau})/(tau sqrt(12))."""
import json
import math
import sys
from pathlib import Path
import numpy as np
from scipy.integrate import solve_ivp

sys.path.insert(0, "<local-path>")
sys.path.insert(0, "<local-path>")
from lib83 import Mz, mix, sector_solutions, zs, F_U, F_D, SR_from_masses, ratios
from lib84 import V0, ERR, DELTA0, DELTAERR, BRANCHES, ckm_delta, _lg


def load_pdg_inputs():
    pdir = Path("sims/batch5/MassScaleOfTheTable/pdg")
    def get_val(fname, pid):
        d = json.loads((pdir / fname).read_text())
        for prop in d["summaries"]["properties"]:
            if prop["pdgid"] == pid:
                return float(prop["pdg_values"][0]["value"])
        raise KeyError(f"{pid} not in {fname}")

    return {
        "m_u_2GeV": get_val("Q123.json", "Q123UM") * 1e-3,
        "m_d_2GeV": get_val("Q123.json", "Q123DM") * 1e-3,
        "m_s_2GeV": get_val("Q123.json", "Q123SM") * 1e-3,
        "m_c_mc": get_val("Q004.json", "Q004M"),
        "mc_over_ms_direct": get_val("Q004.json", "Q004MSR"),
        "m_b_mb": get_val("Q005.json", "Q005M"),
        "mb_over_ms_direct": get_val("Q005.json", "Q005A00"),
        "m_t_msbar_direct": get_val("Q007.json", "Q007TP2"),
        "m_t_pole_direct": get_val("Q007.json", "Q007TP"),
    }


def make_qcd_1loop(mc_thr, mb_thr, mt_thr, alpha_s_mz=0.1180, mz=91.1876):
    """Exact 1-loop QCD alpha_s(mu) and cumulative mass running factor C(mu) normalized C(2.0) = 1.0."""
    def beta0(nf):
        return 11.0 - 2.0 * nf / 3.0

    def alpha_step(mu, mu0, a0, nf):
        return a0 / (1.0 + (beta0(nf) / (2.0 * math.pi)) * a0 * math.log(mu / mu0))

    # Anchor at M_Z in nf=5: run down to mb_thr -> mc_thr -> 1 GeV, and up to mt_thr -> 1e16 GeV
    a_mb = alpha_step(mb_thr, mz, alpha_s_mz, 5)
    a_mc = alpha_step(mc_thr, mb_thr, a_mb, 4)
    a_mt = alpha_step(mt_thr, mz, alpha_s_mz, 5)

    def alpha_s(mu):
        if mu < mc_thr:
            return alpha_step(mu, mc_thr, a_mc, 3)
        elif mu < mb_thr:
            return alpha_step(mu, mb_thr, a_mb, 4)
        elif mu < mt_thr:
            return alpha_step(mu, mz, alpha_s_mz, 5)
        else:
            return alpha_step(mu, mt_thr, a_mt, 6)

    def gamma_factor(a_hi, a_lo, nf):
        # gamma_m^(0) = 1 => d ln m / d ln alpha_s = 12 / (33 - 2 nf)
        return (a_hi / a_lo) ** (12.0 / (33.0 - 2.0 * nf))

    # Build C(mu) continuous across thresholds, normalized at mu = 2.0 GeV (in nf=4 since mc_thr < 2.0 < mb_thr)
    a_2 = alpha_s(2.0)
    C_mc = gamma_factor(a_mc, a_2, 4)
    C_mb = gamma_factor(a_mb, a_2, 4)
    C_mt = C_mb * gamma_factor(a_mt, a_mb, 5)

    def C_mass(mu):
        a = alpha_s(mu)
        if mu < mc_thr:
            return C_mc * gamma_factor(a, a_mc, 3)
        elif mu < mb_thr:
            return gamma_factor(a, a_2, 4)
        elif mu < mt_thr:
            return C_mb * gamma_factor(a, a_mb, 5)
        else:
            return C_mt * gamma_factor(a, a_mt, 6)

    return alpha_s, C_mass


def eval_ckm_from_ratios(ru1, ru2, rd1, rd2, phi_u, phi_d):
    """Evaluate all 16 branch pairs (masses held exact) against PDG 2026 CKM 5 observables."""
    sr_u = {b: SR_from_masses([ru1, ru2, 1.0], v)[:2] for b, v in dict(
        zip(["+++", "-++", "+-+", "--+"], [(1,1,1), (-1,1,1), (1,-1,1), (-1,-1,1)])
    ).items()}
    sr_d = {b: SR_from_masses([rd1, rd2, 1.0], v)[:2] for b, v in dict(
        zip(["+++", "-++", "+-+", "--+"], [(1,1,1), (-1,1,1), (1,-1,1), (-1,-1,1)])
    ).items()}

    best_exact = None
    best_any = None
    for bu in BRANCHES:
        sols_u = sector_solutions(phi_u, *sr_u[bu])
        for bd in BRANCHES:
            sols_d = sector_solutions(phi_d, *sr_d[bd])
            for su, du, eu in sols_u:
                for sd, dd, ed in sols_d:
                    r = mix(Mz(zs(su, du, phi_u)), Mz(zs(sd, dd, phi_d)))
                    delta_val, _ = ckm_delta(r["V"])
                    z5 = np.array([
                        _lg(r["Vus"], "Vus", "P"),
                        _lg(r["Vcb"], "Vcb", "P"),
                        _lg(r["Vub"], "Vub", "P"),
                        _lg(abs(r["J"]), "J", "P"),
                        (delta_val - DELTA0) / DELTAERR,
                    ])
                    max_abs_z = float(np.max(np.abs(z5)))
                    chi2_5 = float(np.sum(z5 ** 2))
                    ru_chk = ratios(r["mu"])
                    rd_chk = ratios(r["md"])
                    cand = {
                        "bu": bu, "bd": bd,
                        "exact_masses": bool(eu and ed),
                        "mass_err_u": max(abs(ru_chk[0] - ru1) / ru1, abs(ru_chk[1] - ru2) / ru2),
                        "mass_err_d": max(abs(rd_chk[0] - rd1) / rd1, abs(rd_chk[1] - rd2) / rd2),
                        "Vus": float(r["Vus"]), "Vcb": float(r["Vcb"]), "Vub": float(r["Vub"]),
                        "J": float(abs(r["J"])), "delta": float(delta_val),
                        "z5": [round(float(v), 4) for v in z5],
                        "max_abs_z": max_abs_z,
                        "chi2_5": chi2_5,
                        "within_2sigma": bool(max_abs_z <= 2.0),
                    }
                    if best_any is None or cand["max_abs_z"] < best_any["max_abs_z"]:
                        best_any = cand
                    if eu and ed:
                        if best_exact is None or cand["max_abs_z"] < best_exact["max_abs_z"]:
                            best_exact = cand
    return best_exact if best_exact is not None else best_any


def sm_1loop_yukawa_above_mt(mt_msbar, mb_mt, mc_mt, ms_mt, md_mt, mu_mt, alpha_s_mt, mus_hi):
    """
    Secondary sensitivity test: 1-loop SM RG above m_t (with alpha_1, alpha_2, alpha_3, y_t, y_b).
    Gauge couplings and Higgs VEV v = 246.22 GeV are marked 'from memory'.
    """
    v_ew = 246.22
    mz = 91.1876
    # Run SU(2)xU(1) gauge couplings (from memory: sin^2 th_W = 0.2312, alpha_em(mz)^-1 = 127.95)
    alpha_em_mz = 1.0 / 127.95
    sw2 = 0.2312
    a2_mz = alpha_em_mz / sw2
    a1_mz = (5.0 / 3.0) * alpha_em_mz / (1.0 - sw2)  # GUT normalized g1^2/(4pi)
    # 1-loop SM beta coeffs: b_1 = 41/10, b_2 = -19/6, b_3 = -7
    t0 = math.log(mt_msbar)
    t_mz = math.log(mz)
    g1_0 = math.sqrt(4.0 * math.pi * (a1_mz / (1.0 - (41.0 / 10.0) * a1_mz / (2.0 * math.pi) * (t0 - t_mz))))
    g2_0 = math.sqrt(4.0 * math.pi * (a2_mz / (1.0 + (19.0 / 6.0) * a2_mz / (2.0 * math.pi) * (t0 - t_mz))))
    g3_0 = math.sqrt(4.0 * math.pi * alpha_s_mt)

    yt0 = math.sqrt(2.0) * mt_msbar / v_ew
    yb0 = math.sqrt(2.0) * mb_mt / v_ew
    yc0 = math.sqrt(2.0) * mc_mt / v_ew
    ys0 = math.sqrt(2.0) * ms_mt / v_ew
    yd0 = math.sqrt(2.0) * md_mt / v_ew
    yu0 = math.sqrt(2.0) * mu_mt / v_ew

    k = 1.0 / (16.0 * math.pi ** 2)
    def rhs(t, y):
        g1, g2, g3, yt, yb, yc, ys, yd, yu = y
        dg1 = k * (41.0 / 10.0) * g1**3
        dg2 = k * (-19.0 / 6.0) * g2**3
        dg3 = k * (-7.0) * g3**3
        dyt = k * yt * (4.5 * yt**2 + 1.5 * yb**2 - 8.0 * g3**2 - 2.25 * g2**2 - 0.85 * g1**2)
        dyb = k * yb * (1.5 * yt**2 + 4.5 * yb**2 - 8.0 * g3**2 - 2.25 * g2**2 - 0.25 * g1**2)
        dyc = k * yc * (3.0 * yt**2 - 8.0 * g3**2 - 2.25 * g2**2 - 0.85 * g1**2)
        dys = k * ys * (3.0 * yt**2 - 8.0 * g3**2 - 2.25 * g2**2 - 0.25 * g1**2)
        dyd = k * yd * (3.0 * yt**2 - 8.0 * g3**2 - 2.25 * g2**2 - 0.25 * g1**2)
        dyu = k * yu * (3.0 * yt**2 - 8.0 * g3**2 - 2.25 * g2**2 - 0.85 * g1**2)
        return [dg1, dg2, dg3, dyt, dyb, dyc, dys, dyd, dyu]

    sol = solve_ivp(
        rhs, [t0, math.log(1e16)],
        [g1_0, g2_0, g3_0, yt0, yb0, yc0, ys0, yd0, yu0],
        t_eval=[math.log(m) for m in mus_hi], rtol=1e-10, atol=1e-13
    )
    out = []
    for idx, mu in enumerate(mus_hi):
        _, _, _, yt, yb, yc, ys, yd, yu = sol.y[:, idx]
        out.append((float(mu), float(yu / yt), float(yc / yt), float(yd / yb), float(ys / yb)))
    return out


def main():
    pdg = load_pdg_inputs()
    tau = 2.0 * math.pi / 30.0
    ca = (1.0 - np.exp(-1j * tau)) / (tau * math.sqrt(12.0))
    phi_u = np.array([1.0 + ca * f for f in F_U], dtype=complex)
    phi_d = np.array([1.0 + ca * f for f in F_D], dtype=complex)

    # 1. Mixed-scale PDG 2026 reproduction baseline (for contrast with CRY-861)
    mixed_res = eval_ckm_from_ratios(
        pdg["m_u_2GeV"] / pdg["m_t_pole_direct"],
        pdg["m_c_mc"] / pdg["m_t_pole_direct"],
        pdg["m_d_2GeV"] / pdg["m_b_mb"],
        pdg["m_s_2GeV"] / pdg["m_b_mb"],
        phi_u, phi_d
    )

    # 2. Primary common-scale 1-loop QCD curves across mu in [1, 1e16] GeV (49 log points)
    mus = np.logspace(0, 16, 49)

    def run_pure_qcd(mt_input, is_pole=False):
        mc_thr = pdg["m_c_mc"]
        mb_thr = pdg["m_b_mb"]
        # Solve 1-loop pole->MSbar if needed (with alpha_s at m_t)
        if is_pole:
            a_fn, _ = make_qcd_1loop(mc_thr, mb_thr, mt_input)
            mt_msbar = mt_input / (1.0 + 4.0 * a_fn(mt_input) / (3.0 * math.pi))
        else:
            mt_msbar = mt_input
        a_fn, C_fn = make_qcd_1loop(mc_thr, mb_thr, mt_msbar)
        C_mc = C_fn(mc_thr)
        C_mb = C_fn(mb_thr)
        C_mt = C_fn(mt_msbar)
        curve = []
        for mu in mus:
            c = C_fn(float(mu))
            mu_u = pdg["m_u_2GeV"] * c  # C(2GeV)=1
            mu_d = pdg["m_d_2GeV"] * c
            mu_s = pdg["m_s_2GeV"] * c
            mu_c = pdg["m_c_mc"] * (c / C_mc)
            mu_b = pdg["m_b_mb"] * (c / C_mb)
            mu_t = mt_msbar * (c / C_mt)
            ru1, ru2 = mu_u / mu_t, mu_c / mu_t
            rd1, rd2 = mu_d / mu_b, mu_s / mu_b
            ckm = eval_ckm_from_ratios(ru1, ru2, rd1, rd2, phi_u, phi_d)
            curve.append({
                "mu_GeV": float(mu), "alpha_s": float(a_fn(float(mu))),
                "mu_over_mt": ru1, "mc_over_mt": ru2, "md_over_mb": rd1, "ms_over_mb": rd2,
                **ckm,
            })
        return mt_msbar, curve

    mt_direct_msbar, curve_qcd_direct = run_pure_qcd(pdg["m_t_msbar_direct"], is_pole=False)
    mt_conv_msbar, curve_qcd_poleconv = run_pure_qcd(pdg["m_t_pole_direct"], is_pole=True)

    # Verify exact 1-loop ratio invariance across ALL 49 scales!
    max_ratio_drift = max(
        max(abs(row["mc_over_mt"] - curve_qcd_direct[0]["mc_over_mt"]) for row in curve_qcd_direct),
        max(abs(row["ms_over_mb"] - curve_qcd_direct[0]["ms_over_mb"]) for row in curve_qcd_direct),
    )
    assert max_ratio_drift < 1e-14

    # 2b. Check M_Z scale (using direct PDG ratios Q004MSR & Q005A00 too)
    mc_ms_direct = pdg["mc_over_ms_direct"]
    mb_ms_direct = pdg["mb_over_ms_direct"]
    ckm_direct_ratios = eval_ckm_from_ratios(
        curve_qcd_direct[0]["mu_over_mt"],
        (pdg["m_s_2GeV"] * mc_ms_direct / (mt_direct_msbar * (make_qcd_1loop(pdg["m_c_mc"], pdg["m_b_mb"], mt_direct_msbar)[1](2.0) / make_qcd_1loop(pdg["m_c_mc"], pdg["m_b_mb"], mt_direct_msbar)[1](mt_direct_msbar)))),
        pdg["m_d_2GeV"] / (pdg["m_s_2GeV"] * mb_ms_direct),
        1.0 / mb_ms_direct,
        phi_u, phi_d
    )

    # 3. Secondary sensitivity curves:
    # (a) Frozen heavy quarks below their thresholds: m_q(mu) = m_q(max(mu, m_q))
    a_fn_d, C_fn_d = make_qcd_1loop(pdg["m_c_mc"], pdg["m_b_mb"], mt_direct_msbar)
    C_mc_d, C_mb_d, C_mt_d = C_fn_d(pdg["m_c_mc"]), C_fn_d(pdg["m_b_mb"]), C_fn_d(mt_direct_msbar)
    curve_frozen = []
    for mu in mus:
        m_f = float(mu)
        mu_u = pdg["m_u_2GeV"] * C_fn_d(m_f)
        mu_d = pdg["m_d_2GeV"] * C_fn_d(m_f)
        mu_s = pdg["m_s_2GeV"] * C_fn_d(m_f)
        mu_c = pdg["m_c_mc"] * (C_fn_d(max(m_f, pdg["m_c_mc"])) / C_mc_d)
        mu_b = pdg["m_b_mb"] * (C_fn_d(max(m_f, pdg["m_b_mb"])) / C_mb_d)
        mu_t = mt_direct_msbar * (C_fn_d(max(m_f, mt_direct_msbar)) / C_mt_d)
        ckm = eval_ckm_from_ratios(mu_u / mu_t, mu_c / mu_t, mu_d / mu_b, mu_s / mu_b, phi_u, phi_d)
        curve_frozen.append({"mu_GeV": m_f, "mc_over_mt": mu_c / mu_t, "ms_over_mb": mu_s / mu_b, **ckm})

    # (b) 1-loop SM Yukawa running above m_t (mu in [m_t, 1e16] GeV)
    mus_hi = np.logspace(math.log10(mt_direct_msbar), 16, 30)
    mb_at_mt = pdg["m_b_mb"] * (C_mt_d / C_mb_d)
    mc_at_mt = pdg["m_c_mc"] * (C_mt_d / C_mc_d)
    ms_at_mt = pdg["m_s_2GeV"] * C_mt_d
    md_at_mt = pdg["m_d_2GeV"] * C_mt_d
    mu_at_mt = pdg["m_u_2GeV"] * C_mt_d
    yuk_pts = sm_1loop_yukawa_above_mt(mt_direct_msbar, mb_at_mt, mc_at_mt, ms_at_mt, md_at_mt, mu_at_mt, a_fn_d(mt_direct_msbar), mus_hi)
    curve_yukawa = []
    for mu_v, ru1, ru2, rd1, rd2 in yuk_pts:
        ckm = eval_ckm_from_ratios(ru1, ru2, rd1, rd2, phi_u, phi_d)
        curve_yukawa.append({"mu_GeV": mu_v, "mc_over_mt": ru2, "ms_over_mb": rd2, **ckm})

    best_qcd_direct = min(curve_qcd_direct, key=lambda x: x["max_abs_z"])
    best_qcd_pole = min(curve_qcd_poleconv, key=lambda x: x["max_abs_z"])
    best_frozen = min(curve_frozen, key=lambda x: x["max_abs_z"])
    best_yukawa = min(curve_yukawa, key=lambda x: x["max_abs_z"])

    out = {
        "pdg_2026_inputs_GeV": pdg,
        "external_from_memory": {"alpha_s_MZ": 0.1180, "MZ_GeV": 91.1876, "v_EW_GeV": 246.22, "sin2_thW": 0.2312},
        "model_fixed_params": {"tau": tau, "ca_real": float(ca.real), "ca_imag": float(ca.imag), "abs_ca": float(abs(ca)), "arg_ca_over_pi": float(np.angle(ca) / math.pi)},
        "mixed_scale_baseline": mixed_res,
        "exact_1loop_ratio_drift_across_1_to_1e16": max_ratio_drift,
        "any_mu_within_2sigma_pure_QCD_direct_mt": any(r["within_2sigma"] for r in curve_qcd_direct),
        "any_mu_within_2sigma_pure_QCD_poleconv_mt": any(r["within_2sigma"] for r in curve_qcd_poleconv),
        "any_mu_within_2sigma_frozen_threshold": any(r["within_2sigma"] for r in curve_frozen),
        "any_mu_within_2sigma_SM_Yukawa_above_mt": any(r["within_2sigma"] for r in curve_yukawa),
        "summary_pure_QCD_direct_mt_162.5": best_qcd_direct,
        "summary_pure_QCD_poleconv_mt": {"mt_msbar_1loop": mt_conv_msbar, **best_qcd_pole},
        "summary_direct_PDG_ratios_Q004MSR_Q005A00": ckm_direct_ratios,
        "best_frozen_threshold": best_frozen,
        "best_SM_Yukawa_above_mt": best_yukawa,
        "curve_pure_QCD_direct_mt": curve_qcd_direct[::6],
        "curve_frozen_selected": curve_frozen[::6],
        "curve_yukawa_above_mt": curve_yukawa[::4],
    }
    Path("sims/batch5/MassScaleOfTheTable/results.json").write_text(json.dumps(out, indent=2))
    print("pure QCD direct best max|z|:", best_qcd_direct["max_abs_z"], "z5:", best_qcd_direct["z5"], "V:", round(best_qcd_direct["Vus"], 5), round(best_qcd_direct["Vcb"], 5), round(best_qcd_direct["Vub"], 6))
    print("pure QCD poleconv best max|z|:", best_qcd_pole["max_abs_z"], "z5:", best_qcd_pole["z5"])
    print("frozen threshold best max|z|:", best_frozen["max_abs_z"], "mu:", best_frozen["mu_GeV"], "z5:", best_frozen["z5"])
    print("SM Yukawa best max|z|:", best_yukawa["max_abs_z"], "mu:", best_yukawa["mu_GeV"], "z5:", best_yukawa["z5"])


if __name__ == "__main__":
    main()

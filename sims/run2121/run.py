"""Run 2121: Where 1/137 Appears in the Refined Framework (and Whether It Appears)."""
import os
for _v in ('OMP_NUM_THREADS', 'OPENBLAS_NUM_THREADS', 'MKL_NUM_THREADS',
           'VECLIB_MAXIMUM_THREADS', 'NUMEXPR_NUM_THREADS'):
    os.environ[_v] = '1'
import json
import math
import sys
import time
import warnings

sys.dont_write_bytecode = True
warnings.filterwarnings('ignore')

HERE = os.path.dirname(os.path.abspath(__file__))
ROOT = os.path.dirname(os.path.dirname(HERE))
if ROOT not in sys.path:
    sys.path.insert(0, ROOT)

import numpy as np
import scipy.linalg as la
from scipy.optimize import brentq, minimize_scalar

import sims.neu_lib as nl
from sims.run2054.run import _extract_tgt
from sims.run2057.run import _make_tier1_ctx
from sims.run2058.run import PHI_GOLD
from sims.run2113.run import load_pdg2026
from sims.run2114.run import (
    run_sm_rge_3L, run_qcd4_qed2, build_mt_boundary,
    zeta_g2_3L, zeta_m_3L, compute_delta_EW, mt_msbar_at_Mt_4L,
)
from sims.run2118.run import G0_WATSON, C_CELL, MP_VAL, MP_RED, _secant_root
from sims.run2120.run import (
    M_CELL_8, M_CELL_14, M_STEP, M_LIGHT_CELL, M_HEAVIEST, E_LV2,
    eval_mu_state, solve_mu_lock,
)
from scripts.verify_0p_mass_identity import compute_e8_phase_ratio
from scripts.certify_paper_identity import RHO, eval_with_const


# ---------------------------------------------------------------------------
# Helpers: QED relation q^2=0 <-> M_Z, fast boundary & Stage 1-4 evaluators
# ---------------------------------------------------------------------------

def ae_mz_to_a0(ae_inv_mz, pdg):
    """Convert 1/alpha_MSbar(M_Z) to 1/alpha_EM(0) via PDG 2026 Eq.(10.20-21)."""
    a0_ref = pdg['const']['alpha0_inv']['val']
    amz_ref = pdg['const']['alpha_ms_inv_MZ']['val']
    # Exact 1-loop additive QED shift (d(1/alpha)/d ln mu is independent of alpha at 1-loop):
    delta_qed_inv = a0_ref - amz_ref  # ~9.0846
    a0_add = ae_inv_mz + delta_qed_inv

    # Self-consistent PDG Eq.(10.20-21) with 1/alpha scaling of Delta alpha:
    mz = pdg['db']['MZ']['val']
    lep_masses = (pdg['db']['e']['val'] * 1e-3,
                  pdg['db']['mu']['val'] * 1e-3,
                  pdg['db']['tau']['val'] * 1e-3)
    c_lep = sum((1.0 / (3.0 * math.pi)) * (math.log(mz * mz / (ml * ml)) - 5.0 / 3.0)
                for ml in lep_masses)
    dal_fixed = 0.000078 + 0.02760 + 0.007123  # 2L/3L lep + had5 + MSbar shift at PDG alpha0
    # Scale dal_fixed linearly with alpha0_ref / a0_inv as leading QED check:
    a0_pdg_scaled = (ae_inv_mz + c_lep) / (1.0 - dal_fixed)
    return a0_add, a0_pdg_scaled, delta_qed_inv


def gauge_summary(g1, g2, g3):
    a1 = (g1 ** 2) / (4.0 * math.pi)
    a2 = (g2 ** 2) / (4.0 * math.pi)
    a3 = (g3 ** 2) / (4.0 * math.pi)
    ia1, ia2, ia3 = 1.0 / a1, 1.0 / a2, 1.0 / a3
    ia_em = (5.0 / 3.0) * ia1 + ia2
    s2w = ia2 / ia_em
    delta0 = (g2 ** 2 + g3 ** 2) / 8.0
    wd_g = 3.0 * (a3 + a1 / 15.0)
    wl_g = 2.0 * (a2 + 3.0 * a1 / 20.0)
    return dict(
        g1=g1, g2=g2, g3=g3,
        a1=a1, a2=a2, a3=a3,
        ia1=ia1, ia2=ia2, ia3=ia3,
        ia_em=ia_em, s2w=s2w,
        delta0=delta0, wd_wl=wd_g / wl_g,
        gap_21=ia2 - ia1, gap_32=ia3 - ia2, gap_31=ia3 - ia1,
    )


def eval_stage14_for_gauge(pdg, bnd_base, B0s, Msss, ts, e8_ph,
                           ae_inv_mz, s2w_mz, as_mz,
                           nsteps_rge=120, nsteps_lock=100, compute_mt_pred=True):
    """Evaluate Stage 1-4 at self-consistent mu_lock for arbitrary (ae_inv_mz, s2w_mz, as_mz)."""
    if (abs(ae_inv_mz - pdg['const']['alpha_ms_inv_MZ']['val']) < 1e-10
            and abs(s2w_mz - pdg['const']['s2w_ms_MZ']['val']) < 1e-10
            and abs(as_mz - pdg['const']['alpha_s_MZ']['val']) < 1e-10):
        bnd = bnd_base
    else:
        bnd = build_mt_boundary(pdg, overrides={
            'alpha_ms_inv_MZ': ae_inv_mz,
            's2w_ms_MZ': s2w_mz,
            'alpha_s_MZ': as_mz,
        })

    # Solve mu_lock = M_cell / M1(mu_lock)
    def lock_resid(lmu):
        st = eval_mu_state(pdg, bnd, B0s, Msss, ts, e8_ph, 10.0 ** lmu, nsteps=nsteps_lock)
        if st is None:
            return 1.0
        return math.log10(M_CELL_8 / st['M1']) - lmu

    l_lock = brentq(lock_resid, 15.0, 16.5, xtol=1e-6)
    mu_lock = 10.0 ** l_lock
    st = eval_mu_state(pdg, bnd, B0s, Msss, ts, e8_ph, mu_lock, nsteps=nsteps_rge)
    if st is None:
        return None

    # Numerical delta_opt (argmin of chi2_16 wrt delta at fixed g_tup, tgt)
    g1, g2, g3 = st['g1'], st['g2'], st['g3']
    g1_Mt, g2_Mt, g3_Mt = bnd['g_Mt']
    _, _, _, Yu, Yd, Ye, kap, lam = run_sm_rge_3L(
        g1_Mt, g2_Mt, g3_Mt, bnd['Yu0'], bnd['Yd0'], bnd['Ye0'], bnd['kap0'],
        bnd['mt_pole'], mu_lock, True, 0.0, nsteps_rge, bnd['lam_mt']
    )
    tgt = _extract_tgt(Yu, Yd, Ye, kap, bnd['vew'], bnd['vew'])
    g_tup = (g1, g2, g3, lam, float(la.svd(Yu, compute_uv=False)[0]))

    def chi2_16_of_delta(d):
        c17, _, p17, *_ = eval_with_const(
            RHO, d, B0s, Msss, ts, g_tup, tgt, e8_ph,
            'Gauge-1.389', 1.0, pdg['ckm']['d_ckm_deg']['val']
        )
        return c17 - float(p17[7] ** 2)

    res_d = minimize_scalar(chi2_16_of_delta, bounds=(0.02, 0.14), method='bounded', options={'xatol': 1e-6})
    delta_opt = float(res_d.x)

    # Full 16-obs + Mt prediction at sc = 3/5
    mt_pred = None
    if compute_mt_pred:
        _, _, _, _, _, _, info = eval_with_const(
            RHO, st['delta0'], B0s, Msss, ts, g_tup, tgt, e8_ph,
            'Gauge-1.389', 1.0, pdg['ckm']['d_ckm_deg']['val']
        )
        Uc = info['mats'][0]
        Dc = info['mats'][1]
        Lc = info['mats'][2]
        Unu, evn = info['mats'][3], info['mats'][4]
        sc = 0.6
        m_raw = np.sqrt(np.maximum(evn, 0.0))
        kap_u = Unu.conj() @ np.diag(m_raw / m_raw[2]) @ Unu.conj().T
        _, _, _, Yu_Mt, _, _, _, _ = run_sm_rge_3L(
            g1, g2, g3, sc * math.pi * Uc, sc * Dc, sc * Lc.conj().T, kap_u,
            mu_lock, bnd['mt_pole'], True, 0.0, nsteps_rge, lam
        )
        svU = np.linalg.svd(Yu_Mt, compute_uv=False)
        yMt_t = float(svU[0])
        r_t_qcd = bnd['mMt_qcd']['t'] / bnd['mt_pole']
        mt_pred = (yMt_t * bnd['vew']) / (r_t_qcd + bnd['dEW']['t'] + bnd['dEW']['d_qcd_ew_t'])

    gs = gauge_summary(g1, g2, g3)
    return dict(
        ae_inv_mz=ae_inv_mz, s2w_mz=s2w_mz, as_mz=as_mz,
        mu_lock=mu_lock, log10_mu=l_lock,
        sc_yt=st['sc_yt'], tanb_opt=st['tanb_opt'],
        delta0=st['delta0'], delta_opt=delta_opt,
        delta_diff=st['delta0'] - delta_opt,
        chi2_16=st['chi2_16'], chi2_17=st['chi2_17'],
        pulls17=st['pulls17'], tau_b_err=st['tau_b_err'],
        mt_pred=mt_pred, B=st['B'], M2=st['M2'], M1=st['M1'],
        gs=gs,
    )


def main():
    t0 = time.time()
    print("=== PRE-RUN PREDICTIONS (run2121) ===")
    print("P1 (Part A): At mu_lock = 7.9225e15 GeV, 3L SM running gives (a1^-1, a2^-1, a3^-1) ~ (37.9, 45.5, 44.8),")
    print("   aEM^-1 ~ 108.6, sin^2 th_W ~ 0.419 (+11.7% above E8's 3/8); at M_cell^8 = 9.3125e18 GeV,")
    print("   (a1^-1, a2^-1, a3^-1) ~ (33.2, 49.0, 52.7), aEM^-1 ~ 104.4.")
    print("P2 (Part B): Freeing aEM^-1(M_Z) alone constrains aEM^-1(0) into the ballpark (~125-150) via")
    print("   delta = (g2^2+g3^2)/8 and kappa_0 = 3/5 with multi-unit 1-sigma uncertainty; freeing")
    print("   (aEM^-1(M_Z), sin^2 th_W(M_Z)) jointly exposes a near-flat direction (weak g1 dependence),")
    print("   so Stage 1-4 alone cannot lock all three gauge couplings without an explicit UV boundary condition.")
    print("P3 (Part C): Placing E8 extra multiplets at high tower scales (>= mu_lock/M_1 ~ 6.7e12 GeV or M_ss)")
    print("   will NOT close the ~7.6-unit a1^-1 - a2^-1 gap at mu_lock with 1-2 extra doublets.")
    print("P4 (Part D): Across ~32 pre-registered refined-framework invariants, any ~1% near-hits to")
    print("   (a_i^-1, aEM^-1, delta) or propagated aEM^-1(0) match look-elsewhere Poisson expectation,")
    print("   and no derived structural formula hits 137.036 to < 0.2%.\n")

    pdg = load_pdg2026()
    bnd0 = build_mt_boundary(pdg)
    B0s, Msss, ts = _make_tier1_ctx()
    e8_ph = compute_e8_phase_ratio()

    # =========================================================================
    # PART A: EXACT GAUGE-COUPLING ANATOMY ACROSS ALL REFINED-FRAMEWORK SCALES
    # =========================================================================
    print("=== PART A: EXACT GAUGE-COUPLING ANATOMY ACROSS REFINED-FRAMEWORK SCALES ===")
    mu_lock = solve_mu_lock(pdg, bnd0, B0s, Msss, ts, e8_ph, M_CELL_8)
    mu_12 = 10.0 ** brentq(lambda x: (lambda p: p['g1'] - p['g2'])(eval_mu_state(pdg, bnd0, B0s, Msss, ts, e8_ph, 10.0 ** x, nsteps=140)), 12.0, 15.0, xtol=1e-6)
    mu_13 = 10.0 ** brentq(lambda x: (lambda p: p['g1'] - p['g3'])(eval_mu_state(pdg, bnd0, B0s, Msss, ts, e8_ph, 10.0 ** x, nsteps=140)), 13.0, 16.0, xtol=1e-6)
    mu_23 = 10.0 ** brentq(lambda x: (lambda p: p['g2'] - p['g3'])(eval_mu_state(pdg, bnd0, B0s, Msss, ts, e8_ph, 10.0 ** x, nsteps=140)), 15.5, 17.5, xtol=1e-6)

    a0_ref = pdg['const']['alpha0_inv']['val']
    amz_ref = pdg['const']['alpha_ms_inv_MZ']['val']
    s2w_ref = pdg['const']['s2w_ms_MZ']['val']
    as_ref = pdg['const']['alpha_s_MZ']['val']
    g1_mz = math.sqrt(5.0 / 3.0) * math.sqrt(4.0 * math.pi / (amz_ref * (1.0 - s2w_ref)))
    g2_mz = math.sqrt(4.0 * math.pi / (amz_ref * s2w_ref))
    g3_mz = math.sqrt(4.0 * math.pi * as_ref)

    print(f"  PDG 2026 q^2=0 -> M_Z: 1/alpha(0) = {a0_ref:.9f} -> 1/alpha_MS(M_Z) = {amz_ref:.6f} (shift = {a0_ref - amz_ref:.6f})")
    print(f"  Exact D(m) = prod_{{j=13}}^m lam_j: D(13)={nl.DIST[13]:.8f}, D(18)={nl.DIST[18]:.8f}, D(25)={nl.DIST[25]:.8f}, D(38)={nl.DIST[38]:.8f}")

    scales_A = [
        ('M_Z (91.19 GeV)', bnd0['mz'], gauge_summary(g1_mz, g2_mz, g3_mz)),
        ('M_t (172.60 GeV)', bnd0['mt_pole'], gauge_summary(*bnd0['g_Mt'])),
        ('M_ss (2.093e14 GeV)', 2.093e14, None),
        ('mu_12 (g1=g2)', mu_12, None),
        ('mu_13 (g1=g3)', mu_13, None),
        ('mu_lock (Mcell/M1)', mu_lock, None),
        ('Fixed 1e16 GeV', 1e16, None),
        ('mu_23 (g2=g3)', mu_23, None),
        ('M_P^red', MP_RED, None),
        ('M_cell^8 (WAL-058)', M_CELL_8, None),
        ('M_P (Planck)', MP_VAL, None),
    ]

    print(f"\n  {'Scale':21s} {'log10':>6s} | {'a1^-1':>7s} {'a2^-1':>7s} {'a3^-1':>7s} | {'aEM^-1':>8s} {'sin2thW':>8s} {'delta0':>8s} {'wd/wl':>7s} | {'a2-a1':>7s} {'a3-a2':>7s}")
    part_a_res = {}
    for nm, mu, gs_pre in scales_A:
        if gs_pre is None:
            st = eval_mu_state(pdg, bnd0, B0s, Msss, ts, e8_ph, mu, nsteps=180)
            gs = gauge_summary(st['g1'], st['g2'], st['g3'])
        else:
            gs = gs_pre
        part_a_res[nm] = dict(mu=mu, log10=math.log10(mu), **gs)
        print(f"  {nm:21s} {math.log10(mu):6.3f} | {gs['ia1']:7.3f} {gs['ia2']:7.3f} {gs['ia3']:7.3f} | "
              f"{gs['ia_em']:8.3f} {gs['s2w']:8.5f} {gs['delta0']:8.5f} {gs['wd_wl']:7.4f} | "
              f"{gs['gap_21']:+7.3f} {gs['gap_32']:+7.3f}")

    # =========================================================================
    # PART B: DOES STAGE 1-4 ALREADY CONSTRAIN 1/alpha_EM(0) INVERSELY?
    # =========================================================================
    print("\n=== PART B.1: 1D SCAN & EXACT INVERSE SOLVE FOR alpha_EM^-1(M_Z) AT FIXED (sin2thW, alpha_s, M_t) ===")
    scan_grid = list(range(80, 185, 5))
    scan_rows = []
    print(f"  {'aEM^-1(MZ)':>10s} {'aEM^-1(0)':>10s} | {'log10_mu':>8s} {'g1':>6s} {'g2':>6s} {'g3':>6s} | {'sc_yt':>7s} {'tanb_opt':>8s} {'delta0':>7s} {'d_opt':>7s} | {'chi2_16':>8s} {'Mt_pred':>8s}")
    for a_mz in scan_grid:
        res = eval_stage14_for_gauge(pdg, bnd0, B0s, Msss, ts, e8_ph, float(a_mz), s2w_ref, as_ref, nsteps_rge=100, nsteps_lock=80, compute_mt_pred=True)
        a0_add, a0_scl, _ = ae_mz_to_a0(float(a_mz), pdg)
        res['a0_add'] = a0_add
        res['a0_scl'] = a0_scl
        scan_rows.append(res)
        print(f"  {a_mz:10.2f} {a0_add:10.3f} | {res['log10_mu']:8.4f} {res['gs']['g1']:6.4f} {res['gs']['g2']:6.4f} {res['gs']['g3']:6.4f} | "
              f"{res['sc_yt']:7.5f} {res['tanb_opt']:8.5f} {res['delta0']:7.5f} {res['delta_opt']:7.5f} | "
              f"{res['chi2_16']:8.2f} {res['mt_pred']:8.3f}")

    # Refine exact 1D optimum and condition roots
    res_min = minimize_scalar(
        lambda x: eval_stage14_for_gauge(pdg, bnd0, B0s, Msss, ts, e8_ph, x, s2w_ref, as_ref, 120, 90, False)['chi2_16'],
        bounds=(95.0, 165.0), method='bounded', options={'xatol': 1e-3}
    )
    amz_chi2_min = float(res_min.x)
    chi2_min_val = float(res_min.fun)

    # 1-sigma interval (chi2_16 = chi2_min + 1.0)
    amz_lo = brentq(
        lambda x: eval_stage14_for_gauge(pdg, bnd0, B0s, Msss, ts, e8_ph, x, s2w_ref, as_ref, 110, 80, False)['chi2_16'] - (chi2_min_val + 1.0),
        80.0, amz_chi2_min, xtol=1e-2
    )
    amz_hi = brentq(
        lambda x: eval_stage14_for_gauge(pdg, bnd0, B0s, Msss, ts, e8_ph, x, s2w_ref, as_ref, 110, 80, False)['chi2_16'] - (chi2_min_val + 1.0),
        amz_chi2_min, 180.0, xtol=1e-2
    )

    amz_delta = brentq(
        lambda x: eval_stage14_for_gauge(pdg, bnd0, B0s, Msss, ts, e8_ph, x, s2w_ref, as_ref, 120, 90, False)['delta_diff'],
        90.0, 170.0, xtol=1e-3
    )
    amz_sc35 = brentq(
        lambda x: eval_stage14_for_gauge(pdg, bnd0, B0s, Msss, ts, e8_ph, x, s2w_ref, as_ref, 120, 90, False)['sc_yt'] - 0.6,
        90.0, 170.0, xtol=1e-3
    )
    amz_tanb = brentq(
        lambda x: eval_stage14_for_gauge(pdg, bnd0, B0s, Msss, ts, e8_ph, x, s2w_ref, as_ref, 120, 90, False)['tanb_opt'] - math.pi,
        90.0, 175.0, xtol=1e-3
    )

    print("\n  Exact 1D inverse determinations of 1/alpha_EM (at fixed sin^2 th_W=0.23122, alpha_s=0.1180, M_t=172.60):")
    inv_1d = {}
    for label, val in [
        ('min chi2_16', amz_chi2_min),
        ('chi2_16 +1 lo', amz_lo),
        ('chi2_16 +1 hi', amz_hi),
        ('delta0 == delta_opt', amz_delta),
        ('kappa_0 == 3/5', amz_sc35),
        ('tanb_opt == pi', amz_tanb),
    ]:
        a0_add, a0_scl, _ = ae_mz_to_a0(val, pdg)
        pct = (a0_add / a0_ref - 1.0) * 100.0
        inv_1d[label] = dict(amz=val, a0_add=a0_add, a0_scl=a0_scl, pct_vs_pdg=pct)
        print(f"    {label:20s}: aEM^-1(MZ) = {val:7.3f} -> aEM^-1(0) = {a0_add:7.3f} (scaled: {a0_scl:7.3f}) [{pct:+6.2f}% vs 137.036]")

    # PART B.2: Full 3D Jacobian & flat-direction audit in (aEM^-1, s2w, alpha_s)
    print("\n=== PART B.2: 3D JACOBIAN & FLAT-DIRECTION AUDIT IN (aEM^-1(MZ), sin2thW(MZ), alpha_s(MZ)) ===")
    base_b = eval_stage14_for_gauge(pdg, bnd0, B0s, Msss, ts, e8_ph, amz_ref, s2w_ref, as_ref, 140, 100, True)
    eps = 0.01  # 1% central difference in ln(x)
    x0 = [amz_ref, s2w_ref, as_ref]
    x_names = ['ln(aEM^-1)', 'ln(s2w)', 'ln(alpha_s)']
    obs_keys = ['sc_yt', 'tanb_opt', 'delta_diff', 'wd_wl', 'chi2_16', 'mt_pred']

    def get_vec(amz, s2w, als):
        r = eval_stage14_for_gauge(pdg, bnd0, B0s, Msss, ts, e8_ph, amz, s2w, als, 140, 100, True)
        return np.array([
            r['sc_yt'], r['tanb_opt'], r['delta_diff'],
            r['gs']['wd_wl'], r['chi2_16'], r['mt_pred'],
        ]), r['pulls17']

    J_obs = np.zeros((len(obs_keys), 3))
    J_pulls16 = np.zeros((16, 3))
    keep_idx = [i for i in range(17) if i != 7]
    for j in range(3):
        xp = list(x0); xm = list(x0)
        xp[j] = x0[j] * math.exp(eps)
        xm[j] = x0[j] * math.exp(-eps)
        vp, pp = get_vec(*xp)
        vm, pm = get_vec(*xm)
        J_obs[:, j] = (vp - vm) / (2.0 * eps)
        J_pulls16[:, j] = (pp[keep_idx] - pm[keep_idx]) / (2.0 * eps)

    print("  Jacobian d(obs) / d(ln x) around PDG 2026 point:")
    print(f"  {'Observable':14s} | {'d/d ln(aEM^-1)':>15s} {'d/d ln(s2w)':>15s} {'d/d ln(alpha_s)':>16s}")
    for i, ok in enumerate(obs_keys):
        print(f"  {ok:14s} | {J_obs[i,0]:+15.5f} {J_obs[i,1]:+15.5f} {J_obs[i,2]:+16.5f}")

    # SVD of 16-obs Fisher/pulls Jacobian (excluding tau/b)
    U_s, sv_p, Vt_s = la.svd(J_pulls16, full_matrices=False)
    print("\n  SVD of 16-obs pull Jacobian wrt (ln aEM^-1, ln s2w, ln alpha_s):")
    for k in range(3):
        v = Vt_s[k]
        # Convert direction in (d ln aEM^-1, d ln s2w, d ln alpha_s) to (d ln a1^-1, d ln a2^-1, d ln a3^-1) at MZ
        # a2^-1 = s2w * aEM^-1 => d ln a2^-1 = d ln aEM^-1 + d ln s2w
        # a1^-1 = (3/5)*(1-s2w)*aEM^-1 => d ln a1^-1 = d ln aEM^-1 - (s2w/(1-s2w)) d ln s2w
        d_lna2 = v[0] + v[1]
        d_lna1 = v[0] - (s2w_ref / (1.0 - s2w_ref)) * v[1]
        d_lna3 = v[2]
        print(f"    mode {k+1}: sigma_pull = {sv_p[k]:7.3f} | v_MZ(aEM^-1, s2w, as) = ({v[0]:+6.3f}, {v[1]:+6.3f}, {v[2]:+6.3f}) "
              f"| gauge(a1^-1, a2^-1, a3^-1) = ({d_lna1:+6.3f}, {d_lna2:+6.3f}, {d_lna3:+6.3f})")

    # Also SVD of the 3 structural locks (kappa_0, tanb_opt, delta_diff)
    J_lock3 = J_obs[:3, :]
    _, sv_l, Vt_l = la.svd(J_lock3)
    print("\n  SVD of 3 Stage-3 locks (sc_yt, tanb_opt, delta0-delta_opt) wrt (ln aEM^-1, ln s2w, ln alpha_s):")
    for k in range(3):
        v = Vt_l[k]
        print(f"    mode {k+1}: sv = {sv_l[k]:8.5f} | v(aEM^-1, s2w, as) = ({v[0]:+6.3f}, {v[1]:+6.3f}, {v[2]:+6.3f})")

    # 2D profile scan over (aEM^-1, s2w) at fixed alpha_s = 0.1180
    print("\n  2D profile over (aEM^-1(MZ), sin^2 th_W(MZ)) at fixed alpha_s=0.1180 (checking constant-g2 valley):")
    s2w_grid = [0.18, 0.21, 0.23122, 0.26, 0.30]
    aem_2d = [95.0, 110.0, 127.95, 145.0, 165.0]
    valley_2d = []
    header = "    aEM^-1 \\ s2w | " + " ".join(f"{s:9.5f}" for s in s2w_grid)
    print(header)
    for a_mz in aem_2d:
        row_strs = []
        for sw in s2w_grid:
            r = eval_stage14_for_gauge(pdg, bnd0, B0s, Msss, ts, e8_ph, a_mz, sw, as_ref, 100, 80, False)
            valley_2d.append(dict(amz=a_mz, s2w=sw, chi2_16=r['chi2_16'], sc_yt=r['sc_yt'], ia2_mz=a_mz * sw))
            row_strs.append(f"{r['chi2_16']:9.2f}")
        print(f"    {a_mz:11.2f} | " + " ".join(row_strs))

    # =========================================================================
    # PART C: E8 THRESHOLD UNIFICATION AT mu_lock AND M_cell^8
    # =========================================================================
    print("\n=== PART C: E8 THRESHOLD UNIFICATION AT mu_lock AND M_cell^8 ===")
    # Check 1L SM running sign first against 3L SM at mu_lock
    ln_u_lock = math.log(mu_lock / bnd0['mz'])
    b_sm = (41.0 / 10.0, -19.0 / 6.0, -7.0)
    ia_mz = (
        (3.0 / 5.0) * amz_ref * (1.0 - s2w_ref),
        amz_ref * s2w_ref,
        1.0 / as_ref,
    )
    ia_1L_lock = tuple(ia_mz[i] - (b_sm[i] / (2.0 * math.pi)) * ln_u_lock for i in range(3))
    print(f"  Sign sanity check at mu_lock (1L SM vs 3L SM):")
    print(f"    1L SM: ({ia_1L_lock[0]:.3f}, {ia_1L_lock[1]:.3f}, {ia_1L_lock[2]:.3f}) vs "
          f"3L SM: ({part_a_res['mu_lock (Mcell/M1)']['ia1']:.3f}, {part_a_res['mu_lock (Mcell/M1)']['ia2']:.3f}, {part_a_res['mu_lock (Mcell/M1)']['ia3']:.3f})")

    # Named tower scales below mu_lock
    M1_lock = eval_mu_state(pdg, bnd0, B0s, Msss, ts, e8_ph, mu_lock, nsteps=140)['M1']
    M2_lock = eval_mu_state(pdg, bnd0, B0s, Msss, ts, e8_ph, mu_lock, nsteps=140)['M2']
    B_lock = eval_mu_state(pdg, bnd0, B0s, Msss, ts, e8_ph, mu_lock, nsteps=140)['B']
    named_thresh_scales = [
        ('M_ss', 2.093e14),
        ('mu_lock / B', mu_lock / B_lock),
        ('mu_lock / M2', mu_lock / M2_lock),
        ('mu_lock / D(25)', mu_lock / nl.DIST[25]),
        ('mu_lock / D(38)', mu_lock / nl.DIST[38]),
        ('mu_lock / M1', mu_lock / M1_lock),
        ('M_cell^8 / M1^2', M_CELL_8 / (M1_lock ** 2)),
        ('v_H (246.22 GeV)', pdg['const']['vH']['val']),
    ]
    print("\n  Named tower threshold scales:")
    for tname, tmu in named_thresh_scales:
        print(f"    {tname:18s}: {tmu:.4e} GeV (log10 = {math.log10(tmu):.3f})")

    # Delta b_i for E8 multiplets (CRY-213, PAIR rule: Weyl pair)
    # 1 extra Weyl doublet pair (1,2)_{+-1/2}: db = (1/5, 1/3, 0)
    # 1 extra Weyl colour triplet pair (3,1)_{+-1/3}: db = (2/15, 0, 1/3)
    # 1 extra Weyl leptoquark pair (3,2)_{-5/6}: db = (5/3, 1, 2/3)
    # 1 complete 16-plet: db = (4/3, 4/3, 4/3)
    part_c_named = []
    for mu_u_name, mu_u in [('mu_lock', mu_lock), ('M_cell^8', M_CELL_8)]:
        gs_u = part_a_res['mu_lock (Mcell/M1)' if mu_u_name == 'mu_lock' else 'M_cell^8 (WAL-058)']
        ia_base = (gs_u['ia1'], gs_u['ia2'], gs_u['ia3'])
        best_hits = []
        for sname, mx in named_thresh_scales:
            if mx >= mu_u:
                continue
            d_ln = math.log(mu_u / mx)
            for nD in range(0, 7):
                for nT in range(0, 7):
                    for nX in (0, 1):
                        if nD == 0 and nT == 0 and nX == 0:
                            continue
                        db1 = nD * (1.0 / 5.0) + nT * (2.0 / 15.0) + nX * (5.0 / 3.0)
                        db2 = nD * (1.0 / 3.0) + nX * 1.0
                        db3 = nT * (1.0 / 3.0) + nX * (2.0 / 3.0)
                        ia_t = (
                            ia_base[0] - (db1 / (2.0 * math.pi)) * d_ln,
                            ia_base[1] - (db2 / (2.0 * math.pi)) * d_ln,
                            ia_base[2] - (db3 / (2.0 * math.pi)) * d_ln,
                        )
                        if min(ia_t) <= 0:
                            continue
                        mean_ia = sum(ia_t) / 3.0
                        spread = (max(ia_t) - min(ia_t)) / mean_ia
                        s2w_u = ia_t[1] / ((5.0 / 3.0) * ia_t[0] + ia_t[1])
                        best_hits.append((spread, sname, mx, nD, nT, nX, ia_t, mean_ia, s2w_u))
        best_hits.sort(key=lambda x: x[0])
        print(f"\n  Top-5 closest E8 threshold unifications at {mu_u_name} (all named tower scales):")
        for sp, sn, mx, nD, nT, nX, iat, mia, s2wu in best_hits[:5]:
            print(f"    {sn:16s} (nD={nD}, nT={nT}, nX={nX}): spread={sp*100:5.2f}%, "
                  f"a_i^-1=({iat[0]:5.2f}, {iat[1]:5.2f}, {iat[2]:5.2f}), mean={mia:5.2f}, sin2={s2wu:.4f}")
        part_c_named.append((mu_u_name, best_hits[:5]))

    # Continuous threshold solve for nD Weyl doublet pairs at M_D (and nT triplets at M_T)
    print("\n  Continuous threshold solve (free M_D, M_T) for exact unification at mu_lock and M_cell^8:")
    part_c_cont = []
    for mu_u_name, mu_u in [('mu_lock', mu_lock), ('M_cell^8', M_CELL_8)]:
        gs_u = part_a_res['mu_lock (Mcell/M1)' if mu_u_name == 'mu_lock' else 'M_cell^8 (WAL-058)']
        ia1, ia2, ia3 = gs_u['ia1'], gs_u['ia2'], gs_u['ia3']
        print(f"    Target {mu_u_name}: base 3L a_i^-1 = ({ia1:.3f}, {ia2:.3f}, {ia3:.3f})")
        for nD in (1, 2, 4, 6):
            # Solve ia1 - (db1/2pi)*ln(mu_u/M_D) = ia2 - (db2/2pi)*ln(mu_u/M_D)
            # db2 - db1 = nD*(1/3 - 1/5) = nD*(2/15)
            d_ln_D = 2.0 * math.pi * (ia2 - ia1) / (nD * (2.0 / 15.0))
            log10_MD = math.log10(mu_u) - d_ln_D / math.log(10.0)
            au_12 = ia1 - (nD * 0.2 / (2.0 * math.pi)) * d_ln_D
            # If triplets nT=nD bring ia3 down to au_12:
            d_ln_T = 2.0 * math.pi * (ia3 - au_12) / (nD / 3.0)
            log10_MT = math.log10(mu_u) - d_ln_T / math.log(10.0)
            part_c_cont.append(dict(mu_u=mu_u_name, nD=nD, log10_MD=log10_MD, au_inv=au_12, log10_MT=log10_MT))
            print(f"      nD={nD}: exact 1=2 needs log10(M_D) = {log10_MD:6.2f} GeV -> aU^-1 = {au_12:6.2f}; "
                  f"with nT={nD} for 3=12 needs log10(M_T) = {log10_MT:6.2f} GeV")

    # =========================================================================
    # PART D: PRE-REGISTERED ANTI-NUMEROLOGY AUDIT OF REFINED INVARIANTS
    # =========================================================================
    print("\n=== PART D: PRE-REGISTERED ANTI-NUMEROLOGY AUDIT OF REFINED INVARIANTS ===")
    lam_inf = RHO
    c_cell = C_CELL
    g_lat = 24.0 / (math.pi ** 2 * (3.0 * G0_WATSON - 1.0))
    M2_0 = 10.0 ** lam_inf
    M1_0 = (PHI_GOLD ** 2) * (M2_0 ** 2)
    c25_0 = (lam_inf ** 6) / 10.0

    # Fixed pre-registered list of 32 framework invariants
    invariants = {
        # E8 / E9 / E12 integers & rationals
        '8 (rank E8)': 8.0,
        '10 (|L0|)': 10.0,
        '12 (E12 dim)': 12.0,
        '24 (higgs24)': 24.0,
        '30 (h(E8))': 30.0,
        '60 (2*h(E8))': 60.0,
        '72 (E6 roots)': 72.0,
        '78 (dim E6)': 78.0,
        '120 (root lines)': 120.0,
        '126 (E7 roots)': 126.0,
        '133 (dim E7)': 133.0,
        '240 (E8 roots)': 240.0,
        '248 (dim E8)': 248.0,
        '2/9 (angle)': 2.0 / 9.0,
        '3/8 (sin2_W tree)': 3.0 / 8.0,
        '5/3 (k_Y)': 5.0 / 3.0,
        '19/40 (mean Q/30)': 19.0 / 40.0,
        '1/30 (1 dot/day)': 1.0 / 30.0,
        '1/120 (1 dot/frame)': 1.0 / 120.0,
        # New tower & icosahedral constants
        'rho (lam_inf)': lam_inf,
        'rho^6': lam_inf ** 6,
        'rho^12': lam_inf ** 12,
        'rho^13': lam_inf ** 13,
        'rho^14': lam_inf ** 14,
        'rho^17': lam_inf ** 17,
        'D(13)': nl.DIST[13],
        'D(18)': nl.DIST[18],
        'D(25)': nl.DIST[25],
        'D(38)': nl.DIST[38],
        'phi (golden)': PHI_GOLD,
        'phi^2': PHI_GOLD ** 2,
        'M2_0 = 10^rho': M2_0,
        'M1_0 = phi^2 M2_0^2': M1_0,
        'c25_0 = rho^6/10': c25_0,
        # E12 lattice constants
        'G0 (Watson)': G0_WATSON,
        'c_cell': c_cell,
        'G_lat (CRY-582)': g_lat,
        '4*pi': 4.0 * math.pi,
        '8*pi': 8.0 * math.pi,
        '4*pi*c_cell^2': 4.0 * math.pi * (c_cell ** 2),
        '4*pi*(3*G0-1)': 4.0 * math.pi * (3.0 * G0_WATSON - 1.0),
        '4*pi/G_lat': 4.0 * math.pi / g_lat,
    }

    # Direct targets
    g_lock = part_a_res['mu_lock (Mcell/M1)']
    g_cell = part_a_res['M_cell^8 (WAL-058)']
    direct_targets = {
        'aEM^-1(0)': a0_ref,
        'aEM^-1(MZ)': amz_ref,
        'a1^-1(mu_lock)': g_lock['ia1'],
        'a2^-1(mu_lock)': g_lock['ia2'],
        'a3^-1(mu_lock)': g_lock['ia3'],
        'aEM^-1(mu_lock)': g_lock['ia_em'],
        'delta0(mu_lock)': g_lock['delta0'],
        'a1^-1(M_cell)': g_cell['ia1'],
        'a2^-1(M_cell)': g_cell['ia2'],
        'a3^-1(M_cell)': g_cell['ia3'],
        'aEM^-1(M_cell)': g_cell['ia_em'],
        'delta0(M_cell)': g_cell['delta0'],
    }

    # Evaluate all direct pairs (also test 1/inv for direct targets in < 1 range like delta0)
    cand_values = {}
    for k, v in invariants.items():
        cand_values[k] = v
        if v > 1.0:
            cand_values[f'1/({k})'] = 1.0 / v

    hits_1pct = []
    hits_02pct = []
    n_pairs_direct = len(cand_values) * len(direct_targets)
    all_c_vals = list(cand_values.values())
    all_t_vals = list(direct_targets.values())
    r_span = max(all_c_vals + all_t_vals) / min(all_c_vals + all_t_vals)

    for cn, cv in cand_values.items():
        for tn, tv in direct_targets.items():
            rel = (cv / tv) - 1.0
            if abs(rel) < 0.01:
                hits_1pct.append((abs(rel), cn, cv, tn, tv, rel))
            if abs(rel) < 0.002:
                hits_02pct.append((abs(rel), cn, cv, tn, tv, rel))
    hits_1pct.sort()
    hits_02pct.sort()

    exp_1pct = n_pairs_direct * (2.0 * 0.01 / math.log(r_span))
    exp_02pct = n_pairs_direct * (2.0 * 0.002 / math.log(r_span))
    print(f"  Direct comparison: {len(cand_values)} candidate values x {len(direct_targets)} targets = {n_pairs_direct} pairs (log-span = {math.log(r_span):.2f})")
    print(f"  Look-elsewhere Poisson expectation: <1% = {exp_1pct:.2f} hits | <0.2% = {exp_02pct:.2f} hits")
    print(f"  Observed hits: <1% = {len(hits_1pct)} | <0.2% = {len(hits_02pct)}")
    for _, cn, cv, tn, tv, rel in hits_1pct:
        print(f"    {cn:24s} = {cv:10.5f} vs {tn:16s} = {tv:10.5f} ({rel*100:+6.3f}%)")

    # Part D.2: Propagate every UV candidate alpha_U^-1 in [15, 70] down from mu_lock and M_cell^8 via 3L SM RGE
    print("\n  Part D.2: Propagating UV candidates alpha_U^-1 in [15, 70] with sin^2(th_W)=3/8 down to q^2=0 (3L SM):")
    # Evolve SM Yukawas from Mt up to mu_lock and M_cell^8 once to get realistic Yu,Yd,Ye,kap,lam at UV
    _, _, _, Yu_lk, Yd_lk, Ye_lk, kap_lk, lam_lk = run_sm_rge_3L(
        bnd0['g_Mt'][0], bnd0['g_Mt'][1], bnd0['g_Mt'][2],
        bnd0['Yu0'], bnd0['Yd0'], bnd0['Ye0'], bnd0['kap0'],
        bnd0['mt_pole'], mu_lock, True, 0.0, 140, bnd0['lam_mt']
    )
    _, _, _, Yu_cl, Yd_cl, Ye_cl, kap_cl, lam_cl = run_sm_rge_3L(
        bnd0['g_Mt'][0], bnd0['g_Mt'][1], bnd0['g_Mt'][2],
        bnd0['Yu0'], bnd0['Yd0'], bnd0['Ye0'], bnd0['kap0'],
        bnd0['mt_pole'], M_CELL_8, True, 0.0, 160, bnd0['lam_mt']
    )

    uv_cands = [(k, v) for k, v in cand_values.items() if 15.0 <= v <= 70.0]
    prop_results = []
    for uv_name, mu_u, Yu_u, Yd_u, Ye_u, kap_u, lam_u in [
        ('mu_lock', mu_lock, Yu_lk, Yd_lk, Ye_lk, kap_lk, lam_lk),
        ('M_cell^8', M_CELL_8, Yu_cl, Yd_cl, Ye_cl, kap_cl, lam_cl),
    ]:
        print(f"\n    UV boundary = {uv_name} ({mu_u:.4e} GeV):")
        print(f"    {'Candidate':24s} {'aU^-1':>8s} | {'1L aEM^-1(0)':>12s} {'1L err%':>8s} | {'3L aEM^-1(0)':>12s} {'3L err%':>8s} | {'s2w(MZ)':>8s} {'as(MZ)':>8s}")
        ln_u_mz = math.log(mu_u / bnd0['mz'])
        for cn, au_inv in sorted(uv_cands, key=lambda x: x[1]):
            # Exact 1-loop analytic SM running (immune to g3 Landau pole)
            ia1_1L = au_inv + (41.0 / 10.0) / (2.0 * math.pi) * ln_u_mz
            ia2_1L = au_inv + (-19.0 / 6.0) / (2.0 * math.pi) * ln_u_mz
            ia_em_1L = (5.0 / 3.0) * ia1_1L + ia2_1L
            a0_1L, _, _ = ae_mz_to_a0(ia_em_1L, pdg)
            err_1L = (a0_1L / a0_ref - 1.0) * 100.0

            # Full 3-loop SM running (may hit QCD Landau pole for small aU^-1)
            g_u = math.sqrt(4.0 * math.pi / au_inv)
            a0_3L = None
            err_3L = None
            amz_3L = None
            s2w_str = f"{ia2_1L/ia_em_1L:8.5f}"
            as_str = "QCD_pole"
            try:
                res_dn = run_sm_rge_3L(g_u, g_u, g_u, Yu_u, Yd_u, Ye_u, kap_u, mu_u, bnd0['mz'], True, 0.0, 120, lam_u)
                g1d, g2d, g3d = res_dn[0], res_dn[1], res_dn[2]
                if all(math.isfinite(x) and 0 < x < 10.0 for x in (g1d, g2d, g3d)):
                    gs_d = gauge_summary(g1d, g2d, g3d)
                    amz_3L = gs_d['ia_em']
                    a0_3L, _, _ = ae_mz_to_a0(amz_3L, pdg)
                    err_3L = (a0_3L / a0_ref - 1.0) * 100.0
                    s2w_str = f"{gs_d['s2w']:8.5f}"
                    as_str = f"{gs_d['a3']:8.4f}"
            except OverflowError:
                pass

            a0_3L_str = f"{a0_3L:12.3f}" if a0_3L is not None else "    QCD_pole"
            err_3L_str = f"{err_3L:+7.2f}%" if err_3L is not None else "     ---"
            prop_results.append(dict(
                uv=uv_name, name=cn, au_inv=au_inv,
                a0_1L=a0_1L, err_1L_pct=err_1L,
                amz_3L=amz_3L, a0_3L=a0_3L, err_3L_pct=err_3L,
                s2w_mz=float(s2w_str), as_mz=(float(as_str) if as_str != 'QCD_pole' else None),
            ))
            print(f"    {cn:24s} {au_inv:8.4f} | {a0_1L:12.3f} {err_1L:+7.2f}% | {a0_3L_str} {err_3L_str} | {s2w_str} {as_str}")

    # What exact aU^-1 would reproduce 137.036 from mu_lock and M_cell^8 under pure SM (sin^2=3/8)?
    for uv_name, mu_u, Yu_u, Yd_u, Ye_u, kap_u, lam_u in [
        ('mu_lock', mu_lock, Yu_lk, Yd_lk, Ye_lk, kap_lk, lam_lk),
        ('M_cell^8', M_CELL_8, Yu_cl, Yd_cl, Ye_cl, kap_cl, lam_cl),
    ]:
        ln_u_mz = math.log(mu_u / bnd0['mz'])
        au_exact_1L = ((a0_ref - (a0_ref - amz_ref)) - (11.0 / 3.0) / (2.0 * math.pi) * ln_u_mz) * (3.0 / 8.0)
        ia2_ex1 = au_exact_1L + (-19.0 / 6.0) / (2.0 * math.pi) * ln_u_mz
        ia3_ex1 = au_exact_1L + (-7.0) / (2.0 * math.pi) * ln_u_mz
        print(f"    Exact 1L SM aU^-1 needed at {uv_name:8s} for aEM^-1(0)=137.036: {au_exact_1L:.4f} "
              f"(gives sin2_W(MZ)={ia2_ex1/amz_ref:.5f}, a3^-1(MZ)={ia3_ex1:+.3f})")

        def resid_au_3L(au_inv):
            g_u = math.sqrt(4.0 * math.pi / au_inv)
            r = run_sm_rge_3L(g_u, g_u, g_u, Yu_u, Yd_u, Ye_u, kap_u, mu_u, bnd0['mz'], True, 0.0, 120, lam_u)
            if not all(math.isfinite(x) and 0 < x < 10.0 for x in (r[0], r[1], r[2])):
                return float('nan')
            gs_d = gauge_summary(r[0], r[1], r[2])
            return ae_mz_to_a0(gs_d['ia_em'], pdg)[0] - a0_ref

        try:
            if resid_au_3L(40.0) < 0:
                au_exact_3L = brentq(resid_au_3L, 40.0, 65.0, xtol=1e-4)
                g_u = math.sqrt(4.0 * math.pi / au_exact_3L)
                r = run_sm_rge_3L(g_u, g_u, g_u, Yu_u, Yd_u, Ye_u, kap_u, mu_u, bnd0['mz'], True, 0.0, 120, lam_u)
                gs_d = gauge_summary(r[0], r[1], r[2])
                print(f"    Exact 3L SM aU^-1 needed at {uv_name:8s} for aEM^-1(0)=137.036: {au_exact_3L:.4f} "
                      f"(gives sin2_W(MZ)={gs_d['s2w']:.5f}, alpha_s(MZ)={gs_d['a3']:.4f})")
            else:
                print(f"    Exact 3L SM aU^-1 needed at {uv_name:8s}: sits below QCD Landau pole")
        except (OverflowError, ValueError):
            print(f"    Exact 3L SM aU^-1 needed at {uv_name:8s}: hits QCD Landau pole before M_Z")

    # CRY-1574 update: Koide 2/9 shortfall vs 2*alpha(0)^3
    me_p = pdg['db']['e']['val']
    mmu_p = pdg['db']['mu']['val']
    mtau_p = pdg['db']['tau']['val']
    s_m = np.array([math.sqrt(me_p), math.sqrt(mmu_p), math.sqrt(mtau_p)])
    mu_mean = float(np.mean(s_m))
    # Koide form sqrt(m_k) = mu * (1 + A cos(delta + 2 pi k / 3)) with A = sqrt(2)
    z0 = sum(s_m[k] * np.exp(-1j * 2.0 * math.pi * k / 3.0) for k in range(3)) / (1.5 * mu_mean)
    # Note: phase convention delta = (2*pi/3) * ... match CRY-843 / CRY-1574: A = sqrt(2) exactly
    # In CRY-843/CRY-1574: delta from cos(3*delta) via A=sqrt(2):
    Q_k = (me_p + mmu_p + mtau_p) / ((math.sqrt(me_p) + math.sqrt(mmu_p) + math.sqrt(mtau_p)) ** 2)
    # Solve (sqrt(mu)/sqrt(e)) with A=sqrt(2):
    r_me = math.sqrt(mmu_p / me_p)
    delta_fit = brentq(
        lambda d: (1.0 + math.sqrt(2.0) * math.cos(d + 4.0 * math.pi / 3.0))
                  / (1.0 + math.sqrt(2.0) * math.cos(d + 2.0 * math.pi / 3.0)) - r_me,
        0.15, 0.25, xtol=1e-12
    )
    shortfall_rel = 1.0 - delta_fit / (2.0 / 9.0)
    two_alpha3 = 2.0 * ((1.0 / a0_ref) ** 3)
    print(f"\n  CRY-1574 PDG26 Koide check (A=sqrt(2), m_e, m_mu):")
    print(f"    delta_fit = {delta_fit:.10f} vs 2/9 = {2/9:.10f} | rel shortfall = {shortfall_rel:.4e} | 2*alpha(0)^3 = {two_alpha3:.4e} (diff = {(shortfall_rel/two_alpha3 - 1)*100:+.2f}%)")

    # Save results.json
    out_data = {
        'elapsed_s': round(time.time() - t0, 2),
        'part_a': part_a_res,
        'part_b_1d_inv': inv_1d,
        'part_b_scan': [{k: (v.tolist() if isinstance(v, np.ndarray) else v) for k, v in r.items()} for r in scan_rows],
        'part_b_jacobian': {
            'obs_keys': obs_keys,
            'J_obs': J_obs.tolist(),
            'svd_pulls16_sv': sv_p.tolist(),
            'svd_pulls16_Vt': Vt_s.tolist(),
            'svd_lock3_sv': sv_l.tolist(),
            'svd_lock3_Vt': Vt_l.tolist(),
            'valley_2d': valley_2d,
        },
        'part_c': {
            'named': [(nm, [(sp, sn, mx, nD, nT, nX, list(iat), mia, s2wu) for sp, sn, mx, nD, nT, nX, iat, mia, s2wu in lst])
                      for nm, lst in part_c_named],
            'continuous': part_c_cont,
        },
        'part_d': {
            'n_pairs_direct': n_pairs_direct,
            'exp_1pct': exp_1pct,
            'exp_02pct': exp_02pct,
            'hits_1pct': hits_1pct,
            'hits_02pct': hits_02pct,
            'propagated': prop_results,
            'cry1574': dict(delta_fit=delta_fit, shortfall_rel=shortfall_rel, two_alpha3=two_alpha3),
        },
    }
    with open(os.path.join(HERE, 'results.json'), 'w') as f:
        json.dump(out_data, f, indent=2)

    print(f"\nSaved results.json | Runtime: {time.time() - t0:.2f}s")


if __name__ == '__main__':
    main()

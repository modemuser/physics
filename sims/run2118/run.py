"""Run 2118: Crystal-Lattice Scale Pinpointing (mu_lock = M_cell / M_1) & True Zero-Scale Closure."""
import os
for _v in ('OMP_NUM_THREADS', 'OPENBLAS_NUM_THREADS', 'MKL_NUM_THREADS',
           'VECLIB_MAXIMUM_THREADS', 'NUMEXPR_NUM_THREADS'):
    os.environ[_v] = '1'
import json, math, sys, time, warnings
sys.dont_write_bytecode = True
warnings.filterwarnings('ignore')

HERE = os.path.dirname(os.path.abspath(__file__))
ROOT = os.path.dirname(os.path.dirname(HERE))
if ROOT not in sys.path:
    sys.path.insert(0, ROOT)

import numpy as np
import scipy.linalg as la
from scipy.optimize import brentq

import sims.neu_lib as nl
from sims.run2054.run import _extract_tgt
from sims.run2057.run import _make_tier1_ctx
from sims.run2058.run import PHI_GOLD
from sims.run2113.run import load_pdg2026, _eig_sv
from sims.run2114.run import (
    Z3, run_qcd4_qed2, zeta_g2_3L, zeta_m_3L, lepton_pole_to_mz_qed2,
    compute_delta_EW, mt_msbar_at_Mt_4L, run_sm_rge_3L,
    build_mt_boundary, eval_at_scale, build_37_tally,
)
from scripts.verify_0p_mass_identity import compute_e8_phase_ratio
from scripts.certify_paper_identity import RHO, eval_with_const

G0_WATSON = (math.gamma(0.25) ** 4) / (4.0 * math.pi ** 3)
C_CELL = math.pi * math.sqrt(G0_WATSON / 8.0)
MP_VAL, MP_ERR = 1.220890e19, 0.000014e19
MP_RED = MP_VAL / math.sqrt(8.0 * math.pi)
C_G3Y2 = 3827.0 / 6.0 - 114.0 * Z3


def eval_up_props(pdg, bnd, B0s, Msss, ts, e8_ph, log_mu, three_loop=True, c_g3y2=0.0, nsteps=140):
    mu = 10.0 ** log_mu
    g1_Mt, g2_Mt, g3_Mt = bnd['g_Mt']
    g1, g2, g3, Yu, Yd, Ye, kap, lam = run_sm_rge_3L(
        g1_Mt, g2_Mt, g3_Mt, bnd['Yu0'], bnd['Yd0'], bnd['Ye0'], bnd['kap0'],
        bnd['mt_pole'], mu, three_loop, c_g3y2, nsteps, bnd['lam_mt']
    )
    tgt = _extract_tgt(Yu, Yd, Ye, kap, bnd['vew'], bnd['vew'])
    g_tup = (g1, g2, g3, lam, float(la.svd(Yu, compute_uv=False)[0]))
    delta0 = (g2 ** 2 + g3 ** 2) / 8.0
    c2, _, _, pr16, _, _, info = eval_with_const(
        RHO, delta0, B0s, Msss, ts, g_tup, tgt, e8_ph, 'Gauge-1.389', 1.0, pdg['ckm']['d_ckm_deg']['val']
    )
    sc_yt = float(g_tup[4] / (math.pi * float(la.svdvals(info['mats'][0])[0])))
    tb_opt = math.pi * (pr16[6] / tgt[6])
    return dict(mu=mu, g=(g1, g2, g3), lam=lam, sc_yt=sc_yt, tb_opt=tb_opt, delta0=delta0,
                g_tup=g_tup, tgt=tgt, info=info, c2=c2)


def _secant_root(fn, x0, dx=0.05, lo=13.5, hi=18.5, tol=1e-5):
    x1, f0 = x0 + dx, fn(x0)
    f1 = fn(x1)
    for _ in range(8):
        if abs(f1) < 1e-7 or abs(x1 - x0) < tol:
            return x1
        denom = f1 - f0
        if abs(denom) < 1e-14:
            break
        x2 = x1 - f1 * (x1 - x0) / denom
        if not (lo <= x2 <= hi):
            break
        x0, f0 = x1, f1
        x1, f1 = x2, fn(x2)
    return brentq(fn, lo, hi, xtol=tol)


def find_scales_for_bnd(pdg, bnd, B0s, Msss, ts, e8_ph, three_loop=True, c_g3y2=0.0, centers=None):
    c = centers or {'35': 15.90, 'tb': 16.10, 'dl': 15.86, '23': 16.41}

    def dchi2_ddelta(lmu):
        p = eval_up_props(pdg, bnd, B0s, Msss, ts, e8_ph, lmu, three_loop, c_g3y2, 120)
        d0, h = p['delta0'], 1e-4
        cp = eval_with_const(RHO, d0 + h, B0s, Msss, ts, p['g_tup'], p['tgt'], e8_ph, 'Gauge-1.389', 1.0, pdg['ckm']['d_ckm_deg']['val'])[0]
        cm = eval_with_const(RHO, d0 - h, B0s, Msss, ts, p['g_tup'], p['tgt'], e8_ph, 'Gauge-1.389', 1.0, pdg['ckm']['d_ckm_deg']['val'])[0]
        return (cp - cm) / (2.0 * h)

    l35 = _secant_root(lambda x: eval_up_props(pdg, bnd, B0s, Msss, ts, e8_ph, x, three_loop, c_g3y2, 120)['sc_yt'] - 0.6, c['35'], 0.05, 14.5, 17.5, 1e-5)
    ltb = _secant_root(lambda x: eval_up_props(pdg, bnd, B0s, Msss, ts, e8_ph, x, three_loop, c_g3y2, 120)['tb_opt'] - math.pi, c['tb'], 0.08, 13.5, 18.5, 1e-5)
    ldl = _secant_root(dchi2_ddelta, c['dl'], 0.05, 14.5, 17.5, 1e-4)
    g1_Mt, g2_Mt, g3_Mt = bnd['g_Mt']
    l23 = _secant_root(lambda x: (lambda s: s[1] - s[2])(run_sm_rge_3L(
        g1_Mt, g2_Mt, g3_Mt, bnd['Yu0'], bnd['Yd0'], bnd['Ye0'], bnd['kap0'],
        bnd['mt_pole'], 10.0 ** x, three_loop, c_g3y2, 120, bnd['lam_mt'])), c['23'], 0.05, 15.0, 17.8, 1e-5)
    return {'35': l35, 'tb': ltb, 'dl': ldl, '23': l23}


def zero_scale_solve(pdg, B0s, Msss, ts, e8_ph, c_anchor=C_CELL, ovr=None,
                     three_loop=True, c_g3y2=0.0, use_mh_lam=False, only_mt=False):
    ovr = ovr or {}
    as_mz = ovr.get('alpha_s_MZ', pdg['const']['alpha_s_MZ']['val'])
    ae_inv_mz = ovr.get('alpha_ms_inv_MZ', pdg['const']['alpha_ms_inv_MZ']['val'])
    ae_mz = 1.0 / ae_inv_mz
    s2w_mz = ovr.get('s2w_ms_MZ', pdg['const']['s2w_ms_MZ']['val'])
    mz = ovr.get('MZ', pdg['db']['MZ']['val'])
    mw = ovr.get('MW', pdg['db']['MW']['val'])
    mh = ovr.get('MH', 125.20)
    vew = ovr.get('vew', pdg['const']['vew']['val'])
    v_gf = math.sqrt(2.0) * vew
    mp_val = ovr.get('M_P', MP_VAL)
    M_cell = mp_val / c_anchor
    lam_mt = (mh ** 2) / (2.0 * v_gf ** 2) if use_mh_lam else ovr.get('lam_Mt', 0.1260)

    g1_MZ = math.sqrt(5.0 / 3.0) * math.sqrt(4.0 * math.pi * ae_mz / (1.0 - s2w_mz))
    g2_MZ = math.sqrt(4.0 * math.pi * ae_mz / s2w_mz)
    g3_MZ = math.sqrt(4.0 * math.pi * as_mz)

    mu_lock, mt_pole = M_cell / 1175.4, 172.6
    Yu_Mt = np.diag([1e-5, 4e-3, 0.93])
    Yd_Mt = np.diag([2e-5, 3e-4, 0.0155])
    Ye_Mt = np.diag([2e-6, 4e-4, 0.010])
    kap_Mt = np.diag([1e-3, 0.01, 1.0])

    for _ in range(10):
        g1_Mt, g2_Mt, *_ = run_sm_rge_3L(g1_MZ, g2_MZ, g3_MZ, Yu_Mt, Yd_Mt, Ye_Mt, kap_Mt, mz, mt_pole, three_loop, c_g3y2, 30, lam_mt)
        as_mt5, ae_mt, _ = run_qcd4_qed2(as_mz, 1.0, 0.0, ae_mz, mz, mt_pole, 5, 4, 2, 60)
        g3_Mt = math.sqrt(4.0 * math.pi * as_mt5)
        g1, g2, g3, _, _, _, _, lam = run_sm_rge_3L(g1_Mt, g2_Mt, g3_Mt, Yu_Mt, Yd_Mt, Ye_Mt, kap_Mt, mt_pole, mu_lock, three_loop, c_g3y2, 140, lam_mt)

        delta0 = (g2 ** 2 + g3 ** 2) / 8.0
        a1, a2, a3 = g1 ** 2 / (4.0 * math.pi), g2 ** 2 / (4.0 * math.pi), g3 ** 2 / (4.0 * math.pi)
        wd_g, wl_g = 3.0 * (a3 + a1 / 15.0), 2.0 * (a2 + 3.0 * a1 / 20.0)
        wd, wl = wd_g / (wd_g + wl_g), wl_g / (wd_g + wl_g)
        B = 10.0 / math.cos(delta0)
        Phi = 0.5 * math.pi + delta0
        c25 = (RHO ** 6) / B
        M2 = B ** RHO
        M1 = (PHI_GOLD ** 2) * (M2 ** 2)
        mu_new = M_cell / M1

        U10, Unu, _, evn = nl.neu_solve_from_basis(B0s, Msss, {'38': 1.0, '25': c25}) if False else __import__('sims.run2054.run', fromlist=['neu_solve_from_basis']).neu_solve_from_basis(B0s, Msss, {'38': 1.0, '25': c25})
        v0, v8 = U10[:, 0], U10[:, 8]
        U5 = np.tensordot(np.conj(v0), ts['TU'], (0, 0))
        U_sch = U5[:3, 3:5] @ la.inv(U5[3:5, 3:5]) @ U5[3:5, :3]
        xi_u = float(la.svdvals(U_sch)[0] / abs(U_sch[2, 2]))
        vd = v0 + (-1.0 / M1) * v8
        vd /= la.norm(vd)
        D5 = np.tensordot(vd, ts['TD'], (0, 0))
        L5 = np.tensordot(v0, ts['TL'], (0, 0))
        D_sch = D5[:3, 3:] @ la.pinv(D5[3:, 3:]) @ D5[3:, :3]
        L_sch = L5[:3, 3:] @ la.pinv(L5[3:, 3:]) @ L5[3:, :3]
        s10, sdc = np.array([1.0 / M1, 1.0 / M2, 1.0]), np.array([c25, 1.0 / B, B])
        Uc = (s10[:, None] * s10[None, :]) * (U5[:3, :3] - xi_u * np.exp(-1j * Phi) * U_sch)
        Dc = (s10[:, None] * sdc[None, :]) * (D5[:3, :3] - np.exp(1j * wd * Phi) * D_sch)
        Lc = s10[:, None] * (L5[:3, :3] - np.exp(1j * wl * Phi) * L_sch)

        sc = 0.6
        m_raw = np.sqrt(np.maximum(evn, 0.0))
        kap_u = Unu.conj() @ np.diag(m_raw / m_raw[2]) @ Unu.conj().T
        _, _, _, Yu_Mt, Yd_Mt, Ye_Mt, kap_Mt, _ = run_sm_rge_3L(
            g1, g2, g3, sc * math.pi * Uc, sc * Dc, sc * Lc.conj().T, kap_u, mu_new, mt_pole, three_loop, c_g3y2, 150, lam
        )
        svU, UuL = _eig_sv(Yu_Mt)
        r_t_qcd = 1.0 - 0.4244131815783876 * as_mt5 - 0.92456 * as_mt5 ** 2 - 2.593 * as_mt5 ** 3 - 8.949 * as_mt5 ** 4
        dEW_t, _ = compute_delta_EW(mt_pole, 0.0, 2 / 3, 0.5, mt_pole, mt_pole, mw, mz, mh, v_gf, True)
        mt_new = (svU[2] * vew) / (r_t_qcd + dEW_t - 0.0011)
        conv = max(abs(mu_new / mu_lock - 1.0), abs(mt_new / mt_pole - 1.0))
        mu_lock, mt_pole = mu_new, mt_new
        if conv < 1e-8:
            break
    if only_mt:
        return dict(mu_lock=mu_lock, obs={'m_t_pole': mt_pole})

    svD, UdL = _eig_sv(Yd_Mt)
    svE, UeL = _eig_sv(Ye_Mt)
    dEW_u, _ = compute_delta_EW(0.0, 0.0, 2 / 3, 0.5, mt_pole, mt_pole, mw, mz, mh, v_gf, False)
    dEW_d, _ = compute_delta_EW(0.0, mt_pole, -1 / 3, -0.5, mt_pole, mt_pole, mw, mz, mh, v_gf, False)
    dEW_c, _ = compute_delta_EW(0.0, 0.0, -1 / 3, -0.5, mt_pole, mt_pole, mw, mz, mh, v_gf, False)
    dEW_l, _ = compute_delta_EW(0.0, 0.0, -1.0, -0.5, mt_pole, mt_pole, mw, mz, mh, v_gf, False)

    mMt_b = (svD[2] * vew) / (1.0 + dEW_d)
    mMt_c = (svU[1] * vew) / (1.0 + dEW_u)
    mMt_u = (svU[0] * vew) / (1.0 + dEW_u)
    mMt_d = (svD[0] * vew) / (1.0 + dEW_c)
    mMt_s = (svD[1] * vew) / (1.0 + dEW_c)

    mb_p = 4.186
    for _ in range(5):
        _, _, mb_p = run_qcd4_qed2(as_mt5, mMt_b, -1 / 3, ae_mt, mt_pole, mb_p, 5)
    as_mb5_p, ae_mb_p, _ = run_qcd4_qed2(as_mz, 1.0, 0.0, ae_mz, mz, mb_p, 5)
    as_mb4_p = as_mb5_p * zeta_g2_3L(as_mb5_p, 4)
    zm_b_p = zeta_m_3L(as_mb5_p, 4)

    mc_at_mb5 = run_qcd4_qed2(as_mt5, mMt_c, 2 / 3, ae_mt, mt_pole, mb_p, 5)[2]
    mc_at_mb4 = mc_at_mb5 * zm_b_p
    mc_p = 1.273
    for _ in range(5):
        _, _, mc_p = run_qcd4_qed2(as_mb4_p, mc_at_mb4, 2 / 3, ae_mb_p, mb_p, mc_p, 4)
    as_mc4_p, ae_mc_p, _ = run_qcd4_qed2(as_mb4_p, 1.0, 0.0, ae_mb_p, mb_p, mc_p, 4)
    as_mc3_p = as_mc4_p * zeta_g2_3L(as_mc4_p, 3)
    zm_c_p = zeta_m_3L(as_mc4_p, 3)

    q_mb5, q_mb4, q_2_nf3, q_2_nf4 = {'b': mb_p, 'c': mc_at_mb5}, {'b': mb_p, 'c': mc_at_mb4}, {}, {}
    for qn, mv, qe in [('u', mMt_u, 2 / 3), ('d', mMt_d, -1 / 3), ('s', mMt_s, -1 / 3)]:
        m_mb5 = run_qcd4_qed2(as_mt5, mv, qe, ae_mt, mt_pole, mb_p, 5)[2]
        m_mb4 = m_mb5 * zm_b_p
        q_mb5[qn], q_mb4[qn] = m_mb5, m_mb4
        q_2_nf4[qn] = run_qcd4_qed2(as_mb4_p, m_mb4, qe, ae_mb_p, mb_p, 2.0, 4)[2]
        m_mc4 = run_qcd4_qed2(as_mb4_p, m_mb4, qe, ae_mb_p, mb_p, mc_p, 4)[2]
        q_2_nf3[qn] = run_qcd4_qed2(as_mc3_p, m_mc4 * zm_c_p, qe, ae_mc_p, mc_p, 2.0, 3)[2]
    c_2_4 = run_qcd4_qed2(as_mc4_p, mc_p, 2 / 3, ae_mc_p, mc_p, 2.0, 4)[2]

    ml_mz, _ = lepton_pole_to_mz_qed2(pdg)
    lep_p = {}
    for idx, ln in enumerate(('e', 'mu', 'tau')):
        ml_mt_ref = run_qcd4_qed2(as_mt5, ml_mz[ln] * 1e-3, -1.0, ae_mz, mz, mt_pole, 5, is_quark=False)[2]
        lep_p[ln] = ((svE[idx] * vew / (1.0 + dEW_l)) / ml_mt_ref) * pdg['db'][ln]['val']

    V_ckm = UuL.conj().T @ UdL
    Vabs = np.abs(V_ckm)
    J_ckm = abs(float(np.imag(V_ckm[0, 1] * V_ckm[1, 2] * np.conj(V_ckm[0, 2]) * np.conj(V_ckm[1, 1]))))
    tri = -(V_ckm[0, 0] * np.conj(V_ckm[0, 2])) / (V_ckm[1, 0] * np.conj(V_ckm[1, 2]))
    rhobar_p, etabar_p = float(tri.real), float(tri.imag)
    gamma_p = math.degrees(math.atan2(etabar_p, rhobar_p))
    s13c = Vabs[0, 2]; c13c = math.sqrt(max(1e-30, 1.0 - s13c ** 2))
    s12c, s23c = Vabs[0, 1] / c13c, Vabs[1, 2] / c13c
    c12c, c23c = math.sqrt(max(1e-30, 1.0 - s12c ** 2)), math.sqrt(max(1e-30, 1.0 - s23c ** 2))
    sin_dc = max(-1.0, min(1.0, J_ckm / max(1e-30, s12c * c12c * s23c * c23c * c13c * c13c * s13c)))
    cos_dc = (Vabs[1, 0] ** 2 - (s12c ** 2 * c23c ** 2 + c12c ** 2 * s23c ** 2 * s13c ** 2)) / max(1e-30, 2 * s12c * c12c * s23c * c23c * s13c)
    d_ckm_p = math.degrees(math.atan2(sin_dc, max(-1.0, min(1.0, cos_dc))))
    tri_b = -(V_ckm[1, 0] * np.conj(V_ckm[1, 2])) / (V_ckm[2, 0] * np.conj(V_ckm[2, 2]))
    sin2beta_p = math.sin(2.0 * math.atan2(float(tri_b.imag), float(tri_b.real)))

    ek_Mt, Unu_Mt = np.linalg.eigh(0.5 * (kap_Mt.conj().T @ kap_Mt + (kap_Mt.conj().T @ kap_Mt).conj().T))
    m_raw_Mt = np.sqrt(np.maximum(ek_Mt, 0.0))
    Up_Mt = UeL.conj().T @ Unu_Mt
    dm32_ref = pdg['db']['nu_dm2_32_NO']['val']
    m_eV_Mt = m_raw_Mt * math.sqrt(dm32_ref / max(1e-30, m_raw_Mt[2] ** 2 - m_raw_Mt[1] ** 2))
    m_meV_Mt = m_eV_Mt * 1000.0
    dm21_Mt, dm31_Mt = m_eV_Mt[1] ** 2 - m_eV_Mt[0] ** 2, m_eV_Mt[2] ** 2 - m_eV_Mt[0] ** 2
    s13p = float(abs(Up_Mt[0, 2]) ** 2); c13p = max(1e-30, 1.0 - s13p)
    s12p, s23p = float(abs(Up_Mt[0, 1]) ** 2) / c13p, float(abs(Up_Mt[1, 2]) ** 2) / c13p
    Qp = Up_Mt[0, 1] * Up_Mt[1, 2] * np.conj(Up_Mt[0, 2]) * np.conj(Up_Mt[1, 1])
    s12r, c12r = math.sqrt(s12p), math.sqrt(max(1e-30, 1.0 - s12p))
    s23r, c23r = math.sqrt(s23p), math.sqrt(max(1e-30, 1.0 - s23p))
    s13r = math.sqrt(s13p)
    sin_dp = max(-1.0, min(1.0, float(np.imag(Qp)) / max(1e-30, s12r * c12r * s23r * c23r * c13p * s13r)))
    cos_dp = (float(abs(Up_Mt[1, 0]) ** 2) - (s12p * c23r ** 2 + c12r ** 2 * s23p * s13p)) / max(1e-30, 2 * s12r * c12r * s23r * c23r * s13r)
    d_pmns_Mt = math.degrees(math.atan2(sin_dp, max(-1.0, min(1.0, cos_dp))))

    _, mt_mt_pred = mt_msbar_at_Mt_4L(mt_pole, as_mt5)
    obs = {
        'm_t_pole': mt_pole, 'm_t_ms_mt': mt_mt_pred, 'm_b_mb': mb_p, 'm_c_mc': mc_p,
        'm_s_2': q_2_nf3['s'] * 1000.0, 'm_d_2': q_2_nf3['d'] * 1000.0, 'm_u_2': q_2_nf3['u'] * 1000.0,
        'mbar_2': 0.5 * (q_2_nf3['u'] + q_2_nf3['d']) * 1000.0,
        'm_tau': lep_p['tau'], 'm_mu': lep_p['mu'], 'm_e': lep_p['e'],
        'mu_md_2': q_2_nf3['u'] / q_2_nf3['d'], 'ms_mbar_2': q_2_nf3['s'] / (0.5 * (q_2_nf3['u'] + q_2_nf3['d'])),
        'mc_ms_2': c_2_4 / q_2_nf4['s'], 'mb_mc_mb': q_mb5['b'] / q_mb5['c'], 'mb_ms_mb': q_mb5['b'] / q_mb5['s'],
        'mu_e': lep_p['mu'] / lep_p['e'], 'tau_mu': lep_p['tau'] / lep_p['mu'],
        'Vud': float(Vabs[0, 0]), 'Vus': float(Vabs[0, 1]), 'Vub': float(Vabs[0, 2]),
        'Vcd': float(Vabs[1, 0]), 'Vcs': float(Vabs[1, 1]), 'Vcb': float(Vabs[1, 2]),
        'Vtd': float(Vabs[2, 0]), 'Vts': float(Vabs[2, 1]), 'Vtb': float(Vabs[2, 2]),
        'J_ckm': J_ckm, 'd_ckm_deg': d_ckm_p, 'gamma_deg': gamma_p, 'rhobar': rhobar_p, 'etabar': etabar_p, 'sin2beta': sin2beta_p,
        'nu_s2_12': s12p, 'nu_s2_23': s23p, 'nu_s2_13': s13p,
        'nu_r21': dm21_Mt / dm31_Mt, 'nu_dm2_21': dm21_Mt, 'nu_delta_CP_deg360': d_pmns_Mt % 360.0,
        'nu_m1_meV': float(m_meV_Mt[0]), 'nu_m2_meV': float(m_meV_Mt[1]),
        'nu_m3_meV': float(m_meV_Mt[2]), 'nu_sum_meV': float(np.sum(m_meV_Mt)),
    }
    return dict(mu_lock=mu_lock, M1=M1, M2=M2, B=B, delta0=delta0, g_lock=(g1, g2, g3),
                m3_rge=1.0 / float(m_raw_Mt[2]), obs=obs, m_raw_Mt=m_raw_Mt, lam_lock=lam, evn=evn)


def main():
    t0 = time.time()
    print("=== PRE-RUN PREDICTIONS (run2118) ===")
    print("P1 (Part A): Exact 8-link c_cell = 1.31102878 gives M_cell = 9.3125e18 GeV and mu_lock = M_cell/M_1")
    print("   ~ 7.92e15 GeV (log10 ~ 15.899), landing within |z_exp| < 0.2 sigma of mu_{3/5} and < 0.5 sigma of")
    print("   mu_delta, while 10^16 GeV sits > 0.5 sigma away and mu_23 (~2.56e16) sits > 3 sigma above mu_lock.")
    print("   Switching lam_Mt from 0.1260 to M_H^2/(2 v_H^2) ~ 0.1293 shifts mu_{3/5} by < 0.02 dex (< 0.5 sigma).")
    print("P2 (Part B): Pure zero-scale fixed point mu_lock = M_cell/M_1(mu_lock) with ZERO 10^16 and ZERO M_t anchor")
    print("   converges and predicts M_t(pole) = 172.6 +- 0.5 GeV (< 1 sigma from PDG 172.60 +- 0.27 GeV),")
    print("   m_b(m_b) ~ 4.18 GeV (< 1 sigma), and inverse check predicts alpha_s(M_Z) within < 1.0 sigma of")
    print("   0.1180 +- 0.0009. The -5% lepton offset persists, keeping 37-obs tally ~ 18/37, 27/37, 30/37.")
    print("P3 (Part C): At mu_lock ~ 7.92e15 GeV, mu_lock / M_ss^eff ~ 37.85. Among the 10 named combinations,")
    print("   mu_lock / rho^13 is closest (~ -2% miss), while D(25) misses by ~+10%, alpha_2/3 by ~-17%, and")
    print("   B^2/M_2/B/(2pi^2) miss by >40%. ln(M_cell/v_H) ~ 38.17 and ln(mu_lock/v_H) ~ 31.10 show no <1% match.\n")

    pdg = load_pdg2026()
    B0s, Msss, ts = _make_tier1_ctx()
    e8_ph = compute_e8_phase_ratio()

    # --- PART A ---
    M_cell = MP_VAL / C_CELL
    anchors_c = [
        ('c_cell (8-link)', C_CELL),
        ('STA-066 (14-link)', 1.3374),
        ('CRY-582 (axis)', 1.1435),
        ('CRY-582 (cube)', 1.316),
        ('rho (plastic)', RHO),
    ]
    print("=== PART A.1: EXACT CRYSTAL LATTICE CELL SCALES (PDG 2026 M_P) ===")
    print(f"  G_0 = {G0_WATSON:.15f} | c_cell = pi*sqrt(G_0/8) = {C_CELL:.12f}")
    print(f"  M_P = {MP_VAL:.6e} +- {MP_ERR:.2e} GeV | M_P^red = {MP_RED:.5e} GeV | M_cell = {M_cell:.6e} GeV")
    for nm, cv in anchors_c:
        print(f"  {nm:18s}: c = {cv:.8f} | M_anchor = {MP_VAL/cv:.6e} GeV")

    bnd0 = build_mt_boundary(pdg, overrides={'MH': 125.20})
    lbase = find_scales_for_bnd(pdg, bnd0, B0s, Msss, ts, e8_ph, True, 0.0)
    lam_tree = (125.20 ** 2) / (2.0 * (246.21967 ** 2))
    bnd_lam = build_mt_boundary(pdg, overrides={'MH': 125.20, 'lam_Mt': lam_tree})
    llam = find_scales_for_bnd(pdg, bnd_lam, B0s, Msss, ts, e8_ph, True, 0.0, lbase)
    l2L = find_scales_for_bnd(pdg, bnd0, B0s, Msss, ts, e8_ph, False, 0.0, lbase)
    l3Ly = find_scales_for_bnd(pdg, bnd0, B0s, Msss, ts, e8_ph, True, C_G3Y2, lbase)

    exp_inputs = [
        ('alpha_s_MZ', 0.1180, 0.0009),
        ('Mt', 172.60, 0.27),
        ('MH', 125.20, 0.11),
        ('MZ', 91.1879, 0.0020),
        ('s2w_ms_MZ', 0.23122, 0.00006),
        ('alpha_ms_inv_MZ', 127.961, 0.014),
        ('vew', 246.21967 / math.sqrt(2.0), 0.00006 / math.sqrt(2.0)),
    ]
    bnd_nom = build_mt_boundary(pdg, overrides={k: v for k, v, _ in exp_inputs})
    lnom = find_scales_for_bnd(pdg, bnd_nom, B0s, Msss, ts, e8_ph, True, 0.0, lbase)
    sig_exp = {s: 0.0 for s in lnom}
    shifts_a = {}
    for pname, val, step in exp_inputs:
        ovr_p, ovr_m = {k: v for k, v, _ in exp_inputs}, {k: v for k, v, _ in exp_inputs}
        ovr_p[pname], ovr_m[pname] = val + step, val - step
        if pname == 'MH':
            ovr_p['lam_Mt'] = 0.1260 + ((val + step) ** 2 - val ** 2) / (2 * 246.21967 ** 2)
            ovr_m['lam_Mt'] = 0.1260 + ((val - step) ** 2 - val ** 2) / (2 * 246.21967 ** 2)
        lp = find_scales_for_bnd(pdg, build_mt_boundary(pdg, overrides=ovr_p), B0s, Msss, ts, e8_ph, True, 0.0, lnom)
        lm = find_scales_for_bnd(pdg, build_mt_boundary(pdg, overrides=ovr_m), B0s, Msss, ts, e8_ph, True, 0.0, lnom)
        shifts_a[pname] = {s: 0.5 * abs(lp[s] - lm[s]) for s in lnom}
        for s in lnom:
            sig_exp[s] = math.hypot(sig_exp[s], shifts_a[pname][s])

    sig_th = {s: math.hypot(abs(l2L[s] - lbase[s]), abs(l3Ly[s] - lbase[s])) for s in lnom}
    sig_tot = {s: math.hypot(sig_exp[s], sig_th[s]) for s in lnom}

    print("\n=== PART A.2: PDG 2026 1-SIGMA UNCERTAINTY BANDS ON (mu_{3/5}, mu_delta, mu_tanb, mu_23) ===")
    slabels = [('35', 'mu_{3/5}'), ('dl', 'mu_delta'), ('tb', 'mu_tanb'), ('23', 'mu_23')]
    for k, lbl in slabels:
        mu_c = 10.0 ** lnom[k]
        mu_hi = 10.0 ** (lnom[k] + sig_exp[k])
        mu_lo = 10.0 ** (lnom[k] - sig_exp[k])
        print(f"  {lbl:9s}: log10={lnom[k]:.5f} +- {sig_exp[k]:.5f} (exp) +- {sig_th[k]:.5f} (th) | "
              f"mu={mu_c:.5e} [{mu_lo:.5e}, {mu_hi:.5e}] GeV | lam_tree shift={llam[k]-lbase[k]:+.5f} dex")
        dom = sorted([(shifts_a[p][k], p) for p, _, _ in exp_inputs], reverse=True)[:3]
        print(f"             top exp drivers (dex): " + ", ".join(f"{p}={v:.5f}" for v, p in dom))

    # --- PART B.1: True zero-scale closure ---
    zs = zero_scale_solve(pdg, B0s, Msss, ts, e8_ph, C_CELL, {k: v for k, v, _ in exp_inputs if k != 'Mt'}, True, 0.0, False)
    zs_lam = zero_scale_solve(pdg, B0s, Msss, ts, e8_ph, C_CELL, {k: v for k, v, _ in exp_inputs if k != 'Mt'}, True, 0.0, True)
    zs_2L = zero_scale_solve(pdg, B0s, Msss, ts, e8_ph, C_CELL, {k: v for k, v, _ in exp_inputs if k != 'Mt'}, False, 0.0, False)
    zs_3Ly = zero_scale_solve(pdg, B0s, Msss, ts, e8_ph, C_CELL, {k: v for k, v, _ in exp_inputs if k != 'Mt'}, True, C_G3Y2, False)

    # Self-consistent M_1 for alternative anchors
    anchor_mus = []
    for nm, cv in anchors_c:
        if nm == 'c_cell (8-link)':
            mu_a = zs['mu_lock']
        else:
            mu_a = (MP_VAL / cv) / zs['M1']
        anchor_mus.append((nm, math.log10(mu_a), mu_a))
    anchor_mus.append(('Fixed 10^16 GeV', 16.0, 1e16))

    print("\n=== PART A.3: EXACT z-PULLS BETWEEN LATTICE ANCHORS AND SM SCALES (in exp sigma / tot sigma) ===")
    print(f"  {'Anchor':18s} {'log10':>8s} | {'z(mu_3/5)':>13s} | {'z(mu_delta)':>13s} | {'z(mu_tanb)':>13s} | {'z(mu_23)':>13s}")
    z_table = {}
    for nm, lmu, mu_a in anchor_mus:
        row_z = {}
        cells = []
        for sk, _ in slabels:
            ze = (lmu - lnom[sk]) / sig_exp[sk]
            zt = (lmu - lnom[sk]) / sig_tot[sk]
            row_z[sk] = (ze, zt)
            cells.append(f"{ze:+6.2f}/{zt:+5.2f}s")
        z_table[nm] = row_z
        print(f"  {nm:18s} {lmu:8.5f} | " + " | ".join(cells))

    # --- PART B.2: Zero-scale error propagation & inverse alpha_s check ---
    print("\n=== PART B: TRUE ZERO-SCALE CLOSURE (mu_lock = M_cell / M_1, ZERO 10^16 & ZERO M_t ANCHOR) ===")
    print(f"  mu_lock (lam=0.1260)  = {zs['mu_lock']:.6e} GeV (log10={math.log10(zs['mu_lock']):.5f}) | M1={zs['M1']:.4f}, M2={zs['M2']:.4f}, B={zs['B']:.5f}")
    print(f"  mu_lock (lam=MH^2/2v^2) = {zs_lam['mu_lock']:.6e} GeV | M_t(pole): {zs['obs']['m_t_pole']:.4f} vs {zs_lam['obs']['m_t_pole']:.4f} GeV")

    zs_inputs = [
        ('alpha_s_MZ', 0.1180, 0.0009),
        ('MH', 125.20, 0.11),
        ('MZ', 91.1879, 0.0020),
        ('s2w_ms_MZ', 0.23122, 0.00006),
        ('alpha_ms_inv_MZ', 127.961, 0.014),
        ('vew', 246.21967 / math.sqrt(2.0), 0.00006 / math.sqrt(2.0)),
        ('M_P', MP_VAL, MP_ERR),
    ]
    sp_zs = {k: 0.0 for k in zs['obs']}
    sig_mulock = 0.0
    sig_mt_other = 0.0
    base_ovr_zs = {k: v for k, v, _ in zs_inputs}
    for pname, val, step in zs_inputs:
        op, om = dict(base_ovr_zs), dict(base_ovr_zs)
        op[pname], om[pname] = val + step, val - step
        if pname == 'MH':
            op['lam_Mt'] = 0.1260 + ((val + step) ** 2 - val ** 2) / (2 * 246.21967 ** 2)
            om['lam_Mt'] = 0.1260 + ((val - step) ** 2 - val ** 2) / (2 * 246.21967 ** 2)
        rp = zero_scale_solve(pdg, B0s, Msss, ts, e8_ph, C_CELL, op, True, 0.0, False)
        rm = zero_scale_solve(pdg, B0s, Msss, ts, e8_ph, C_CELL, om, True, 0.0, False)
        sig_mulock = math.hypot(sig_mulock, 0.5 * abs(rp['mu_lock'] - rm['mu_lock']))
        if pname != 'alpha_s_MZ':
            sig_mt_other = math.hypot(sig_mt_other, 0.5 * abs(rp['obs']['m_t_pole'] - rm['obs']['m_t_pole']))
        for k in sp_zs:
            sp_zs[k] = math.hypot(sp_zs[k], 0.5 * abs(rp['obs'][k] - rm['obs'][k]))

    sig_mt_th = math.hypot(abs(zs_2L['obs']['m_t_pole'] - zs['obs']['m_t_pole']),
                           abs(zs_3Ly['obs']['m_t_pole'] - zs['obs']['m_t_pole']))
    print(f"  Zero-scale M_t(pole) = {zs['obs']['m_t_pole']:.4f} +- {sp_zs['m_t_pole']:.4f} (exp) +- {sig_mt_th:.4f} (th) GeV "
          f"vs PDG 172.60 +- 0.27 (z_exp={(zs['obs']['m_t_pole']-172.60)/0.27:+.2f}, z_comb={(zs['obs']['m_t_pole']-172.60)/math.hypot(0.27, sp_zs['m_t_pole']):+.2f})")

    # Inverse check: fix M_t = 172.60 +- 0.27 -> predict alpha_s(M_Z)
    def mt_of_as(as_val, three_loop=True, c_g3y2=0.0):
        ov = dict(base_ovr_zs)
        ov['alpha_s_MZ'] = as_val
        return zero_scale_solve(pdg, B0s, Msss, ts, e8_ph, C_CELL, ov, three_loop, c_g3y2, False, True)['obs']['m_t_pole']

    as_pred = _secant_root(lambda a: mt_of_as(a) - 172.60, 0.1180, 0.0005, 0.110, 0.126, 1e-6)
    dmt_das = (mt_of_as(as_pred + 5e-4) - mt_of_as(as_pred - 5e-4)) / 1e-3
    sig_as_mt = 0.27 / abs(dmt_das)
    sig_as_other = sig_mt_other / abs(dmt_das)
    sig_as_tot = math.hypot(sig_as_mt, sig_as_other)
    as_2L = _secant_root(lambda a: mt_of_as(a, False) - 172.60, as_pred, 0.0005, 0.110, 0.126, 1e-6)
    as_3Ly = _secant_root(lambda a: mt_of_as(a, True, C_G3Y2) - 172.60, as_pred, 0.0005, 0.110, 0.126, 1e-6)
    sig_as_th = math.hypot(abs(as_2L - as_pred), abs(as_3Ly - as_pred))
    z_as_exp = (as_pred - 0.1180) / 0.0009
    z_as_cmb = (as_pred - 0.1180) / math.hypot(0.0009, sig_as_tot)
    print(f"  Inverse alpha_s(M_Z) = {as_pred:.5f} +- {sig_as_tot:.5f} (exp) +- {sig_as_th:.5f} (th) "
          f"vs PDG 0.1180 +- 0.0009 (z_exp={z_as_exp:+.2f}s, z_comb={z_as_cmb:+.2f}s)")

    # 37-obs scorecard comparison: mu_lock vs 10^16 vs mu_{3/5}
    bnd_pdg = build_mt_boundary(pdg)
    res_1e16 = eval_at_scale(pdg, bnd_pdg, B0s, Msss, ts, e8_ph, mu=1e16, three_loop=True)
    res_mu35 = eval_at_scale(pdg, bnd_pdg, B0s, Msss, ts, e8_ph, mu=10.0 ** lnom['35'], three_loop=True)
    # Build scorecard rows for mu_lock (using zs['obs']), 10^16, mu_{3/5}
    rows_zs = build_37_tally(pdg, dict(obs=zs['obs']), sp_zs)
    rows_16 = build_37_tally(pdg, res_1e16, sp_zs)
    rows_35 = build_37_tally(pdg, res_mu35, sp_zs)
    def counts(rows):
        return ([sum(1 for r in rows if abs(r['z_exp']) <= k) for k in (1, 2, 3)],
                [sum(1 for r in rows if abs(r['z_comb']) <= k) for k in (1, 2, 3)])
    c_zs, c_16, c_35 = counts(rows_zs), counts(rows_16), counts(rows_35)
    print(f"\n  37-obs PDG26 tally:")
    print(f"    mu_lock (zero-scale): z_exp <=1/2/3s: {c_zs[0][0]}/37, {c_zs[0][1]}/37, {c_zs[0][2]}/37 | z_comb: {c_zs[1][0]}/37, {c_zs[1][1]}/37, {c_zs[1][2]}/37")
    print(f"    mu_{{3/5}} (M_t-fixed): z_exp <=1/2/3s: {c_35[0][0]}/37, {c_35[0][1]}/37, {c_35[0][2]}/37 | z_comb: {c_35[1][0]}/37, {c_35[1][1]}/37, {c_35[1][2]}/37")
    print(f"    10^16   (M_t-fixed): z_exp <=1/2/3s: {c_16[0][0]}/37, {c_16[0][1]}/37, {c_16[0][2]}/37 | z_comb: {c_16[1][0]}/37, {c_16[1][1]}/37, {c_16[1][2]}/37")
    print("  All 37 PDG 2026 observables (true zero-scale mu_lock):")
    for r in rows_zs:
        print(f"    {r['name']:18s}: pred={r['pred']:10.5g} +- {r['sp']:<8.3g} | PDG={r['pdg']:10.5g} ({r['err_pct']:+6.2f}%, z_e={r['z_exp']:+6.2f}, z_c={r['z_comb']:+6.2f})")
    print(f"    gamma_CKM(deg)    : pred={zs['obs']['gamma_deg']:.3f} +- {sp_zs['gamma_deg']:.4f} | PDG=66.4+2.7-2.8")
    print(f"    nu masses (meV)   : m1={zs['obs']['nu_m1_meV']:.4f}, m2={zs['obs']['nu_m2_meV']:.4f}, m3={zs['obs']['nu_m3_meV']:.4f}, sum={zs['obs']['nu_sum_meV']:.4f} (DESI<64)")

    # --- PART C ---
    mu_lk, M2_lk, B_lk = zs['mu_lock'], zs['M2'], zs['B']
    g1l, g2l, g3l = zs['g_lock']
    a1l, a2l, a3l = g1l ** 2 / (4 * math.pi), g2l ** 2 / (4 * math.pi), g3l ** 2 / (4 * math.pi)
    vew_lk = 246.21967 / math.sqrt(2.0)
    m3_Mt_eV = math.sqrt(pdg['db']['nu_dm2_32_NO']['val'] / (1.0 - (zs['m_raw_Mt'][1] / zs['m_raw_Mt'][2]) ** 2))
    m3_lk_eV = m3_Mt_eV * zs['m3_rge']
    Mss_lk = ((0.6 * vew_lk) ** 2) * math.sqrt(zs['evn'][2]) * 1e9 / m3_lk_eV
    Mss_ref = 2.093e14
    combos = [
        ('mu_lock / M_2', mu_lk / M2_lk),
        ('mu_lock / B', mu_lk / B_lk),
        ('mu_lock / B^2', mu_lk / (B_lk ** 2)),
        ('mu_lock / D(25)', mu_lk / nl.DIST[25]),
        ('mu_lock * alpha_2', mu_lk * a2l),
        ('mu_lock * alpha_3', mu_lk * a3l),
        ('mu_lock / (2*pi^2)', mu_lk / (2.0 * math.pi ** 2)),
        ('mu_lock*(3/5)/M_2', mu_lk * 0.6 / M2_lk),
        ('mu_lock / rho^13', mu_lk / (RHO ** 13)),
        ('mu_lock / rho^14', mu_lk / (RHO ** 14)),
    ]
    print(f"\n=== PART C.1: M_ss^eff = {Mss_ref:.3e} GeV (exact @ mu_lock: {Mss_lk:.4e} GeV) ===")
    for nm, val in sorted(combos, key=lambda kv: abs(kv[1] / Mss_ref - 1.0)):
        print(f"  {nm:20s} = {val:11.4e} GeV | ratio/M_ss^eff = {val/Mss_ref:7.4f} | miss = {(val/Mss_ref-1)*100:+7.2f}% (vs exact lk: {(val/Mss_lk-1)*100:+7.2f}%)")

    vH = 246.21967
    ln_mc_v, ln_ml_v = math.log(M_cell / vH), math.log(mu_lk / vH)
    a1_z = (5 / 3) * (1 / 127.961) / (1 - 0.23122)
    a2_z = (1 / 127.961) / 0.23122
    a3_z = 0.1180
    d_full = lambda m: math.prod(nl._salem(j) for j in range(13, m + 1))
    ew_refs = [
        ('2*pi/a1(mu_lock)', 2 * math.pi / a1l), ('2*pi/a2(mu_lock)', 2 * math.pi / a2l), ('2*pi/a3(mu_lock)', 2 * math.pi / a3l),
        ('2*pi/a1(MZ)', 2 * math.pi / a1_z), ('2*pi/a2(MZ)', 2 * math.pi / a2_z), ('2*pi/a3(MZ)', 2 * math.pi / a3_z),
        ('D(25)', nl.DIST[25]), ('D(26)', d_full(26)), ('D(24)', d_full(24)), ('D(18)', nl.DIST[18]),
        ('rho^12', RHO ** 12), ('rho^13', RHO ** 13), ('2*rho^12', 2 * RHO ** 12),
    ]
    print(f"\n=== PART C.2: EW HIERARCHY ln(M_cell/v_H) = {ln_mc_v:.5f} | ln(mu_lock/v_H) = {ln_ml_v:.5f} ===")
    for lbl, target in [('ln(M_cell/v_H)', ln_mc_v), ('ln(mu_lock/v_H)', ln_ml_v)]:
        best = sorted([(abs(v / target - 1.0), nm, v, (v / target - 1.0) * 100.0) for nm, v in ew_refs])[:4]
        print(f"  {lbl:16s}: " + " | ".join(f"{nm}={v:.3f} ({m:+.2f}%)" for _, nm, v, m in best))

    out = dict(
        elapsed_s=round(time.time() - t0, 3),
        part_a=dict(G0=G0_WATSON, c_cell=C_CELL, M_cell=M_cell,
                    scales={k: dict(log10=lnom[k], sig_exp=sig_exp[k], sig_th=sig_th[k], sig_tot=sig_tot[k],
                                    mu=10 ** lnom[k], lam_tree_shift=llam[k] - lbase[k]) for k in lnom},
                    z_pulls=z_table),
        part_b=dict(mu_lock=zs['mu_lock'], sig_mulock=sig_mulock, mt_pred=zs['obs']['m_t_pole'],
                    sig_mt_exp=sp_zs['m_t_pole'], sig_mt_th=sig_mt_th,
                    as_pred=as_pred, sig_as_exp=sig_as_tot, sig_as_th=sig_as_th,
                    z_as_exp=z_as_exp, z_as_cmb=z_as_cmb,
                    obs_zs=zs['obs'], sp_zs=sp_zs,
                    tallies=dict(mu_lock=c_zs, mu_35=c_35, mu_1e16=c_16)),
        part_c=dict(Mss_ref=Mss_ref, Mss_lk=Mss_lk,
                    combos={nm: dict(val=val, miss_pct=(val / Mss_ref - 1) * 100) for nm, val in combos},
                    ln_Mcell_vH=ln_mc_v, ln_mulock_vH=ln_ml_v),
    )
    with open(os.path.join(HERE, 'results.json'), 'w') as f:
        json.dump(out, f, indent=2)
    print(f"\nSaved results.json | Runtime: {time.time() - t0:.2f}s")


if __name__ == '__main__':
    main()

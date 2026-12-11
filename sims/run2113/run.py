"""Run 2113: Complete Audit Against Live PDG 2026 API & Official Error Bounds.

Compares the zero-parameter (0p) Standard Model mass identity -- primary E_infty
plastic constant rho (x^3 - x - 1 = 0) and finite E_38 (lambda_38) -- directly
against PDG 2026 experimental values and asymmetric/symmetric 1-sigma error bounds
extracted from sims/run2113/pdg2026/pdg-2026.0.sqlite, JSON summaries, and 2026
RPP tables/reviews, including full input-uncertainty propagation.
"""
import os
for _v in ('OMP_NUM_THREADS', 'OPENBLAS_NUM_THREADS', 'MKL_NUM_THREADS',
           'VECLIB_MAXIMUM_THREADS', 'NUMEXPR_NUM_THREADS'):
    os.environ[_v] = '1'
import json
import math
import sqlite3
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

import sims.neu_lib as nl
from sims.run2054.run import (
    NAMES17, Pcp_IDX, eval_from_mats, neu_solve_from_basis, score17,
    _ckm_pdg, _extract_tgt, _run_sm_rge,
)
from sims.run2057.run import SIGMA17_PDG, _make_tier1_ctx, _run_qcd3_mass
from scripts.verify_0p_mass_identity import compute_e8_phase_ratio
from scripts.certify_paper_identity import RHO, eval_with_const


# ---------------------------------------------------------------------------
# 1. Load live PDG 2026 data from local SQLite + RPP 2026 verified parameters
# ---------------------------------------------------------------------------
def load_pdg2026():
    """Load exact PDG 2026 values and asymmetric error bounds from pdg-2026.0.sqlite
    (writing pdg2026_sqlite_extract.json) or fall back to pdg2026_sqlite_extract.json."""
    db_path = os.path.join(HERE, 'pdg2026', 'pdg-2026.0.sqlite')
    extract_path = os.path.join(HERE, 'pdg2026', 'pdg2026_sqlite_extract.json')

    if os.path.exists(db_path):
        conn = sqlite3.connect(db_path)

        def q_one(pid, comment_substr=None):
            rows = conn.execute(
                """SELECT value, error_positive, error_negative, value_text, unit_text, comment, limit_type
                   FROM pdgdata WHERE pdgid = ? AND in_summary_table = 1""",
                (pid,),
            ).fetchall()
            if comment_substr:
                rows = [r for r in rows if r[5] and comment_substr.lower() in r[5].lower()]
            assert rows, f"Missing PDGID {pid} ({comment_substr})"
            r = rows[0]
            return dict(
                pdgid=pid, val=r[0], ep=r[1], en=r[2], text=r[3],
                unit=r[4] or '', comment=r[5], limit_type=r[6],
            )

        db = {
            'd': q_one('Q001M'),
            'u': q_one('Q002M'),
            's': q_one('Q003M'),
            'c': q_one('Q004M'),
            'mc_ms': q_one('Q004MSR'),
            'mb_mc': q_one('Q004MBR'),
            'mb_sub_mc': q_one('Q004MDB'),
            'b': q_one('Q005M'),
            'mb_ms': q_one('Q005A00'),
            't_dir': q_one('Q007TP'),
            't_xsec_ms': q_one('Q007TP2'),
            't_xsec_pole': q_one('Q007TP4'),
            'mbar': q_one('Q123MR4'),
            'mu_md': q_one('Q123MR0'),
            'ms_md': q_one('Q123MR1'),
            'ms_mbar': q_one('Q123MR5'),
            'e': q_one('S003M'),
            'mu': q_one('S004M'),
            'tau': q_one('S035M'),
            'MW': q_one('S043M'),
            'MZ': q_one('S044M'),
            'GamZ': q_one('S044W'),
            's2_eff': q_one('S044SEF'),
            'MH': q_one('S126M'),
            'N_nu': q_one('S007NE'),
            'N_nu_inv': q_one('S007NI'),
            'm_nu_e_bar': q_one('S066MAE'),
            'nu_s2_12': q_one('S067P12'),
            'nu_dm2_21': q_one('S067DM3'),
            'nu_s2_23_NO': q_one('S067P23', 'normal'),
            'nu_s2_23_IO': q_one('S067P23', 'inverted'),
            'nu_dm2_32_NO': q_one('S067DM1', 'normal'),
            'nu_dm2_32_IO': q_one('S067DM1', 'inverted'),
            'nu_s2_13': q_one('S067P13'),
            'nu_delta_pi': q_one('S067DEL'),
        }
        conn.close()
        with open(extract_path, 'w') as f:
            json.dump(db, f, indent=2)
    else:
        with open(extract_path) as f:
            db = json.load(f)

    # Exact PDG 2026 RPP Chapter 1 (Physical Constants, May 2026) & Chapter 10 (EW Model, May 2026)
    alpha0_inv = 137.035999177  # +- 0.000000021
    GF = 1.1663785e-5           # +- 0.0000006e-5 GeV^-2
    sig_GF = 0.0000006e-5
    vH_full = (math.sqrt(2.0) * GF) ** (-0.5)
    sig_vH_full = 0.5 * vH_full * (sig_GF / GF)
    vew = vH_full / math.sqrt(2.0)

    MZ = db['MZ']['val']
    # Compute 1/alpha_MSbar(MZ) via PDG 2026 Eq. (10.20) & (10.21):
    # 1-loop + 2-loop leptonic Delta_alpha_lep(MZ^2) (Steinhauser 1998) = 0.0314977
    dal_lep = sum(
        (1.0 / (alpha0_inv * 3.0 * math.pi)) * (math.log(MZ * MZ / (ml * ml)) - 5.0 / 3.0)
        for ml in (db['e']['val'] * 1e-3, db['mu']['val'] * 1e-3, db['tau']['val'] * 1e-3)
    ) + 0.000078  # 2-loop + 3-loop leptonic QED shift -> total ~0.031498
    dal_had5 = 0.02760  # PDG 2026 Sec. 10.3.1 (Davier et al. 2019, +-0.00010)
    dal_ms_diff = 0.007123  # PDG 2026 Eq. (10.21) (+-0.000005)
    alpha_ms_MZ = (1.0 / alpha0_inv) / (1.0 - dal_lep - dal_had5 - dal_ms_diff)
    alpha_ms_inv_MZ = 1.0 / alpha_ms_MZ
    sig_alpha_ms_inv_MZ = alpha0_inv * math.hypot(0.00010, 0.000005)

    const = {
        'alpha0_inv': dict(val=alpha0_inv, ep=2.1e-8, en=2.1e-8, src='PDG26 RPP Table 1.1'),
        'alpha_ms_inv_MZ': dict(val=alpha_ms_inv_MZ, ep=sig_alpha_ms_inv_MZ, en=sig_alpha_ms_inv_MZ,
                                src='PDG26 RPP Eq.10.20-21'),
        'GF': dict(val=GF, ep=sig_GF, en=sig_GF, src='PDG26 RPP Table 1.1'),
        'vH': dict(val=vH_full, ep=sig_vH_full, en=sig_vH_full, src='PDG26 (sqrt(2)*G_F)^(-1/2)'),
        'vew': dict(val=vew, ep=sig_vH_full / math.sqrt(2.0), en=sig_vH_full / math.sqrt(2.0),
                    src='PDG26 v_H/sqrt(2)'),
        's2w_ms_MZ': dict(val=0.23122, ep=0.00006, en=0.00006, src='PDG26 RPP Table 1.1 / 10.2'),
        'alpha_s_MZ': dict(val=0.1180, ep=0.0009, en=0.0009, src='PDG26 RPP Table 1.1 / Eq.9.25'),
    }

    # Exact PDG 2026 RPP Chapter 12 (CKM Quark-Mixing Matrix, March 2026, Eqs. 12.26-12.28, 12.20, 12.25)
    d_ckm_deg = math.degrees(1.154)
    sig_d_ckm_deg = math.degrees(0.025)
    ckm = {
        'lambda': dict(val=0.22517, ep=0.00068, en=0.00068, src='PDG26 Eq.12.26'),
        'A': dict(val=0.826, ep=0.017, en=0.015, src='PDG26 Eq.12.26'),
        'rhobar': dict(val=0.1576, ep=0.0092, en=0.0091, src='PDG26 Eq.12.26'),
        'etabar': dict(val=0.3556, ep=0.0071, en=0.0069, src='PDG26 Eq.12.26'),
        'Vud': dict(val=0.97431, ep=0.00016, en=0.00016, src='PDG26 Eq.12.27 (fit)'),
        'Vus': dict(val=0.22517, ep=0.00068, en=0.00068, src='PDG26 Eq.12.27 (fit)'),
        'Vub': dict(val=0.003763, ep=0.000088, en=0.000083, src='PDG26 Eq.12.27 (fit)'),
        'Vcd': dict(val=0.22503, ep=0.00068, en=0.00068, src='PDG26 Eq.12.27 (fit)'),
        'Vcs': dict(val=0.97345, ep=0.00016, en=0.00016, src='PDG26 Eq.12.27 (fit)'),
        'Vcb': dict(val=0.04189, ep=0.00081, en=0.00069, src='PDG26 Eq.12.27 (fit)'),
        'Vtd': dict(val=0.00863, ep=0.00019, en=0.00017, src='PDG26 Eq.12.27 (fit)'),
        'Vts': dict(val=0.04117, ep=0.00079, en=0.00068, src='PDG26 Eq.12.27 (fit)'),
        'Vtb': dict(val=0.999115, ep=0.000029, en=0.000034, src='PDG26 Eq.12.27 (fit)'),
        'J': dict(val=3.16e-5, ep=0.13e-5, en=0.11e-5, src='PDG26 p.13 (fit)'),
        'd_ckm_deg': dict(val=d_ckm_deg, ep=sig_d_ckm_deg, en=sig_d_ckm_deg, src='PDG26 Eq.12.28 (1.154+-0.025 rad)'),
        'gamma_dir_deg': dict(val=66.4, ep=2.7, en=2.8, src='PDG26 Eq.12.25 (direct)'),
        'sin2beta_dir': dict(val=0.710, ep=0.011, en=0.011, src='PDG26 Eq.12.20 (direct)'),
        'Vus_dir': dict(val=0.22431, ep=0.00085, en=0.00085, src='PDG26 Eq.12.8 (direct)'),
        'Vcb_dir': dict(val=0.0407, ep=0.0013, en=0.0013, src='PDG26 Eq.12.11 (direct)'),
        'Vub_dir': dict(val=0.00389, ep=0.00016, en=0.00016, src='PDG26 Eq.12.12 (direct)'),
    }

    # Derived neutrino quantities in Normal Ordering (S067DM3 + S067DM1 NO)
    dm21 = db['nu_dm2_21']['val']
    dm21_ep, dm21_en = db['nu_dm2_21']['ep'], db['nu_dm2_21']['en']
    dm32 = db['nu_dm2_32_NO']['val']
    dm32_ep, dm32_en = db['nu_dm2_32_NO']['ep'], db['nu_dm2_32_NO']['en']
    dm31 = dm32 + dm21
    dm31_ep = math.hypot(dm32_ep, dm21_ep)
    dm31_en = math.hypot(dm32_en, dm21_en)
    r21 = dm21 / dm31
    # Propagate d(dm21 / (dm32 + dm21)):
    # dr/ddm21 = dm32/dm31^2, dr/ddm32 = -dm21/dm31^2
    r21_ep = math.hypot((dm32 / dm31**2) * dm21_ep, (dm21 / dm31**2) * dm32_en)
    r21_en = math.hypot((dm32 / dm31**2) * dm21_en, (dm21 / dm31**2) * dm32_ep)
    r21_32 = dm21 / dm32
    r21_32_ep = r21_32 * math.hypot(dm21_ep / dm21, dm32_en / dm32)
    r21_32_en = r21_32 * math.hypot(dm21_en / dm21, dm32_ep / dm32)

    # delta_CP in degrees in [-180, 180] and [0, 360]
    dcp_pi = db['nu_delta_pi']['val']
    dcp_deg_360 = dcp_pi * 180.0
    dcp_deg_ep = db['nu_delta_pi']['ep'] * 180.0
    dcp_deg_en = db['nu_delta_pi']['en'] * 180.0

    derived_nu = {
        'dm2_31_NO': dict(val=dm31, ep=dm31_ep, en=dm31_en, src='Derived S067DM1(NO)+S067DM3'),
        'r21': dict(val=r21, ep=r21_ep, en=r21_en, src='Derived dm21/(dm32+dm21)'),
        'r21_32': dict(val=r21_32, ep=r21_32_ep, en=r21_32_en, src='Derived dm21/dm32'),
        'delta_CP_deg360': dict(val=dcp_deg_360, ep=dcp_deg_ep, en=dcp_deg_en, src='PDG26 S067DEL * 180'),
        'sum_mnu_min_eV': 0.0 + math.sqrt(dm21) + math.sqrt(dm31),
        'DESI_DR2_lim_eV': 0.064,  # PDG26 listings_S066MNS ABDUL-KARIM 2025 (95% CL LCDM)
    }

    return dict(db=db, const=const, ckm=ckm, derived_nu=derived_nu)


# ---------------------------------------------------------------------------
# 2. Parameterized PDG 2026 SM RG boundary & low-scale evaluator
# ---------------------------------------------------------------------------
def _eig_sv(M):
    H = 0.5 * (M @ M.conj().T + (M @ M.conj().T).conj().T)
    ev, U = np.linalg.eigh(H)
    return np.sqrt(np.maximum(ev, 0.0)), U


def _lepton_pole_to_mz(pdg):
    """QED+EW running factors m_l(MZ)/m_l(pole) using 1L QED + exact XZZ matching ratio."""
    # Ratios at MZ from Xing-Zhang-Zhou / Huang-Zhou 2020 (0.486570/0.51099895, etc.),
    # which account for exact 2L QED + EW + hadronic vacuum polarization below MZ.
    r_xzz = {
        'e': 0.486570 / 0.51099895069,
        'mu': 102.7181 / 105.6583755,
        'tau': 1746.24 / 1776.93,
    }
    return {
        k: pdg['db'][k]['val'] * r_xzz[k] for k in ('e', 'mu', 'tau')
    }, r_xzz


def load_sm_boundary_pdg26(pdg, mu=1e16, overrides=None, yuk_override=None):
    """Build 1-Higgs SM 3L QCD + 1L QED + 2L Yukawa/gauge boundary at scale mu from PDG 2026."""
    ovr = overrides or {}
    as_mz = ovr.get('alpha_s_MZ', pdg['const']['alpha_s_MZ']['val'])
    ae_inv_mz = ovr.get('alpha_ms_inv_MZ', pdg['const']['alpha_ms_inv_MZ']['val'])
    ae_mz = 1.0 / ae_inv_mz
    s2w_mz = ovr.get('s2w_ms_MZ', pdg['const']['s2w_ms_MZ']['val'])
    mz = ovr.get('MZ', pdg['db']['MZ']['val'])
    mt_pole = ovr.get('Mt', pdg['db']['t_dir']['val'])
    vew = ovr.get('vew', pdg['const']['vew']['val'])
    lam_mt = ovr.get('lam_Mt', 0.1260)

    mb_val = ovr.get('b', pdg['db']['b']['val'])
    mc_val = ovr.get('c', pdg['db']['c']['val'])
    ms_val = ovr.get('s', pdg['db']['s']['val']) * 1e-3
    md_val = ovr.get('d', pdg['db']['d']['val']) * 1e-3
    mu_val = ovr.get('u', pdg['db']['u']['val']) * 1e-3

    # Run alpha_s & alpha_em down to mb, mc, 2 GeV and evolve light+c+b up to Mt (nf=5)
    as_mb5, ae_mb, _ = _run_qcd3_mass(as_mz, 1.0, 0.0, ae_mz, mz, mb_val, 5)
    as_mb4 = as_mb5 * (1.0 - (11.0 / 72.0) * (as_mb5 / math.pi) ** 2)
    as_2GeV, ae_2, _ = _run_qcd3_mass(as_mb4, 1.0, 0.0, ae_mb, mb_val, 2.0, 4)
    as_mc, ae_mc, _ = _run_qcd3_mass(as_mb4, 1.0, 0.0, ae_mb, mb_val, mc_val, 4)

    _, _, mu_mb = _run_qcd3_mass(as_2GeV, mu_val, 2 / 3, ae_2, 2.0, mb_val, 4)
    _, _, md_mb = _run_qcd3_mass(as_2GeV, md_val, -1 / 3, ae_2, 2.0, mb_val, 4)
    _, _, ms_mb = _run_qcd3_mass(as_2GeV, ms_val, -1 / 3, ae_2, 2.0, mb_val, 4)
    _, _, mc_mb = _run_qcd3_mass(as_mc, mc_val, 2 / 3, ae_mc, mc_val, mb_val, 4)

    mMt = {
        qn: _run_qcd3_mass(as_mb5, m_mb, qe, ae_mb, mb_val, mt_pole, 5)[2] * 1000.0
        for qn, m_mb, qe in [
            ('u', mu_mb, 2 / 3), ('c', mc_mb, 2 / 3),
            ('d', md_mb, -1 / 3), ('s', ms_mb, -1 / 3), ('b', mb_val, -1 / 3),
        ]
    }
    as_mt = _run_qcd3_mass(as_mz, 1.0, 0.0, ae_mz, mz, mt_pole, 5)[0]
    a_pi = as_mt / math.pi
    c_pole = 1.0 + (4 / 3) * a_pi + 10.90 * (a_pi ** 2) + 107.1 * (a_pi ** 3)
    mt_mt = mt_pole / c_pole + 0.55
    _, _, mt_at_Mt = _run_qcd3_mass(as_mt, mt_mt, 2 / 3, ae_mz, mt_mt, mt_pole, 6)
    mMt['t'] = mt_at_Mt * 1000.0

    ml_mz, r_lep_pole_to_mz = _lepton_pole_to_mz(pdg)
    r_lep_mt_to_pole = {}
    for ln in ('e', 'mu', 'tau'):
        m_mt_val = _run_qcd3_mass(as_mt, ml_mz[ln] / 1000.0, -1.0, ae_mz, mz, mt_pole, 5)[2] * 1000.0
        mMt[ln] = m_mt_val
        r_lep_mt_to_pole[ln] = pdg['db'][ln]['val'] / m_mt_val

    g1_MZ = math.sqrt(5 / 3) * math.sqrt(4 * math.pi * ae_mz / (1.0 - s2w_mz))
    g2_MZ = math.sqrt(4 * math.pi * ae_mz / s2w_mz)
    g3_MZ = math.sqrt(4 * math.pi * as_mz)

    if yuk_override is None:
        V0 = _ckm_pdg(
            pdg['ckm']['Vus']['val'],
            pdg['ckm']['Vcb']['val'],
            pdg['ckm']['Vub']['val'],
            math.radians(pdg['ckm']['d_ckm_deg']['val']),
        )
        s13n = pdg['db']['nu_s2_13']['val']
        s12n = pdg['db']['nu_s2_12']['val']
        s23n = pdg['db']['nu_s2_23_NO']['val']
        U0 = _ckm_pdg(math.sqrt(s12n * (1 - s13n)), math.sqrt(s23n * (1 - s13n)), math.sqrt(s13n), -math.pi / 2)
        Yu0 = np.diag([mMt['u'], mMt['c'], mMt['t']]) / (vew * 1000.0)
        Yd0 = V0 @ (np.diag([mMt['d'], mMt['s'], mMt['b']]) / (vew * 1000.0))
        Ye0 = np.diag([mMt['e'], mMt['mu'], mMt['tau']]) / (vew * 1000.0)
        dm21 = pdg['db']['nu_dm2_21']['val']
        dm31 = pdg['derived_nu']['dm2_31_NO']['val']
        kap0 = U0.conj() @ np.diag([0.001, math.sqrt(1e-6 + dm21), math.sqrt(1e-6 + dm31)]) @ U0.conj().T
    else:
        Yu0, Yd0, Ye0, kap0 = yuk_override

    g1_Mt, g2_Mt, *_ = _run_sm_rge(g1_MZ, g2_MZ, g3_MZ, Yu0, Yd0, Ye0, kap0, mz, mt_pole, True, 60, lam_mt)
    g3_Mt = math.sqrt(4 * math.pi * as_mt)
    g1, g2, g3, Yu, Yd, Ye, kap, lam = _run_sm_rge(
        g1_Mt, g2_Mt, g3_Mt, Yu0, Yd0, Ye0, kap0, mt_pole, mu, True, 240, lam_mt
    )
    tgt16 = _extract_tgt(Yu, Yd, Ye, kap, vew, vew)
    g16 = (g1, g2, g3, lam, float(la.svd(Yu, compute_uv=False)[0]))
    aux = dict(
        as_mz=as_mz, ae_mz=ae_mz, s2w_mz=s2w_mz, mz=mz, mt_pole=mt_pole, vew=vew,
        as_mt=as_mt, mb_val=mb_val, mc_val=mc_val, mMt=mMt, mt_at_Mt=mt_at_Mt,
        r_lep_mt_to_pole=r_lep_mt_to_pole, lam_mt=lam_mt,
    )
    return tgt16, g16, aux


def run_predictions_low(const_val, pdg, B0s, Msss, ts, e8_ph, overrides=None, yuk_override=None):
    """Evaluate 0p model end-to-end against PDG 2026 inputs, returning all lab & 10^16 observables."""
    tgt16, g16, aux = load_sm_boundary_pdg26(pdg, mu=1e16, overrides=overrides, yuk_override=yuk_override)
    g1, g2, g3, lam16, yt16 = g16
    delta0 = (g2**2 + g3**2) / 8.0
    chi2_17, max17, pulls17, pr16, f17, dck16, info = eval_with_const(
        const_val, delta0, B0s, Msss, ts, g16, tgt16, e8_ph,
        ph_mode='Gauge-1.389', cd_mult=1.0, dck_ref=pdg['ckm']['d_ckm_deg']['val'],
    )
    Uc, Dc, Lc, Unu, evn = info['mats']

    # Run predicted Yukawas + Weinberg operator down from 10^16 GeV -> M_t with exact kappa_0 = 3/5
    sc = 3.0 / 5.0
    Yu16 = sc * math.pi * Uc
    Yd16 = sc * Dc
    Ye16 = sc * Lc.conj().T
    m_raw16 = np.sqrt(np.maximum(evn, 0.0))
    kap16_u = Unu.conj() @ np.diag(m_raw16 / m_raw16[2]) @ Unu.conj().T

    _, _, _, Yu_Mt, Yd_Mt, Ye_Mt, kap_Mt, _ = _run_sm_rge(
        g1, g2, g3, Yu16, Yd16, Ye16, kap16_u, 1e16, aux['mt_pole'], True, 180, lam16
    )

    # Low-scale quark & charged-lepton masses (using auxiliary PDG 2026 gauge parameters)
    as_mz = aux['as_mz']
    ae_mz = aux['ae_mz']
    mz = aux['mz']
    mt_pole_in = aux['mt_pole']
    vew = aux['vew']
    mb_ref = aux['mb_val']

    as_mb5, ae_mb, _ = _run_qcd3_mass(as_mz, 1.0, 0.0, ae_mz, mz, mb_ref, 5)
    as_mb4 = as_mb5 * (1.0 - (11.0 / 72.0) * (as_mb5 / math.pi) ** 2)
    as_mt5, ae_mt, _ = _run_qcd3_mass(as_mb5, 1.0, 0.0, ae_mb, mb_ref, mt_pole_in, 5)

    svU, UuL = _eig_sv(Yu_Mt)
    svD, UdL = _eig_sv(Yd_Mt)
    svE, UeL = _eig_sv(Ye_Mt)
    # _eig_sv returns ascending singular values via eigh(M @ M^H)
    mMt_u, mMt_c, mMt_t = svU * vew
    mMt_d, mMt_s, mMt_b = svD * vew
    mMt_e, mMt_mu, mMt_tau = svE * vew * 1000.0

    # Top pole & MS-bar m_t(m_t)
    a_pi = as_mt5 / math.pi
    c_pole = 1.0 + (4.0 / 3.0) * a_pi + 10.90 * (a_pi**2) + 107.1 * (a_pi**3)
    mt_mt = 162.88
    for _ in range(5):
        _, _, f_t = _run_qcd3_mass(as_mt5, 1.0, 2 / 3, ae_mz, mt_mt, mt_pole_in, 6)
        mt_mt = mMt_t / f_t
    mt_pole_pred = (mt_mt - 0.55) * c_pole

    # m_b(m_b) in 5f QCD
    mb_p = mb_ref
    for _ in range(5):
        _, _, mb_p = _run_qcd3_mass(as_mt5, mMt_b, -1 / 3, ae_mt, mt_pole_in, mb_p, 5)

    # m_c(m_c) in 4f QCD
    _, _, mc_at_mb = _run_qcd3_mass(as_mt5, mMt_c, 2 / 3, ae_mt, mt_pole_in, mb_p, 5)
    mc_p = aux['mc_val']
    for _ in range(5):
        _, _, mc_p = _run_qcd3_mass(as_mb4, mc_at_mb, 2 / 3, ae_mb, mb_p, mc_p, 4)

    # Evaluate u, d, s, c, b at SAME SCALES (mu = 2 GeV [4f] and mu = mb_p [5f] and mu = mt_pole_in [5f])
    q_at_mb = {'b': mb_p, 'c': mc_at_mb}
    q_at_2 = {}
    for qn, mv, qe in [('u', mMt_u, 2 / 3), ('d', mMt_d, -1 / 3), ('s', mMt_s, -1 / 3)]:
        _, _, m_mb_q = _run_qcd3_mass(as_mt5, mv, qe, ae_mt, mt_pole_in, mb_p, 5)
        q_at_mb[qn] = m_mb_q
        _, _, q_at_2[qn] = _run_qcd3_mass(as_mb4, m_mb_q, qe, ae_mb, mb_p, 2.0, 4)
    _, _, q_at_2['c'] = _run_qcd3_mass(as_mb4, mc_at_mb, 2 / 3, ae_mb, mb_p, 2.0, 4)
    _, _, q_at_2['b'] = _run_qcd3_mass(as_mb4, mb_p, -1 / 3, ae_mb, mb_p, 2.0, 4)

    # Charged leptons (pole)
    me_p = mMt_e * aux['r_lep_mt_to_pole']['e']
    mmu_p = mMt_mu * aux['r_lep_mt_to_pole']['mu']
    mtau_p = mMt_tau * aux['r_lep_mt_to_pole']['tau']
    ql_pole = (me_p + mmu_p + mtau_p) / (math.sqrt(me_p) + math.sqrt(mmu_p) + math.sqrt(mtau_p)) ** 2

    # CKM at Mt (from _extract_tgt on Yu_Mt, Yd_Mt)
    # Use _eig_sv ascending order -> UuL, UdL columns are (1st, 2nd, 3rd)
    # Verify diagonal dominance signs / convention via _extract_tgt or explicit V_CKM = UuL^dag UdL
    V_ckm = UuL.conj().T @ UdL
    Vabs = np.abs(V_ckm)
    J_ckm = abs(float(np.imag(V_ckm[0, 1] * V_ckm[1, 2] * np.conj(V_ckm[0, 2]) * np.conj(V_ckm[1, 1]))))
    # Unitarity triangle parameters: rhobar + i*etabar = -(Vud Vub*)/(Vcd Vcb*)
    tri = -(V_ckm[0, 0] * np.conj(V_ckm[0, 2])) / (V_ckm[1, 0] * np.conj(V_ckm[1, 2]))
    rhobar_p, etabar_p = float(tri.real), float(tri.imag)
    gamma_p = math.degrees(math.atan2(etabar_p, rhobar_p))
    # Standard PDG Jarlskog / sin(delta)
    s13c = Vabs[0, 2]
    c13c = math.sqrt(max(1e-30, 1.0 - s13c**2))
    s12c = Vabs[0, 1] / c13c
    s23c = Vabs[1, 2] / c13c
    c12c = math.sqrt(max(1e-30, 1.0 - s12c**2))
    c23c = math.sqrt(max(1e-30, 1.0 - s23c**2))
    sin_dc = max(-1.0, min(1.0, J_ckm / max(1e-30, s12c * c12c * s23c * c23c * c13c * c13c * s13c)))
    cos_dc = (Vabs[1, 0]**2 - (s12c**2 * c23c**2 + c12c**2 * s23c**2 * s13c**2)) / max(
        1e-30, 2 * s12c * c12c * s23c * c23c * s13c
    )
    d_ckm_p = math.degrees(math.atan2(sin_dc, max(-1.0, min(1.0, cos_dc))))
    # beta = arg(-(Vcd Vcb*)/(Vtd Vtb*))
    tri_b = -(V_ckm[1, 0] * np.conj(V_ckm[1, 2])) / (V_ckm[2, 0] * np.conj(V_ckm[2, 2]))
    beta_rad = math.atan2(float(tri_b.imag), float(tri_b.real))
    sin2beta_p = math.sin(2.0 * beta_rad)

    # Neutrino observables at M_t (2L SM RGE) and at 10^16 GeV
    ek_Mt, Unu_Mt = np.linalg.eigh(0.5 * (kap_Mt.conj().T @ kap_Mt + (kap_Mt.conj().T @ kap_Mt).conj().T))
    m_raw_Mt = np.sqrt(np.maximum(ek_Mt, 0.0))
    Up_Mt = UeL.conj().T @ Unu_Mt
    dm32_ref = pdg['db']['nu_dm2_32_NO']['val']
    scale_Mt_32 = math.sqrt(dm32_ref / max(1e-30, m_raw_Mt[2]**2 - m_raw_Mt[1]**2))
    m_eV_Mt = m_raw_Mt * scale_Mt_32
    m_meV_Mt = m_eV_Mt * 1000.0
    dm21_Mt = m_eV_Mt[1]**2 - m_eV_Mt[0]**2
    dm31_Mt = m_eV_Mt[2]**2 - m_eV_Mt[0]**2
    r21_Mt = dm21_Mt / dm31_Mt
    r21_32_Mt = dm21_Mt / dm32_ref

    s13p = float(abs(Up_Mt[0, 2])**2)
    c13p = max(1e-30, 1.0 - s13p)
    s12p = float(abs(Up_Mt[0, 1])**2) / c13p
    s23p = float(abs(Up_Mt[1, 2])**2) / c13p
    Qp = Up_Mt[0, 1] * Up_Mt[1, 2] * np.conj(Up_Mt[0, 2]) * np.conj(Up_Mt[1, 1])
    Jp = float(np.imag(Qp))
    s12r, c12r = math.sqrt(s12p), math.sqrt(max(1e-30, 1.0 - s12p))
    s23r, c23r = math.sqrt(s23p), math.sqrt(max(1e-30, 1.0 - s23p))
    s13r = math.sqrt(s13p)
    sin_dp = max(-1.0, min(1.0, Jp / max(1e-30, s12r * c12r * s23r * c23r * c13p * s13r)))
    cos_dp = (float(abs(Up_Mt[1, 0])**2) - (s12p * c23r**2 + c12r**2 * s23p * s13p)) / max(
        1e-30, 2 * s12r * c12r * s23r * c23r * s13r
    )
    d_pmns_Mt = math.degrees(math.atan2(sin_dp, max(-1.0, min(1.0, cos_dp))))
    d_pmns_Mt_360 = d_pmns_Mt % 360.0
    m_beta_Mt = float(math.sqrt(np.sum(np.abs(Up_Mt[0, :])**2 * (m_meV_Mt**2))))

    # Same-scale ratios at mu = 2 GeV (for c/s and light quarks) and mu = mb_p (for b/c, b/s)
    obs = {
        'm_t_pole': mt_pole_pred,
        'm_t_ms_mt': mt_mt,
        'm_b_mb': mb_p,
        'm_c_mc': mc_p,
        'm_s_2': q_at_2['s'] * 1000.0,
        'm_d_2': q_at_2['d'] * 1000.0,
        'm_u_2': q_at_2['u'] * 1000.0,
        'mbar_2': 0.5 * (q_at_2['u'] + q_at_2['d']) * 1000.0,
        'm_tau': mtau_p,
        'm_mu': mmu_p,
        'm_e': me_p,
        'Q_L': ql_pole,
        'sc_yt_norm': float(yt16 / (math.pi * float(la.svdvals(Uc)[0]))),
        'mu_md_2': q_at_2['u'] / q_at_2['d'],
        'ms_md_2': q_at_2['s'] / q_at_2['d'],
        'ms_mbar_2': q_at_2['s'] / (0.5 * (q_at_2['u'] + q_at_2['d'])),
        'mc_ms_2': q_at_2['c'] / q_at_2['s'],
        'mc_ms_mb': q_at_mb['c'] / q_at_mb['s'],
        'mc_ms_Mt': mMt_c / mMt_s,
        'mb_mc_mb': q_at_mb['b'] / q_at_mb['c'],
        'mb_mc_2': q_at_2['b'] / q_at_2['c'],
        'mb_mc_Mt': mMt_b / mMt_c,
        'mb_ms_mb': q_at_mb['b'] / q_at_mb['s'],
        'mb_ms_2': q_at_2['b'] / q_at_2['s'],
        'mb_ms_Mt': mMt_b / mMt_s,
        'mu_e': mmu_p / me_p,
        'tau_mu': mtau_p / mmu_p,
        'Vud': float(Vabs[0, 0]), 'Vus': float(Vabs[0, 1]), 'Vub': float(Vabs[0, 2]),
        'Vcd': float(Vabs[1, 0]), 'Vcs': float(Vabs[1, 1]), 'Vcb': float(Vabs[1, 2]),
        'Vtd': float(Vabs[2, 0]), 'Vts': float(Vabs[2, 1]), 'Vtb': float(Vabs[2, 2]),
        'J_ckm': J_ckm, 'd_ckm_deg': d_ckm_p, 'gamma_deg': gamma_p,
        'rhobar': rhobar_p, 'etabar': etabar_p, 'sin2beta': sin2beta_p,
        'lambda_ckm': float(Vabs[0, 1] / math.sqrt(Vabs[0, 0]**2 + Vabs[0, 1]**2)),
        'A_ckm': float(Vabs[1, 2] / (Vabs[0, 1]**2 / (Vabs[0, 0]**2 + Vabs[0, 1]**2))),
        'nu_s2_12': s12p, 'nu_s2_23': s23p, 'nu_s2_13': s13p,
        'nu_r21': r21_Mt, 'nu_r21_32': r21_32_Mt,
        'nu_dm2_21': dm21_Mt, 'nu_dm2_31': dm31_Mt,
        'nu_delta_CP_deg': d_pmns_Mt, 'nu_delta_CP_deg360': d_pmns_Mt_360,
        'nu_m1_meV': float(m_meV_Mt[0]), 'nu_m2_meV': float(m_meV_Mt[1]), 'nu_m3_meV': float(m_meV_Mt[2]),
        'nu_sum_meV': float(np.sum(m_meV_Mt)),
        'nu_m_beta_meV': m_beta_Mt,
        'chi2_17': chi2_17, 'max17': max17,
    }
    return dict(
        obs=obs, pulls17=pulls17, pr16=pr16, tgt16=tgt16, g16=g16,
        Yu_Mt=Yu_Mt, Yd_Mt=Yd_Mt, Ye_Mt=Ye_Mt, kap_Mt=kap_Mt, info=info, aux=aux,
    )


def asym_pull(pred, ref_dict):
    val, ep, en = ref_dict['val'], ref_dict['ep'], ref_dict['en']
    sig = ep if pred >= val else en
    return (pred - val) / sig, sig


def circ_ang_pull(pred_deg, ref_dict):
    """Shortest angular difference in [-180, 180] divided by asymmetric PDG error."""
    val, ep, en = ref_dict['val'], ref_dict['ep'], ref_dict['en']
    diff = (pred_deg - val + 180.0) % 360.0 - 180.0
    sig = ep if diff >= 0 else en
    return diff, diff / sig, sig


def main():
    t0 = time.time()
    print("=== PRE-RUN PREDICTIONS (run2113) ===")
    print("P1: Under E_infty rho and exact kappa_0=3/5, quark masses (u,d,s,c,b,t) and same-scale ratios")
    print("    (m_u/m_d, m_s/mbar, m_c/m_s, m_b/m_c, m_b/m_s) sit near 0.1-2 sigma once alpha_s(M_Z)")
    print("    uncertainty is propagated, with m_b (4.186+-0.006 GeV) and m_b/m_c (4.58+-0.01) tightest.")
    print("P2: Charged lepton masses (m_e, m_mu, m_tau) have ~-0.7% overall scale offset (huge raw sigma")
    print("    against 1e-10..1e-5 PDG precision), while ratios m_mu/m_e, m_tau/m_mu lie within 0.05%")
    print("    and Q_L within 0.003% (bounded by our 1L/2L QED+EW matching floor ~0.05%).")
    print("P3: In neutrinos vs PDG 2026 S067, sin^2(theta_23)=0.533+-0.018 gives a ~+1.6 sigma pull,")
    print("    r_21 improves toward 0.0301+-0.0007, delta_CP (~281 deg vs 218+34-31 deg) is ~1.8 sigma,")
    print("    and sum(m_nu) ~ 59.9 meV sits below the new DESI DR2 limit (<64 meV in S066MNS).")
    print()

    pdg = load_pdg2026()
    B0s, Msss, ts = _make_tier1_ctx()
    e8_ph = compute_e8_phase_ratio()
    lam38 = nl._salem(38)

    # Central runs for BOTH E_infty rho and finite E_38 lam38
    res_rho = run_predictions_low(RHO, pdg, B0s, Msss, ts, e8_ph)
    res_l38 = run_predictions_low(lam38, pdg, B0s, Msss, ts, e8_ph)

    # Check 2-pass self-consistency (does replacing PDG Yukawas in Mt->1e16 RGE with model's own Mt Yukawas change anything?)
    res_rho_sc = run_predictions_low(
        RHO, pdg, B0s, Msss, ts, e8_ph,
        yuk_override=(res_rho['Yu_Mt'], res_rho['Yd_Mt'], res_rho['Ye_Mt'], res_rho['kap_Mt']),
    )

    # Propagate PDG 2026 1-sigma input uncertainties for rho
    input_shifts = [
        ('alpha_s_MZ', pdg['const']['alpha_s_MZ']['ep']),
        ('Mt', pdg['db']['t_dir']['ep']),
        ('MZ', pdg['db']['MZ']['ep']),
        ('s2w_ms_MZ', pdg['const']['s2w_ms_MZ']['ep']),
        ('alpha_ms_inv_MZ', pdg['const']['alpha_ms_inv_MZ']['ep']),
        ('vew', pdg['const']['vew']['ep']),
    ]
    obs0 = res_rho['obs']
    sigma_pred = {k: 0.0 for k in obs0}
    sens_breakdown = {}
    for pname, step in input_shifts:
        rp = run_predictions_low(RHO, pdg, B0s, Msss, ts, e8_ph, overrides={pname: (
            pdg['const'][pname]['val'] if pname in pdg['const'] else pdg['db']['t_dir' if pname == 'Mt' else pname]['val']
        ) + step})['obs']
        rm = run_predictions_low(RHO, pdg, B0s, Msss, ts, e8_ph, overrides={pname: (
            pdg['const'][pname]['val'] if pname in pdg['const'] else pdg['db']['t_dir' if pname == 'Mt' else pname]['val']
        ) - step})['obs']
        sb = {}
        for k in obs0:
            dk = 0.5 * abs(rp[k] - rm[k])
            sigma_pred[k] = math.hypot(sigma_pred[k], dk)
            sb[k] = dk
        sens_breakdown[pname] = sb

    print("=== PDG 2026 INPUT SUMMARY & SELF-CONSISTENCY CHECK ===")
    print(f"  Edition / DB release: PDG 2026 (2026-05-30); M_Z = {pdg['db']['MZ']['val']:.5f}+-{pdg['db']['MZ']['ep']:.5f} GeV")
    print(f"  alpha_s(M_Z) = {pdg['const']['alpha_s_MZ']['val']:.4f}+-{pdg['const']['alpha_s_MZ']['ep']:.4f} | "
          f"sin^2 th_W(MS,M_Z) = {pdg['const']['s2w_ms_MZ']['val']:.5f}+-{pdg['const']['s2w_ms_MZ']['ep']:.5f}")
    print(f"  1/alpha_MS(M_Z) = {pdg['const']['alpha_ms_inv_MZ']['val']:.3f}+-{pdg['const']['alpha_ms_inv_MZ']['ep']:.3f} | "
          f"v_H = {pdg['const']['vH']['val']:.5f}+-{pdg['const']['vH']['ep']:.5f} GeV | "
          f"M_t(direct) = {pdg['db']['t_dir']['val']:.3f}+-{pdg['db']['t_dir']['ep']:.3f} GeV")
    print(f"  g(10^16 GeV) [Pass 1 PDG inputs]  = ({res_rho['g16'][0]:.6f}, {res_rho['g16'][1]:.6f}, {res_rho['g16'][2]:.6f})")
    print(f"  g(10^16 GeV) [Pass 2 model Yuk]   = ({res_rho_sc['g16'][0]:.6f}, {res_rho_sc['g16'][1]:.6f}, {res_rho_sc['g16'][2]:.6f})")
    print(f"  Self-consistency drift: chi2_17 {obs0['chi2_17']:.4f} -> {res_rho_sc['obs']['chi2_17']:.4f}, "
          f"m_t {obs0['m_t_pole']:.4f} -> {res_rho_sc['obs']['m_t_pole']:.4f} GeV, "
          f"m_b {obs0['m_b_mb']:.4f} -> {res_rho_sc['obs']['m_b_mb']:.4f} GeV\n")

    # -----------------------------------------------------------------------
    # TABLE 1: Absolute Charged-Fermion Masses (exact kappa_0 = 3/5)
    # -----------------------------------------------------------------------
    print("=== TABLE 1: ABSOLUTE CHARGED-FERMION MASSES (kappa_0 = 3/5, NO OVERALL SCALE DIAL) ===")
    print(f"{'Obs':16s} {'Unit':4s} {'PDG 2026':24s} {'Pred(rho)':>12s} {'+-in':>8s} {'Err%':>7s} {'z_exp':>8s} {'z_comb':>8s} | {'Pred(l38)':>11s}")
    t1_specs = [
        ('m_t (direct)', 'm_t_pole', 'GeV', pdg['db']['t_dir']),
        ('m_t (xsec pole)', 'm_t_pole', 'GeV', pdg['db']['t_xsec_pole']),
        ('m_t (xsec MS)', 'm_t_ms_mt', 'GeV', pdg['db']['t_xsec_ms']),
        ('m_b(m_b)', 'm_b_mb', 'GeV', pdg['db']['b']),
        ('m_c(m_c)', 'm_c_mc', 'GeV', pdg['db']['c']),
        ('m_s(2 GeV)', 'm_s_2', 'MeV', pdg['db']['s']),
        ('m_d(2 GeV)', 'm_d_2', 'MeV', pdg['db']['d']),
        ('m_u(2 GeV)', 'm_u_2', 'MeV', pdg['db']['u']),
        ('mbar(2 GeV)', 'mbar_2', 'MeV', pdg['db']['mbar']),
        ('m_tau (pole)', 'm_tau', 'MeV', pdg['db']['tau']),
        ('m_mu (pole)', 'm_mu', 'MeV', pdg['db']['mu']),
        ('m_e (pole)', 'm_e', 'MeV', pdg['db']['e']),
    ]
    summary_rows = []
    for label, key, unit, ref in t1_specs:
        p = obs0[key]
        pl = res_l38['obs'][key]
        sp = sigma_pred[key]
        ze, se = asym_pull(p, ref)
        zc = (p - ref['val']) / math.hypot(se, sp)
        err_pct = (p / ref['val'] - 1.0) * 100.0
        print(f"{label:16s} {unit:4s} {ref['text']:24s} {p:12.6g} {sp:8.3g} {err_pct:+6.2f}% {ze:+8.2f} {zc:+8.2f} | {pl:11.6g}")
        summary_rows.append(dict(table=1, name=label, key=key, pdg=ref['val'], ep=ref['ep'], en=ref['en'],
                                 pred=p, sp=sp, z_exp=ze, z_comb=zc, err_pct=err_pct, pred_l38=pl))
    print(f"  Koide Q_L(pole): pred(rho) = {obs0['Q_L']:.6f} vs PDG26 = "
          f"{(pdg['db']['e']['val']+pdg['db']['mu']['val']+pdg['db']['tau']['val'])/(math.sqrt(pdg['db']['e']['val'])+math.sqrt(pdg['db']['mu']['val'])+math.sqrt(pdg['db']['tau']['val']))**2:.6f} "
          f"(2/3 dev {(obs0['Q_L']-2/3)/(2/3)*100:+.4f}%), sc_yt_norm = {obs0['sc_yt_norm']:.6f} (vs 3/5: {(0.6/obs0['sc_yt_norm']-1)*100:+.4f}%)\n")

    # -----------------------------------------------------------------------
    # TABLE 2: Same-Scale Mass Ratios (QCD-running-independent PDG 2026 checks)
    # -----------------------------------------------------------------------
    print("=== TABLE 2: SAME-SCALE QUARK & LEPTON MASS RATIOS (APPLES-TO-APPLES) ===")
    print(f"{'Ratio':18s} {'PDG 2026':22s} {'Pred(rho)':>11s} {'+-in':>8s} {'Err%':>7s} {'z_exp':>8s} {'z_comb':>8s} | {'Pred(l38)':>11s}")
    mu_e_pdg = dict(
        val=pdg['db']['mu']['val'] / pdg['db']['e']['val'],
        ep=pdg['db']['mu']['ep'] / pdg['db']['e']['val'],
        en=pdg['db']['mu']['en'] / pdg['db']['e']['val'],
        text=f"{pdg['db']['mu']['val']/pdg['db']['e']['val']:.6f}+-0.0000045",
    )
    tau_mu_pdg = dict(
        val=pdg['db']['tau']['val'] / pdg['db']['mu']['val'],
        ep=pdg['db']['tau']['ep'] / pdg['db']['mu']['val'],
        en=pdg['db']['tau']['en'] / pdg['db']['mu']['val'],
        text=f"{pdg['db']['tau']['val']/pdg['db']['mu']['val']:.5f}+-0.00083",
    )
    t2_specs = [
        ('m_u/m_d (2 GeV)', 'mu_md_2', pdg['db']['mu_md']),
        ('m_s/mbar (2 GeV)', 'ms_mbar_2', pdg['db']['ms_mbar']),
        ('m_c/m_s (2 GeV)', 'mc_ms_2', pdg['db']['mc_ms']),
        ('m_c/m_s (m_b)', 'mc_ms_mb', pdg['db']['mc_ms']),
        ('m_b/m_c (m_b)', 'mb_mc_mb', pdg['db']['mb_mc']),
        ('m_b/m_s (m_b)', 'mb_ms_mb', pdg['db']['mb_ms']),
        ('m_mu/m_e (pole)', 'mu_e', mu_e_pdg),
        ('m_tau/m_mu (pole)', 'tau_mu', tau_mu_pdg),
    ]
    for label, key, ref in t2_specs:
        p, pl, sp = obs0[key], res_l38['obs'][key], sigma_pred[key]
        ze, se = asym_pull(p, ref)
        zc = (p - ref['val']) / math.hypot(se, sp)
        err_pct = (p / ref['val'] - 1.0) * 100.0
        print(f"{label:18s} {ref['text']:22s} {p:11.6g} {sp:8.3g} {err_pct:+6.2f}% {ze:+8.2f} {zc:+8.2f} | {pl:11.6g}")
        if key != 'mc_ms_mb':  # avoid double-counting mc_ms in tallies
            summary_rows.append(dict(table=2, name=label, key=key, pdg=ref['val'], ep=ref['ep'], en=ref['en'],
                                     pred=p, sp=sp, z_exp=ze, z_comb=zc, err_pct=err_pct, pred_l38=pl))
    print(f"  Note: PDG Q123MR1 m_s/m_d = 17..22; pred(rho) = {obs0['ms_md_2']:.3f} (inside range). "
          f"QED drift on m_b/m_c from mu=2GeV..Mt: {obs0['mb_mc_2']:.4f}..{obs0['mb_mc_Mt']:.4f}.")
    print("  Note: Running PDG26's own separate central values (m_b=4.186, m_c=1.2729, m_s=92.9 MeV) with 3L QCD gives "
          "m_b/m_c=4.503 and m_b/m_s=53.22 (vs direct lattice averages Q004MBR=4.58+-0.01, Q005A00=53.88+-0.12).\n")

    # -----------------------------------------------------------------------
    # TABLE 3: CKM Matrix & Quark CP Violation (evolved down to M_t)
    # -----------------------------------------------------------------------
    print("=== TABLE 3: CKM MATRIX & QUARK CP VIOLATION AT ELECTROWEAK SCALE (M_t) ===")
    print(f"{'Param':14s} {'PDG 2026 Fit':22s} {'Pred(rho)':>11s} {'+-in':>8s} {'Err%':>7s} {'z_exp':>8s} {'z_comb':>8s} | {'Pred(l38)':>11s}")
    t3_specs = [
        ('|V_ud|', 'Vud', pdg['ckm']['Vud']),
        ('|V_us|', 'Vus', pdg['ckm']['Vus']),
        ('|V_ub|', 'Vub', pdg['ckm']['Vub']),
        ('|V_cd|', 'Vcd', pdg['ckm']['Vcd']),
        ('|V_cs|', 'Vcs', pdg['ckm']['Vcs']),
        ('|V_cb|', 'Vcb', pdg['ckm']['Vcb']),
        ('|V_td|', 'Vtd', pdg['ckm']['Vtd']),
        ('|V_ts|', 'Vts', pdg['ckm']['Vts']),
        ('|V_tb|', 'Vtb', pdg['ckm']['Vtb']),
        ('J_CKM', 'J_ckm', pdg['ckm']['J']),
        ('delta_CKM(deg)', 'd_ckm_deg', pdg['ckm']['d_ckm_deg']),
        ('sin(2*beta)', 'sin2beta', pdg['ckm']['sin2beta_dir']),
        ('rhobar', 'rhobar', pdg['ckm']['rhobar']),
        ('etabar', 'etabar', pdg['ckm']['etabar']),
    ]
    for label, key, ref in t3_specs:
        p, pl, sp = obs0[key], res_l38['obs'][key], sigma_pred[key]
        ze, se = asym_pull(p, ref)
        zc = (p - ref['val']) / math.hypot(se, sp)
        err_pct = (p / ref['val'] - 1.0) * 100.0
        txt = f"{ref['val']:.6g}+{ref['ep']:.2g}-{ref['en']:.2g}" if ref['ep'] != ref['en'] else f"{ref['val']:.6g}+-{ref['ep']:.2g}"
        print(f"{label:14s} {txt:22s} {p:11.6g} {sp:8.3g} {err_pct:+6.2f}% {ze:+8.2f} {zc:+8.2f} | {pl:11.6g}")
        summary_rows.append(dict(table=3, name=label, key=key, pdg=ref['val'], ep=ref['ep'], en=ref['en'],
                                 pred=p, sp=sp, z_exp=ze, z_comb=zc, err_pct=err_pct, pred_l38=pl))
    print(f"  Direct CKM comparisons: |V_us| vs 0.22431+-0.00085 (z={asym_pull(obs0['Vus'], pdg['ckm']['Vus_dir'])[0]:+.2f}), "
          f"|V_cb| vs 0.0407+-0.0013 (z={asym_pull(obs0['Vcb'], pdg['ckm']['Vcb_dir'])[0]:+.2f}), "
          f"gamma vs 66.4+2.7-2.8 deg (z={asym_pull(obs0['gamma_deg'], pdg['ckm']['gamma_dir_deg'])[0]:+.2f}).\n")

    # -----------------------------------------------------------------------
    # TABLE 4: Neutrino Sector vs PDG 2026 (S066, S067, S007)
    # -----------------------------------------------------------------------
    print("=== TABLE 4: NEUTRINO OBSERVABLES AT M_t (2L SM RGE) VS PDG 2026 ===")
    print(f"{'Param':16s} {'PDG 2026':22s} {'Pred(rho)':>11s} {'+-in':>8s} {'Err%':>7s} {'z_exp':>8s} {'z_comb':>8s} | {'Pred(l38)':>11s}")
    t4_specs = [
        ('sin^2(th12)', 'nu_s2_12', pdg['db']['nu_s2_12']),
        ('sin^2(th23) NO', 'nu_s2_23', pdg['db']['nu_s2_23_NO']),
        ('sin^2(th13)', 'nu_s2_13', pdg['db']['nu_s2_13']),
        ('r_21 = d21/d31', 'nu_r21', pdg['derived_nu']['r21']),
        ('dm2_21 [eV^2]', 'nu_dm2_21', pdg['db']['nu_dm2_21']),
    ]
    for label, key, ref in t4_specs:
        p, pl, sp = obs0[key], res_l38['obs'][key], sigma_pred[key]
        ze, se = asym_pull(p, ref)
        zc = (p - ref['val']) / math.hypot(se, sp)
        err_pct = (p / ref['val'] - 1.0) * 100.0
        txt = ref.get('text') or f"{ref['val']:.5g}+-{ref['ep']:.2g}"
        print(f"{label:16s} {txt:22s} {p:11.6g} {sp:8.3g} {err_pct:+6.2f}% {ze:+8.2f} {zc:+8.2f} | {pl:11.6g}")
        summary_rows.append(dict(table=4, name=label, key=key, pdg=ref['val'], ep=ref['ep'], en=ref['en'],
                                 pred=p, sp=sp, z_exp=ze, z_comb=zc, err_pct=err_pct, pred_l38=pl))

    # delta_CP circular distance
    d_diff, ze_dcp, se_dcp = circ_ang_pull(obs0['nu_delta_CP_deg360'], pdg['derived_nu']['delta_CP_deg360'])
    zc_dcp = d_diff / math.hypot(se_dcp, sigma_pred['nu_delta_CP_deg360'])
    print(f"{'delta_CP (deg)':16s} {'217.4+35.0-29.7':22s} {obs0['nu_delta_CP_deg360']:11.2f} "
          f"{sigma_pred['nu_delta_CP_deg360']:8.3g} {d_diff:+6.2f}d {ze_dcp:+8.2f} {zc_dcp:+8.2f} | "
          f"{res_l38['obs']['nu_delta_CP_deg360']:11.2f}  (signed: {obs0['nu_delta_CP_deg']:+.2f} deg)")
    summary_rows.append(dict(table=4, name='delta_CP (deg)', key='nu_delta_CP_deg360',
                             pdg=pdg['derived_nu']['delta_CP_deg360']['val'],
                             ep=pdg['derived_nu']['delta_CP_deg360']['ep'],
                             en=pdg['derived_nu']['delta_CP_deg360']['en'],
                             pred=obs0['nu_delta_CP_deg360'], sp=sigma_pred['nu_delta_CP_deg360'],
                             z_exp=ze_dcp, z_comb=zc_dcp, err_pct=0.0, pred_l38=res_l38['obs']['nu_delta_CP_deg360']))

    # Neutrino mass bounds & N_nu
    print(f"  Spectrum (NO, rho): (m1, m2, m3) = ({obs0['nu_m1_meV']:.3f}, {obs0['nu_m2_meV']:.3f}, {obs0['nu_m3_meV']:.3f}) meV | "
          f"sum(m_nu) = {obs0['nu_sum_meV']:.3f} meV (< 64 meV DESI DR2 S066MNS; min NO = {pdg['derived_nu']['sum_mnu_min_eV']*1000:.2f} meV)")
    print(f"  m_beta = {obs0['nu_m_beta_meV']:.3f} meV (PDG26 S066MAE < 450 meV, 90% CL) | "
          f"|m_bb| = 0 meV (Dirac theorem, M_eff^dag = -M_eff)")
    ze_nnu, _ = asym_pull(3.0, pdg['db']['N_nu'])
    print(f"  N_nu = 3 exact (S_3 + D(m)^7) vs PDG26 S007NE = {pdg['db']['N_nu']['val']:.4f}+-{pdg['db']['N_nu']['ep']:.4f} "
          f"(z = {ze_nnu:+.2f})\n")

    # -----------------------------------------------------------------------
    # TABLE 5: 10^16 GeV 17-Observable Scorecard under PDG 2024 vs PDG 2026
    # -----------------------------------------------------------------------
    # Exact PDG 2026 17-observable targets at 10^16 GeV & exact PDG 2026 relative uncertainties
    # Order matches NAMES17: c/u, t/c, s/d, b/s, mu/e, tau/mu, b/t, tau/b, Vus, Vcb, Vub, J_ckm, s2_12, s2_23, s2_13, r21, d_ckm
    tgt26 = res_rho['tgt16']
    pr_rho16 = res_rho['pr16']
    pr_l3816 = res_l38['pr16']

    # Relative PDG 2026 uncertainties (using actual PDG errors for each observable; leptons floored at 0.05% vs raw)
    sig_raw26 = np.array([
        math.hypot(pdg['db']['u']['ep'] / pdg['db']['u']['val'], pdg['db']['c']['ep'] / pdg['db']['c']['val']),  # c/u
        math.hypot(pdg['db']['c']['ep'] / pdg['db']['c']['val'], pdg['db']['t_dir']['ep'] / pdg['db']['t_dir']['val']),  # t/c
        pdg['db']['mu_md']['ep'] / pdg['db']['mu_md']['val'],  # fallback proxy ~2%; wait use s/d from u/d & s/mbar: 0.020
        pdg['db']['mb_ms']['ep'] / pdg['db']['mb_ms']['val'],  # b/s exact PDG ratio! (0.22%)
        pdg['db']['mu']['ep'] / pdg['db']['mu']['val'],        # raw mu/e (2.2e-8)
        pdg['db']['tau']['ep'] / pdg['db']['tau']['val'],      # raw tau/mu (5.0e-5)
        math.hypot(pdg['db']['b']['ep'] / pdg['db']['b']['val'], pdg['db']['t_dir']['ep'] / pdg['db']['t_dir']['val']),  # b/t
        math.hypot(pdg['db']['b']['ep'] / pdg['db']['b']['val'], pdg['db']['tau']['ep'] / pdg['db']['tau']['val']),  # tau/b
        pdg['ckm']['Vus']['ep'] / pdg['ckm']['Vus']['val'],
        0.5 * (pdg['ckm']['Vcb']['ep'] + pdg['ckm']['Vcb']['en']) / pdg['ckm']['Vcb']['val'],
        0.5 * (pdg['ckm']['Vub']['ep'] + pdg['ckm']['Vub']['en']) / pdg['ckm']['Vub']['val'],
        0.5 * (pdg['ckm']['J']['ep'] + pdg['ckm']['J']['en']) / pdg['ckm']['J']['val'],
        pdg['db']['nu_s2_12']['ep'] / pdg['db']['nu_s2_12']['val'],
        0.5 * (pdg['db']['nu_s2_23_NO']['ep'] + pdg['db']['nu_s2_23_NO']['en']) / pdg['db']['nu_s2_23_NO']['val'],
        0.5 * (pdg['db']['nu_s2_13']['ep'] + pdg['db']['nu_s2_13']['en']) / pdg['db']['nu_s2_13']['val'],
        0.5 * (pdg['derived_nu']['r21']['ep'] + pdg['derived_nu']['r21']['en']) / pdg['derived_nu']['r21']['val'],
        pdg['ckm']['d_ckm_deg']['ep'] / pdg['ckm']['d_ckm_deg']['val'],
    ], float)
    # PDG s/d lattice error (consistent with FLAG/Q123MR1 & SIGMA17_PDG): 0.020
    sig_raw26[2] = math.hypot(pdg['db']['s']['ep'] / pdg['db']['s']['val'], pdg['db']['d']['ep'] / pdg['db']['d']['val'])
    # Compare with RGE/QED-floor (0.05% leptons, and also note b/s has +-0.7% alpha_s running uncertainty from 2->Mt)
    sig_floor26 = sig_raw26.copy()
    sig_floor26[4] = max(sig_floor26[4], 0.0005)
    sig_floor26[5] = max(sig_floor26[5], 0.0005)
    # Include RGE/matching floor in quadrature with experimental error for quarks at 10^16 (from Table 10/input propagation)
    rel_in16 = np.zeros(17)
    dck0_v = res_rho['pulls17'][16] * SIGMA17_PDG[16]
    for pname, step in input_shifts:
        base_v = pdg['const'][pname]['val'] if pname in pdg['const'] else pdg['db']['t_dir' if pname == 'Mt' else pname]['val']
        tp, gp, *_ = load_sm_boundary_pdg26(pdg, mu=1e16, overrides={pname: base_v + step})
        tm, gm, *_ = load_sm_boundary_pdg26(pdg, mu=1e16, overrides={pname: base_v - step})
        ep_res = eval_with_const(RHO, (gp[2]**2 + gp[1]**2) / 8.0, B0s, Msss, ts, gp, tp, e8_ph, 'Gauge-1.389', 1.0, pdg['ckm']['d_ckm_deg']['val'])
        em_res = eval_with_const(RHO, (gm[2]**2 + gm[1]**2) / 8.0, B0s, Msss, ts, gm, tm, e8_ph, 'Gauge-1.389', 1.0, pdg['ckm']['d_ckm_deg']['val'])
        rp_rel = np.log((ep_res[3] / tp) / (pr_rho16 / tgt26))
        rm_rel = np.log((em_res[3] / tm) / (pr_rho16 / tgt26))
        rel_in16[:16] = np.hypot(rel_in16[:16], 0.5 * np.abs(rp_rel - rm_rel))
        dck_p = ep_res[2][16] * SIGMA17_PDG[16]
        dck_m = em_res[2][16] * SIGMA17_PDG[16]
        rel_in16[16] = math.hypot(rel_in16[16], 0.5 * abs(dck_p - dck_m))
    sig_comb26 = np.hypot(sig_floor26, rel_in16)

    def _chi2(pr, tgt, sig):
        p16 = np.log(np.maximum(pr[:16] / tgt[:16], 1e-12)) / sig[:16]
        return float(np.sum(p16**2)), p16

    # Note eval_with_const returns dck in info? Let's get exact dck16 cleanly:
    dck_rho16 = res_rho['pulls17'][16] * SIGMA17_PDG[16]  # log(dck/d_ref)
    dck_l3816 = res_l38['pulls17'][16] * SIGMA17_PDG[16]

    print("=== TABLE 5: 10^16 GeV 17-OBSERVABLE SCORECARD UNDER PDG 2026 INPUTS & ERRORS ===")
    print(f"{'Observable':10s} {'PDG26_1e16':>11s} {'rho_1e16':>11s} {'Miss%':>7s} {'sig26_exp':>10s} {'z_PDG24':>8s} {'z_raw26':>8s} {'z_flr26':>8s} {'z_comb':>8s}")
    chi_p24 = chi_raw = chi_flr = chi_cmb = 0.0
    chi_p24_l = chi_flr_l = chi_cmb_l = 0.0
    for i, nm in enumerate(NAMES17):
        if i < 16:
            lr_r = math.log(pr_rho16[i] / tgt26[i])
            lr_l = math.log(pr_l3816[i] / tgt26[i])
            t_v, p_v = tgt26[i], pr_rho16[i]
        else:
            lr_r, lr_l = dck_rho16, dck_l3816
            t_v = pdg['ckm']['d_ckm_deg']['val']
            p_v = t_v * math.exp(lr_r)
        mpct = (math.exp(lr_r) - 1.0) * 100.0
        zp24 = lr_r / SIGMA17_PDG[i]
        zraw = lr_r / sig_raw26[i]
        zflr = lr_r / sig_floor26[i]
        zcmb = lr_r / sig_comb26[i]
        chi_p24 += zp24**2
        chi_raw += zraw**2
        chi_flr += zflr**2
        chi_cmb += zcmb**2
        chi_p24_l += (lr_l / SIGMA17_PDG[i])**2
        chi_flr_l += (lr_l / sig_floor26[i])**2
        chi_cmb_l += (lr_l / sig_comb26[i])**2
        sig_s = f"{sig_raw26[i]*100:.2e}%" if sig_raw26[i] < 1e-4 else f"{sig_raw26[i]*100:8.4f}%"
        print(f"{nm:10s} {t_v:11.5g} {p_v:11.5g} {mpct:+6.2f}% {sig_s:>10s} {zp24:+8.2f} {zraw:+8.2f} {zflr:+8.2f} {zcmb:+8.2f}")
    print(f"TOTAL chi^2 (17 obs): rho  = {chi_p24:.3f} (SIGMA17_PDG) | {chi_flr:.3f} (PDG26+0.05% QED floor) | {chi_cmb:.3f} (+input err) | raw(no QED floor) = {chi_raw:.1f}")
    print(f"TOTAL chi^2 (17 obs): l38  = {chi_p24_l:.3f} (SIGMA17_PDG) | {chi_flr_l:.3f} (PDG26+0.05% QED floor) | {chi_cmb_l:.3f} (+input err)\n")

    # -----------------------------------------------------------------------
    # TABLE 6: Honest Tally & Input Sensitivity
    # -----------------------------------------------------------------------
    # Build clean non-overlapping physical observable list (32 distinct PDG 2026 quantities from Tables 1-4)
    # Note: remove duplicate t representations (keep t_dir) and keep unique ratios (tau/mu, mu/e, mc/ms, mb/mc, mb/ms, mu/md, ms/mbar)
    uniq_rows = [r for r in summary_rows if r['name'] not in ('m_t (xsec pole)', 'm_t (xsec MS)')]
    n_tot = len(uniq_rows)
    w1_raw = sum(1 for r in uniq_rows if abs(r['z_exp']) <= 1.0)
    w2_raw = sum(1 for r in uniq_rows if abs(r['z_exp']) <= 2.0)
    w3_raw = sum(1 for r in uniq_rows if abs(r['z_exp']) <= 3.0)
    w1_cmb = sum(1 for r in uniq_rows if abs(r['z_comb']) <= 1.0)
    w2_cmb = sum(1 for r in uniq_rows if abs(r['z_comb']) <= 2.0)
    w3_cmb = sum(1 for r in uniq_rows if abs(r['z_comb']) <= 3.0)

    print("=== TABLE 6: HONEST AUDIT SUMMARY & LARGEST TENSIONS VS PDG 2026 ===")
    print(f"  Distinct lab-scale PDG 2026 observables tested ({n_tot}):")
    print(f"    Raw experimental error only (z_exp):     <=1s: {w1_raw}/{n_tot}, <=2s: {w2_raw}/{n_tot}, <=3s: {w3_raw}/{n_tot}")
    print(f"    Exp + PDG26 input propagation (z_comb):  <=1s: {w1_cmb}/{n_tot}, <=2s: {w2_cmb}/{n_tot}, <=3s: {w3_cmb}/{n_tot}")
    print("\n  Top tensions (|z_comb| > 2.0) — why each occurs:")
    for r in sorted(uniq_rows, key=lambda x: -abs(x['z_comb'])):
        if abs(r['z_comb']) > 2.0:
            print(f"    {r['name']:18s}: pred={r['pred']:.6g} vs PDG26={r['pdg']:.6g} ({r['err_pct']:+.3f}%), "
                  f"z_exp={r['z_exp']:+.1f}, z_comb={r['z_comb']:+.2f}")

    print("\n  Top input-uncertainty drivers (1-sigma PDG26 shift on alpha_s=0.1180+-0.0009 vs M_t=172.60+-0.27):")
    for k in ('m_t_pole', 'm_b_mb', 'm_c_mc', 'm_s_2', 'm_tau', 'm_e', 'Vus', 'Vcb', 'Vub', 'nu_s2_23', 'nu_r21'):
        print(f"    {k:12s}: tot +-in={sigma_pred[k]:.4g}  "
              f"(alpha_s:{sens_breakdown['alpha_s_MZ'][k]:.3g}, M_t:{sens_breakdown['Mt'][k]:.3g}, "
              f"s2w:{sens_breakdown['s2w_ms_MZ'][k]:.3g}, vH:{sens_breakdown['vew'][k]:.3g})")

    out_json = dict(
        elapsed_s=round(time.time() - t0, 3),
        chi2_1e16=dict(
            rho=dict(PDG24_sigma=chi_p24, PDG26_floor=chi_flr, PDG26_comb=chi_cmb, PDG26_raw_no_floor=chi_raw, max17=res_rho['obs']['max17']),
            lam38=dict(PDG24_sigma=chi_p24_l, PDG26_floor=chi_flr_l, PDG26_comb=chi_cmb_l, max17=res_l38['obs']['max17']),
        ),
        obs_rho=obs0,
        obs_lam38=res_l38['obs'],
        sigma_pred_rho=sigma_pred,
        summary_rows=uniq_rows,
        counts=dict(n=n_tot, raw=[w1_raw, w2_raw, w3_raw], comb=[w1_cmb, w2_cmb, w3_cmb]),
    )
    with open(os.path.join(HERE, 'results.json'), 'w') as f:
        json.dump(out_json, f, indent=2)
    print(f"\nSaved results.json | Runtime: {time.time() - t0:.2f}s")


if __name__ == '__main__':
    main()

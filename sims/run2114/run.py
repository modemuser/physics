"""Run 2114: Precision SM Matching/Running Ruler (PDG 2026) & E_8 Pinpointing of mu_*.

Zero changes to the 4-stage 0p identity (rho, kappa_0=3/5, tanb=pi, delta=(g2^2+g3^2)/8).
Upgrades ONLY the SM matching & running ruler:
  Part A: 4L QCD + 3L decoupling (zeta_g, zeta_m) + 2L QED below M_t;
          Full 1L EW (Feynman gauge, FJ tadpole scheme) + 4L QCD + 2L QCDxEW at M_t;
          Leading 3L SM RGE (M_t -> 10^16 GeV); side-by-side 37-obs PDG 2026 scorecard.
  Part B: Scan log10(mu) in [15.0, 17.5] to pinpoint mu_{3/5}, mu_delta, mu_min, mu_tanb, mu_23;
          evaluate fully self-consistent 0p scale mu_* = mu_{3/5} and test structural E8/Planck anchors.
"""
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
from scipy.optimize import brentq, minimize_scalar

import sims.neu_lib as nl
from sims.run2054.run import NAMES17, _ckm_pdg, _extract_tgt
from sims.run2057.run import SIGMA17_PDG, _make_tier1_ctx
from sims.run2113.run import asym_pull, circ_ang_pull, load_pdg2026, _eig_sv
from scripts.verify_0p_mass_identity import compute_e8_phase_ratio
from scripts.certify_paper_identity import RHO, eval_with_const

Z3 = 1.2020569031595942
Z4 = math.pi ** 4 / 90.0
Z5 = 1.0369277551433699
B4_CONST = -1.7628000870737717


# ---------------------------------------------------------------------------
# 1. 4-Loop QCD + 3-Loop Heavy-Quark Decoupling + 2-Loop QED below M_t
# ---------------------------------------------------------------------------
def _qcd4_coeffs(nf):
    b0 = 11.0 - (2.0 / 3.0) * nf
    b1 = 102.0 - (38.0 / 3.0) * nf
    b2 = 2857.0 / 2.0 - (5033.0 / 18.0) * nf + (325.0 / 54.0) * nf * nf
    b3 = ((149753.0 / 6.0 + 3564.0 * Z3) - (1078361.0 / 162.0 + 6508.0 / 27.0 * Z3) * nf
          + (50065.0 / 162.0 + 6472.0 / 81.0 * Z3) * nf * nf + (1093.0 / 729.0) * nf ** 3)
    g0 = 4.0
    g1 = 202.0 / 3.0 - (20.0 / 9.0) * nf
    g2 = 1249.0 - (2216.0 / 27.0 + 160.0 / 3.0 * Z3) * nf - (140.0 / 81.0) * nf * nf
    g3 = ((4603055.0 / 162.0 + 135680.0 / 27.0 * Z3 - 8800.0 * Z5)
          + (-91723.0 / 27.0 - 34192.0 / 9.0 * Z3 + 880.0 * Z4 + 18400.0 / 9.0 * Z5) * nf
          + (5242.0 / 243.0 + 800.0 / 9.0 * Z3 - 160.0 / 3.0 * Z4) * nf * nf
          + (-332.0 / 243.0 + 64.0 / 27.0 * Z3) * nf ** 3)
    return (b0, b1, b2, b3), (g0, g1, g2, g3)


def _qed_sums(nf, nlep=3):
    nu, nd = nf // 2, (nf + 1) // 2
    sq2 = 3.0 * (nu * (4.0 / 9.0) + nd * (1.0 / 9.0))
    sq4 = 3.0 * (nu * (16.0 / 81.0) + nd * (1.0 / 81.0))
    return sq2 + nlep, sq4 + nlep, nu * (4.0 / 9.0) + nd * (1.0 / 9.0)


def run_qcd4_qed2(as0, m0, q_em, ae0, mu0, mu1, nf, qcd_loops=4, qed_loops=2, nsteps=140, is_quark=True):
    """Integrate 4L QCD + 2L QED (incl. mixed QCDxQED) between mu0 and mu1."""
    if abs(mu1 - mu0) < 1e-12 * max(1.0, mu0):
        return as0, ae0, m0
    dt = math.log(mu1 / mu0) / nsteps
    a, ae, lnm = as0 / (4.0 * math.pi), ae0 / (4.0 * math.pi), math.log(m0)
    bs, gs = _qcd4_coeffs(nf)
    s2, s4, sq2_1 = _qed_sums(nf, 3)
    q2, q4 = q_em ** 2, q_em ** 4
    g1e = 1.5 * q4 - (10.0 / 3.0) * q2 * s2
    ges = 4.0 * q2 if (is_quark and q_em != 0.0) else 0.0

    def rhs(a_, ae_):
        da = -2.0 * sum(bs[k] * (a_ ** (k + 2)) for k in range(qcd_loops))
        dae = 2.0 * ((4.0 / 3.0) * s2 * ae_ ** 2 + (4.0 * s4 * ae_ ** 3 + 16.0 * sq2_1 * ae_ ** 2 * a_ if qed_loops >= 2 else 0.0))
        qcd_m = sum(gs[k] * (a_ ** (k + 1)) for k in range(qcd_loops)) if is_quark else 0.0
        dlm = -2.0 * (qcd_m + 3.0 * q2 * ae_ + (g1e * ae_ ** 2 + ges * a_ * ae_ if qed_loops >= 2 else 0.0))
        return da, dae, dlm

    for _ in range(nsteps):
        k1 = rhs(a, ae)
        k2 = rhs(a + 0.5 * dt * k1[0], ae + 0.5 * dt * k1[1])
        k3 = rhs(a + 0.5 * dt * k2[0], ae + 0.5 * dt * k2[1])
        k4 = rhs(a + dt * k3[0], ae + dt * k3[1])
        a += (dt / 6.0) * (k1[0] + 2 * k2[0] + 2 * k3[0] + k4[0])
        ae += (dt / 6.0) * (k1[1] + 2 * k2[1] + 2 * k3[1] + k4[1])
        lnm += (dt / 6.0) * (k1[2] + 2 * k2[2] + 2 * k3[2] + k4[2])
    return 4.0 * math.pi * a, 4.0 * math.pi * ae, math.exp(lnm)


def zeta_g2_3L(as_nf, nl, dec_loops=3):
    """alpha_s^(nl)(m_h) = zeta_g^2 * alpha_s^(nf)(m_h) at mu = m_h(m_h) (CKS)."""
    api = as_nf / math.pi
    val = 1.0 + (11.0 / 72.0) * api ** 2
    if dec_loops >= 3:
        val += (564731.0 / 124416.0 - (82043.0 / 27648.0) * Z3 - (2633.0 / 31104.0) * nl) * api ** 3
    return val


def zeta_m_3L(as_nf, nl, dec_loops=3):
    """m_q^(nl)(m_h) = zeta_m * m_q^(nf)(m_h) at mu = m_h(m_h) (CKS)."""
    api = as_nf / math.pi
    val = 1.0 + (89.0 / 432.0) * api ** 2
    if dec_loops >= 3:
        c3 = (2951.0 / 2916.0 - (407.0 / 864.0) * Z3 + 1.25 * Z4 - B4_CONST / 36.0) + (-1327.0 / 11664.0 + (2.0 / 27.0) * Z3) * nl
        val += c3 * api ** 3
    return val


def decouple_up_as(as_nl, nl, dec_loops=3):
    as_nf = as_nl
    for _ in range(4):
        as_nf = as_nl / zeta_g2_3L(as_nf, nl, dec_loops)
    return as_nf


def lepton_pole_to_mz_qed2(pdg, m_had=0.82):
    """Exact 2-loop QED running from m_e -> MZ (m_had calibrated to PDG26 Delta alpha_had=0.02760)."""
    alpha0 = 1.0 / pdg['const']['alpha0_inv']['val']
    mz = pdg['db']['MZ']['val']
    me = pdg['db']['e']['val'] * 1e-3
    mmu = pdg['db']['mu']['val'] * 1e-3
    mtau = pdg['db']['tau']['val'] * 1e-3
    mc, mb = pdg['db']['c']['val'], pdg['db']['b']['val']
    ths = sorted([(me, 1.0, 1.0), (mmu, 1.0, 1.0), (m_had, 2.0, 3 * ((2 / 3) ** 4 + 2 * (1 / 3) ** 4)),
                  (mc, 4 / 3, 3 * (2 / 3) ** 4), (mtau, 1.0, 1.0), (mb, 1 / 3, 3 * (1 / 3) ** 4), (mz, 0.0, 0.0)])
    a_cur, mu_cur = alpha0, me
    m_cur = {'e': me / (1.0 + a_cur / math.pi)}
    for m_th, _, _ in ths[1:]:
        s2 = sum(w2 for mt_, w2, _ in ths if mt_ < m_th - 1e-12)
        s4 = sum(w4 for mt_, _, w4 in ths if mt_ < m_th - 1e-12)
        n = 150
        dt = math.log(m_th / mu_cur) / n
        for _ in range(n):
            ae = a_cur / (4.0 * math.pi)
            da = 2.0 * ((4.0 / 3.0) * s2 * ae ** 2 + 4.0 * s4 * ae ** 3) * dt
            dlm = -2.0 * (3.0 * ae + (1.5 - (10.0 / 3.0) * s2) * ae ** 2) * dt
            a_cur = 4.0 * math.pi * (ae + da)
            for k in m_cur:
                m_cur[k] *= math.exp(dlm)
        mu_cur = m_th
        if abs(m_th - mmu) < 1e-9:
            m_cur['mu'] = mmu / (1.0 + a_cur / math.pi)
        if abs(m_th - mtau) < 1e-9:
            m_cur['tau'] = mtau / (1.0 + a_cur / math.pi)
    return {k: v * 1000.0 for k, v in m_cur.items()}, 1.0 / a_cur


# ---------------------------------------------------------------------------
# 2. Full 1-Loop EW (FJ Tadpole-Free Feynman Gauge) + 4L QCD at mu = M_t
# ---------------------------------------------------------------------------
def _A0(m2, mu2):
    return 0.0 if m2 <= 0.0 else m2 * (1.0 - math.log(m2 / mu2))


def _B0(p2, m12, m22, mu2, n=200):
    dx = 1.0 / n
    s = 0.0
    for i in range(n):
        x = (i + 0.5) * dx
        d = abs(x * m22 + (1.0 - x) * m12 - x * (1.0 - x) * p2)
        if d > 1e-30:
            s += math.log(d / mu2)
    return -s * dx


def _I1(p2, m12, m22, mu2, n=200):
    dx = 1.0 / n
    s = 0.0
    for i in range(n):
        x = (i + 0.5) * dx
        d = abs(x * m22 + (1.0 - x) * m12 - x * (1.0 - x) * p2)
        if d > 1e-30:
            s += (1.0 - x) * math.log(d / mu2)
    return -s * dx


def _B00_0(m12, m22, mu2):
    if abs(m12 - m22) < 1e-12:
        return 0.25 * (2.0 * _A0(m12, mu2) + m12)
    return 0.25 * ((m12 * _A0(m12, mu2) - m22 * _A0(m22, mu2)) / (m12 - m22) + 0.5 * (m12 + m22))


def compute_delta_EW(mf, mfp, Q, I3, mu, Mt, MW, MZ, MH, v_gf, include_qed=True):
    """Exact 1L EW shift delta_EW in FJ tadpole-free scheme (verified 1e-15 UV cancellation)."""
    mu2, mw2, mz2, mh2, mf2, mfp2, mt2 = mu ** 2, MW ** 2, MZ ** 2, MH ** 2, mf ** 2, mfp ** 2, Mt ** 2
    cw2 = mw2 / mz2
    sw2 = 1.0 - cw2
    g2 = 2.0 * MW / v_gf
    e2 = g2 ** 2 * sw2
    k = 1.0 / (16.0 * math.pi ** 2)

    sig_gam = k * e2 * (Q ** 2) * (3.0 * math.log(mf2 / mu2) - 4.0) if (include_qed and mf > 0.0) else 0.0
    cVZ = g2 / (2.0 * math.sqrt(cw2)) * (I3 - 2.0 * sw2 * Q)
    cAZ = g2 / (2.0 * math.sqrt(cw2)) * I3
    sig_Z = k * ((cVZ ** 2 + cAZ ** 2) * (2.0 * _I1(mf2, mz2, mf2, mu2) - 1.0)
                 + (cVZ ** 2 - cAZ ** 2) * (2.0 - 4.0 * _B0(mf2, mz2, mf2, mu2)))
    sig_W = k * (g2 ** 2 / 4.0) * (2.0 * _I1(mf2, mw2, mfp2, mu2) - 1.0)
    sig_H = k * (mf2 / v_gf ** 2) * (_I1(mf2, mh2, mf2, mu2) + _B0(mf2, mh2, mf2, mu2)) if mf > 0.0 else 0.0
    sig_G0 = k * (mf2 / v_gf ** 2) * (_I1(mf2, mz2, mf2, mu2) - _B0(mf2, mz2, mf2, mu2)) if mf > 0.0 else 0.0
    sig_Gp = k * (((mf2 + mfp2) / v_gf ** 2) * _I1(mf2, mw2, mfp2, mu2) - 2.0 * (mfp2 / v_gf ** 2) * _B0(mf2, mw2, mfp2, mu2))

    sig_WW_tb = k * (6.0 * mt2 / v_gf ** 2) * (0.5 - math.log(mt2 / mu2))
    sig_WW_bos = k * g2 ** 2 / mw2 * (
        -0.25 * (_A0(mh2, mu2) + _A0(mw2, mu2) - 4.0 * _B00_0(mh2, mw2, mu2))
        - 0.25 * (_A0(mz2, mu2) + _A0(mw2, mu2) - 4.0 * _B00_0(mz2, mw2, mu2))
        - (mw2 * _B0(0.0, mw2, mh2, mu2) + mz2 * (sw2 ** 2) * _B0(0.0, mz2, mw2, mu2) + mw2 * sw2 * _B0(0.0, 0.0, mw2, mu2))
        - 3.0 * (_A0(mw2, mu2) + cw2 * _A0(mz2, mu2)) + 2.0 * (mw2 + cw2 * mz2)
        + 4.0 * (cw2 * 4.0 * _B00_0(mw2, mz2, mu2) + sw2 * 4.0 * _B00_0(mw2, 0.0, mu2)) - 3.0 * (cw2 * (mw2 + mz2) + sw2 * mw2)
    )
    delta_VB = k * (g2 ** 2) * (-4.0 * math.log(mw2 / mu2) + 6.0 + ((7.0 - 4.0 * sw2) / (2.0 * sw2)) * math.log(cw2))
    minus_dv = 0.5 * (sig_WW_tb + sig_WW_bos - delta_VB)
    return (sig_gam + sig_Z + sig_W + sig_H + sig_G0 + sig_Gp) + minus_dv, minus_dv


def mt_msbar_at_Mt_4L(mt_pole, as_mt5):
    """4L QCD m_t(M_t)/M_t from Marquard et al. (1502.01030, nl=5) + 3L m_t(m_t) inverse."""
    c1, c2, c3, c4 = 0.4244131815783876, 0.92456, 2.593, 8.949
    mt_at_Mt = mt_pole * (1.0 - c1 * as_mt5 - c2 * as_mt5 ** 2 - c3 * as_mt5 ** 3 - c4 * as_mt5 ** 4)
    # 3L/4L m_t(m_t) from M_t (Marquard 1502.01030: M_t/m_t(m_t) with nf=6)
    as_mt6 = decouple_up_as(as_mt5, 5, 3)
    mt_mt, _, _ = run_qcd4_qed2(as_mt6, mt_at_Mt, 0.0, 0.0, mt_pole, mt_at_Mt, 6, 4, 0, 60)
    return mt_at_Mt, mt_mt


# ---------------------------------------------------------------------------
# 3. 2-Loop + Leading 3-Loop SM RGE (M_t <-> High Scale)
# ---------------------------------------------------------------------------
def run_sm_rge_3L(g1, g2, g3, Yu, Yd, Ye, kap, mu0, mu1, three_loop=True, c_g3y2=0.0, nsteps=240, lamH=0.1260):
    k16 = 1.0 / (16.0 * math.pi ** 2)
    k16_2, k16_3 = k16 * k16, k16 ** 3
    dt = math.log(mu1 / mu0) / nsteps
    Bg = ((199 / 50, 27 / 10, 44 / 5), (9 / 10, 35 / 6, 12.0), (11 / 10, 9 / 2, -26.0))
    c_g3_6 = -4166.0 / 3.0 + 640.0 * Z3

    def rhs(st):
        g1_, g2_, g3_, U, D, E, K, lH = st
        UU, DD, EE = U @ U.conj().T, D @ D.conj().T, E @ E.conj().T
        Tu, Td, Te = float(np.trace(UU).real), float(np.trace(DD).real), float(np.trace(EE).real)
        T = 3 * Tu + 3 * Td + Te
        g1_2, g2_2, g3_2 = g1_ * g1_, g2_ * g2_, g3_ * g3_
        dg1 = k16 * (41 / 10) * (g1_ ** 3)
        dg2 = k16 * (-19 / 6) * (g2_ ** 3)
        dg3 = k16 * (-7.0) * (g3_ ** 3)
        dU = k16 * ((T - (17 / 20 * g1_2 + 9 / 4 * g2_2 + 8 * g3_2)) * U + 1.5 * (UU - DD) @ U)
        dD = k16 * ((T - (1 / 4 * g1_2 + 9 / 4 * g2_2 + 8 * g3_2)) * D + 1.5 * (DD - UU) @ D)
        dE = k16 * ((T - (9 / 4 * g1_2 + 9 / 4 * g2_2)) * E + 1.5 * (EE @ E))
        dK = k16 * ((-3.0 * g2_2 + 8.0 * lH + 2.0 * T) * K - 1.5 * (EE.T @ K + K @ EE))
        T4 = float(np.trace(3 * (UU @ UU) + 3 * (DD @ DD) + (EE @ EE)).real)
        dlH = k16 * (24 * lH ** 2 - (9 / 5 * g1_2 + 9 * g2_2) * lH + 27 / 200 * g1_2 ** 2 + 9 / 20 * g1_2 * g2_2 + 9 / 8 * g2_2 ** 2 + 4 * T * lH - 2 * T4)
        # 2-loop
        dg1 += k16_2 * (g1_ ** 3) * (Bg[0][0] * g1_2 + Bg[0][1] * g2_2 + Bg[0][2] * g3_2 - 17 / 10 * Tu - 1 / 2 * Td - 3 / 2 * Te)
        dg2 += k16_2 * (g2_ ** 3) * (Bg[1][0] * g1_2 + Bg[1][1] * g2_2 + Bg[1][2] * g3_2 - 3 / 2 * Tu - 3 / 2 * Td - 1 / 2 * Te)
        dg3 += k16_2 * (g3_ ** 3) * (Bg[2][0] * g1_2 + Bg[2][1] * g2_2 + Bg[2][2] * g3_2 - 2 * Tu - 2 * Td)
        Y4 = (27 / 4) * float(np.trace(UU @ UU + DD @ DD).real) - 1.5 * float(np.trace(UU @ DD).real) + (9 / 4) * float(np.trace(EE @ EE).real)
        Y2_g = (85 / 12 * g1_2 + 45 / 4 * g2_2 + 40 * g3_2) * Tu + (25 / 12 * g1_2 + 45 / 4 * g2_2 + 40 * g3_2) * Td + (25 / 4 * g1_2 + 15 / 4 * g2_2) * Te
        Cu_g = 1187 / 600 * g1_2 ** 2 - 23 / 4 * g2_2 ** 2 - 108 * g3_2 ** 2 - 9 / 20 * g1_2 * g2_2 + 19 / 15 * g1_2 * g3_2 + 9 * g2_2 * g3_2 + 6 * lH ** 2
        Cd_g = -127 / 600 * g1_2 ** 2 - 23 / 4 * g2_2 ** 2 - 108 * g3_2 ** 2 - 27 / 20 * g1_2 * g2_2 + 31 / 15 * g1_2 * g3_2 + 9 * g2_2 * g3_2 + 6 * lH ** 2
        Ce_g = 1371 / 200 * g1_2 ** 2 - 23 / 4 * g2_2 ** 2 + 27 / 20 * g1_2 * g2_2 + 6 * lH ** 2
        Mu2 = (1.5 * (UU @ UU) - (DD @ UU) + 11 / 4 * (DD @ DD)
               + (223 / 80 * g1_2 + 135 / 16 * g2_2 + 16 * g3_2 - 12 * lH - 9 / 4 * T) * UU
               + (-43 / 80 * g1_2 + 9 / 16 * g2_2 - 16 * g3_2 + 5 / 4 * T) * DD)
        Md2 = (1.5 * (DD @ DD) - (UU @ DD) + 11 / 4 * (UU @ UU)
               + (187 / 80 * g1_2 + 135 / 16 * g2_2 + 16 * g3_2 - 12 * lH - 9 / 4 * T) * DD
               + (-79 / 80 * g1_2 + 9 / 16 * g2_2 - 16 * g3_2 + 5 / 4 * T) * UU)
        Me2 = 1.5 * (EE @ EE) + (387 / 80 * g1_2 + 135 / 16 * g2_2 - 12 * lH - 9 / 4 * T) * EE
        dU += k16_2 * ((Cu_g + Y2_g - Y4) * U + Mu2 @ U)
        dD += k16_2 * ((Cd_g + Y2_g - Y4) * D + Md2 @ D)
        dE += k16_2 * ((Ce_g + Y2_g - Y4) * E + Me2 @ E)
        if three_loop:
            dg3 += k16_3 * (g3_ ** 3) * (32.5 * g3_2 ** 2 - 40.0 * g3_2 * (Tu + Td))
            dU += k16_3 * (c_g3_6 * (g3_2 ** 3) * U + c_g3y2 * (g3_2 ** 2) * (UU @ U))
            dD += k16_3 * (c_g3_6 * (g3_2 ** 3) * D)
        return (dg1, dg2, dg3, dU, dD, dE, dK, dlH)

    s = (g1, g2, g3, Yu, Yd, Ye, kap, lamH)
    for _ in range(nsteps):
        k1 = rhs(s)
        k2 = rhs(tuple(a + 0.5 * dt * b for a, b in zip(s, k1)))
        k3 = rhs(tuple(a + 0.5 * dt * b for a, b in zip(s, k2)))
        k4 = rhs(tuple(a + dt * b for a, b in zip(s, k3)))
        s = tuple(a + (dt / 6.0) * (b1 + 2 * b2 + 2 * b3 + b4) for a, b1, b2, b3, b4 in zip(s, k1, k2, k3, k4))
    return s


# ---------------------------------------------------------------------------
# 4. Precision SM Boundary & End-to-End 0p Evaluator
# ---------------------------------------------------------------------------
def build_mt_boundary(pdg, overrides=None, ms_2_nf3=True):
    ovr = overrides or {}
    as_mz = ovr.get('alpha_s_MZ', pdg['const']['alpha_s_MZ']['val'])
    ae_inv_mz = ovr.get('alpha_ms_inv_MZ', pdg['const']['alpha_ms_inv_MZ']['val'])
    ae_mz = 1.0 / ae_inv_mz
    s2w_mz = ovr.get('s2w_ms_MZ', pdg['const']['s2w_ms_MZ']['val'])
    mz = ovr.get('MZ', pdg['db']['MZ']['val'])
    mw = ovr.get('MW', pdg['db']['MW']['val'])
    mh = ovr.get('MH', pdg['db']['MH']['val'])
    mt_pole = ovr.get('Mt', pdg['db']['t_dir']['val'])
    vew = ovr.get('vew', pdg['const']['vew']['val'])
    v_gf = math.sqrt(2.0) * vew
    lam_mt = ovr.get('lam_Mt', 0.1260)

    mb, mc = pdg['db']['b']['val'], pdg['db']['c']['val']
    ms, md, mu_q = pdg['db']['s']['val'] * 1e-3, pdg['db']['d']['val'] * 1e-3, pdg['db']['u']['val'] * 1e-3

    # 4L QCD + 3L decoupling + 2L QED below Mt
    as_mb5, ae_mb, _ = run_qcd4_qed2(as_mz, 1.0, 0.0, ae_mz, mz, mb, 5)
    as_mb4 = as_mb5 * zeta_g2_3L(as_mb5, 4)
    zm_b = zeta_m_3L(as_mb5, 4)
    as_mc4, ae_mc, _ = run_qcd4_qed2(as_mb4, 1.0, 0.0, ae_mb, mb, mc, 4)
    as_mc3 = as_mc4 * zeta_g2_3L(as_mc4, 3)
    zm_c = zeta_m_3L(as_mc4, 3)
    as_2_4, ae_2_4, _ = run_qcd4_qed2(as_mb4, 1.0, 0.0, ae_mb, mb, 2.0, 4)
    as_2_3, ae_2_3, _ = run_qcd4_qed2(as_mc3, 1.0, 0.0, ae_mc, mc, 2.0, 3)

    def light_to_mb(m2, qe):
        if ms_2_nf3:
            _, _, m_mc3 = run_qcd4_qed2(as_2_3, m2, qe, ae_2_3, 2.0, mc, 3)
            _, _, m_mb4 = run_qcd4_qed2(as_mc4, m_mc3 / zm_c, qe, ae_mc, mc, mb, 4)
        else:
            _, _, m_mb4 = run_qcd4_qed2(as_2_4, m2, qe, ae_2_4, 2.0, mb, 4)
        return m_mb4 / zm_b

    mu_mb = light_to_mb(mu_q, 2 / 3)
    md_mb = light_to_mb(md, -1 / 3)
    ms_mb = light_to_mb(ms, -1 / 3)
    mc_mb = run_qcd4_qed2(as_mc4, mc, 2 / 3, ae_mc, mc, mb, 4)[2] / zm_b

    as_mt5, ae_mt, _ = run_qcd4_qed2(as_mb5, 1.0, 0.0, ae_mb, mb, mt_pole, 5)
    mMt_qcd = {qn: run_qcd4_qed2(as_mb5, m_mb, qe, ae_mb, mb, mt_pole, 5)[2]
               for qn, m_mb, qe in [('u', mu_mb, 2 / 3), ('c', mc_mb, 2 / 3),
                                    ('d', md_mb, -1 / 3), ('s', ms_mb, -1 / 3), ('b', mb, -1 / 3)]}
    mt_at_Mt_qcd, mt_mt_qcd = mt_msbar_at_Mt_4L(mt_pole, as_mt5)
    mMt_qcd['t'] = mt_at_Mt_qcd

    ml_mz, inv_a_qed_mz = lepton_pole_to_mz_qed2(pdg)
    for ln in ('e', 'mu', 'tau'):
        mMt_qcd[ln] = run_qcd4_qed2(as_mt5, ml_mz[ln] * 1e-3, -1.0, ae_mz, mz, mt_pole, 5, is_quark=False)[2]

    # Full 1L EW + 2L QCDxEW (-0.0011 on y_t, -2.86*(as/pi)*Delta_rho_t on v) at mu = M_t
    dEW_t, minus_dv = compute_delta_EW(mt_pole, 0.0, 2 / 3, 0.5, mt_pole, mt_pole, mw, mz, mh, v_gf, True)
    dEW_u, _ = compute_delta_EW(0.0, 0.0, 2 / 3, 0.5, mt_pole, mt_pole, mw, mz, mh, v_gf, False)
    dEW_d, _ = compute_delta_EW(0.0, mt_pole, -1 / 3, -0.5, mt_pole, mt_pole, mw, mz, mh, v_gf, False)
    dEW_c, _ = compute_delta_EW(0.0, 0.0, -1 / 3, -0.5, mt_pole, mt_pole, mw, mz, mh, v_gf, False)
    dEW_l, _ = compute_delta_EW(0.0, 0.0, -1.0, -0.5, mt_pole, mt_pole, mw, mz, mh, v_gf, False)
    # 2L mixed QCDxEW on top (Buttazzo 1307.3536 / BKKS 1205.2893: -0.0011 on yt)
    d_qcd_ew_t = -0.0011

    y_Mt = {
        't': (mMt_qcd['t'] / vew) + (mt_pole / vew) * (dEW_t + d_qcd_ew_t),
        'u': (mMt_qcd['u'] / vew) * (1.0 + dEW_u),
        'c': (mMt_qcd['c'] / vew) * (1.0 + dEW_u),
        'd': (mMt_qcd['d'] / vew) * (1.0 + dEW_c),
        's': (mMt_qcd['s'] / vew) * (1.0 + dEW_c),
        'b': (mMt_qcd['b'] / vew) * (1.0 + dEW_d),
        'e': (mMt_qcd['e'] / vew) * (1.0 + dEW_l),
        'mu': (mMt_qcd['mu'] / vew) * (1.0 + dEW_l),
        'tau': (mMt_qcd['tau'] / vew) * (1.0 + dEW_l),
    }

    V0 = _ckm_pdg(pdg['ckm']['Vus']['val'], pdg['ckm']['Vcb']['val'], pdg['ckm']['Vub']['val'], math.radians(pdg['ckm']['d_ckm_deg']['val']))
    s13n, s12n, s23n = pdg['db']['nu_s2_13']['val'], pdg['db']['nu_s2_12']['val'], pdg['db']['nu_s2_23_NO']['val']
    U0 = _ckm_pdg(math.sqrt(s12n * (1 - s13n)), math.sqrt(s23n * (1 - s13n)), math.sqrt(s13n), -math.pi / 2)
    Yu0 = np.diag([y_Mt['u'], y_Mt['c'], y_Mt['t']])
    Yd0 = V0 @ np.diag([y_Mt['d'], y_Mt['s'], y_Mt['b']])
    Ye0 = np.diag([y_Mt['e'], y_Mt['mu'], y_Mt['tau']])
    dm21, dm31 = pdg['db']['nu_dm2_21']['val'], pdg['derived_nu']['dm2_31_NO']['val']
    kap0 = U0.conj() @ np.diag([0.001, math.sqrt(1e-6 + dm21), math.sqrt(1e-6 + dm31)]) @ U0.conj().T

    g1_MZ = math.sqrt(5 / 3) * math.sqrt(4 * math.pi * ae_mz / (1.0 - s2w_mz))
    g2_MZ = math.sqrt(4 * math.pi * ae_mz / s2w_mz)
    g3_MZ = math.sqrt(4 * math.pi * as_mz)
    g1_Mt, g2_Mt, *_ = run_sm_rge_3L(g1_MZ, g2_MZ, g3_MZ, Yu0, Yd0, Ye0, kap0, mz, mt_pole, True, 0.0, 60, lam_mt)
    g3_Mt = math.sqrt(4 * math.pi * as_mt5)

    return dict(
        g_Mt=(g1_Mt, g2_Mt, g3_Mt), Yu0=Yu0, Yd0=Yd0, Ye0=Ye0, kap0=kap0, lam_mt=lam_mt,
        mt_pole=mt_pole, mz=mz, mw=mw, mh=mh, vew=vew, v_gf=v_gf, as_mz=as_mz, ae_mz=ae_mz,
        mb=mb, mc=mc, as_mt5=as_mt5, as_mb5=as_mb5, as_mb4=as_mb4, as_mc4=as_mc4, as_mc3=as_mc3,
        as_2_3=as_2_3, as_2_4=as_2_4, ae_mt=ae_mt, ae_mb=ae_mb, ae_mc=ae_mc, ae_2_3=ae_2_3, ae_2_4=ae_2_4,
        zm_b=zm_b, zm_c=zm_c, mMt_qcd=mMt_qcd, mt_mt_qcd=mt_mt_qcd, y_Mt=y_Mt,
        dEW=dict(t=dEW_t, b=dEW_d, u=dEW_u, l=dEW_l, minus_dv=minus_dv, d_qcd_ew_t=d_qcd_ew_t),
        inv_a_qed_mz=inv_a_qed_mz, ms_2_nf3=ms_2_nf3,
    )


def eval_at_scale(pdg, bnd, B0s, Msss, ts, e8_ph, mu=1e16, three_loop=True, c_g3y2=0.0, yuk_override=None):
    Yu0, Yd0, Ye0, kap0 = yuk_override if yuk_override is not None else (bnd['Yu0'], bnd['Yd0'], bnd['Ye0'], bnd['kap0'])
    g1_Mt, g2_Mt, g3_Mt = bnd['g_Mt']
    g1, g2, g3, Yu, Yd, Ye, kap, lam = run_sm_rge_3L(
        g1_Mt, g2_Mt, g3_Mt, Yu0, Yd0, Ye0, kap0, bnd['mt_pole'], mu, three_loop, c_g3y2, 240, bnd['lam_mt']
    )
    vew = bnd['vew']
    tgt = _extract_tgt(Yu, Yd, Ye, kap, vew, vew)
    g_tup = (g1, g2, g3, lam, float(la.svd(Yu, compute_uv=False)[0]))
    delta0 = (g2 ** 2 + g3 ** 2) / 8.0
    chi2_17, max17, pulls17, pr16, f17, dck16, info = eval_with_const(
        RHO, delta0, B0s, Msss, ts, g_tup, tgt, e8_ph, 'Gauge-1.389', 1.0, pdg['ckm']['d_ckm_deg']['val']
    )
    Uc, Dc, Lc, Unu, evn = info['mats']
    sc = 3.0 / 5.0
    m_raw = np.sqrt(np.maximum(evn, 0.0))
    kap_u = Unu.conj() @ np.diag(m_raw / m_raw[2]) @ Unu.conj().T
    _, _, _, Yu_Mt, Yd_Mt, Ye_Mt, kap_Mt, _ = run_sm_rge_3L(
        g1, g2, g3, sc * math.pi * Uc, sc * Dc, sc * Lc.conj().T, kap_u, mu, bnd['mt_pole'], three_loop, c_g3y2, 180, lam
    )

    svU, UuL = _eig_sv(Yu_Mt)
    svD, UdL = _eig_sv(Yd_Mt)
    svE, UeL = _eig_sv(Ye_Mt)
    vew_mev = vew * 1000.0
    yMt_u, yMt_c, yMt_t = svU
    yMt_d, yMt_s, yMt_b = svD
    yMt_e, yMt_mu, yMt_tau = svE

    dEW = bnd['dEW']
    # Top pole & m_t(m_t)
    mt_pole_in = bnd['mt_pole']
    r_t_qcd = bnd['mMt_qcd']['t'] / mt_pole_in
    mt_pole_pred = (yMt_t * vew) / (r_t_qcd + dEW['t'] + dEW['d_qcd_ew_t'])
    _, mt_mt_pred = mt_msbar_at_Mt_4L(mt_pole_pred, bnd['as_mt5'])

    # Invert 1L EW at M_t -> pure QCD+QED MS-bar masses at M_t
    mMt_b = (yMt_b * vew) / (1.0 + dEW['b'])
    mMt_c = (yMt_c * vew) / (1.0 + dEW['u'])
    mMt_u = (yMt_u * vew) / (1.0 + dEW['u'])
    mMt_d = (yMt_d * vew) / (1.0 + dEW['u'] * 0.0 + dEW['b'] * 0.0 + (bnd['y_Mt']['d'] * vew / bnd['mMt_qcd']['d'] - 1.0))
    mMt_s = (yMt_s * vew) / (bnd['y_Mt']['s'] * vew / bnd['mMt_qcd']['s'])

    # Run down to m_b(m_b), m_c(m_c), 2 GeV (4L QCD + 3L decoupling + 2L QED)
    mb_p = bnd['mb']
    for _ in range(5):
        _, _, mb_p = run_qcd4_qed2(bnd['as_mt5'], mMt_b, -1 / 3, bnd['ae_mt'], mt_pole_in, mb_p, 5)
    as_mb5_p, ae_mb_p, _ = run_qcd4_qed2(bnd['as_mz'], 1.0, 0.0, bnd['ae_mz'], bnd['mz'], mb_p, 5)
    as_mb4_p = as_mb5_p * zeta_g2_3L(as_mb5_p, 4)
    zm_b_p = zeta_m_3L(as_mb5_p, 4)

    mc_at_mb5 = run_qcd4_qed2(bnd['as_mt5'], mMt_c, 2 / 3, bnd['ae_mt'], mt_pole_in, mb_p, 5)[2]
    mc_at_mb4 = mc_at_mb5 * zm_b_p
    mc_p = bnd['mc']
    for _ in range(5):
        _, _, mc_p = run_qcd4_qed2(as_mb4_p, mc_at_mb4, 2 / 3, ae_mb_p, mb_p, mc_p, 4)
    as_mc4_p, ae_mc_p, _ = run_qcd4_qed2(as_mb4_p, 1.0, 0.0, ae_mb_p, mb_p, mc_p, 4)
    as_mc3_p = as_mc4_p * zeta_g2_3L(as_mc4_p, 3)
    zm_c_p = zeta_m_3L(as_mc4_p, 3)

    q_mb5 = {'b': mb_p, 'c': mc_at_mb5}
    q_mb4 = {'b': mb_p, 'c': mc_at_mb4}
    q_2_nf3, q_2_nf4 = {}, {}
    for qn, mv, qe in [('u', mMt_u, 2 / 3), ('d', mMt_d, -1 / 3), ('s', mMt_s, -1 / 3)]:
        m_mb5 = run_qcd4_qed2(bnd['as_mt5'], mv, qe, bnd['ae_mt'], mt_pole_in, mb_p, 5)[2]
        m_mb4 = m_mb5 * zm_b_p
        q_mb5[qn], q_mb4[qn] = m_mb5, m_mb4
        q_2_nf4[qn] = run_qcd4_qed2(as_mb4_p, m_mb4, qe, ae_mb_p, mb_p, 2.0, 4)[2]
        m_mc4 = run_qcd4_qed2(as_mb4_p, m_mb4, qe, ae_mb_p, mb_p, mc_p, 4)[2]
        q_2_nf3[qn] = run_qcd4_qed2(as_mc3_p, m_mc4 * zm_c_p, qe, ae_mc_p, mc_p, 2.0, 3)[2]

    # Charged leptons (pole in MeV)
    me_p = ((yMt_e * vew / (1.0 + dEW['l'])) / bnd['mMt_qcd']['e']) * pdg['db']['e']['val']
    mmu_p = ((yMt_mu * vew / (1.0 + dEW['l'])) / bnd['mMt_qcd']['mu']) * pdg['db']['mu']['val']
    mtau_p = ((yMt_tau * vew / (1.0 + dEW['l'])) / bnd['mMt_qcd']['tau']) * pdg['db']['tau']['val']
    ql_pole = (me_p + mmu_p + mtau_p) / (math.sqrt(me_p) + math.sqrt(mmu_p) + math.sqrt(mtau_p)) ** 2

    # CKM & Neutrinos at M_t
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
    Jp = float(np.imag(Qp))
    s12r, c12r = math.sqrt(s12p), math.sqrt(max(1e-30, 1.0 - s12p))
    s23r, c23r = math.sqrt(s23p), math.sqrt(max(1e-30, 1.0 - s23p))
    s13r = math.sqrt(s13p)
    sin_dp = max(-1.0, min(1.0, Jp / max(1e-30, s12r * c12r * s23r * c23r * c13p * s13r)))
    cos_dp = (float(abs(Up_Mt[1, 0]) ** 2) - (s12p * c23r ** 2 + c12r ** 2 * s23p * s13p)) / max(1e-30, 2 * s12r * c12r * s23r * c23r * s13r)
    d_pmns_Mt = math.degrees(math.atan2(sin_dp, max(-1.0, min(1.0, cos_dp))))

    q_2 = q_2_nf3 if bnd['ms_2_nf3'] else q_2_nf4
    q_2_other = q_2_nf4 if bnd['ms_2_nf3'] else q_2_nf3
    # Same-scale c/s at 2 GeV (nf=4) and at m_b (nf=4)
    c_2_4 = run_qcd4_qed2(as_mc4_p, mc_p, 2 / 3, ae_mc_p, mc_p, 2.0, 4)[2]
    obs = {
        'm_t_pole': mt_pole_pred, 'm_t_ms_mt': mt_mt_pred, 'm_b_mb': mb_p, 'm_c_mc': mc_p,
        'm_s_2': q_2['s'] * 1000.0, 'm_d_2': q_2['d'] * 1000.0, 'm_u_2': q_2['u'] * 1000.0,
        'mbar_2': 0.5 * (q_2['u'] + q_2['d']) * 1000.0,
        'm_s_2_alt': q_2_other['s'] * 1000.0,
        'm_tau': mtau_p, 'm_mu': mmu_p, 'm_e': me_p, 'Q_L': ql_pole,
        'sc_yt_norm': float(g_tup[4] / (math.pi * float(la.svdvals(Uc)[0]))),
        'tanb_opt': math.pi * (pr16[6] / tgt[6]),
        'mu_md_2': q_2['u'] / q_2['d'], 'ms_md_2': q_2['s'] / q_2['d'],
        'ms_mbar_2': q_2['s'] / (0.5 * (q_2['u'] + q_2['d'])),
        'mc_ms_2': c_2_4 / q_2_nf4['s'], 'mc_ms_mb': q_mb4['c'] / q_mb4['s'],
        'mb_mc_mb': q_mb5['b'] / q_mb5['c'], 'mb_mc_mb4': q_mb4['b'] / q_mb4['c'],
        'mb_ms_mb': q_mb5['b'] / q_mb5['s'], 'mb_ms_mb4': q_mb4['b'] / q_mb4['s'],
        'mu_e': mmu_p / me_p, 'tau_mu': mtau_p / mmu_p,
        'Vud': float(Vabs[0, 0]), 'Vus': float(Vabs[0, 1]), 'Vub': float(Vabs[0, 2]),
        'Vcd': float(Vabs[1, 0]), 'Vcs': float(Vabs[1, 1]), 'Vcb': float(Vabs[1, 2]),
        'Vtd': float(Vabs[2, 0]), 'Vts': float(Vabs[2, 1]), 'Vtb': float(Vabs[2, 2]),
        'J_ckm': J_ckm, 'd_ckm_deg': d_ckm_p, 'gamma_deg': gamma_p,
        'rhobar': rhobar_p, 'etabar': etabar_p, 'sin2beta': sin2beta_p,
        'nu_s2_12': s12p, 'nu_s2_23': s23p, 'nu_s2_13': s13p,
        'nu_r21': dm21_Mt / dm31_Mt, 'nu_dm2_21': dm21_Mt,
        'nu_delta_CP_deg': d_pmns_Mt, 'nu_delta_CP_deg360': d_pmns_Mt % 360.0,
        'nu_m1_meV': float(m_meV_Mt[0]), 'nu_m2_meV': float(m_meV_Mt[1]), 'nu_m3_meV': float(m_meV_Mt[2]),
        'nu_sum_meV': float(np.sum(m_meV_Mt)), 'chi2_17': chi2_17, 'max17': max17,
    }
    return dict(obs=obs, pulls17=pulls17, pr16=pr16, tgt16=tgt, g16=g_tup, delta0=delta0,
                Yu_Mt=Yu_Mt, Yd_Mt=Yd_Mt, Ye_Mt=Ye_Mt, kap_Mt=kap_Mt, info=info)


def build_37_tally(pdg, res, sigma_pred):
    obs = res['obs']
    mu_e_pdg = dict(val=pdg['db']['mu']['val'] / pdg['db']['e']['val'],
                    ep=pdg['db']['mu']['ep'] / pdg['db']['e']['val'],
                    en=pdg['db']['mu']['en'] / pdg['db']['e']['val'])
    tau_mu_pdg = dict(val=pdg['db']['tau']['val'] / pdg['db']['mu']['val'],
                      ep=pdg['db']['tau']['ep'] / pdg['db']['mu']['val'],
                      en=pdg['db']['tau']['en'] / pdg['db']['mu']['val'])
    specs = [
        ('m_t (direct)', 'm_t_pole', pdg['db']['t_dir']),
        ('m_b(m_b)', 'm_b_mb', pdg['db']['b']),
        ('m_c(m_c)', 'm_c_mc', pdg['db']['c']),
        ('m_s(2 GeV)', 'm_s_2', pdg['db']['s']),
        ('m_d(2 GeV)', 'm_d_2', pdg['db']['d']),
        ('m_u(2 GeV)', 'm_u_2', pdg['db']['u']),
        ('mbar(2 GeV)', 'mbar_2', pdg['db']['mbar']),
        ('m_tau (pole)', 'm_tau', pdg['db']['tau']),
        ('m_mu (pole)', 'm_mu', pdg['db']['mu']),
        ('m_e (pole)', 'm_e', pdg['db']['e']),
        ('m_u/m_d (2 GeV)', 'mu_md_2', pdg['db']['mu_md']),
        ('m_s/mbar (2 GeV)', 'ms_mbar_2', pdg['db']['ms_mbar']),
        ('m_c/m_s (2 GeV)', 'mc_ms_2', pdg['db']['mc_ms']),
        ('m_b/m_c (m_b)', 'mb_mc_mb', pdg['db']['mb_mc']),
        ('m_b/m_s (m_b)', 'mb_ms_mb', pdg['db']['mb_ms']),
        ('m_mu/m_e (pole)', 'mu_e', mu_e_pdg),
        ('m_tau/m_mu (pole)', 'tau_mu', tau_mu_pdg),
        ('|V_ud|', 'Vud', pdg['ckm']['Vud']), ('|V_us|', 'Vus', pdg['ckm']['Vus']),
        ('|V_ub|', 'Vub', pdg['ckm']['Vub']), ('|V_cd|', 'Vcd', pdg['ckm']['Vcd']),
        ('|V_cs|', 'Vcs', pdg['ckm']['Vcs']), ('|V_cb|', 'Vcb', pdg['ckm']['Vcb']),
        ('|V_td|', 'Vtd', pdg['ckm']['Vtd']), ('|V_ts|', 'Vts', pdg['ckm']['Vts']),
        ('|V_tb|', 'Vtb', pdg['ckm']['Vtb']), ('J_CKM', 'J_ckm', pdg['ckm']['J']),
        ('delta_CKM(deg)', 'd_ckm_deg', pdg['ckm']['d_ckm_deg']),
        ('sin(2*beta)', 'sin2beta', pdg['ckm']['sin2beta_dir']),
        ('rhobar', 'rhobar', pdg['ckm']['rhobar']), ('etabar', 'etabar', pdg['ckm']['etabar']),
        ('sin^2(th12)', 'nu_s2_12', pdg['db']['nu_s2_12']),
        ('sin^2(th23) NO', 'nu_s2_23', pdg['db']['nu_s2_23_NO']),
        ('sin^2(th13)', 'nu_s2_13', pdg['db']['nu_s2_13']),
        ('r_21 = d21/d31', 'nu_r21', pdg['derived_nu']['r21']),
        ('dm2_21 [eV^2]', 'nu_dm2_21', pdg['db']['nu_dm2_21']),
        ('delta_CP (deg)', 'nu_delta_CP_deg360', pdg['derived_nu']['delta_CP_deg360']),
    ]
    rows = []
    for name, key, ref in specs:
        p, sp = obs[key], sigma_pred[key]
        if key == 'nu_delta_CP_deg360':
            diff, ze, se = circ_ang_pull(p, ref)
            zc = diff / math.hypot(se, sp)
            err_pct = 0.0
        else:
            ze, se = asym_pull(p, ref)
            zc = (p - ref['val']) / math.hypot(se, sp)
            err_pct = (p / ref['val'] - 1.0) * 100.0
        rows.append(dict(name=name, key=key, pdg=ref['val'], pred=p, sp=sp, err_pct=err_pct, z_exp=ze, z_comb=zc))
    return rows


def main():
    t0 = time.time()
    print("=== PRE-RUN PREDICTIONS (run2114) ===")
    print("P1: Upgrading PDG26 central values (4.186, 1.2729, 92.9 MeV) from 3L QCD (4.503, 53.22) to 4L QCD")
    print("    + 3L decoupling closes >50% of the gap to lattice (4.54-4.55, 53.4-53.6 vs 4.58+-0.01, 53.88+-0.12),")
    print("    and improves 0p m_b/m_c and m_b/m_s by ~+1% (~4.53, ~53.1).")
    print("P2: Full 1L EW + 4L QCD + 2L QCDxEW at M_t gives y_t(M_t) within 0.3% of Buttazzo (~0.933-0.936),")
    print("    y_b(M_t) ~ 0.01566 (-0.62% EW), y_tau(M_t) ~ 0.00999-0.01001 (-0.24% EW), shifting 0p m_b(m_b)")
    print("    UP to ~4.190 GeV (<0.15% / <1s raw), tanb_opt(10^16) within 0.2% of pi, while the -0.7% lepton")
    print("    offset shrinks by ~1/3 to ~-0.5% (a real residual ~0.4-0.5% tension remains).")
    print("P3: Leading 3L SM RGE (M_t->10^16) shifts 10^16 Yukawas by <0.15% and chi2_17 by <0.5 vs 2L RGE.")
    print("P4: Precision SM Ruler places mu_*=mu_{3/5} slightly above 10^16 (1.0e16-1.3e16), mu_23 near ~10^17 GeV,")
    print("    and M_P^red/mu_* near 240 (or M_P/mu_* near M_1) within <15% (testing exact % misses honestly).\n")

    pdg = load_pdg2026()
    B0s, Msss, ts = _make_tier1_ctx()
    e8_ph = compute_e8_phase_ratio()
    bnd = build_mt_boundary(pdg, ms_2_nf3=True)

    # --- PART A.1: 3L vs 4L QCD + 3L Decoupling Verification on PDG26 central values ---
    as_mz, ae_mz, mz = bnd['as_mz'], bnd['ae_mz'], bnd['mz']
    mb, mc, ms = bnd['mb'], bnd['mc'], pdg['db']['s']['val'] * 1e-3
    print("=== PART A.1: 4-LOOP QCD + 3-LOOP DECOUPLING + 2-LOOP QED CHECK (PDG 2026 CENTRAL VALUES) ===")
    for tag, ql, dl, nf_s in [('3L QCD + 2L dec (nf=4 ms)', 3, 2, 4), ('4L QCD + 3L dec (nf=4 ms)', 4, 3, 4), ('4L QCD + 3L dec (nf=3 ms)', 4, 3, 3)]:
        as_mb5, ae_mb, _ = run_qcd4_qed2(as_mz, 1.0, 0.0, ae_mz, mz, mb, 5, ql, 2)
        as_mb4 = as_mb5 * zeta_g2_3L(as_mb5, 4, dl)
        zm_b = zeta_m_3L(as_mb5, 4, dl)
        as_mc4, ae_mc, _ = run_qcd4_qed2(as_mb4, 1.0, 0.0, ae_mb, mb, mc, 4, ql, 2)
        as_mc3 = as_mc4 * zeta_g2_3L(as_mc4, 3, dl)
        zm_c = zeta_m_3L(as_mc4, 3, dl)
        as_2_4, ae_2_4, _ = run_qcd4_qed2(as_mb4, 1.0, 0.0, ae_mb, mb, 2.0, 4, ql, 2)
        as_2_3, ae_2_3, _ = run_qcd4_qed2(as_mc3, 1.0, 0.0, ae_mc, mc, 2.0, 3, ql, 2)
        mc_mb4 = run_qcd4_qed2(as_mc4, mc, 2 / 3, ae_mc, mc, mb, 4, ql, 2)[2]
        if nf_s == 3:
            ms_mc3 = run_qcd4_qed2(as_2_3, ms, -1 / 3, ae_2_3, 2.0, mc, 3, ql, 2)[2]
            ms_mb4 = run_qcd4_qed2(as_mc4, ms_mc3 / zm_c, -1 / 3, ae_mc, mc, mb, 4, ql, 2)[2]
        else:
            ms_mb4 = run_qcd4_qed2(as_2_4, ms, -1 / 3, ae_2_4, 2.0, mb, 4, ql, 2)[2]
        print(f"  {tag:28s}: as(mb)={as_mb5:.5f} | mb/mc(mb,5f)={mb/(mc_mb4/zm_b):.4f} (4f={mb/mc_mb4:.4f}) | "
              f"mb/ms(mb,5f)={mb/(ms_mb4/zm_b):.3f} (4f={mb/ms_mb4:.3f}) | mc/ms={mc_mb4/ms_mb4:.3f}")
    print(f"  PDG 2026 direct lattice avgs: mb/mc = 4.58+-0.01 | mb/ms = 53.88+-0.12 | mc/ms = 11.761+-0.047\n")

    # --- PART A.2: Full 1L EW + 4L QCD Matching Benchmarks at M_t ---
    # Also compute Buttazzo benchmark (Mt=173.10, MH=125.6, MW=80.384, MZ=91.1876, as=0.1184)
    bnd_but = build_mt_boundary(pdg, overrides={'Mt': 173.10, 'MH': 125.6, 'MW': 80.384, 'MZ': 91.1876, 'alpha_s_MZ': 0.1184})
    yt_but = bnd_but['y_Mt']['t']
    yt_pdg, yb_pdg, ytau_pdg = bnd['y_Mt']['t'], bnd['y_Mt']['b'], bnd['y_Mt']['tau']
    print("=== PART A.2: FULL 1L EW (FJ) + 4L QCD + 2L QCDxEW MATCHING AT M_t ===")
    print(f"  v_GF = {bnd['v_gf']:.5f} GeV | v_MSbar(M_t) = {bnd['v_gf']*(1.0 - bnd['dEW']['minus_dv']):.5f} GeV (-delta_v = {bnd['dEW']['minus_dv']*100:+.4f}%)")
    print(f"  1L EW shifts: dEW_t={bnd['dEW']['t']*100:+.4f}% (+dQCDxEW=-0.1100%), dEW_b={bnd['dEW']['b']*100:+.4f}%, dEW_l={bnd['dEW']['l']*100:+.4f}%")
    print(f"  2L QED m_l(MZ) [MeV]: e={bnd['mMt_qcd']['e']*1e3:.4f} (at Mt), MZ: e={lepton_pole_to_mz_qed2(pdg)[0]['e']:.5f}, "
          f"mu={lepton_pole_to_mz_qed2(pdg)[0]['mu']:.4f}, tau={lepton_pole_to_mz_qed2(pdg)[0]['tau']:.3f} (mu/e={lepton_pole_to_mz_qed2(pdg)[0]['mu']/lepton_pole_to_mz_qed2(pdg)[0]['e']:.4f})")
    print(f"  PDG26 @ Mt={bnd['mt_pole']:.2f}: y_t={yt_pdg:.5f} (bench 0.934-0.937: {((yt_pdg/0.9355)-1)*100:+.3f}% vs mid), "
          f"y_b={yb_pdg:.6f} (bench 0.0155-0.0158: {((yb_pdg/0.01565)-1)*100:+.3f}%), "
          f"y_tau={ytau_pdg:.6f} (bench 0.01000-0.01007: {((ytau_pdg/0.010035)-1)*100:+.3f}%)")
    print(f"  Buttazzo inputs (Mt=173.10, as=0.1184): y_t(M_t) = {yt_but:.5f} vs Buttazzo NNLO 0.93558 (diff = {((yt_but/0.93558)-1)*100:+.3f}%)\n")

    # --- PART A.3: 2L vs 3L SM RGE at 10^16 GeV ---
    res_2L = eval_at_scale(pdg, bnd, B0s, Msss, ts, e8_ph, mu=1e16, three_loop=False)
    res_3L = eval_at_scale(pdg, bnd, B0s, Msss, ts, e8_ph, mu=1e16, three_loop=True, c_g3y2=0.0)
    res_3Ly = eval_at_scale(pdg, bnd, B0s, Msss, ts, e8_ph, mu=1e16, three_loop=True, c_g3y2=3827.0 / 6.0 - 114.0 * Z3)
    print("=== PART A.3: 2-LOOP vs 3-LOOP SM RGE (M_t -> 10^16 GeV) ===")
    for tag, rr in [('2L SM RGE', res_2L), ('3L SM (g3^7,g3^5y^2,g3^6)', res_3L), ('3L SM (+g3^4*yt^2)', res_3Ly)]:
        print(f"  {tag:26s}: g=({rr['g16'][0]:.6f},{rr['g16'][1]:.6f},{rr['g16'][2]:.6f}) yt={rr['g16'][4]:.6f} | "
              f"chi2_17={rr['obs']['chi2_17']:.4f} | sc_yt={rr['obs']['sc_yt_norm']:.6f} | tanb_opt={rr['obs']['tanb_opt']:.5f}")
    print("  17-obs scorecard @ 10^16 (3L SM RGE):")
    for i, nm in enumerate(NAMES17):
        pv, tv = (res_3L['pr16'][i], res_3L['tgt16'][i]) if i < 16 else (pdg['ckm']['d_ckm_deg']['val'] * math.exp(res_3L['pulls17'][16] * SIGMA17_PDG[16]), pdg['ckm']['d_ckm_deg']['val'])
        print(f"    {nm:8s}: pred={pv:10.5g} tgt={tv:10.5g} miss={(pv/tv-1)*100:+6.2f}% pull24={res_3L['pulls17'][i]:+6.2f}s")
    print()

    # --- PART A.4: Propagate PDG26 uncertainties & Side-by-Side 37-Obs Comparison vs run2113 ---
    with open(os.path.join(ROOT, 'sims', 'run2113', 'results.json')) as f:
        r2113 = json.load(f)

    def get_sigma_pred(mu_eval):
        shifts = [
            ('alpha_s_MZ', pdg['const']['alpha_s_MZ']['ep'], pdg['const']['alpha_s_MZ']['val']),
            ('Mt', pdg['db']['t_dir']['ep'], pdg['db']['t_dir']['val']),
            ('MZ', pdg['db']['MZ']['ep'], pdg['db']['MZ']['val']),
            ('s2w_ms_MZ', pdg['const']['s2w_ms_MZ']['ep'], pdg['const']['s2w_ms_MZ']['val']),
            ('alpha_ms_inv_MZ', pdg['const']['alpha_ms_inv_MZ']['ep'], pdg['const']['alpha_ms_inv_MZ']['val']),
            ('vew', pdg['const']['vew']['ep'], pdg['const']['vew']['val']),
        ]
        sp = {k: 0.0 for k in res_3L['obs']}
        for pname, step, base_v in shifts:
            rp = eval_at_scale(pdg, build_mt_boundary(pdg, {pname: base_v + step}), B0s, Msss, ts, e8_ph, mu_eval, True)['obs']
            rm = eval_at_scale(pdg, build_mt_boundary(pdg, {pname: base_v - step}), B0s, Msss, ts, e8_ph, mu_eval, True)['obs']
            for k in sp:
                sp[k] = math.hypot(sp[k], 0.5 * abs(rp[k] - rm[k]))
        return sp

    sp_16 = get_sigma_pred(1e16)
    rows_16 = build_37_tally(pdg, res_3L, sp_16)
    rows_2113_map = {r['key']: r for r in r2113['summary_rows']}

    print("=== PART A.4: 37-OBSERVABLE PDG 2026 SCORECARD SIDE-BY-SIDE (run2113 vs run2114 @ 10^16) ===")
    print(f"{'Observable':18s} {'PDG26':>11s} {'r2113':>11s} {'r2114':>11s} {'Err%14':>8s} {'z_exp13':>8s} {'z_exp14':>8s} {'z_cmb13':>8s} {'z_cmb14':>8s}")
    for r in rows_16:
        r13 = rows_2113_map[r['key']]
        print(f"{r['name']:18s} {r['pdg']:11.5g} {r13['pred']:11.5g} {r['pred']:11.5g} "
              f"{r['err_pct']:+7.2f}% {r13['z_exp']:+8.2f} {r['z_exp']:+8.2f} {r13['z_comb']:+8.2f} {r['z_comb']:+8.2f}")

    def tally_str(rows):
        n = len(rows)
        re = [sum(1 for r in rows if abs(r['z_exp']) <= k) for k in (1, 2, 3)]
        rc = [sum(1 for r in rows if abs(r['z_comb']) <= k) for k in (1, 2, 3)]
        return f"z_exp <=1/2/3s: {re[0]}/{n}, {re[1]}/{n}, {re[2]}/{n} | z_comb <=1/2/3s: {rc[0]}/{n}, {rc[1]}/{n}, {rc[2]}/{n}", re, rc

    ts14, re14, rc14 = tally_str(rows_16)
    print(f"  r2113 (2L/3L): z_exp <=1/2/3s: {r2113['counts']['raw'][0]}/37, {r2113['counts']['raw'][1]}/37, {r2113['counts']['raw'][2]}/37 | "
          f"z_comb <=1/2/3s: {r2113['counts']['comb'][0]}/37, {r2113['counts']['comb'][1]}/37, {r2113['counts']['comb'][2]}/37")
    print(f"  r2114 (1e16) : {ts14}")
    print(f"  Key checks @ 1e16: tanb_opt = {res_3L['obs']['tanb_opt']:.5f} (pi={math.pi:.5f}, dev={(res_3L['obs']['tanb_opt']/math.pi-1)*100:+.3f}% vs r2113 3.1248/-0.54%), "
          f"m_b(m_b) = {res_3L['obs']['m_b_mb']:.5f} GeV, Q_L = {res_3L['obs']['Q_L']:.6f}, m_s(2 GeV, 4f alt) = {res_3L['obs']['m_s_2_alt']:.2f} MeV\n")

    # --- PART B: Pinpointing mu_* from E_8 (log10(mu) in [15.0, 17.5]) ---
    def eval_scan_pt(log_mu, want_delta_opt=False):
        mu_v = 10.0 ** log_mu
        g1_Mt, g2_Mt, g3_Mt = bnd['g_Mt']
        g1, g2, g3, Yu, Yd, Ye, kap, lam = run_sm_rge_3L(
            g1_Mt, g2_Mt, g3_Mt, bnd['Yu0'], bnd['Yd0'], bnd['Ye0'], bnd['kap0'], bnd['mt_pole'], mu_v, True, 0.0, 200, bnd['lam_mt']
        )
        tgt = _extract_tgt(Yu, Yd, Ye, kap, bnd['vew'], bnd['vew'])
        g_tup = (g1, g2, g3, lam, float(la.svd(Yu, compute_uv=False)[0]))
        delta0 = (g2 ** 2 + g3 ** 2) / 8.0
        c2, m17, _, pr16, _, _, info = eval_with_const(RHO, delta0, B0s, Msss, ts, g_tup, tgt, e8_ph, 'Gauge-1.389', 1.0, pdg['ckm']['d_ckm_deg']['val'])
        Uc = info['mats'][0]
        sc_yt = float(g_tup[4] / (math.pi * float(la.svdvals(Uc)[0])))
        tb_opt = math.pi * (pr16[6] / tgt[6])
        d_opt = delta0
        if want_delta_opt:
            opt = minimize_scalar(lambda d: eval_with_const(RHO, d, B0s, Msss, ts, g_tup, tgt, e8_ph, 'Gauge-1.389', 1.0, pdg['ckm']['d_ckm_deg']['val'])[0],
                                  bounds=(0.04, 0.09), method='bounded')
            d_opt = float(opt.x)
        return dict(log_mu=log_mu, mu=mu_v, g=(g1, g2, g3), sc_yt=sc_yt, chi2=c2, m17=m17, tb_opt=tb_opt, delta0=delta0, d_opt=d_opt, info=info)

    lmu_35 = brentq(lambda x: eval_scan_pt(x)['sc_yt'] - 0.6, 15.0, 17.5, xtol=1e-6)
    lmu_tb = brentq(lambda x: eval_scan_pt(x)['tb_opt'] - math.pi, 15.0, 17.5, xtol=1e-6)
    lmu_dl = brentq(lambda x: (eval_scan_pt(x, True)['d_opt'] - eval_scan_pt(x)['delta0']), 15.0, 17.5, xtol=1e-5)
    lmu_23 = brentq(lambda x: (lambda p: p['g'][1] - p['g'][2])(eval_scan_pt(x)), 15.0, 17.5, xtol=1e-6)
    opt_min = minimize_scalar(lambda x: eval_scan_pt(x)['chi2'], bounds=(15.0, 17.5), method='bounded')
    lmu_min = float(opt_min.x)

    print("=== PART B.1: PRECISION SCALE PINPOINTING (log10(mu) in [15.0, 17.5]) ===")
    scales = {}
    for sname, lx in [('mu_{3/5} (kap0=3/5)', lmu_35), ('mu_tanb (tb_opt=pi)', lmu_tb),
                      ('mu_delta (d_opt=d0)', lmu_dl), ('mu_min (min chi2_17)', lmu_min), ('mu_23 (g2 == g3)', lmu_23)]:
        pt = eval_scan_pt(lx, want_delta_opt=True)
        scales[sname] = pt
        print(f"  {sname:22s}: log10(mu)={lx:.5f} (mu={pt['mu']:.5e} GeV) | chi2_17={pt['chi2']:.4f} | sc_yt={pt['sc_yt']:.6f} | "
              f"tb_opt={pt['tb_opt']:.5f} | d_opt/d0={pt['d_opt']/pt['delta0']:.5f} | g2/g3={pt['g'][1]/pt['g'][2]:.5f}")
    print()

    # --- PART B.2: Evaluate fully self-consistent 0p scale mu_* = mu_{3/5} ---
    mu_star = 10.0 ** lmu_35
    res_star = eval_at_scale(pdg, bnd, B0s, Msss, ts, e8_ph, mu=mu_star, three_loop=True)
    sp_star = get_sigma_pred(mu_star)
    rows_star = build_37_tally(pdg, res_star, sp_star)
    ts_star, re_star, rc_star = tally_str(rows_star)
    # Pass 2 self-consistency at mu_*
    res_star_p2 = eval_at_scale(pdg, bnd, B0s, Msss, ts, e8_ph, mu=mu_star, three_loop=True,
                                yuk_override=(res_star['Yu_Mt'], res_star['Yd_Mt'], res_star['Ye_Mt'], res_star['kap_Mt']))

    print(f"=== PART B.2: FULLY SELF-CONSISTENT 0p SCALE mu_* = mu_{{3/5}} = {mu_star:.5e} GeV (NO 10^16 BY HAND) ===")
    print(f"  chi2_17(SIGMA17_PDG): {res_star['obs']['chi2_17']:.4f} (vs 1e16: {res_3L['obs']['chi2_17']:.4f}) | Pass-2 chi2_17 = {res_star_p2['obs']['chi2_17']:.4f}")
    print(f"  max17 = {res_star['obs']['max17']:.4f}x | sc_yt_norm = {res_star['obs']['sc_yt_norm']:.6f} | tanb_opt = {res_star['obs']['tanb_opt']:.5f}")
    print(f"  Tally (mu_*): {ts_star}")
    for k in ('m_t_pole', 'm_b_mb', 'm_c_mc', 'm_s_2', 'm_tau', 'm_mu', 'm_e', 'mb_mc_mb', 'mb_ms_mb', 'mu_e'):
        r = next(x for x in rows_star if x['key'] == k)
        print(f"    {r['name']:18s}: pred={r['pred']:10.5g} vs PDG={r['pdg']:10.5g} ({r['err_pct']:+6.2f}%, z_exp={r['z_exp']:+8.2f}, z_comb={r['z_comb']:+7.2f})")
    print()

    # --- PART B.3: Structural E8 / Lattice / Planck Anchors for mu_* ---
    M_P = 1.22089e19
    M_Pred = 2.43536e18
    M_cell = M_P / 1.311
    g1s, g2s, g3s = res_star['g16'][:3]
    a1s, a2s, a3s = g1s ** 2 / (4 * math.pi), g2s ** 2 / (4 * math.pi), g3s ** 2 / (4 * math.pi)
    a23_avg = 0.5 * (a2s + a3s)
    B_st, M2_st, M1_st = res_star['info']['B'], res_star['info']['M2'], res_star['info']['M1']
    anchors = [
        ('|roots(E8)| = 240', 240.0), ('dim(E8) = 248', 248.0),
        ('M1', M1_st), ('D(25)', nl.DIST[25]), ('D(38)', nl.DIST[38]),
        ('rho^25', RHO ** 25), ('rho^26', RHO ** 26),
        ('4pi/a1(mu*)', 4 * math.pi / a1s), ('4pi/a2(mu*)', 4 * math.pi / a2s),
        ('4pi/a3(mu*)', 4 * math.pi / a3s), ('4pi/a23_avg', 4 * math.pi / a23_avg),
        ('1/a1(mu*)', 1 / a1s), ('1/a2(mu*)', 1 / a2s), ('1/a3(mu*)', 1 / a3s), ('1/a23_avg', 1 / a23_avg),
        ('rho*M1', RHO * M1_st), ('pi*M1', math.pi * M1_st), ('2*pi*M2', 2 * math.pi * M2_st),
        ('B*M2', B_st * M2_st), ('pi*B*M2', math.pi * B_st * M2_st), ('M2^2', M2_st ** 2),
        ('240*pi', 240 * math.pi), ('248*pi', 248 * math.pi), ('240*rho', 240 * RHO), ('248*rho', 248 * RHO),
        ('10*M2', 10.0 * M2_st), ('B^2', B_st ** 2), ('M1/pi', M1_st / math.pi), ('M1/rho', M1_st / RHO),
    ]
    print("=== PART B.3: STRUCTURAL E_8 / LATTICE / PLANCK ANCHORS FOR mu_* ===")
    print(f"  mu_* = {mu_star:.5e} GeV | M_P/mu_* = {M_P/mu_star:.4f} | M_P^red/mu_* = {M_Pred/mu_star:.4f} | M_cell/mu_* = {M_cell/mu_star:.4f}")
    hits = []
    for ptag, Mp_val in [('M_P', M_P), ('M_P^red', M_Pred), ('M_cell', M_cell)]:
        ratio = Mp_val / mu_star
        for aname, aval in anchors:
            miss = (aval / ratio - 1.0) * 100.0
            hits.append((abs(miss), ptag, ratio, aname, aval, miss))
    hits.sort()
    print("  Closest 15 structural ratios (honest % misses):")
    for _, ptag, ratio, aname, aval, miss in hits[:15]:
        print(f"    {ptag:8s}/mu_* = {ratio:9.4f}  vs  {aname:15s} = {aval:9.4f}  (miss = {miss:+6.2f}%)")

    out_json = dict(
        elapsed_s=round(time.time() - t0, 3),
        mt_matching=dict(v_MS=bnd['v_gf'] * (1.0 - bnd['dEW']['minus_dv']), y_Mt=bnd['y_Mt'], y_t_buttazzo=yt_but, dEW=bnd['dEW']),
        rge_1e16=dict(c2_2L=res_2L['obs']['chi2_17'], c2_3L=res_3L['obs']['chi2_17'], c2_3Ly=res_3Ly['obs']['chi2_17']),
        scales={k: dict(log10_mu=v['log_mu'], mu=v['mu'], chi2=v['chi2'], sc_yt=v['sc_yt'], tb_opt=v['tb_opt']) for k, v in scales.items()},
        obs_1e16=res_3L['obs'], obs_star=res_star['obs'],
        counts_1e16=dict(raw=re14, comb=rc14), counts_star=dict(raw=re_star, comb=rc_star),
        rows_1e16=rows_16, rows_star=rows_star,
        top_anchors=[dict(anchor=h[1], ratio=h[2], const=h[3], val=h[4], miss_pct=h[5]) for h in hits[:15]],
    )
    with open(os.path.join(HERE, 'results.json'), 'w') as f:
        json.dump(out_json, f, indent=2)
    print(f"\nSaved results.json | Runtime: {time.time() - t0:.2f}s")


if __name__ == '__main__':
    main()

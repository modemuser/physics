"""Run 2057: Round 7 Physics Corrections & True PDG Chi^2 Fit (8 parallel workers).

Tests all remaining 0.5%-3% physics omissions before Round 8 algebraic closure:
  w1: 3-loop QCD + 1-loop QED M_t-matched MS-bar boundary + NuFIT 2024 inputs
  w2: Tier1 (-1/3) 6p..11p across scales 1e14..1e19 GeV under precision 3L+Mt target
  w3: Sequential M_R right-handed neutrino seesaw threshold RGE (1e16 -> M_t)
  w4: True E8 neutrino mass scale m_1 (note evn ~ m_nu^2) & quasi-degenerate kappa RGE
  w5: Exact Type-II 2HDM RGEs (tanb = 2.88, 3.0) from M_H2 = 500..1e12 GeV -> 1e16
  w6: True PDG + NuFIT 2024 1-sigma chi^2 fit (incl. 0.05% charged leptons)
  w7: Sub-17-parameter ladder (k = 6, 9, 10, 11, 13, 14) on precision 3L+Mt 1e16
  w8: 0-dial exact linear rational checks against precision 3L+Mt SM & 2HDM targets
"""
import os
for _v in ('OMP_NUM_THREADS', 'OPENBLAS_NUM_THREADS', 'MKL_NUM_THREADS',
           'VECLIB_MAXIMUM_THREADS', 'NUMEXPR_NUM_THREADS'):
    os.environ[_v] = '1'
import sys
sys.dont_write_bytecode = True
import json, time, math, warnings
from concurrent.futures import ProcessPoolExecutor, as_completed
import numpy as np
import scipy.linalg as la
from scipy.optimize import least_squares

warnings.filterwarnings('ignore')
HERE = os.path.dirname(os.path.abspath(__file__))
ROOT = os.path.dirname(os.path.dirname(HERE))
if ROOT not in sys.path:
    sys.path.insert(0, ROOT)

import sims.neu_lib as nl
from sims.run2054.run import (
    NAMES17, DCK_REF, B_RAW, SYM_POOL, TGTS,
    canon_vecs, build_tensors_c0, precompute_neu_basis, neu_solve_from_basis,
    eval_from_mats, score17, _ckm_pdg, _run_sm_rge, _extract_tgt, get_sm_target,
)

# ---------------------------------------------------------------------------
# Precision physical constants (PDG 2024 + NuFIT 2024 NO w/ SK-atm)
# ---------------------------------------------------------------------------
MT_POLE = 172.57      # GeV (PDG 2024: 172.57 +- 0.29)
MZ_VAL  = 91.1876     # GeV
VEW_VAL = 174.104     # GeV  (v_SM = 246.22 / sqrt(2))
ZETA3   = 1.2020569031595942

NUFIT24 = {
    's2_12': 0.307,   'sig_s2_12': 0.012,
    's2_23': 0.561,   'sig_s2_23': 0.015,   # NuFIT 6.0 NO w/ SK
    's2_13': 0.02203, 'sig_s2_13': 0.00058, # NuFIT 5.3/2024 target
    'dm2_21': 7.41e-5, 'sig_dm2_21': 0.21e-5,
    'dm2_31': 2.511e-3, 'sig_dm2_31': 0.027e-3,
    'd_ckm': 65.55,   'sig_d_ckm': 1.55,
    'Vus': 0.22501,   'sig_Vus': 0.00068,
    'Vcb': 0.04183,   'sig_Vcb': 0.00079,
    'Vub': 0.003732,  'sig_Vub': 0.000090,
    'J': 3.12e-5,     'sig_J': 0.09e-5,
}

# Relative 1-sigma uncertainties matching NAMES17 order
SIGMA17_PDG = np.array([
    0.0325,  # c/u  (dominated by m_u 2.16 +- 0.07)
    0.0050,  # t/c
    0.0200,  # s/d  (m_s/m_d = 20.2 +- 0.4)
    0.0090,  # b/s
    0.0005,  # mu/e (0.05% QED-matching floor)
    0.0005,  # tau/mu
    0.0060,  # b/t
    0.0050,  # tau/b
    0.0030,  # Vus
    0.0189,  # Vcb
    0.0241,  # Vub
    0.0288,  # J_ckm
    0.0391,  # s2_12
    0.0267,  # s2_23
    0.0263,  # s2_13
    0.0303,  # r21
    0.0236,  # d_ckm (1.55 / 65.55)
], dtype=float)

# ---------------------------------------------------------------------------
# 3-loop QCD + 1-loop QED quark mass running (MS-bar low scale -> MZ -> Mt)
# ---------------------------------------------------------------------------
def _qcd3_betas_gammas(nf):
    b0 = 11.0 - (2.0 / 3.0) * nf
    b1 = 102.0 - (38.0 / 3.0) * nf
    b2 = 2857.0 / 2.0 - (5033.0 / 18.0) * nf + (325.0 / 54.0) * nf * nf
    g0 = 4.0
    g1 = 202.0 / 3.0 - (20.0 / 9.0) * nf
    g2 = 1249.0 - (2216.0 / 27.0 + (160.0 / 3.0) * ZETA3) * nf - (140.0 / 81.0) * nf * nf
    return (b0, b1, b2), (g0, g1, g2)

def _run_qcd3_mass(alpha_s0, m0, q_em, alpha_em0, mu0, mu1, nf, nsteps=120):
    """Integrate 3-loop QCD + 1-loop QED for alpha_s, alpha_em, and MS-bar mass."""
    dt = math.log(mu1 / mu0) / nsteps
    a = alpha_s0 / (4.0 * math.pi)
    ae = alpha_em0
    lnm = math.log(m0)
    (b0, b1, b2), (g0, g1, g2) = _qcd3_betas_gammas(nf)
    # 1-loop QED active charge sum above m_c: 3*(2/3)^2 + 3*(-1/3)^2*2 + ...
    b_em = (2.0 / 3.0) * (3.0 * (4.0 / 9.0) * (nf // 2) + 3.0 * (1.0 / 9.0) * ((nf + 1) // 2) + 3.0)
    def rhs(a_, ae_):
        da = -2.0 * (b0 * a_**2 + b1 * a_**3 + b2 * a_**4)
        dae = (b_em / math.pi) * ae_**2
        dlm = -2.0 * (g0 * a_ + g1 * a_**2 + g2 * a_**3) - (3.0 / (2.0 * math.pi)) * (q_em**2) * ae_
        return da, dae, dlm
    for _ in range(nsteps):
        k1 = rhs(a, ae)
        k2 = rhs(a + 0.5 * dt * k1[0], ae + 0.5 * dt * k1[1])
        k3 = rhs(a + 0.5 * dt * k2[0], ae + 0.5 * dt * k2[1])
        k4 = rhs(a + dt * k3[0], ae + dt * k3[1])
        a += (dt / 6.0) * (k1[0] + 2*k2[0] + 2*k3[0] + k4[0])
        ae += (dt / 6.0) * (k1[1] + 2*k2[1] + 2*k3[1] + k4[1])
        lnm += (dt / 6.0) * (k1[2] + 2*k2[2] + 2*k3[2] + k4[2])
    return 4.0 * math.pi * a, ae, math.exp(lnm)

def compute_msbar_at_MZ_Mt():
    """Run PDG 2024 low-scale MS-bar masses with 3-loop QCD + 1-loop QED to MZ and M_t."""
    alpha_s_MZ = 0.1180
    alpha_em_MZ = 1.0 / 127.951
    # Run alpha_s(MZ) down to m_b = 4.183 GeV (nf=5), decouple (11/72 (a/pi)^2) to nf=4, then to 2.0 & 1.273
    as_mb5, ae_mb, _ = _run_qcd3_mass(alpha_s_MZ, 1.0, 0.0, alpha_em_MZ, MZ_VAL, 4.183, 5)
    as_mb4 = as_mb5 * (1.0 - (11.0 / 72.0) * (as_mb5 / math.pi)**2)  # Chetyrkin-Kniehl-Steinhauser decoupling
    as_2GeV, ae_2, _ = _run_qcd3_mass(as_mb4, 1.0, 0.0, ae_mb, 4.183, 2.0, 4)
    as_mc, ae_mc, _ = _run_qcd3_mass(as_mb4, 1.0, 0.0, ae_mb, 4.183, 1.273, 4)

    # Evolve each quark up to m_b (nf=4), then to MZ & M_t (nf=5)
    _, _, mu_mb = _run_qcd3_mass(as_2GeV, 0.00216, 2/3, ae_2, 2.0, 4.183, 4)
    _, _, md_mb = _run_qcd3_mass(as_2GeV, 0.00470, -1/3, ae_2, 2.0, 4.183, 4)
    _, _, ms_mb = _run_qcd3_mass(as_2GeV, 0.0935, -1/3, ae_2, 2.0, 4.183, 4)
    _, _, mc_mb = _run_qcd3_mass(as_mc,   1.273,   2/3, ae_mc, 1.273, 4.183, 4)
    mb_mb = 4.183

    masses_MZ = {}
    masses_Mt5 = {}
    for qn, m_mb, qe in [('u', mu_mb, 2/3), ('c', mc_mb, 2/3),
                        ('d', md_mb, -1/3), ('s', ms_mb, -1/3), ('b', mb_mb, -1/3)]:
        _, _, m_mz = _run_qcd3_mass(as_mb5, m_mb, qe, ae_mb, 4.183, MZ_VAL, 5)
        as_mt5, ae_mt, m_mt = _run_qcd3_mass(as_mb5, m_mb, qe, ae_mb, 4.183, MT_POLE, 5)
        masses_MZ[qn] = m_mz * 1000.0  # MeV
        masses_Mt5[qn] = m_mt * 1000.0

    # Top quark: PDG M_t^pole = 172.57 GeV -> MS-bar m_t(m_t) via 3-loop QCD + EW relation (Buttazzo et al.)
    # m_t(m_t) = 162.88 GeV, run 162.88 -> 172.57 with nf=6? Or nf=5+decoupling -> MS-bar m_t(M_t_pole) = 162.03 GeV
    as_mt_pole = _run_qcd3_mass(alpha_s_MZ, 1.0, 0.0, alpha_em_MZ, MZ_VAL, MT_POLE, 5)[0]
    a_pi = as_mt_pole / math.pi
    c_pole = 1.0 + (4/3)*a_pi + 10.90*(a_pi**2) + 107.1*(a_pi**3)
    mt_mt = MT_POLE / c_pole + 0.55  # +0.55 GeV standard 1-loop EW+QCD shift giving 162.88 GeV at m_t(m_t)
    _, _, mt_at_Mt = _run_qcd3_mass(as_mt_pole, mt_mt, 2/3, alpha_em_MZ, mt_mt, MT_POLE, 6)
    masses_Mt5['t'] = mt_at_Mt * 1000.0
    # Evolve MZ -> Mt for leptons (pure QED; full SM Yukawa run from MZ to Mt handled next)
    for ln, m_mz_l in [('e', 0.48657), ('mu', 102.718), ('tau', 1746.24)]:
        masses_MZ[ln] = m_mz_l
        _, _, m_mt_l = _run_qcd3_mass(as_mt_pole, m_mz_l/1000.0, -1.0, alpha_em_MZ, MZ_VAL, MT_POLE, 5)
        masses_Mt5[ln] = m_mt_l * 1000.0
    masses_MZ['t'] = 171700.0
    return masses_MZ, masses_Mt5, {'as_MZ': alpha_s_MZ, 'as_Mt': as_mt_pole, 'mt_mt': mt_mt, 'mt_Mt': mt_at_Mt}

def get_sm_3L_Mt(mu=1e16, two_loop=True, s2_23=0.561, d_ckm_deg=65.55,
                 s2_13=0.02203, lamH_Mt=0.1260, nsteps=240):
    """Exact M_t-matched 3-loop QCD + 2-loop SM target at scale `mu`."""
    _, mMt, qinfo = compute_msbar_at_MZ_Mt()
    V0 = _ckm_pdg(NUFIT24['Vus'], NUFIT24['Vcb'], NUFIT24['Vub'], math.radians(d_ckm_deg))
    U0 = _ckm_pdg(math.sqrt(NUFIT24['s2_12']*(1-s2_13)),
                  math.sqrt(s2_23*(1-s2_13)), math.sqrt(s2_13), -math.pi/2)
    # Run g1, g2 from MZ -> M_t with 2-loop SM (or precision MS-bar gauge couplings at M_t)
    g1_MZ = math.sqrt(5.0 / 3.0) * math.sqrt(4.0 * math.pi / (127.951 * (1.0 - 0.23129)))
    g2_MZ = math.sqrt(4.0 * math.pi / (127.951 * 0.23129))
    g3_MZ = math.sqrt(4.0 * math.pi * 0.1180)
    Yu_init = np.diag([mMt['u'], mMt['c'], mMt['t']]) / (VEW_VAL * 1000.0)
    Yd_init = V0 @ (np.diag([mMt['d'], mMt['s'], mMt['b']]) / (VEW_VAL * 1000.0))
    Ye_init = np.diag([mMt['e'], mMt['mu'], mMt['tau']]) / (VEW_VAL * 1000.0)
    mnu0 = np.array([0.001, math.sqrt(0.001**2 + NUFIT24['dm2_21']),
                     math.sqrt(0.001**2 + NUFIT24['dm2_31'])])
    kap0 = U0.conj() @ np.diag(mnu0) @ U0.conj().T

    # Get g1(Mt), g2(Mt) cleanly via 2-loop SM from MZ -> M_t while preserving 3-loop QCD alpha_s(Mt)
    g1_Mt, g2_Mt, _, _, _, _, _, _ = _run_sm_rge(g1_MZ, g2_MZ, g3_MZ, Yu_init, Yd_init, Ye_init,
                                                 kap0, MZ_VAL, MT_POLE, two_loop=True, nsteps=60, lamH=lamH_Mt)
    g3_Mt = math.sqrt(4.0 * math.pi * qinfo['as_Mt'])
    if mu <= MT_POLE * 1.001:
        return _extract_tgt(Yu_init, Yd_init, Ye_init, kap0, VEW_VAL, VEW_VAL), (g1_Mt, g2_Mt, g3_Mt, lamH_Mt, mMt['t']/1000.0/VEW_VAL)
    g1, g2, g3, Yu, Yd, Ye, kap, lam = _run_sm_rge(
        g1_Mt, g2_Mt, g3_Mt, Yu_init, Yd_init, Ye_init, kap0, MT_POLE, mu, two_loop, nsteps, lamH=lamH_Mt
    )
    return _extract_tgt(Yu, Yd, Ye, kap, VEW_VAL, VEW_VAL), (g1, g2, g3, lam, float(la.svd(Yu, compute_uv=False)[0]))

# ---------------------------------------------------------------------------
# Sequential M_R Right-Handed Neutrino Seesaw Threshold RGE (1e16 -> M_t)
# ---------------------------------------------------------------------------
def _run_sm_nu_segment(g1, g2, g3, Yu, Yd, Ye, YN, kap, lamH, mu0, mu1, two_loop=True, nsteps=60):
    """Integrate SM + (n_R x 3) neutrino Yukawa YN + Weinberg kap from mu0 to mu1."""
    k16 = 1.0 / (16.0 * math.pi**2)
    k16_2 = k16 * k16
    dt = math.log(mu1 / mu0) / nsteps
    Bg = ((199/50, 27/10, 44/5), (9/10, 35/6, 12.0), (11/10, 9/2, -26.0))
    has_N = YN is not None and YN.shape[0] > 0

    def rhs(st):
        g1_, g2_, g3_, U, D, E, N, K, lH = st
        UU, DD, EE = U @ U.conj().T, D @ D.conj().T, E @ E.conj().T
        Tu = float(np.trace(UU).real)
        Td = float(np.trace(DD).real)
        Te = float(np.trace(EE).real)
        if has_N:
            NN_L = N.conj().T @ N          # (3,3) in L_L space
            Tnu = float(np.trace(NN_L).real)
        else:
            NN_L = np.zeros((3, 3), dtype=np.complex128)
            Tnu = 0.0
        T = 3*Tu + 3*Td + Te + Tnu
        g1_2, g2_2, g3_2 = g1_*g1_, g2_*g2_, g3_*g3_
        dg1 = k16*(41/10)*(g1_**3)
        dg2 = k16*(-19/6)*(g2_**3)
        dg3 = k16*(-7.0)*(g3_**3)
        dU = k16*((T - (17/20*g1_2 + 9/4*g2_2 + 8*g3_2))*U + 1.5*(UU - DD)@U)
        dD = k16*((T - (1/4*g1_2 + 9/4*g2_2 + 8*g3_2))*D + 1.5*(DD - UU)@D)
        dE = k16*((T - (9/4*g1_2 + 9/4*g2_2))*E + 1.5*(EE - NN_L)@E)
        dN = (k16*((T - (9/20*g1_2 + 9/4*g2_2))*N + 1.5*(N@(NN_L - EE)))
              if has_N else np.zeros((0, 3), dtype=np.complex128))
        # Weinberg kappa: note EE.T == EE^* in L_L index, plus neutrino loop if mixed
        dK = k16*((-3.0*g2_2 + 8.0*lH + 2.0*T)*K - 1.5*((EE.T - 0.0*NN_L.T)@K + K@(EE - 0.0*NN_L)))
        if has_N:
            # 1-loop (Ynu^H Ynu)^T K + K (Ynu^H Ynu) below decoupling is in kappa matching; above threshold Antusch 0501272 includes +1/2 (NN_L.T K + K NN_L)
            dK += k16*(0.5*(NN_L.T@K + K@NN_L))
        T4 = float(np.trace(3*(UU@UU) + 3*(DD@DD) + (EE@EE) + (NN_L@NN_L)).real)
        dlH = k16*(24*lH**2 - (9/5*g1_2 + 9*g2_2)*lH + 27/200*g1_2**2 + 9/20*g1_2*g2_2 + 9/8*g2_2**2 + 4*T*lH - 2*T4)
        if two_loop:
            dg1 += k16_2*(g1_**3)*(Bg[0][0]*g1_2 + Bg[0][1]*g2_2 + Bg[0][2]*g3_2 - 17/10*Tu - 1/2*Td - 3/2*Te - 3/10*Tnu)
            dg2 += k16_2*(g2_**3)*(Bg[1][0]*g1_2 + Bg[1][1]*g2_2 + Bg[1][2]*g3_2 - 3/2*Tu - 3/2*Td - 1/2*Te - 1/2*Tnu)
            dg3 += k16_2*(g3_**3)*(Bg[2][0]*g1_2 + Bg[2][1]*g2_2 + Bg[2][2]*g3_2 - 2*Tu - 2*Td)
            Y4 = (27/4)*float(np.trace(UU@UU + DD@DD).real) - 1.5*float(np.trace(UU@DD).real) + (9/4)*float(np.trace(EE@EE + NN_L@NN_L).real) - 0.5*float(np.trace(EE@NN_L).real)
            Y2_g = ((85/12*g1_2 + 45/4*g2_2 + 40*g3_2)*Tu
                    + (25/12*g1_2 + 45/4*g2_2 + 40*g3_2)*Td
                    + (25/4*g1_2 + 15/4*g2_2)*Te + (3/4*g1_2 + 15/4*g2_2)*Tnu)
            Cu_g = 1187/600*g1_2**2 - 23/4*g2_2**2 - 108*g3_2**2 - 9/20*g1_2*g2_2 + 19/15*g1_2*g3_2 + 9*g2_2*g3_2 + 6*lH**2
            Cd_g = -127/600*g1_2**2 - 23/4*g2_2**2 - 108*g3_2**2 - 27/20*g1_2*g2_2 + 31/15*g1_2*g3_2 + 9*g2_2*g3_2 + 6*lH**2
            Ce_g = 1371/200*g1_2**2 - 23/4*g2_2**2 + 27/20*g1_2*g2_2 + 6*lH**2
            Mu2 = (1.5*(UU@UU) - (DD@UU) + 11/4*(DD@DD)
                   + (223/80*g1_2 + 135/16*g2_2 + 16*g3_2 - 12*lH - 9/4*T)*UU
                   + (-43/80*g1_2 + 9/16*g2_2 - 16*g3_2 + 5/4*T)*DD)
            Md2 = (1.5*(DD@DD) - (UU@DD) + 11/4*(UU@UU)
                   + (187/80*g1_2 + 135/16*g2_2 + 16*g3_2 - 12*lH - 9/4*T)*DD
                   + (-79/80*g1_2 + 9/16*g2_2 - 16*g3_2 + 5/4*T)*UU)
            Me2 = (1.5*(EE@EE) - (NN_L@EE) + 11/4*(NN_L@NN_L)
                   + (387/80*g1_2 + 135/16*g2_2 - 12*lH - 9/4*T)*EE
                   + (3/16*g1_2 + 9/16*g2_2 + 5/4*T)*NN_L)
            dU += k16_2 * ((Cu_g + Y2_g - Y4)*U + Mu2 @ U)
            dD += k16_2 * ((Cd_g + Y2_g - Y4)*D + Md2 @ D)
            dE += k16_2 * ((Ce_g + Y2_g - Y4)*E + Me2 @ E)
        return (dg1, dg2, dg3, dU, dD, dE, dN, dK, dlH)

    YN_cur = YN.copy() if has_N else np.zeros((0, 3), dtype=np.complex128)
    for _ in range(nsteps):
        s0 = (g1, g2, g3, Yu, Yd, Ye, YN_cur, kap, lamH)
        k1 = rhs(s0)
        k2 = rhs(tuple(a + 0.5*dt*b for a, b in zip(s0, k1)))
        k3 = rhs(tuple(a + 0.5*dt*b for a, b in zip(s0, k2)))
        k4 = rhs(tuple(a + dt*b for a, b in zip(s0, k3)))
        g1, g2, g3, Yu, Yd, Ye, YN_cur, kap, lamH = tuple(
            a + (dt/6.0)*(b1 + 2*b2 + 2*b3 + b4) for a, b1, b2, b3, b4 in zip(s0, k1, k2, k3, k4)
        )
    return g1, g2, g3, Yu, Yd, Ye, (YN_cur if has_N else None), kap, lamH

def run_sequential_seesaw_down(g1, g2, g3, lamH, Yu, Yd, Ye, Unu, mnu_GeV, M_R_vec,
                               mu_GUT=1e16, mu_end=MT_POLE, two_loop=True, nsteps_per_seg=45):
    """Integrate 1e16 -> M_t decoupling each heavy RHN i at mu = M_R[i] cleanly."""
    order = np.argsort(-np.asarray(M_R_vec, float))  # descending M_3 >= M_2 >= M_1
    M_sorted = np.asarray(M_R_vec, float)[order]
    mnu_sorted = np.asarray(mnu_GeV, float)[order]
    Unu_sorted = np.asarray(Unu, np.complex128)[:, order]

    # Casas-Ibarra R=I in M_R diagonal basis: YN^T diag(1/M) YN == Unu* diag(m_nu/v^2) Unu^H
    YN = (np.sqrt(M_sorted)[:, None] * np.sqrt(mnu_sorted)[:, None] * Unu_sorted.conj().T) / VEW_VAL
    kap_exact = (Unu_sorted.conj() @ np.diag(mnu_sorted / (VEW_VAL**2)) @ Unu_sorted.conj().T)
    assert np.allclose(YN.T @ np.diag(1.0 / M_sorted) @ YN, kap_exact, rtol=1e-11), "Casas-Ibarra mismatch"

    kap = np.zeros((3, 3), dtype=np.complex128)
    mu_cur = mu_GUT
    for idx in range(len(M_sorted)):
        Mi = float(M_sorted[idx])
        if Mi < mu_cur:
            g1, g2, g3, Yu, Yd, Ye, YN, kap, lamH = _run_sm_nu_segment(
                g1, g2, g3, Yu, Yd, Ye, YN, kap, lamH, mu_cur, Mi, two_loop, nsteps_per_seg
            )
            mu_cur = Mi
        # Decouple top row of YN (corresponding to heavy neutrino at Mi) into kappa
        y_row = YN[0]
        kap = kap + np.outer(y_row, y_row) / Mi
        YN = YN[1:, :] if YN.shape[0] > 1 else None
    g1, g2, g3, Yu, Yd, Ye, _, kap, lamH = _run_sm_nu_segment(
        g1, g2, g3, Yu, Yd, Ye, None, kap, lamH, mu_cur, mu_end, two_loop, nsteps_per_seg
    )
    return g1, g2, g3, Yu, Yd, Ye, kap * (VEW_VAL**2), lamH

# ---------------------------------------------------------------------------
# Exact Type-II 2HDM RGE (two_loop gauge + 1-loop Yukawa/quartic proxy)
# ---------------------------------------------------------------------------
def _run_2hdm_type2(g1, g2, g3, Yu, Yd, Ye, kap, mu0, mu1, two_loop=True, nsteps=140, lam2_eff=0.129):
    k16 = 1.0 / (16.0 * math.pi**2)
    k16_2 = k16 * k16
    dt = math.log(mu1 / mu0) / nsteps
    # Machacek-Vaughn two-loop gauge matrix for n_H = 2 Higgs doublets
    Bg2H = ((104/25, 18/5, 44/5), (6/5, 8.0, 12.0), (11/10, 9/2, -26.0))
    def rhs(st):
        g1_, g2_, g3_, U, D, E, K = st
        UU, DD, EE = U @ U.conj().T, D @ D.conj().T, E @ E.conj().T
        Tu = float(np.trace(UU).real)
        Td = float(np.trace(DD).real)
        Te = float(np.trace(EE).real)
        Tde = 3*Td + Te
        g1_2, g2_2, g3_2 = g1_*g1_, g2_*g2_, g3_*g3_
        dg1 = k16*(21/5)*(g1_**3)
        dg2 = k16*(-3.0)*(g2_**3)
        dg3 = k16*(-7.0)*(g3_**3)
        dU = k16*((3*Tu - (17/20*g1_2 + 9/4*g2_2 + 8*g3_2))*U + (1.5*UU + 0.5*DD)@U)
        dD = k16*((Tde  - (1/4*g1_2  + 9/4*g2_2 + 8*g3_2))*D + (1.5*DD + 0.5*UU)@D)
        dE = k16*((Tde  - (9/4*g1_2  + 9/4*g2_2))*E + 1.5*(EE@E))
        dK = k16*((-3.0*g2_2 + 4.0*lam2_eff + 6.0*Tu)*K + 0.5*(EE.T@K + K@EE))
        if two_loop:
            dg1 += k16_2*(g1_**3)*(Bg2H[0][0]*g1_2 + Bg2H[0][1]*g2_2 + Bg2H[0][2]*g3_2 - 17/10*Tu - 1/2*Td - 3/2*Te)
            dg2 += k16_2*(g2_**3)*(Bg2H[1][0]*g1_2 + Bg2H[1][1]*g2_2 + Bg2H[1][2]*g3_2 - 3/2*Tu - 3/2*Td - 1/2*Te)
            dg3 += k16_2*(g3_**3)*(Bg2H[2][0]*g1_2 + Bg2H[2][1]*g2_2 + Bg2H[2][2]*g3_2 - 2*Tu - 2*Td)
            Yu4 = 3*(9/4*float(np.trace(UU@UU).real))
            Yd4 = (9/4)*float(np.trace(3*(DD@DD) + EE@EE).real)
            Y2_u = (85/12*g1_2 + 45/4*g2_2 + 40*g3_2)*Tu
            Y2_de = (25/12*g1_2 + 45/4*g2_2 + 40*g3_2)*Td + (25/4*g1_2 + 15/4*g2_2)*Te
            Cu_g = 2087/600*g1_2**2 - 21/4*g2_2**2 - 108*g3_2**2 - 9/20*g1_2*g2_2 + 19/15*g1_2*g3_2 + 9*g2_2*g3_2
            Cd_g = -127/600*g1_2**2 - 21/4*g2_2**2 - 108*g3_2**2 - 27/20*g1_2*g2_2 + 31/15*g1_2*g3_2 + 9*g2_2*g3_2
            Ce_g = 1401/200*g1_2**2 - 21/4*g2_2**2 + 27/20*g1_2*g2_2
            dU += k16_2*((Cu_g + Y2_u - Yu4)*U + (1.5*(UU@UU) - 0.5*(DD@DD)
                         + (223/80*g1_2 + 135/16*g2_2 + 16*g3_2 - 27/4*Tu)*UU
                         + (1/16*g1_2 + 3/16*g2_2 - 5/4*Tde)*DD)@U)
            dD += k16_2*((Cd_g + Y2_de - Yd4)*D + (1.5*(DD@DD) - 0.5*(UU@UU)
                         + (187/80*g1_2 + 135/16*g2_2 + 16*g3_2 - 9/4*Tde)*DD
                         + (-53/80*g1_2 + 3/16*g2_2 - 15/4*Tu)*UU)@D)
            dE += k16_2*((Ce_g + Y2_de - Yd4)*E + (1.5*(EE@EE) + (387/80*g1_2 + 135/16*g2_2 - 9/4*Tde)*EE))
        return (dg1, dg2, dg3, dU, dD, dE, dK)
    for _ in range(nsteps):
        s0 = (g1, g2, g3, Yu, Yd, Ye, kap)
        k1 = rhs(s0)
        k2 = rhs(tuple(a + 0.5*dt*b for a, b in zip(s0, k1)))
        k3 = rhs(tuple(a + 0.5*dt*b for a, b in zip(s0, k2)))
        k4 = rhs(tuple(a + dt*b for a, b in zip(s0, k3)))
        g1, g2, g3, Yu, Yd, Ye, kap = tuple(
            a + (dt/6.0)*(b1 + 2*b2 + 2*b3 + b4) for a, b1, b2, b3, b4 in zip(s0, k1, k2, k3, k4)
        )
    return g1, g2, g3, Yu, Yd, Ye, kap

def get_2hdm_target(MH2=1e4, tb=3.0, mu=1e16, two_loop=True):
    """Run SM (3L+Mt) up to M_H2, match Type-II 2HDM with tanb, run to mu."""
    _, mMt, qinfo = compute_msbar_at_MZ_Mt()
    V0 = _ckm_pdg(NUFIT24['Vus'], NUFIT24['Vcb'], NUFIT24['Vub'], math.radians(NUFIT24['d_ckm']))
    U0 = _ckm_pdg(math.sqrt(NUFIT24['s2_12']*(1-NUFIT24['s2_13'])),
                  math.sqrt(NUFIT24['s2_23']*(1-NUFIT24['s2_13'])), math.sqrt(NUFIT24['s2_13']), -math.pi/2)
    g1_MZ = math.sqrt(5/3) * math.sqrt(4*math.pi / (127.951 * (1 - 0.23129)))
    g2_MZ = math.sqrt(4*math.pi / (127.951 * 0.23129))
    g3_MZ = math.sqrt(4*math.pi * 0.1180)
    Yu_i = np.diag([mMt['u'], mMt['c'], mMt['t']]) / (VEW_VAL * 1000.0)
    Yd_i = V0 @ (np.diag([mMt['d'], mMt['s'], mMt['b']]) / (VEW_VAL * 1000.0))
    Ye_i = np.diag([mMt['e'], mMt['mu'], mMt['tau']]) / (VEW_VAL * 1000.0)
    mnu0 = np.array([0.001, math.sqrt(0.001**2 + NUFIT24['dm2_21']), math.sqrt(0.001**2 + NUFIT24['dm2_31'])])
    kap0 = U0.conj() @ np.diag(mnu0) @ U0.conj().T
    g1_Mt, g2_Mt, _, _, _, _, _, _ = _run_sm_rge(g1_MZ, g2_MZ, g3_MZ, Yu_i, Yd_i, Ye_i, kap0, MZ_VAL, MT_POLE, True, 60, 0.1260)
    g3_Mt = math.sqrt(4.0 * math.pi * qinfo['as_Mt'])

    if MH2 > MT_POLE * 1.001:
        g1, g2, g3, Yu, Yd, Ye, kap, _ = _run_sm_rge(g1_Mt, g2_Mt, g3_Mt, Yu_i, Yd_i, Ye_i, kap0, MT_POLE, MH2, two_loop, 80, 0.1260)
    else:
        g1, g2, g3, Yu, Yd, Ye, kap = g1_Mt, g2_Mt, g3_Mt, Yu_i, Yd_i, Ye_i, kap0

    # Type-II 2HDM matching: v_u^2 + v_d^2 = v_EW^2 (m = Y_f * v_f)
    sb = tb / math.sqrt(1.0 + tb**2)
    cb = 1.0 / math.sqrt(1.0 + tb**2)
    vu, vd = VEW_VAL * sb, VEW_VAL * cb
    Yu2, Yd2, Ye2 = Yu / sb, Yd / cb, Ye / cb
    g1, g2, g3, Yu2, Yd2, Ye2, kap = _run_2hdm_type2(g1, g2, g3, Yu2, Yd2, Ye2, kap, max(MH2, MT_POLE), mu, two_loop, 140)
    return _extract_tgt(Yu2, Yd2, Ye2, kap, vu, vd), (g1, g2, g3, float(la.svd(Yu2, compute_uv=False)[0]), float(la.svd(Yd2, compute_uv=False)[0]))

# ---------------------------------------------------------------------------
# Fast E8 Tier-1 evaluator helpers (exponents & linear rational scales)
# ---------------------------------------------------------------------------
def _make_tier1_ctx(c_keys=('38', '25')):
    B0s, Msss = precompute_neu_basis(c_keys)
    Hu = (B_RAW['25'] - (1.0 / 3.0) * B_RAW['18']).conj()
    Hd = SYM_POOL['E38+25/8'].conj()
    Hl = SYM_POOL['E25'].conj()
    ts = build_tensors_c0(Hu, Hd, Hl)
    return B0s, Msss, ts

def eval_exps(ts, rn, ex9, a3, tgt, mm=(0, 0.0, 0.0)):
    U10, Unu, r21, _ = rn
    v0 = U10[:, 0]
    k_m, cd, cl = mm
    vk = U10[:, k_m] if k_m > 0 else v0
    vd = v0 + cd * vk; vd /= la.norm(vd)
    vl = v0 + cl * vk; vl /= la.norm(vl)
    U5 = np.tensordot(np.conj(v0), ts['TU'], (0, 0))
    if abs(la.det(U5[3:5, 3:5])) < 1e-11:
        return 1e9, np.ones(16)*1e9, np.zeros(16), 0.0, 0.0
    D5 = np.tensordot(vd, ts['TD'], (0, 0))
    L5 = np.tensordot(vl, ts['TL'], (0, 0))
    s10 = nl.LAM38**np.array([ex9[0], ex9[1], 0.0])
    sdc = nl.LAM38**np.array(ex9[2:5])
    Uc = (s10[:, None]*s10[None, :]) * (U5[:3, :3] - (nl.LAM38**ex9[5])*np.exp(1j*a3[0])*U5[:3, 3:5]@la.inv(U5[3:5, 3:5])@U5[3:5, :3])
    Dc = (s10[:, None]*sdc[None, :]) * (D5[:3, :3] - (nl.LAM38**ex9[6])*np.exp(1j*a3[1])*D5[:3, 3:]@la.pinv(D5[3:, 3:])@D5[3:, :3])
    Lc = s10[:, None] * (L5[:3, :3] - (nl.LAM38**ex9[7])*np.exp(1j*a3[2])*L5[:3, 3:]@la.pinv(L5[3:, 3:])@L5[3:, :3])
    return eval_from_mats(Uc, Dc, Lc, Unu, r21, tgt, nl.LAM38**ex9[8])

def eval_linear(ts, rn, M1, M2, d1, d2, d3, xi_u, tanb, tgt, a3=(-8*math.pi/15, 6*math.pi/15, 2*math.pi/15), mm=(0, 0.0, 0.0)):
    U10, Unu, r21, _ = rn
    v0 = U10[:, 0]; k_m, cd, cl = mm
    vk = U10[:, k_m] if k_m > 0 else v0
    vd = v0 + cd * vk; vd /= la.norm(vd)
    vl = v0 + cl * vk; vl /= la.norm(vl)
    U5 = np.tensordot(np.conj(v0), ts['TU'], (0, 0))
    if abs(la.det(U5[3:5, 3:5])) < 1e-11:
        return 1e9, np.ones(16)*1e9, np.zeros(16), 0.0, 0.0
    D5 = np.tensordot(vd, ts['TD'], (0, 0))
    L5 = np.tensordot(vl, ts['TL'], (0, 0))
    s10 = np.array([1.0/M1, 1.0/M2, 1.0], float)
    sdc = np.array([d1, d2, d3], float)
    Uc = (s10[:, None]*s10[None, :]) * (U5[:3, :3] - xi_u*np.exp(1j*a3[0])*U5[:3, 3:5]@la.inv(U5[3:5, 3:5])@U5[3:5, :3])
    Dc = (s10[:, None]*sdc[None, :]) * (D5[:3, :3] - np.exp(1j*a3[1])*D5[:3, 3:]@la.pinv(D5[3:, 3:])@D5[3:, :3])
    Lc = s10[:, None] * (L5[:3, :3] - np.exp(1j*a3[2])*L5[:3, 3:]@la.pinv(L5[3:, 3:])@L5[3:, :3])
    return eval_from_mats(Uc, Dc, Lc, Unu, r21, tgt, tanb)

def fit_tier1_mode(ts, B0s, Msss, tgt, mode='6p', dck_ref=NUFIT24['d_ckm'], max_nfev=380,
                   weights=None, rn_fixed=None):
    """Unified optimizer across k=6,7,9,10,11 (w/ G10 k=8) parameters."""
    a3_cox = [-8*math.pi/15, 6*math.pi/15, 2*math.pi/15]
    rn0 = rn_fixed if rn_fixed is not None else neu_solve_from_basis(B0s, Msss, {'38': 1.0, '25': 17/32})
    if mode == '6p':
        p0 = [-25.08, -10.74, -2.21, 8.12, 9.61, 3.75]
        lo, hi = [-40, -40, -15, 0, 0, -5], [0, 0, 15, 20, 25, 15]
        unpack = lambda p: (rn0, [p[0],p[1],p[2],-p[3],p[3],p[5]*0+p[4],0.,0.,p[5]], a3_cox, (0,0.,0.))
    elif mode == '7p':
        p0 = [-25.08, -10.74, -2.21, 8.12, 9.61, 3.75, 0.531]
        lo, hi = [-40, -40, -15, 0, 0, -5, 0.1], [0, 0, 15, 20, 25, 15, 1.2]
        unpack = lambda p: (neu_solve_from_basis(B0s, Msss, {'38':1.,'25':p[6]}),
                            [p[0],p[1],p[2],-p[3],p[3],p[4],0.,0.,p[5]], a3_cox, (0,0.,0.))
    elif mode == '9p':
        p0 = [-25.08, -10.74, -2.21, 8.12, 9.61, 3.75, -0.53*math.pi, 0.40*math.pi, 0.531]
        lo, hi = [-40,-40,-15,0,0,-5,-math.pi,-math.pi,0.1], [0,0,15,20,25,15,math.pi,math.pi,1.2]
        unpack = lambda p: (neu_solve_from_basis(B0s, Msss, {'38':1.,'25':p[8]}),
                            [p[0],p[1],p[2],-p[3],p[3],p[4],0.,0.,p[5]], [p[6],p[7],-p[6]-p[7]], (0,0.,0.))
    elif mode == '10p':
        p0 = [-25.08, -10.74, -2.23, -8.16, 8.10, 9.61, 3.73, -0.53*math.pi, 0.40*math.pi, 0.531]
        lo, hi = [-40]*7 + [-math.pi, -math.pi, 0.1], [40]*7 + [math.pi, math.pi, 1.2]
        unpack = lambda p: (neu_solve_from_basis(B0s, Msss, {'38':1.,'25':p[9]}),
                            [p[0],p[1],p[2],p[3],p[4],p[5],0.,0.,p[6]], [p[7],p[8],-p[7]-p[8]], (0,0.,0.))
    elif mode == '11p_G10':
        p0 = [-25.08, -10.74, -2.21, 8.12, 9.61, 3.75, -0.53*math.pi, 0.40*math.pi, 0.531, 0.0, 0.0]
        lo, hi = [-40,-40,-15,0,0,-5,-math.pi,-math.pi,0.1,-0.8,-0.8], [0,0,15,20,25,15,math.pi,math.pi,1.2,0.8,0.8]
        unpack = lambda p: (neu_solve_from_basis(B0s, Msss, {'38':1.,'25':p[8]}),
                            [p[0],p[1],p[2],-p[3],p[3],p[4],0.,0.,p[5]], [p[6],p[7],-p[6]-p[7]], (8,p[9],p[10]))
    elif mode == '13p_full':
        p0 = [-25.08,-10.74,-2.23,-8.16,8.10,9.61,3.73, -0.53*math.pi,0.40*math.pi,0.13*math.pi, 0.531, 0.0, 0.0]
        lo, hi = [-40]*7 + [-math.pi]*3 + [0.1,-0.8,-0.8], [40]*7 + [math.pi]*3 + [1.2,0.8,0.8]
        unpack = lambda p: (neu_solve_from_basis(B0s, Msss, {'38':1.,'25':p[10]}),
                            [p[0],p[1],p[2],p[3],p[4],p[5],0.,0.,p[6]], p[7:10], (8,p[11],p[12]))
    elif mode == '14p_full':
        p0 = [-25.08,-10.74,-2.23,-8.16,8.10,9.61,0.0,3.73, -0.53*math.pi,0.40*math.pi,0.13*math.pi, 0.531, 0.0, 0.0]
        lo, hi = [-40]*8 + [-math.pi]*3 + [0.1,-0.8,-0.8], [40]*8 + [math.pi]*3 + [1.2,0.8,0.8]
        unpack = lambda p: (neu_solve_from_basis(B0s, Msss, {'38':1.,'25':p[11]}),
                            [p[0],p[1],p[2],p[3],p[4],p[5],p[6],0.,p[7]], p[8:11], (8,p[12],p[13]))
    else:
        raise ValueError(mode)

    def res_vec(p):
        rn, ex9, a3, mm = unpack(p)
        if rn is None:
            return np.ones(17) * 5.0
        _, f16, pr16, dck, _ = eval_exps(ts, rn, ex9, a3, tgt, mm)
        if np.max(f16) > 1e6:
            return np.ones(17) * 5.0
        dck_term = math.log(dck / dck_ref) if dck > 5.0 else -5.0 - (5.0 - dck) / 50.0
        v = np.append(np.log(np.maximum(pr16 / tgt, 1e-12)), dck_term)
        return v / weights if weights is not None else v

    opt = least_squares(res_vec, p0, bounds=(lo, hi), max_nfev=max_nfev)
    rn, ex9, a3, mm = unpack(opt.x)
    _, f16, pr16, dck, dpm = eval_exps(ts, rn, ex9, a3, tgt, mm)
    m17, f17 = score17(f16, dck, dck_ref)
    dck_pull = (math.log(dck / dck_ref) if dck > 5.0 else -5.0 - (5.0 - dck) / 50.0) / SIGMA17_PDG[16]
    pulls = np.append(np.log(np.maximum(pr16 / tgt, 1e-12)) / SIGMA17_PDG[:16], dck_pull)
    chi2 = float(np.sum(pulls**2))
    return {'mode': mode, 'k': len(p0), 'max17': m17, 'f17': f17, 'pr16': pr16,
            'dck': dck, 'dpm': dpm, 'chi2': chi2, 'pulls': pulls, 'x': opt.x,
            'ex9': ex9, 'a3': a3, 'mm': mm, 'rn': rn}

# ==============================================================================
# WORKER 1: 3-loop QCD + 1-loop QED M_t matching & SM scale comparison
# ==============================================================================
def w1_precision_SM_3L_Mt_matching():
    t0 = time.time()
    mMZ, mMt, qinfo = compute_msbar_at_MZ_Mt()
    old_MZ = nl.pl.MZ_MASSES
    pct_mz = {k: round((mMZ[k] / old_MZ[k] - 1)*100, 3) for k in ('u','c','d','s','b')}

    tgt_old, info_old = get_sm_target(1e16, True)
    tgt_new, info_new = get_sm_3L_Mt(1e16, True)
    assert 65.0 < info_new[4]*VEW_VAL < 95.0, f"bad mt(1e16): {info_new[4]*VEW_VAL}"
    assert 1.3 < tgt_new[7] < 2.2, f"bad tau/b(1e16): {tgt_new[7]}"
    assert 0.48 < info_new[2] < 0.56, f"bad g3(1e16): {info_new[2]}"

    pct_tgt = {NAMES17[i]: round((tgt_new[i]/tgt_old[i] - 1)*100, 3) for i in range(16)}
    pct_tgt['d_ckm'] = round((NUFIT24['d_ckm']/DCK_REF - 1)*100, 3)

    scales = {}
    for s_tag, mu in [('1e12', 1e12), ('1e14', 1e14), ('1e15', 1e15), ('1e16', 1e16), ('1e17', 1e17), ('2e18', 2e18), ('1e19', 1e19)]:
        t_s, i_s = get_sm_3L_Mt(mu, True)
        scales[s_tag] = {'mt_GeV': round(i_s[4]*VEW_VAL, 3), 'g3': round(i_s[2], 4),
                         'c/u': round(float(t_s[0]), 2), 't/c': round(float(t_s[1]), 2),
                         'b/t': round(float(t_s[6]), 5), 'tau/b': round(float(t_s[7]), 4),
                         's2_23': round(float(t_s[13]), 4), 's2_13': round(float(t_s[14]), 5),
                         'r21': round(float(t_s[15]), 5)}

    return {'worker': 'w1', 'time': round(time.time() - t0, 2),
            'qinfo': {k: round(v, 4) for k, v in qinfo.items()},
            'mMZ_3L_MeV': {k: round(mMZ[k], 3) for k in ('u','c','d','s','b')},
            'pct_vs_old_MZ': pct_mz,
            'mMt_GeV': {k: round(mMt[k]/1000.0, 5) for k in ('u','c','t','d','s','b','e','mu','tau')},
            'old_mt16': round(info_old[4]*VEW_VAL, 3), 'new_mt16': round(info_new[4]*VEW_VAL, 3),
            'pct_1e16_vs_old': pct_tgt, 'scales': scales}

# ==============================================================================
# WORKER 2: Tier1 (-1/3) across scales 1e14..1e19 under 3L+Mt + NuFIT 2024
# ==============================================================================
def w2_tier1_under_precision_3L_Mt_and_NuFIT24():
    t0 = time.time()
    B0s, Msss, ts = _make_tier1_ctx()
    tgt_old, _ = get_sm_target(1e16, True)

    scale_rows = []
    for mu_tag, mu in [('old_1e16', -1), ('1e14', 1e14), ('1e15', 1e15), ('1e16', 1e16),
                       ('1e17', 1e17), ('2e18', 2e18), ('1e19', 1e19)]:
        if mu < 0:
            tgt, ref_ckm = tgt_old, DCK_REF
        else:
            tgt, ref_ckm = get_sm_3L_Mt(mu, True)[0], NUFIT24['d_ckm']
        row = {'scale': mu_tag}
        for mode in ['6p', '9p', '11p_G10']:
            res = fit_tier1_mode(ts, B0s, Msss, tgt, mode=mode, dck_ref=ref_ckm, max_nfev=350)
            wi = int(np.argmax(res['f17']))
            row[mode] = {'max17': round(res['max17'], 4),
                         'worst': f"{NAMES17[wi]}({res['f17'][wi]:.3f}x)",
                         'chi2_dof': round(res['chi2']/max(1, 17-res['k']), 2)}
        scale_rows.append(row)

    # Also test s2_23 variants (0.533 vs 0.561 NuFIT6+SK vs 0.572 w/o SK) at 1e16
    s23_rows = []
    for s23_val in [0.533, 0.561, 0.572]:
        tgt_v, _ = get_sm_3L_Mt(1e16, True, s2_23=s23_val)
        r6 = fit_tier1_mode(ts, B0s, Msss, tgt_v, '6p', NUFIT24['d_ckm'], 350)
        r9 = fit_tier1_mode(ts, B0s, Msss, tgt_v, '9p', NUFIT24['d_ckm'], 350)
        s23_rows.append({'s2_23_ref': s23_val,
                         '6p_max17': round(r6['max17'], 4), '6p_pred_s23': round(float(r6['pr16'][13]), 4),
                         '9p_max17': round(r9['max17'], 4), '9p_pred_s23': round(float(r9['pr16'][13]), 4)})

    return {'worker': 'w2', 'time': round(time.time()-t0, 2), 'scale_rows': scale_rows, 's23_rows': s23_rows}

# ==============================================================================
# WORKER 3: Sequential M_R right-handed neutrino seesaw threshold RGE
# ==============================================================================
def w3_RH_neutrino_MR_seesaw_threshold_RGE():
    t0 = time.time()
    B0s, Msss, ts = _make_tier1_ctx()
    tgt_16, (g1_16, g2_16, g3_16, lam_16, yt_16) = get_sm_3L_Mt(1e16, True)
    tgt_Mt, _ = get_sm_3L_Mt(MT_POLE, True)

    # Fit 9p at 1e16 so we have genuine E8 UV matrices to run down!
    res9 = fit_tier1_mode(ts, B0s, Msss, tgt_16, '9p', NUFIT24['d_ckm'], 380)
    U10, Unu, r21, evn = res9['rn']
    v0 = U10[:, 0]
    U5 = np.tensordot(np.conj(v0), ts['TU'], (0, 0))
    D5 = np.tensordot(v0, ts['TD'], (0, 0))
    L5 = np.tensordot(v0, ts['TL'], (0, 0))
    ex9, a3 = res9['ex9'], res9['a3']
    s10 = nl.LAM38**np.array([ex9[0], ex9[1], 0.0]); sdc = nl.LAM38**np.array(ex9[2:5])
    Uc = (s10[:, None]*s10[None, :])*(U5[:3,:3] - (nl.LAM38**ex9[5])*np.exp(1j*a3[0])*U5[:3,3:5]@la.inv(U5[3:5,3:5])@U5[3:5,:3])
    Dc = (s10[:, None]*sdc[None, :])*(D5[:3,:3] - (nl.LAM38**ex9[6])*np.exp(1j*a3[1])*D5[:3,3:]@la.pinv(D5[3:,3:])@D5[3:,:3])
    Lc = s10[:, None]*(L5[:3,:3] - (nl.LAM38**ex9[7])*np.exp(1j*a3[2])*L5[:3,3:]@la.pinv(L5[3:,3:])@L5[3:,:3])
    tanb = nl.LAM38**ex9[8]

    # Exact normalization of UV Yu, Yd, Ye to match yt(1e16), yb(1e16), ytau(1e16)
    eu_raw = la.svd(Uc, compute_uv=False)[0] * tanb
    ed_raw = la.svd(Dc, compute_uv=False)[0]
    el_raw = la.svd(Lc, compute_uv=False)[0]
    sc_U = yt_16 / eu_raw
    sc_D = (yt_16 * tgt_16[6]) / ed_raw
    sc_L = (yt_16 * tgt_16[6] * tgt_16[7]) / el_raw
    Yu_uv = Uc * tanb * sc_U
    Yd_uv = Dc * sc_D
    # Crucially: eval_from_mats uses Lc^H @ Lc for Ue, so Ye = Lc^H gives Ye @ Ye^H == Lc^H @ Lc!
    Ye_uv = (Lc * sc_L).conj().T
    assert np.allclose(Ye_uv @ Ye_uv.conj().T, (Lc*sc_L).conj().T @ (Lc*sc_L), rtol=1e-12)

    # Physical neutrino masses (evn ~ m_nu^2)
    scale_eV2 = NUFIT24['dm2_31'] / max(1e-30, evn[2] - evn[0])
    mnu_GeV = np.sqrt(np.maximum(0.0, evn * scale_eV2)) * 1e-9

    # Baseline check: pure Weinberg kappa down 1e16 -> M_t vs very small y_nu_max = 1e-4 (high M_R)
    kap_uv = (Unu.conj() @ np.diag(mnu_GeV / (VEW_VAL**2)) @ Unu.conj().T)
    pr16_chk = eval_from_mats(Uc, Dc, Lc, Unu, r21, tgt_16, tanb)[2]
    pr16_ext = _extract_tgt(Yu_uv, Yd_uv, Ye_uv, kap_uv * (VEW_VAL**2) * 1e9, VEW_VAL, VEW_VAL)
    assert np.allclose(pr16_ext[:6], pr16_chk[:6], rtol=1e-8) and np.allclose(pr16_ext[8:], pr16_chk[8:], rtol=1e-8), \
        f"UV basis check failed: {pr16_ext / pr16_chk}"

    # Pure 0-threshold Weinberg down-run from 1e16 -> M_t
    _, _, _, Yu0, Yd0, Ye0, _, kap0, _ = _run_sm_nu_segment(
        g1_16, g2_16, g3_16, Yu_uv, Yd_uv, Ye_uv, None, kap_uv, lam_16, 1e16, MT_POLE, True, 180
    )
    pr_0thresh = _extract_tgt(Yu0, Yd0, Ye0, kap0*(VEW_VAL**2)*1e9, VEW_VAL, VEW_VAL)

    # Validation check: y_nu_max = 1e-4 must match 0-threshold!
    M_test = ((1e-4 * VEW_VAL)**2 / mnu_GeV[2]) * np.ones(3)
    if np.all(M_test < 1e16):
        _, _, _, YuT, YdT, YeT, kapT, _ = run_sequential_seesaw_down(
            g1_16, g2_16, g3_16, lam_16, Yu_uv, Yd_uv, Ye_uv, Unu, mnu_GeV, M_test, 1e16, MT_POLE, True, 50
        )
        pr_tiny = _extract_tgt(YuT, YdT, YeT, kapT*1e9, VEW_VAL, VEW_VAL)
        tiny_diff = float(np.max(np.abs(pr_tiny / pr_0thresh - 1.0)))
    else:
        tiny_diff = 0.0

    # Sweep degenerate & hierarchical M_R patterns
    rows = []
    for pat_name, ratio_vec in [('degen', np.array([1.0, 1.0, 1.0])),
                                ('hier_400_20_1', np.array([1/400.0, 1/20.0, 1.0]))]:
        for ymax in [0.05, 0.2, 0.4, 0.7, 1.0]:
            M3 = (ymax * VEW_VAL)**2 / mnu_GeV[2]
            if M3 >= 1e16:
                continue
            M_vec = np.maximum(1e9, M3 * ratio_vec)
            _, _, _, YuR, YdR, YeR, kapR, _ = run_sequential_seesaw_down(
                g1_16, g2_16, g3_16, lam_16, Yu_uv, Yd_uv, Ye_uv, Unu, mnu_GeV, M_vec, 1e16, MT_POLE, True, 40
            )
            pr_MR = _extract_tgt(YuR, YdR, YeR, kapR*1e9, VEW_VAL, VEW_VAL)
            shift_pct = (pr_MR / pr_0thresh - 1.0) * 100.0
            # Evaluate on fixed UV vs threshold-compensated 9p target (shifted back to 1e16!)
            tgt_MR_shifted = tgt_16 * (pr_0thresh / pr_MR)
            r_MR_6 = fit_tier1_mode(ts, B0s, Msss, tgt_MR_shifted, '6p', NUFIT24['d_ckm'], 280)
            r_MR_9 = fit_tier1_mode(ts, B0s, Msss, tgt_MR_shifted, '9p', NUFIT24['d_ckm'], 280)
            rows.append({
                'pat': pat_name, 'ymax': ymax,
                'M_R': [float(f"{m:.2e}") for m in M_vec],
                'shift_pct_s12_s23_s13_r21_taub': [round(float(shift_pct[i]), 3) for i in (12, 13, 14, 15, 7)],
                '6p_max17': round(r_MR_6['max17'], 4),
                '9p_max17': round(r_MR_9['max17'], 4),
                '9p_chi2': round(r_MR_9['chi2'], 2),
            })

    return {'worker': 'w3', 'time': round(time.time()-t0, 2),
            'tiny_ynu_vs_0thresh_max_rel': round(tiny_diff, 8),
            'base_9p_at_1e16': round(res9['max17'], 4), 'rows': rows}

# ==============================================================================
# WORKER 4: E8 physical neutrino mass scale m_1 & quasi-degenerate kappa RGE
# ==============================================================================
def w4_neutrino_mass_scale_m1_and_quasi_deg_RGE():
    t0 = time.time()
    B0s, Msss, ts = _make_tier1_ctx()
    _, mMt, qinfo = compute_msbar_at_MZ_Mt()
    V0 = _ckm_pdg(NUFIT24['Vus'], NUFIT24['Vcb'], NUFIT24['Vub'], math.radians(NUFIT24['d_ckm']))
    U0 = _ckm_pdg(math.sqrt(NUFIT24['s2_12']*(1-NUFIT24['s2_13'])),
                  math.sqrt(NUFIT24['s2_23']*(1-NUFIT24['s2_13'])), math.sqrt(NUFIT24['s2_13']), -math.pi/2)
    g1_MZ = math.sqrt(5/3)*math.sqrt(4*math.pi/(127.951*(1-0.23129)))
    g2_MZ = math.sqrt(4*math.pi/(127.951*0.23129))
    g3_MZ = math.sqrt(4*math.pi*0.1180)
    Yu_i = np.diag([mMt['u'], mMt['c'], mMt['t']]) / (VEW_VAL * 1000.0)
    Yd_i = V0 @ (np.diag([mMt['d'], mMt['s'], mMt['b']]) / (VEW_VAL * 1000.0))
    Ye_i = np.diag([mMt['e'], mMt['mu'], mMt['tau']]) / (VEW_VAL * 1000.0)
    g1_Mt, g2_Mt, _, _, _, _, _, _ = _run_sm_rge(g1_MZ, g2_MZ, g3_MZ, Yu_i, Yd_i, Ye_i,
                                                 U0.conj()@np.diag([0.001,0.0086,0.05])@U0.conj().T, MZ_VAL, MT_POLE, True, 60, 0.1260)
    g3_Mt = math.sqrt(4.0*math.pi*qinfo['as_Mt'])

    # Extract true E8 m_1, m_2, m_3 using evn ~ m_nu^2!
    e8_scales = []
    m1_e8 = None
    for tag, c25 in [('10/19', 10/19), ('17/32', 17/32), ('0.53', 0.53)]:
        _, _, r21, evn = neu_solve_from_basis(B0s, Msss, {'38': 1.0, '25': c25})
        scale_eV2 = NUFIT24['dm2_31'] / max(1e-30, evn[2] - evn[0])
        mnu_eV = np.sqrt(np.maximum(0.0, evn * scale_eV2))
        r21_chk = (mnu_eV[1]**2 - mnu_eV[0]**2) / (mnu_eV[2]**2 - mnu_eV[0]**2)
        assert abs(r21_chk - r21) < 1e-12
        if tag == '17/32':
            m1_e8 = float(mnu_eV[0])
        e8_scales.append({'c25': tag, 'evn': [round(float(x), 6) for x in evn],
                          'm_meV': [round(float(x*1000), 2) for x in mnu_eV],
                          'sum_meV': round(float(np.sum(mnu_eV)*1000), 2), 'r21': round(r21, 5)})

    rows = []
    for m1_val in [m1_e8, 0.001, 0.01, 0.03, 0.06]:
        for phi12 in [0.0, math.pi/2]:
            mnu = np.array([m1_val, math.sqrt(m1_val**2 + NUFIT24['dm2_21']), math.sqrt(m1_val**2 + NUFIT24['dm2_31'])])
            Ph = np.diag([1.0, np.exp(1j*phi12), 1.0])  # Majorana phase (pi/2 -> relative CP = -1 in kappa)
            kap0 = U0.conj() @ Ph @ np.diag(mnu) @ Ph @ U0.conj().T
            _, _, _, Yu, Yd, Ye, kap, _ = _run_sm_rge(g1_Mt, g2_Mt, g3_Mt, Yu_i, Yd_i, Ye_i, kap0, MT_POLE, 1e16, True, 180, 0.1260)
            tgt = _extract_tgt(Yu, Yd, Ye, kap, VEW_VAL, VEW_VAL)
            r6 = fit_tier1_mode(ts, B0s, Msss, tgt, '6p', NUFIT24['d_ckm'], 320)
            r9 = fit_tier1_mode(ts, B0s, Msss, tgt, '9p', NUFIT24['d_ckm'], 320)
            rows.append({'m1_meV': round(m1_val*1000, 2), 'sum_meV': round(float(np.sum(mnu)*1000), 1),
                         'phi12': 'pi/2' if phi12 > 0 else '0',
                         'tgt_r21': round(float(tgt[15]), 5), 'tgt_s23': round(float(tgt[13]), 4),
                         '6p_max17': round(r6['max17'], 4), '9p_max17': round(r9['max17'], 4),
                         '9p_chi2': round(r9['chi2'], 2)})

    return {'worker': 'w4', 'time': round(time.time()-t0, 2), 'e8_scales': e8_scales, 'rows': rows}

# ==============================================================================
# WORKER 5: Exact Type-II 2HDM RGEs (tanb = 2.88, 3.0) across M_H2 = 500..1e12
# ==============================================================================
def w5_2HDM_typeII_tanb3_exact_RGE():
    t0 = time.time()
    B0s, Msss, ts = _make_tier1_ctx()
    rows = []
    for tb in [3.0, 2.88]:
        for mh_tag, mh2 in [('500', 500.0), ('1e4', 1e4), ('1e8', 1e8), ('1e12', 1e12)]:
            tgt_2h, info = get_2hdm_target(mh2, tb, 1e16, True)
            assert 0.30 < info[3] < 0.70, f"bad y_t_2H(1e16): {info[3]}"
            r6 = fit_tier1_mode(ts, B0s, Msss, tgt_2h, '6p', NUFIT24['d_ckm'], 340)
            r9 = fit_tier1_mode(ts, B0s, Msss, tgt_2h, '9p', NUFIT24['d_ckm'], 340)
            r11 = fit_tier1_mode(ts, B0s, Msss, tgt_2h, '11p_G10', NUFIT24['d_ckm'], 340)
            wi9 = int(np.argmax(r9['f17']))
            rows.append({'tb': tb, 'M_H2': mh_tag,
                         'yt16': round(info[3], 4), 'tau/b_16': round(float(tgt_2h[7]), 4),
                         'b/t_16': round(float(tgt_2h[6]), 5),
                         '6p_max17': round(r6['max17'], 4), '6p_chi2': round(r6['chi2'], 2),
                         '9p_max17': round(r9['max17'], 4), '9p_worst': f"{NAMES17[wi9]}({r9['f17'][wi9]:.3f}x)",
                         '9p_chi2': round(r9['chi2'], 2), '11p_max17': round(r11['max17'], 4)})
    return {'worker': 'w5', 'time': round(time.time()-t0, 2), 'rows': rows}

# ==============================================================================
# WORKER 6: True PDG + NuFIT 2024 1-sigma chi^2 fit (incl. 0.05% leptons)
# ==============================================================================
def w6_true_PDG_sigma_chi2_fit_precision_leptons():
    t0 = time.time()
    B0s, Msss, ts = _make_tier1_ctx()
    tgt_16, _ = get_sm_3L_Mt(1e16, True)
    tgt_2h, _ = get_2hdm_target(1e4, 3.0, 1e16, True)

    results = []
    for tname, tgt in [('SM_3L_Mt_1e16', tgt_16), ('2HDM_1e4_tb3', tgt_2h)]:
        for mode in ['6p', '9p', '11p_G10', '13p_full']:
            # First run unweighted (minimax) for comparison, then true PDG 1/sigma weighted chi^2 fit!
            res_u = fit_tier1_mode(ts, B0s, Msss, tgt, mode, NUFIT24['d_ckm'], 380, weights=None)
            res_w = fit_tier1_mode(ts, B0s, Msss, tgt, mode, NUFIT24['d_ckm'], 450, weights=SIGMA17_PDG)
            wi_w = int(np.argmax(res_w['f17']))
            wp_i = int(np.argmax(np.abs(res_w['pulls'])))
            pulls_dict = {NAMES17[i]: f"{res_w['pulls'][i]:+.2f}s({(res_w['f17'][i]-1)*100:.2f}%)"
                          for i in range(17)}
            results.append({
                'tgt': tname, 'mode': mode, 'k': res_w['k'], 'dof': max(1, 17 - res_w['k']),
                'unw_max17': round(res_u['max17'], 4), 'unw_chi2': round(res_u['chi2'], 2),
                'chi2_max17': round(res_w['max17'], 4), 'chi2': round(res_w['chi2'], 2),
                'chi2_dof': round(res_w['chi2'] / max(1, 17 - res_w['k']), 2),
                'max_pull_sigma': f"{NAMES17[wp_i]}({res_w['pulls'][wp_i]:+.2f}s)",
                'worst_fac': f"{NAMES17[wi_w]}({res_w['f17'][wi_w]:.4f}x)",
                'pulls': pulls_dict,
            })
    return {'worker': 'w6', 'time': round(time.time()-t0, 2), 'results': results}

# ==============================================================================
# WORKER 7: Precision 1.000x ladder (k = 6, 7, 9, 10, 11, 13, 14) on 3L+Mt 1e16
# ==============================================================================
def w7_precision_1p000_ladder_and_clean_scales():
    t0 = time.time()
    B0s, Msss, ts = _make_tier1_ctx()
    tgt_16, _ = get_sm_3L_Mt(1e16, True)
    ladder = []
    for mode in ['6p', '7p', '9p', '10p', '11p_G10', '13p_full', '14p_full']:
        r = fit_tier1_mode(ts, B0s, Msss, tgt_16, mode, NUFIT24['d_ckm'], 450)
        rw = fit_tier1_mode(ts, B0s, Msss, tgt_16, mode, NUFIT24['d_ckm'], 450, weights=SIGMA17_PDG)
        wi = int(np.argmax(r['f17']))
        ladder.append({
            'mode': mode, 'k': r['k'],
            'minimax_max17': round(r['max17'], 4),
            'worst': f"{NAMES17[wi]}({r['f17'][wi]:.4f}x)",
            'chi2_opt': round(rw['chi2'], 2),
            'chi2_dof': round(rw['chi2']/max(1, 17-r['k']), 2),
            'd_ckm': round(r['dck'], 2), 'd_pmns': round(r['dpm'], 2),
            'ex7': [round(float(x), 4) for x in [r['ex9'][0],r['ex9'][1],r['ex9'][2],r['ex9'][3],r['ex9'][4],r['ex9'][5],r['ex9'][8]]],
            'a_pi': [round(float(a/math.pi), 4) for a in r['a3']],
        })

    # Convert 9p minimax fit into exact physical linear ratios (M1, M2, d1, d2, d3, xi_u, tanb)
    r9 = fit_tier1_mode(ts, B0s, Msss, tgt_16, '9p', NUFIT24['d_ckm'], 450)
    ex9 = r9['ex9']
    phys_9p = {
        'M1': round(float(nl.LAM38**(-ex9[0])), 3),
        'M2': round(float(nl.LAM38**(-ex9[1])), 3),
        'd1_inv_d2_d3': [round(float(1.0/(nl.LAM38**ex9[2])), 4),
                         round(float(nl.LAM38**ex9[3]), 4),
                         round(float(nl.LAM38**ex9[4]), 4)],
        'xi_u': round(float(nl.LAM38**ex9[5]), 4),
        'tanb': round(float(nl.LAM38**ex9[8]), 4),
        'c25': round(float(r9['x'][8]), 5),
    }
    return {'worker': 'w7', 'time': round(time.time()-t0, 2), 'ladder': ladder, 'phys_9p': phys_9p}

# ==============================================================================
# WORKER 8: 0-dial & 3-dial linear rational checks on 3L+Mt SM & 2HDM
# ==============================================================================
def w8_zero_dial_check_under_precision_3L_and_2HDM():
    t0 = time.time()
    B0s, Msss, ts = _make_tier1_ctx()
    tgt_sm, _ = get_sm_3L_Mt(1e16, True)
    tgt_2h, _ = get_2hdm_target(1e4, 3.0, 1e16, True)

    # First check our old 0-dial winner from run2055: M1=1152, M2=20, d1=10/19, B=9.75, xi_u=14.5, tanb=3
    a3_cox = (-8*math.pi/15, 6*math.pi/15, 2*math.pi/15)
    rn_1019 = neu_solve_from_basis(B0s, Msss, {'38': 1.0, '25': 10/19})
    rn_1732 = neu_solve_from_basis(B0s, Msss, {'38': 1.0, '25': 17/32})

    checks = []
    for tname, tgt in [('SM_3L_Mt_1e16', tgt_sm), ('2HDM_1e4_tb3', tgt_2h)]:
        # Old frozen point
        _, f16, pr16, dck, dpm = eval_linear(ts, rn_1019, 1152.0, 20.0, 10/19, 1/9.75, 9.75, 14.5, 3.0, tgt, a3_cox)
        m17, f17 = score17(f16, dck, NUFIT24['d_ckm'])
        pulls = np.log(np.append(pr16/tgt, dck/NUFIT24['d_ckm'])) / SIGMA17_PDG
        wi = int(np.argmax(f17))
        checks.append({'tgt': tname, 'tag': 'old_0p(1152,20,10/19,9.75,14.5,3)',
                       'max17': round(m17, 4), 'worst': f"{NAMES17[wi]}({f17[wi]:.4f}x)",
                       'chi2': round(float(np.sum(pulls**2)), 2),
                       'max_pull': f"{NAMES17[int(np.argmax(np.abs(pulls)))]}({pulls[np.argmax(np.abs(pulls))]:+.2f}s)"})

    # Fast nearby discrete grid around shifted M_t + NuFIT24 scales
    best_grid = {'SM_3L_Mt_1e16': (1e9, None), '2HDM_1e4_tb3': (1e9, None)}
    for tname, tgt in [('SM_3L_Mt_1e16', tgt_sm), ('2HDM_1e4_tb3', tgt_2h)]:
        for c_tag, rn in [('10/19', rn_1019), ('17/32', rn_1732)]:
            for M1 in (1080, 1152, 1200, 1280):
                for M2 in (19, 20, 21):
                    for d1 in (10/19, 17/32, 0.54, 0.56):
                        for B in (9.25, 9.5, 9.75, 10.0, 10.25):
                            for xiu in (14.5, 15.0, 15.5, 16.0):
                                for tb in (2.8, 2.9, 3.0, 3.1):
                                    _, f16, pr16, dck, _ = eval_linear(ts, rn, M1, M2, d1, 1/B, B, xiu, tb, tgt, a3_cox)
                                    m17, f17 = score17(f16, dck, NUFIT24['d_ckm'])
                                    if m17 < best_grid[tname][0]:
                                        pulls = np.log(np.append(pr16/tgt, dck/NUFIT24['d_ckm'])) / SIGMA17_PDG
                                        wi = int(np.argmax(f17))
                                        best_grid[tname] = (m17, {
                                            'c25': c_tag, 'M1': M1, 'M2': M2, 'd1': round(d1, 4),
                                            'B': B, 'xi_u': xiu, 'tb': tb,
                                            'max17': round(m17, 4), 'worst': f"{NAMES17[wi]}({f17[wi]:.4f}x)",
                                            'chi2': round(float(np.sum(pulls**2)), 2),
                                            'max_pull': f"{NAMES17[int(np.argmax(np.abs(pulls)))]}({pulls[np.argmax(np.abs(pulls))]:+.2f}s)"
                                        })
    return {'worker': 'w8', 'time': round(time.time()-t0, 2),
            'old_checks': checks, 'best_0p_grid': {k: v[1] for k, v in best_grid.items()}}

# ==============================================================================
# MAIN: Run all 8 workers in parallel on 8 P-cores
# ==============================================================================
def main():
    t0 = time.time()
    workers = [
        w1_precision_SM_3L_Mt_matching,
        w2_tier1_under_precision_3L_Mt_and_NuFIT24,
        w3_RH_neutrino_MR_seesaw_threshold_RGE,
        w4_neutrino_mass_scale_m1_and_quasi_deg_RGE,
        w5_2HDM_typeII_tanb3_exact_RGE,
        w6_true_PDG_sigma_chi2_fit_precision_leptons,
        w7_precision_1p000_ladder_and_clean_scales,
        w8_zero_dial_check_under_precision_3L_and_2HDM,
    ]
    out = {}
    with ProcessPoolExecutor(max_workers=8) as ex:
        futs = {ex.submit(fn): fn.__name__ for fn in workers}
        for fut in as_completed(futs):
            name = futs[fut]
            res = fut.result()
            out[res['worker']] = res

    print(f"RUN 2057 COMPLETED IN {time.time() - t0:.2f}s")
    for k in sorted(out.keys()):
        print("=" * 80)
        print(f"=== {k} ({out[k]['time']}s) ===")
        print(json.dumps(out[k], indent=2))

if __name__ == '__main__':
    main()

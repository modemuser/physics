"""Run 2120: Gravity-Scale Yukawa Running, Lattice Planck Scales, and the -5% Lepton Offset."""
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

from sims.run2054.run import _extract_tgt
from sims.run2057.run import _make_tier1_ctx
from sims.run2058.run import PHI_GOLD
from sims.run2113.run import load_pdg2026
from sims.run2114.run import Z3, run_sm_rge_3L, build_mt_boundary, eval_at_scale
from sims.run2118.run import G0_WATSON, C_CELL, MP_VAL, MP_RED
from scripts.verify_0p_mass_identity import compute_e8_phase_ratio
from scripts.certify_paper_identity import RHO, eval_with_const

C_CELL_14 = 1.3374
C_STEP_CRY582 = math.sqrt(math.pi ** 2 * (3.0 * G0_WATSON - 1.0) / 24.0)  # 1.1434857 (CRY-582)
C_LIGHT_WAL171 = math.pi / math.sqrt(8.0)                                 # 1.1107207 (WAL-171)

M_CELL_8 = MP_VAL / C_CELL
M_CELL_14 = MP_VAL / C_CELL_14
M_STEP = MP_VAL / C_STEP_CRY582
M_LIGHT_CELL = MP_VAL / C_LIGHT_WAL171
M_HEAVIEST = (math.pi / 2.0) * M_CELL_8
E_LV2 = 2.615e19


def run_sm_grav_rge_3L(g1, g2, g3, Yu, Yd, Ye, kap, mu0, mu1,
                       M_grav=M_CELL_8, f_y=0.0, f_g=0.0,
                       three_loop=True, c_g3y2=0.0, nsteps=250, lamH=0.1260):
    """3-loop SM RGE augmented by perturbative gravitational beta terms -(f_g, f_y)*(mu/M_grav)^2."""
    k16 = 1.0 / (16.0 * math.pi ** 2)
    k16_2, k16_3 = k16 * k16, k16 ** 3
    ln0 = math.log(mu0)
    dt = math.log(mu1 / mu0) / nsteps
    Bg = ((199 / 50, 27 / 10, 44 / 5), (9 / 10, 35 / 6, 12.0), (11 / 10, 9 / 2, -26.0))
    c_g3_6 = -4166.0 / 3.0 + 640.0 * Z3

    def rhs(t_cur, st):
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
        if f_g != 0.0 or f_y != 0.0:
            mu_cur = math.exp(ln0 + t_cur)
            grav2 = (mu_cur / M_grav) ** 2
            if f_g != 0.0:
                dg1 -= f_g * grav2 * g1_
                dg2 -= f_g * grav2 * g2_
                dg3 -= f_g * grav2 * g3_
            if f_y != 0.0:
                dU -= f_y * grav2 * U
                dD -= f_y * grav2 * D
                dE -= f_y * grav2 * E
        return (dg1, dg2, dg3, dU, dD, dE, dK, dlH)

    s = (g1, g2, g3, Yu, Yd, Ye, kap, lamH)
    t_cur = 0.0
    for _ in range(nsteps):
        k1 = rhs(t_cur, s)
        k2 = rhs(t_cur + 0.5 * dt, tuple(a + 0.5 * dt * b for a, b in zip(s, k1)))
        k3 = rhs(t_cur + 0.5 * dt, tuple(a + 0.5 * dt * b for a, b in zip(s, k2)))
        k4 = rhs(t_cur + dt, tuple(a + dt * b for a, b in zip(s, k3)))
        s = tuple(a + (dt / 6.0) * (b1 + 2 * b2 + 2 * b3 + b4) for a, b1, b2, b3, b4 in zip(s, k1, k2, k3, k4))
        t_cur += dt
        if not (math.isfinite(s[0]) and math.isfinite(s[1]) and math.isfinite(s[2]) and math.isfinite(s[7])):
            return None
        if s[0] < 0 or s[1] < 0 or s[2] < 0 or max(abs(s[0]), abs(s[1]), abs(s[2])) > 20.0:
            return None
    return s


def eval_mu_state(pdg, bnd, B0s, Msss, ts, e8_ph, mu, delta_extra=0.0, M_grav=M_CELL_8, f_y=0.0, f_g=0.0, nsteps=240):
    g1_Mt, g2_Mt, g3_Mt = bnd['g_Mt']
    if f_y == 0.0 and f_g == 0.0:
        g1, g2, g3, Yu, Yd, Ye, kap, lam = run_sm_rge_3L(
            g1_Mt, g2_Mt, g3_Mt, bnd['Yu0'], bnd['Yd0'], bnd['Ye0'], bnd['kap0'],
            bnd['mt_pole'], mu, True, 0.0, nsteps, bnd['lam_mt']
        )
    else:
        st = run_sm_grav_rge_3L(
            g1_Mt, g2_Mt, g3_Mt, bnd['Yu0'], bnd['Yd0'], bnd['Ye0'], bnd['kap0'],
            bnd['mt_pole'], mu, M_grav, f_y, f_g, True, 0.0, nsteps, bnd['lam_mt']
        )
        if st is None:
            return None
        g1, g2, g3, Yu, Yd, Ye, kap, lam = st
    tgt = _extract_tgt(Yu, Yd, Ye, kap, bnd['vew'], bnd['vew'])
    g_tup = (g1, g2, g3, lam, float(la.svd(Yu, compute_uv=False)[0]))
    delta0 = (g2 ** 2 + g3 ** 2) / 8.0
    delta_use = delta0 + delta_extra
    chi2_17, max17, pulls17, pr16, _, dck16, info = eval_with_const(
        RHO, delta_use, B0s, Msss, ts, g_tup, tgt, e8_ph, 'Gauge-1.389', 1.0, pdg['ckm']['d_ckm_deg']['val']
    )
    chi2_16 = chi2_17 - float(pulls17[7] ** 2)
    Uc = info['mats'][0]
    sc_yt = float(g_tup[4] / (math.pi * float(la.svdvals(Uc)[0])))
    tanb_opt = math.pi * (pr16[6] / tgt[6])
    tau_b_pred = float(pr16[7])
    tau_b_sm = float(tgt[7])
    tau_b_err = (tau_b_pred / tau_b_sm - 1.0) * 100.0
    bt_err = (float(pr16[6]) / float(tgt[6]) - 1.0) * 100.0
    return dict(
        mu=mu, log10=math.log10(mu), g1=g1, g2=g2, g3=g3, lam=lam, yt=g_tup[4],
        delta0=delta0, delta_use=delta_use, sc_yt=sc_yt, tanb_opt=tanb_opt,
        tau_b_pred=tau_b_pred, tau_b_sm=tau_b_sm, tau_b_err=tau_b_err, bt_err=bt_err,
        chi2_16=chi2_16, chi2_17=chi2_17, pulls17=pulls17, dck=dck16,
        M1=info['M1'], M2=info['M2'], B=info['B'],
    )


def solve_mu_lock(pdg, bnd, B0s, Msss, ts, e8_ph, M_anchor=M_CELL_8):
    def resid(lmu):
        st = eval_mu_state(pdg, bnd, B0s, Msss, ts, e8_ph, 10.0 ** lmu, nsteps=160)
        return math.log10(M_anchor / st['M1']) - lmu
    l_lock = brentq(resid, 15.0, 16.5, xtol=1e-7)
    return 10.0 ** l_lock


def main():
    t0 = time.time()
    print("=== PRE-RUN PREDICTIONS (run2120) ===")
    print("P1 (Upward SM scale scan): Moving the 0p Yukawa boundary UP from mu_lock (~7.92e15 GeV) to")
    print("   M_P^red (2.44e18), M_cell (9.31e18), M_step (1.07e19), M_P (1.22e19), and M_heaviest (1.46e19 GeV)")
    print("   under 3L SM running pushes SM tau/b HIGHER (widening the -5.05% deficit to roughly -7% to -9%,")
    print("   NOT removing it), drops sc_yt below 0.60, moves tanb_opt away from pi, drops delta0, crosses")
    print("   lambda_H < 0 (~10^10-10^11 GeV), and drives chi2_17 sharply up. Conversely, solving tau/b_pred == tau/b_SM")
    print("   in pure SM running lands DOWN near ~10^12-10^13 GeV, breaking sc_yt, tanb_opt, and delta0.")
    print("P2 (Gravity scale crossings): Standard mu/M_P crosses gauge couplings near ~(5-8)e18 GeV (log10 ~18.7-18.9),")
    print("   mu/M_P^red crosses near ~(1.2-1.8)e18 GeV, and lattice mu/M_cell_8 crosses near ~(4-6)e18 GeV;")
    print("   the framework already encodes M_cell_8 directly inside mu_lock = M_cell_8 / M_1 = 7.9225e15 GeV.")
    print("P3 (Gravity back-reaction & Stage-3 tilt): Flavor-universal -f_y*(mu/M_grav)^2 Yukawa running cancels")
    print("   in y_tau/y_b at 1L (shifting tau/b by < 0.5% at M_cell and < 1e-5% at mu_lock), while gauge terms f_g > 0")
    print("   suppress g3 near M_cell and thus raise or mildly shift tau/b without closing -5% unless extreme/unfit;")
    print("   adding c_G*(mu/M_cell)^2 to delta0 restores delta_opt near ~10^18 GeV where sc_yt, tanb_opt, and tau/b fail.")

    pdg = load_pdg2026()
    bnd = build_mt_boundary(pdg)
    B0s, Msss, ts = _make_tier1_ctx()
    e8_ph = compute_e8_phase_ratio()

    mu_lock = solve_mu_lock(pdg, bnd, B0s, Msss, ts, e8_ph, M_CELL_8)
    mu_12 = 10.0 ** brentq(lambda x: (lambda p: p['g1'] - p['g2'])(eval_mu_state(pdg, bnd, B0s, Msss, ts, e8_ph, 10.0 ** x, nsteps=140)), 12.0, 15.0, xtol=1e-6)
    mu_13 = 10.0 ** brentq(lambda x: (lambda p: p['g1'] - p['g3'])(eval_mu_state(pdg, bnd, B0s, Msss, ts, e8_ph, 10.0 ** x, nsteps=140)), 13.0, 16.0, xtol=1e-6)
    mu_23 = 10.0 ** brentq(lambda x: (lambda p: p['g2'] - p['g3'])(eval_mu_state(pdg, bnd, B0s, Msss, ts, e8_ph, 10.0 ** x, nsteps=140)), 15.5, 17.5, xtol=1e-6)
    mu_lam0 = 10.0 ** brentq(lambda x: eval_mu_state(pdg, bnd, B0s, Msss, ts, e8_ph, 10.0 ** x, nsteps=140)['lam'], 8.0, 14.0, xtol=1e-6)
    mu_taub0 = 10.0 ** brentq(lambda x: eval_mu_state(pdg, bnd, B0s, Msss, ts, e8_ph, 10.0 ** x, nsteps=140)['tau_b_err'], 8.0, 17.0, xtol=1e-6)
    mu_35 = 10.0 ** brentq(lambda x: eval_mu_state(pdg, bnd, B0s, Msss, ts, e8_ph, 10.0 ** x, nsteps=140)['sc_yt'] - 0.6, 15.0, 17.0, xtol=1e-6)
    mu_tanb = 10.0 ** brentq(lambda x: eval_mu_state(pdg, bnd, B0s, Msss, ts, e8_ph, 10.0 ** x, nsteps=140)['tanb_opt'] - math.pi, 14.5, 18.0, xtol=1e-6)

    named = [
        ('mu_lam=0 (SM vac)', mu_lam0),
        ('mu_{tau/b=0}', mu_taub0),
        ('mu_{12} (g1=g2)', mu_12),
        ('mu_{13} (g1=g3)', mu_13),
        ('mu_lock (Mcell/M1)', mu_lock),
        ('mu_{3/5} (sc=0.6)', mu_35),
        ('Fixed 10^16 GeV', 1e16),
        ('mu_{tanb=pi}', mu_tanb),
        ('mu_{23} (g2=g3)', mu_23),
        ('M_P^red (MP/sqrt8pi)', MP_RED),
        ('M_cell^14 (STA-066)', M_CELL_14),
        ('M_cell^8 (WAL-058)', M_CELL_8),
        ('M_step (CRY-582)', M_STEP),
        ('M_light (WAL-171)', M_LIGHT_CELL),
        ('M_P (Planck)', MP_VAL),
        ('M_heaviest (BOD-055)', M_HEAVIEST),
        ('E_LV2 (CRY-1308)', E_LV2),
    ]

    print("\n=== PART A.1: PURE 3L SM SCALE SCAN ACROSS ALL NAMED & GRAVITY SCALES ===")
    print(f"  {'Scale':21s} {'log10':>6s} | {'g1':>6s} {'g2':>6s} {'g3':>6s} {'lamH':>7s} | {'sc_yt':>7s} {'tanb_opt':>8s} {'delta0':>7s} | {'tau/b_p':>7s} {'tau/b_SM':>8s} {'tb_err%':>8s} | {'chi2_16':>8s} {'chi2_17':>8s}")
    named_res = {}
    for nm, mu in named:
        st = eval_mu_state(pdg, bnd, B0s, Msss, ts, e8_ph, mu)
        obs = eval_at_scale(pdg, bnd, B0s, Msss, ts, e8_ph, mu=mu)['obs']
        st['obs'] = obs
        named_res[nm] = st
        print(f"  {nm:21s} {st['log10']:6.3f} | {st['g1']:6.4f} {st['g2']:6.4f} {st['g3']:6.4f} {st['lam']:+7.4f} | "
              f"{st['sc_yt']:7.5f} {st['tanb_opt']:8.5f} {st['delta0']:7.5f} | {st['tau_b_pred']:7.4f} {st['tau_b_sm']:8.4f} "
              f"{st['tau_b_err']:+7.2f}% | {st['chi2_16']:8.2f} {st['chi2_17']:8.2f}")

    print("\n=== PART A.2: LOW-ENERGY FERMION & CKM PREDICTIONS AT KEY SCALES (kappa_0=3/5, tanb=pi) ===")
    print(f"  {'Scale':21s} | {'m_t(pole)':>9s} {'m_b(mb)':>8s} {'m_c(mc)':>8s} {'m_tau(MeV)':>10s} {'m_mu(MeV)':>9s} {'m_e(MeV)':>9s} | {'Vus':>7s} {'Vcb':>7s}")
    for nm, _ in named:
        o = named_res[nm]['obs']
        print(f"  {nm:21s} | {o['m_t_pole']:9.3f} {o['m_b_mb']:8.4f} {o['m_c_mc']:8.4f} {o['m_tau']:10.2f} {o['m_mu']:9.3f} {o['m_e']:9.5f} | {o['Vus']:7.4f} {o['Vcb']:7.5f}")

    # Dense grid 12.0..19.5 for smooth trend
    print("\n=== PART A.3: COARSE TREND GRID log10(mu) = 12.0 .. 19.5 ===")
    print(f"  {'log10':>5s} | {'g1':>6s} {'g2':>6s} {'g3':>6s} {'lamH':>7s} | {'sc_yt':>7s} {'tanb':>7s} {'tau/b_p':>7s} {'tb_SM':>7s} {'tb_err%':>8s} | {'chi2_16':>8s} {'chi2_17':>8s}")
    for lmu in [12.0, 13.0, 14.0, 15.0, 15.5, 16.0, 16.5, 17.0, 17.5, 18.0, 18.5, 19.0, 19.5]:
        st = eval_mu_state(pdg, bnd, B0s, Msss, ts, e8_ph, 10.0 ** lmu, nsteps=180)
        print(f"  {lmu:5.1f} | {st['g1']:6.4f} {st['g2']:6.4f} {st['g3']:6.4f} {st['lam']:+7.4f} | "
              f"{st['sc_yt']:7.5f} {st['tanb_opt']:7.4f} {st['tau_b_pred']:7.4f} {st['tau_b_sm']:7.4f} {st['tau_b_err']:+7.2f}% | "
              f"{st['chi2_16']:8.2f} {st['chi2_17']:8.2f}")

    # --- PART B: GRAVITY COUPLINGS & EXACT CROSSING SCALES ---
    print("\n=== PART B: DIMENSIONLESS GRAVITATIONAL COUPLINGS & GAUGE-GRAVITY CROSSINGS ===")
    print(f"  Exact lattice anchors (PDG 2026 M_P = {MP_VAL:.6e} GeV):")
    print(f"    M_P^red          = {MP_RED:.6e} GeV (log10={math.log10(MP_RED):.5f})")
    print(f"    M_cell^14 (STA66)= {M_CELL_14:.6e} GeV (c=1.33740, log10={math.log10(M_CELL_14):.5f})")
    print(f"    M_cell^8 (WAL058)= {M_CELL_8:.6e} GeV (c={C_CELL:.6f}, log10={math.log10(M_CELL_8):.5f})")
    print(f"    M_step (CRY582)  = {M_STEP:.6e} GeV (c={C_STEP_CRY582:.6f}, log10={math.log10(M_STEP):.5f})")
    print(f"    M_light (WAL171) = {M_LIGHT_CELL:.6e} GeV (c={C_LIGHT_WAL171:.6f}, log10={math.log10(M_LIGHT_CELL):.5f})")
    print(f"    M_P              = {MP_VAL:.6e} GeV (log10={math.log10(MP_VAL):.5f})")
    print(f"    M_heaviest(BOD55)= {M_HEAVIEST:.6e} GeV (pi/2 * M_cell^8 = 1.1981*M_P, log10={math.log10(M_HEAVIEST):.5f})")
    print(f"    E_LV2 (CRY1308)  = {E_LV2:.6e} GeV (log10={math.log10(E_LV2):.5f})")

    print(f"\n  {'Scale':21s} | {'mu/M_P':>9s} {'mu/M_Pred':>9s} {'mu/M_cell8':>10s} {'u_modem':>9s} {'N_modem':>9s} | {'aG=(mu/MP)^2/4pi':>16s} {'(mu/M_cell8)^2':>14s}")
    for nm in ['mu_lock (Mcell/M1)', 'Fixed 10^16 GeV', 'mu_{23} (g2=g3)', 'M_P^red (MP/sqrt8pi)',
               'M_cell^8 (WAL-058)', 'M_step (CRY-582)', 'M_P (Planck)', 'M_heaviest (BOD-055)']:
        mu = named_res[nm]['mu']
        u_m = mu / (2.0 * M_CELL_8)
        n_m = (1.0 - u_m) / (1.0 + u_m)
        print(f"  {nm:21s} | {mu/MP_VAL:9.3e} {mu/MP_RED:9.3e} {mu/M_CELL_8:10.3e} {u_m:9.3e} {n_m:+9.5f} | "
              f"{(mu/MP_VAL)**2/(4*math.pi):16.3e} {(mu/M_CELL_8)**2:14.3e}")

    def find_cross(lhs_fn, rhs_fn, lo=15.0, hi=19.8):
        lmu = brentq(lambda x: lhs_fn(10.0 ** x) - rhs_fn(eval_mu_state(pdg, bnd, B0s, Msss, ts, e8_ph, 10.0 ** x, nsteps=120)), lo, hi, xtol=1e-6)
        mu = 10.0 ** lmu
        st = eval_mu_state(pdg, bnd, B0s, Msss, ts, e8_ph, mu, nsteps=140)
        return mu, lmu, st

    cross_specs = [
        ('mu/M_P == g3', lambda m: m / MP_VAL, lambda s: s['g3']),
        ('mu/M_P == g2', lambda m: m / MP_VAL, lambda s: s['g2']),
        ('mu/M_P == g1', lambda m: m / MP_VAL, lambda s: s['g1']),
        ('mu/M_P^red == g3', lambda m: m / MP_RED, lambda s: s['g3']),
        ('mu/M_P^red == g2', lambda m: m / MP_RED, lambda s: s['g2']),
        ('mu/M_P^red == g1', lambda m: m / MP_RED, lambda s: s['g1']),
        ('mu/M_cell8 == g3', lambda m: m / M_CELL_8, lambda s: s['g3']),
        ('mu/M_cell8 == g2', lambda m: m / M_CELL_8, lambda s: s['g2']),
        ('mu/M_cell8 == g1', lambda m: m / M_CELL_8, lambda s: s['g1']),
        ('(mu/M_cell8)^2/(4pi)==a3', lambda m: ((m / M_CELL_8) ** 2) / (4 * math.pi), lambda s: s['g3'] ** 2 / (4 * math.pi)),
        ('(mu/M_P^red)^2/(4pi)==a3', lambda m: ((m / MP_RED) ** 2) / (4 * math.pi), lambda s: s['g3'] ** 2 / (4 * math.pi)),
        ('u_modem == delta0', lambda m: m / (2.0 * M_CELL_8), lambda s: s['delta0']),
        ('u_modem == alpha_3', lambda m: m / (2.0 * M_CELL_8), lambda s: s['g3'] ** 2 / (4 * math.pi)),
        ('u_modem == 1/(2*M1)', lambda m: m / (2.0 * M_CELL_8), lambda s: 1.0 / (2.0 * s['M1'])),
    ]
    print("\n  Gauge-gravity crossing scales:")
    print(f"  {'Crossing':26s} {'log10':>6s} {'mu [GeV]':>12s} | {'sc_yt':>7s} {'tanb_opt':>8s} {'tb_err%':>8s} {'chi2_16':>8s} {'chi2_17':>8s}")
    cross_res = {}
    for nm, lfn, rfn in cross_specs:
        mu, lmu, st = find_cross(lfn, rfn)
        cross_res[nm] = st
        print(f"  {nm:26s} {lmu:6.3f} {mu:12.4e} | {st['sc_yt']:7.5f} {st['tanb_opt']:8.5f} {st['tau_b_err']:+7.2f}% {st['chi2_16']:8.2f} {st['chi2_17']:8.2f}")

    # --- PART C: GRAVITY BACK-REACTION IN RGE & STAGE-3 TILT ---
    print("\n=== PART C.1: GRAVITATIONAL YUKAWA / GAUGE RGE BACK-REACTION (-(f_g, f_y)*(mu/M_grav)^2) ===")
    print("  Testing whether gravity terms in RGEs shift tau/b (flavor-universal f_y vs gauge-damping f_g):")
    print(f"  {'M_grav':8s} {'Target':12s} {'f_y':>5s} {'f_g':>5s} | {'g1':>6s} {'g2':>6s} {'g3':>6s} {'sc_yt':>7s} {'tanb':>7s} {'tb_SM':>7s} {'tb_err%':>8s} {'chi2_16':>8s} {'chi2_17':>8s}")
    rge_grav = []
    for mg_lbl, M_grav in [('M_cell8', M_CELL_8), ('M_Pred', MP_RED)]:
        for tgt_lbl, mu_t in [('mu_lock', mu_lock), ('M_Pred', MP_RED), ('M_cell8', M_CELL_8)]:
            if mg_lbl == 'M_Pred' and tgt_lbl == 'M_cell8':
                continue
            cases = [(0.0, 0.0), (1.0, 0.0), (-1.0, 0.0), (2.0, 0.0), (10.0, 0.0), (-10.0, 0.0),
                     (0.0, 1.0), (0.0, 2.0), (0.0, -1.0), (1.0, 1.0)]
            for fy, fg in cases:
                st = eval_mu_state(pdg, bnd, B0s, Msss, ts, e8_ph, mu_t, 0.0, M_grav, fy, fg, 250)
                if st is None:
                    print(f"  {mg_lbl:8s} {tgt_lbl:12s} {fy:5.1f} {fg:5.1f} | NUMERICAL INSTABILITY / LANDAU POLE")
                    continue
                rge_grav.append((mg_lbl, tgt_lbl, fy, fg, st))
                print(f"  {mg_lbl:8s} {tgt_lbl:12s} {fy:5.1f} {fg:5.1f} | {st['g1']:6.4f} {st['g2']:6.4f} {st['g3']:6.4f} "
                      f"{st['sc_yt']:7.5f} {st['tanb_opt']:7.4f} {st['tau_b_sm']:7.4f} {st['tau_b_err']:+7.2f}% {st['chi2_16']:8.2f} {st['chi2_17']:8.2f}")

    # What gauge f_g at M_cell8 would it take to shift tau/b_SM down to tau/b_pred?
    print("\n  Check: at M_cell8, asymptotic-safety f_g = +1/+2 suppresses g3 at high energy, making y_b run LESS down,")
    print("  so y_b(M_cell8) is LARGER and tau/b_SM(M_cell8) DROPS toward tau/b_pred. Let's solve f_g where tau/b_err == 0 at M_cell8:")
    try:
        fg_zero = brentq(lambda fg: eval_mu_state(pdg, bnd, B0s, Msss, ts, e8_ph, M_CELL_8, 0.0, M_CELL_8, 0.0, fg, 250)['tau_b_err'], -0.5, 4.0, xtol=1e-5)
        st_fgz = eval_mu_state(pdg, bnd, B0s, Msss, ts, e8_ph, M_CELL_8, 0.0, M_CELL_8, 0.0, fg_zero, 250)
        print(f"    At M_cell8, tau/b_err = 0 occurs at f_g = {fg_zero:.5f}, giving g=( {st_fgz['g1']:.4f}, {st_fgz['g2']:.4f}, {st_fgz['g3']:.4f} ), "
              f"sc_yt={st_fgz['sc_yt']:.5f}, tanb={st_fgz['tanb_opt']:.4f}, chi2_16={st_fgz['chi2_16']:.2f}, chi2_17={st_fgz['chi2_17']:.2f}")
    except Exception as e:
        print(f"    No clean root in [-0.5, 4.0]: {e}")

    # --- PART C.2: GRAVITATIONAL TILT delta_eff = (g2^2 + g3^2)/8 + c_G*(mu/M_grav)^2 ---
    print("\n=== PART C.2: STAGE-3 GRAVITATIONAL TILT delta_eff = (g2^2+g3^2)/8 + c_G*(mu/M_grav)^2 ===")
    delta_target = named_res['mu_lock (Mcell/M1)']['delta0']
    g_lat_8 = 8.0 / (math.pi ** 2 * G0_WATSON)
    g_lat_ax = 24.0 / (math.pi ** 2 * (3.0 * G0_WATSON - 1.0))
    cG_list = [
        ('c_G = 1/(4*pi)', 1.0 / (4.0 * math.pi), M_CELL_8, 'M_cell8'),
        ('c_G = 1/8', 0.125, M_CELL_8, 'M_cell8'),
        ('c_G = g_8/8', g_lat_8 / 8.0, M_CELL_8, 'M_cell8'),
        ('c_G = g_ax/8', g_lat_ax / 8.0, M_STEP, 'M_step'),
        ('c_G = 1/2', 0.5, M_CELL_8, 'M_cell8'),
        ('c_G = 1', 1.0, M_CELL_8, 'M_cell8'),
        ('c_G = 1 (MP^red)', 1.0, MP_RED, 'M_Pred'),
        ('c_G = 1/8 (MP^red)', 0.125, MP_RED, 'M_Pred'),
    ]
    print(f"  Reference delta0 at mu_lock = {delta_target:.6f}")
    print(f"  {'Model':20s} {'log10_mu':>8s} {'mu [GeV]':>11s} | {'delta_eff':>9s} {'sc_yt':>7s} {'tanb':>7s} {'tb_err%':>8s} {'chi2_16':>8s} {'chi2_17':>8s}")
    tilt_res = []
    for lbl, cG, Mg, _ in cG_list:
        def dchi2_ddelta_eff(lmu):
            mu = 10.0 ** lmu
            dex = cG * (mu / Mg) ** 2
            st_p = eval_mu_state(pdg, bnd, B0s, Msss, ts, e8_ph, mu, dex + 1e-4, nsteps=120)
            st_m = eval_mu_state(pdg, bnd, B0s, Msss, ts, e8_ph, mu, dex - 1e-4, nsteps=120)
            return st_p['chi2_17'] - st_m['chi2_17']
        # Look for upper root where delta_eff grows back up to delta_opt
        lgrid = np.linspace(16.0, 19.2, 33)
        vals = [dchi2_ddelta_eff(x) for x in lgrid]
        found = False
        for i in range(len(lgrid) - 1):
            if vals[i] * vals[i + 1] <= 0 and lgrid[i] > 16.2:
                l_root = brentq(dchi2_ddelta_eff, lgrid[i], lgrid[i + 1], xtol=1e-5)
                mu_r = 10.0 ** l_root
                st = eval_mu_state(pdg, bnd, B0s, Msss, ts, e8_ph, mu_r, cG * (mu_r / Mg) ** 2, nsteps=200)
                tilt_res.append((lbl, st))
                print(f"  {lbl:20s} {l_root:8.4f} {mu_r:11.4e} | {st['delta_use']:9.5f} {st['sc_yt']:7.5f} {st['tanb_opt']:7.4f} "
                      f"{st['tau_b_err']:+7.2f}% {st['chi2_16']:8.2f} {st['chi2_17']:8.2f}")
                found = True
                break
        if not found:
            mu_r = Mg
            st = eval_mu_state(pdg, bnd, B0s, Msss, ts, e8_ph, mu_r, cG * (mu_r / Mg) ** 2, nsteps=200)
            print(f"  {lbl + ' @Mg':20s} {math.log10(mu_r):8.4f} {mu_r:11.4e} | {st['delta_use']:9.5f} {st['sc_yt']:7.5f} {st['tanb_opt']:7.4f} "
                  f"{st['tau_b_err']:+7.2f}% {st['chi2_16']:8.2f} {st['chi2_17']:8.2f}")

    out = dict(
        elapsed_s=round(time.time() - t0, 3),
        named={k: {kk: (float(vv) if isinstance(vv, (int, float, np.floating)) else vv)
                   for kk, vv in v.items() if kk not in ('pulls17',)}
               for k, v in named_res.items()},
        crossings={k: {kk: float(vv) for kk, vv in v.items() if isinstance(vv, (int, float, np.floating))}
                   for k, v in cross_res.items()},
    )
    with open(os.path.join(HERE, 'results.json'), 'w') as f:
        json.dump(out, f, indent=2)
    print(f"\nSaved results.json | Runtime: {time.time() - t0:.2f}s")


if __name__ == '__main__':
    main()

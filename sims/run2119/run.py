"""Run 2119: Buttazzo 2013 Audit, Schur-Factor Anatomy, Y_e Jacobian & Structural Scalar Tests."""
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
from scipy.optimize import minimize_scalar, brentq

import sims.neu_lib as nl
from sims.run2054.run import (
    NAMES17, B_RAW, P0, Pc, P10_ORD, Pcp_IDX, H_DN_ALL,
    mk_m_basis10, neu_solve_from_basis, _extract_tgt, eval_from_mats, score17, ORB_U_SYM,
)
from sims.run2057.run import SIGMA17_PDG, _make_tier1_ctx
from sims.run2058.run import PHI_GOLD
from sims.run2113.run import load_pdg2026, _eig_sv
from sims.run2114.run import (
    run_qcd4_qed2, decouple_up_as, compute_delta_EW, run_sm_rge_3L,
    build_mt_boundary, eval_at_scale, build_37_tally,
)
from sims.run2117.run import eval_custom_0p
from sims.run2118.run import C_CELL, MP_VAL, zero_scale_solve
from scripts.verify_0p_mass_identity import compute_e8_phase_ratio
from scripts.certify_paper_identity import RHO, eval_with_const


def _A0(m2, mu2):
    return 0.0 if m2 <= 0.0 else m2 * (1.0 - math.log(m2 / mu2))


def _B0_1(p2, m12, m22, mu2, n=500):
    dx = 1.0 / n
    s0 = s1 = 0.0
    for i in range(n):
        x = (i + 0.5) * dx
        d = abs(x * m22 + (1.0 - x) * m12 - x * (1.0 - x) * p2)
        if d > 1e-30:
            ld = math.log(d / mu2)
            s0 += ld
            s1 += x * ld
    return -s0 * dx, s1 * dx


def _B00(p2, m12, m22, mu2):
    b0, b1 = _B0_1(p2, m12, m22, mu2)
    return (_A0(m22, mu2) + 2.0 * m12 * b0 + (m12 - m22 + p2) * b1 + m12 + m22 - p2 / 3.0) / 6.0


def match_g1_g2_sirlin_1L(mt, mw, mz, mh, vgf, mu=None):
    """Exact 1L EW FJ-scheme matching of (g'(mu), g2(mu)) from (G_F, M_W, M_Z, M_t, M_H)."""
    mu = mu or mt
    mu2, mw2, mz2, mh2, mt2 = mu ** 2, mw ** 2, mz ** 2, mh ** 2, mt ** 2
    cw2 = mw2 / mz2
    sw2 = 1.0 - cw2
    g2 = 2.0 * mw / vgf
    gz = 2.0 * mz / vgf
    k = 1.0 / (16.0 * math.pi ** 2)

    def pi_ww(p2):
        def fw(m12, m22, nc):
            b0, _ = _B0_1(p2, m12, m22, mu2)
            return -nc * 0.5 * (4 * _B00(p2, m12, m22, mu2) - _A0(m12, mu2) - _A0(m22, mu2) + (p2 - m12 - m22) * b0)
        ferm = fw(mt2, 0.0, 3) + 2 * fw(0.0, 0.0, 3) + 3 * fw(0.0, 0.0, 1)
        bh = (-0.25 * (_A0(mh2, mu2) + _A0(mw2, mu2) - 4.0 * _B00(p2, mh2, mw2, mu2))
              - 0.25 * (_A0(mz2, mu2) + _A0(mw2, mu2) - 4.0 * _B00(p2, mz2, mw2, mu2))
              - (mw2 * _B0_1(p2, mw2, mh2, mu2)[0] + mz2 * sw2 ** 2 * _B0_1(p2, mz2, mw2, mu2)[0]
                 + mw2 * sw2 * _B0_1(p2, 0.0, mw2, mu2)[0]))
        bg = (-3.0 * (_A0(mw2, mu2) + cw2 * _A0(mz2, mu2)) + 2.0 * (mw2 + cw2 * mz2)
              + 4.0 * (cw2 * 4.0 * _B00(p2, mw2, mz2, mu2) + sw2 * 4.0 * _B00(p2, mw2, 0.0, mu2))
              - 3.0 * (cw2 * (mw2 + mz2) + sw2 * mw2)
              + (14.0 / 3.0) * p2 * (cw2 * _B0_1(p2, mw2, mz2, mu2)[0] + sw2 * _B0_1(p2, mw2, 0.0, mu2)[0]))
        return k * (g2 ** 2) * (ferm + bh + bg)

    def pi_zz(p2):
        ferms = [(0.5, 0.0, 0.0, 1, 3), (-0.5, -1.0, 0.0, 1, 3),
                 (0.5, 2 / 3, 0.0, 3, 2), (-0.5, -1 / 3, 0.0, 3, 2),
                 (0.5, 2 / 3, mt2, 3, 1), (-0.5, -1 / 3, 0.0, 3, 1)]
        ferm = 0.0
        for i3, q, m2, nc, mult in ferms:
            vf, af = 0.5 * (i3 - 2.0 * q * sw2), 0.5 * i3
            b0, _ = _B0_1(p2, m2, m2, mu2)
            ferm += -mult * nc * (2 * (vf ** 2 + af ** 2) * (4 * _B00(p2, m2, m2, mu2) - 2 * _A0(m2, mu2) + (p2 - 2 * m2) * b0)
                                  + 4 * (vf ** 2 - af ** 2) * m2 * b0)
        higgs = (-0.25 * (_A0(mh2, mu2) + _A0(mz2, mu2) - 4.0 * _B00(p2, mh2, mz2, mu2))
                 - 0.25 * ((cw2 - sw2) ** 2) * (2.0 * _A0(mw2, mu2) - 4.0 * _B00(p2, mw2, mw2, mu2))
                 - mz2 * _B0_1(p2, mz2, mh2, mu2)[0] - 2.0 * mw2 * (sw2 ** 2) * _B0_1(p2, mw2, mw2, mu2)[0])
        ww = (cw2 ** 2) * (-6.0 * _A0(mw2, mu2) + 4.0 * mw2 + 16.0 * _B00(p2, mw2, mw2, mu2)
                           - 6.0 * mw2 + (14.0 / 3.0) * p2 * _B0_1(p2, mw2, mw2, mu2)[0])
        return k * (gz ** 2) * (ferm + higgs + ww)

    _, mdv = compute_delta_EW(mt, 0.0, 2 / 3, 0.5, mu, mt, mw, mz, mh, vgf, True)
    g2_sq = (4 * mw2 / vgf ** 2) * (1.0 + 2.0 * mdv - pi_ww(mw2) / mw2)
    gz_sq = (4 * mz2 / vgf ** 2) * (1.0 + 2.0 * mdv - pi_zz(mz2) / mz2)
    return math.sqrt(gz_sq - g2_sq), math.sqrt(g2_sq)


def eval_lepton_custom(pdg, bnd, B0s, Msss, ts, mu_lock, tgt_st, g_st,
                       xi_l=1.0, xi_d=1.0, wl_ovr=None, p_nsym=1.0, flip_nsym=False,
                       kappa_mult=1.0, calc_pole=True):
    """Evaluate 0p model at mu_lock with custom L_c / D_c / N_sym parameters."""
    g1, g2, g3, lam, _ = g_st
    delta0 = (g2 ** 2 + g3 ** 2) / 8.0
    a1, a2, a3 = g1 ** 2 / (4 * math.pi), g2 ** 2 / (4 * math.pi), g3 ** 2 / (4 * math.pi)
    wd_g, wl_g = 3.0 * (a3 + a1 / 15.0), 2.0 * (a2 + 3.0 * a1 / 20.0)
    wd = wd_g / (wd_g + wl_g)
    wl = wl_ovr if wl_ovr is not None else (wl_g / (wd_g + wl_g))
    B = 10.0 / math.cos(delta0)
    Phi = 0.5 * math.pi + delta0
    c25 = (RHO ** 6) / B
    U10, Unu, r21, evn = neu_solve_from_basis(B0s, Msss, {'38': 1.0, '25': c25})
    v0, v8 = U10[:, 0], U10[:, 8]
    M2 = B ** RHO
    M1 = (PHI_GOLD ** 2) * (M2 ** 2)
    vd = v0 + (-1.0 / M1) * v8
    vd /= la.norm(vd)

    U5 = np.tensordot(np.conj(v0), ts['TU'], (0, 0))
    U_sch = U5[:3, 3:5] @ la.inv(U5[3:5, 3:5]) @ U5[3:5, :3]
    xi_u = float(la.svdvals(U_sch)[0] / abs(U_sch[2, 2]))
    D5 = np.tensordot(vd, ts['TD'], (0, 0))
    D_sch = D5[:3, 3:] @ la.pinv(D5[3:, 3:]) @ D5[3:, :3]

    if abs(p_nsym - 1.0) < 1e-13 and not flip_nsym:
        L5 = np.tensordot(v0, ts['TL'], (0, 0))
    else:
        ec5 = nl.get_pl(nl.d8['EC'], Pc + list(P0))
        lm10 = nl.get_pl(nl.d8['LM'], P10_ORD)
        cal10 = [nl.L0[pr] for pr in P10_ORD]
        Hl = B_RAW['25'].conj()
        L5 = np.zeros((5, 10), np.complex128)
        for i, a in enumerate(ec5):
            ia = nl.INDEX[a]
            for j, b in enumerate(lm10):
                ib = nl.INDEX[b]
                if nl.INNER[ia, ib] != -1:
                    continue
                h = nl.e8.neg(nl.add(a, b))
                if h not in H_DN_ALL:
                    continue
                cs = nl.eps(nl.W_ROOT, cal10[j])
                vh = np.conj(v0[nl.PIDX[nl.P_LB0[h]]]) if h in nl.P_LB0 else v0[nl.PIDX[nl.P_L0[h]]]
                sw = nl.SQRT[nl.mir_of(b, 'max_place')]
                iL, iR = (ia, ib) if flip_nsym else (ib, ia)
                u = (ORB_U_SYM[iL] - ORB_U_SYM[iR]) / (1.0 - ORB_U_SYM[iL] * ORB_U_SYM[iR])
                mw = float((1.0 - u) / (1.0 + u)) ** p_nsym
                L5[i, j] += cs * nl.eps(a, b) * nl.sgm(h) * vh * Hl[ia, ib] * sw * mw
    L_sch = L5[:3, 3:] @ la.pinv(L5[3:, 3:]) @ L5[3:, :3]

    s10 = np.array([1.0 / M1, 1.0 / M2, 1.0])
    sdc = np.array([c25, 1.0 / B, B])
    Uc = (s10[:, None] * s10[None, :]) * (U5[:3, :3] - xi_u * np.exp(-1j * Phi) * U_sch)
    Dc = (s10[:, None] * sdc[None, :]) * (D5[:3, :3] - xi_d * np.exp(1j * wd * Phi) * D_sch)
    Lc = kappa_mult * (s10[:, None] * (L5[:3, :3] - xi_l * np.exp(1j * wl * Phi) * L_sch))

    m16, f16, pr16, dck, _ = eval_from_mats(Uc, Dc, Lc, Unu, r21, tgt_st, math.pi)
    if m16 > 1e8:
        return dict(chi2_17=1e9, tau_b=0.0, mu_e=0.0, tau_mu=0.0, Q_L=0.0, me_p=0.0, mmu_p=0.0, mtau_p=0.0)
    dt = math.log(dck / pdg['ckm']['d_ckm_deg']['val']) if dck > 5.0 else -5.0 - (5.0 - dck) / 50.0
    pulls = np.append(np.log(np.maximum(pr16 / tgt_st, 1e-12)) / SIGMA17_PDG[:16], dt / SIGMA17_PDG[16])
    chi2 = float(np.sum(pulls ** 2))
    ql_gut = float((1.0 + pr16[4] + pr16[4] * pr16[5]) / ((1.0 + math.sqrt(pr16[4]) + math.sqrt(pr16[4] * pr16[5])) ** 2))
    me_p = mmu_p = mtau_p = float('nan')
    if calc_pole:
        sc = 0.6
        m_raw = np.sqrt(np.maximum(evn, 0.0))
        kap_u = Unu.conj() @ np.diag(m_raw / m_raw[2]) @ Unu.conj().T
        _, _, _, _, _, Ye_Mt, _, _ = run_sm_rge_3L(
            g1, g2, g3, sc * math.pi * Uc, sc * Dc, sc * Lc.conj().T, kap_u, mu_lock, bnd['mt_pole'], True, 0.0, 120, lam
        )
        svE, _ = _eig_sv(Ye_Mt)
        vew, dEW_l = bnd['vew'], bnd['dEW']['l']
        me_p = ((svE[0] * vew / (1.0 + dEW_l)) / bnd['mMt_qcd']['e']) * pdg['db']['e']['val']
        mmu_p = ((svE[1] * vew / (1.0 + dEW_l)) / bnd['mMt_qcd']['mu']) * pdg['db']['mu']['val']
        mtau_p = ((svE[2] * vew / (1.0 + dEW_l)) / bnd['mMt_qcd']['tau']) * pdg['db']['tau']['val']
    return dict(chi2_17=chi2, tau_b=float(pr16[7]), mu_e=float(pr16[4]), tau_mu=float(pr16[5]),
                Q_L=ql_gut, me_p=me_p, mmu_p=mmu_p, mtau_p=mtau_p,
                mu_e_p=mmu_p / me_p if calc_pole else float('nan'),
                tau_mu_p=mtau_p / mmu_p if calc_pole else float('nan'),
                U5=U5, U_sch=U_sch, D5=D5, D_sch=D_sch, L5=L5, L_sch=L_sch,
                v0=v0, v8=v8, vd=vd, delta0=delta0, M1=M1, M2=M2, B=B, wd=wd, wl=wl)


def main():
    t0 = time.time()
    print("=== PRE-RUN PREDICTIONS (run2119) ===")
    print("P1 (Part A): On Buttazzo Table 3 inputs (Mt=173.10, MH=125.09, MW=80.384, MZ=91.1876, as=0.1184,")
    print("   1/alpha_MS(MZ)~127.961), run2114 build_mt_boundary() matches Buttazzo's (g', g2, g3, y_t=0.93558)")
    print("   to <0.25% on all four, and lam(Mt)=0.1260 vs 0.12604 is -0.03% (tree MH^2/(2v^2) is +2.4%).")
    print("   Switching to 1L Sirlin-Buttazzo (MW, MZ, Mt, MH) EW matching shifts g1(Mt), g2(Mt) by <0.25%,")
    print("   moving delta_0 by <0.15%, mu_lock by <2%, tau/b by <0.1%, and chi2_17 by <1.0.")
    print("P2 (Part B): Unlike U_sch (xi_u~14.20), L_sch has xi_L != 14 (either ~1..2 or large if |L_sch[2,2]| is")
    print("   tiny); applying xi_L to L_sch or xi_D to D_sch will severely distort mu/e and tau/mu (chi2_17 > 500).")
    print("P3 (Part C): Varying kappa_l/kappa_d scales tau/b linearly (1:1) with zero effect on mu/e, tau/mu, Q_L,")
    print("   dropping chi2_17 to <5 around 1.0532; NO single internal parameter (xi_l, w_l, p, N_sym flip) can")
    print("   shift tau/b by +5.3% without breaking mu/e and tau/mu (chi2_17 > 100).")
    print("P4 (Part D): 1/sin(beta)=sqrt(1+1/pi^2)=1.04944 (-0.36% from 1.05322) drops chi2_17 from ~135 to <12")
    print("   and lifts PDG26 37-obs tally (z_exp<=1/2/3s) from 18/27/30 to >=20/30/33; Stage-2/4 norms")
    print("   sqrt(1+1/8^2)~1.0078, ||v0||/||v0|Pcp||~1.0125, 1/(1-1/M1)~1.0008 miss 1.0532 by >3.5%.\n")

    pdg = load_pdg2026()
    B0s, Msss, ts = _make_tier1_ctx()
    e8_ph = compute_e8_phase_ratio()

    # =========================================================================
    # PART A: Complete Buttazzo et al. (2013) Audit & 1L EW Gauge Matching
    # =========================================================================
    print("=== PART A.1: BUTTAZZO ET AL. (1307.3536 TABLE 3) BENCHMARK AT mu = M_t ===")
    dal_lep_b = 0.0314977
    dal_had5_b = 0.0276
    dal_ms_b = 0.007123
    ae_inv_b = 137.036 * (1.0 - dal_lep_b - dal_had5_b - dal_ms_b)
    lam_tree_b = 125.09 ** 2 / (2.0 * (246.21967 ** 2))
    bnd_but = build_mt_boundary(pdg, overrides={
        'Mt': 173.10, 'MH': 125.09, 'MW': 80.384, 'MZ': 91.1876,
        'alpha_s_MZ': 0.1184, 'alpha_ms_inv_MZ': ae_inv_b,
    })
    g1_b, g2_b, g3_b = bnd_but['g_Mt']
    gp_b = math.sqrt(3.0 / 5.0) * g1_b
    as_mt6_b = decouple_up_as(run_qcd4_qed2(bnd_but['as_mt5'], 1.0, 0.0, 0.0, 173.10, bnd_but['mMt_qcd']['t'], 5, 4, 0, 60)[0], 5, 3)
    as_Mt6_b = run_qcd4_qed2(as_mt6_b, 1.0, 0.0, 0.0, bnd_but['mMt_qcd']['t'], 173.10, 6, 4, 0, 60)[0]
    g3_b_nf6 = math.sqrt(4.0 * math.pi * as_Mt6_b)
    yt_b, yb_b, ytau_b = bnd_but['y_Mt']['t'], bnd_but['y_Mt']['b'], bnd_but['y_Mt']['tau']
    but_ref = {'gp': 0.35830, 'g2': 0.64779, 'g3': 1.1666, 'yt_2L': 0.93558, 'yt_1L': 0.93690, 'lam': 0.12604}
    print(f"  1/alpha_MS(MZ) from 137.036 + Dal_had5=0.0276 (+Dal_lep=0.031498+Dal_MS=0.007123) = {ae_inv_b:.5f}")
    print(f"  g'(Mt)   = {gp_b:.5f}  vs Buttazzo {but_ref['gp']:.5f} ({(gp_b/but_ref['gp']-1)*100:+.4f}%)")
    print(f"  g2(Mt)   = {g2_b:.5f}  vs Buttazzo {but_ref['g2']:.5f} ({(g2_b/but_ref['g2']-1)*100:+.4f}%)")
    print(f"  g3(Mt)5f = {g3_b:.5f}  vs Buttazzo {but_ref['g3']:.5f} ({(g3_b/but_ref['g3']-1)*100:+.4f}%) | nf=6: {g3_b_nf6:.5f} ({(g3_b_nf6/but_ref['g3']-1)*100:+.4f}%)")
    print(f"  yt(Mt)   = {yt_b:.5f}  vs Buttazzo {but_ref['yt_2L']:.5f} ({(yt_b/but_ref['yt_2L']-1)*100:+.4f}%) | vs {but_ref['yt_1L']:.5f} ({(yt_b/but_ref['yt_1L']-1)*100:+.4f}%)")
    print(f"  yb(Mt)   = {yb_b:.6f} | ytau(Mt) = {ytau_b:.6f}")
    print(f"  lam(Mt)  = {bnd_but['lam_mt']:.5f} (run2114 default) vs {but_ref['lam']:.5f} ({(bnd_but['lam_mt']/but_ref['lam']-1)*100:+.4f}%) | tree MH^2/(2v^2)={lam_tree_b:.5f} ({(lam_tree_b/but_ref['lam']-1)*100:+.4f}%)")

    print("\n=== PART A.2: 1-LOOP EW (M_W, M_Z, M_t, M_H) GAUGE MATCHING VS s2w_MSbar(MZ) + RGE ===")
    gp_sb_but, g2_sb_but = match_g1_g2_sirlin_1L(173.10, 80.384, 91.1876, 125.09, bnd_but['v_gf'])
    print(f"  Sirlin-1L on Buttazzo inputs: gp={gp_sb_but:.5f} ({(gp_sb_but/but_ref['gp']-1)*100:+.4f}% vs But), g2={g2_sb_but:.5f} ({(g2_sb_but/but_ref['g2']-1)*100:+.4f}% vs But)")

    bnd_pdg = build_mt_boundary(pdg, ms_2_nf3=True)
    gp_sb_pdg, g2_sb_pdg = match_g1_g2_sirlin_1L(bnd_pdg['mt_pole'], bnd_pdg['mw'], bnd_pdg['mz'], bnd_pdg['mh'], bnd_pdg['v_gf'])
    g1_sb_pdg = math.sqrt(5.0 / 3.0) * gp_sb_pdg
    # Quantify shifts on delta_0, mu_lock, tau/b, chi2_17 for PDG26 inputs:
    # (1) Baseline run2114/run2118; (2) Sirlin 1L (MW,MZ,Mt,MH) g1,g2 at Mt; (3) Buttazzo-like shifted g1,g2 (-0.11%, -0.08%)
    def eval_with_g_mt(g1_m, g2_m, g3_m, label):
        # Solve mu_lock = M_cell / M1 self-consistently with fixed Mt boundary Yukawas
        mu_v = 7.9225e15
        for _ in range(8):
            g1, g2, g3, Yu, Yd, Ye, kap, lam = run_sm_rge_3L(
                g1_m, g2_m, g3_m, bnd_pdg['Yu0'], bnd_pdg['Yd0'], bnd_pdg['Ye0'], bnd_pdg['kap0'],
                bnd_pdg['mt_pole'], mu_v, True, 0.0, 180, bnd_pdg['lam_mt']
            )
            d0 = (g2 ** 2 + g3 ** 2) / 8.0
            B = 10.0 / math.cos(d0)
            M2 = B ** RHO
            M1 = (PHI_GOLD ** 2) * (M2 ** 2)
            mu_new = (MP_VAL / C_CELL) / M1
            if abs(mu_new / mu_v - 1.0) < 1e-9:
                mu_v = mu_new
                break
            mu_v = mu_new
        tgt = _extract_tgt(Yu, Yd, Ye, kap, bnd_pdg['vew'], bnd_pdg['vew'])
        g_t = (g1, g2, g3, lam, float(la.svd(Yu, compute_uv=False)[0]))
        c2, _, _, pr16, _, _, _ = eval_with_const(RHO, d0, B0s, Msss, ts, g_t, tgt, e8_ph, 'Gauge-1.389', 1.0, pdg['ckm']['d_ckm_deg']['val'])
        return dict(label=label, g1=g1_m, g2=g2_m, g3=g3_m, delta0=d0, mu_lock=mu_v,
                    tau_b_pr=float(pr16[7]), tau_b_tg=float(tgt[7]), chi2_17=c2)

    g1_0, g2_0, g3_0 = bnd_pdg['g_Mt']
    as_mt6_p = decouple_up_as(run_qcd4_qed2(bnd_pdg['as_mt5'], 1.0, 0.0, 0.0, bnd_pdg['mt_pole'], bnd_pdg['mMt_qcd']['t'], 5, 4, 0, 60)[0], 5, 3)
    g3_0_nf6 = math.sqrt(4.0 * math.pi * run_qcd4_qed2(as_mt6_p, 1.0, 0.0, 0.0, bnd_pdg['mMt_qcd']['t'], bnd_pdg['mt_pole'], 6, 4, 0, 60)[0])
    m_base = eval_with_g_mt(g1_0, g2_0, g3_0, 'run2114 baseline (s2w+3L)')
    m_sirl = eval_with_g_mt(g1_sb_pdg, g2_sb_pdg, g3_0, 'Sirlin-1L (MW,MZ,Mt,MH)')
    m_nf6  = eval_with_g_mt(g1_0, g2_0, g3_0_nf6, 'run2114 + g3^(6)(Mt)')
    m_buts = eval_with_g_mt(g1_0 * (but_ref['gp'] / gp_b), g2_0 * (but_ref['g2'] / g2_b), g3_0 * (but_ref['g3'] / g3_b), 'Buttazzo-2L-EW shifts')
    partA_variants = [m_base, m_sirl, m_nf6, m_buts]
    for mv in partA_variants:
        dd = (mv['delta0'] / m_base['delta0'] - 1) * 100
        dm = (mv['mu_lock'] / m_base['mu_lock'] - 1) * 100
        dtb = (mv['tau_b_pr'] / mv['tau_b_tg'] - 1) * 100
        print(f"  {mv['label']:26s}: g'= {math.sqrt(3/5)*mv['g1']:.5f}, g2={mv['g2']:.5f}, g3={mv['g3']:.5f} | "
              f"d0={mv['delta0']:.6f} ({dd:+.3f}%) | mu_lock={mv['mu_lock']:.5e} ({dm:+.3f}%) | "
              f"tau/b_err={dtb:+.3f}% | chi2={mv['chi2_17']:.2f}")

    # =========================================================================
    # PART B: Exact Schur-Factor Test (xi_L, xi_D) & L_5 Block Anatomy
    # =========================================================================
    print("\n=== PART B: EXACT SCHUR-FACTOR TEST (xi_L, xi_D) & L_5 ANATOMY AT mu_lock ===")
    zs = zero_scale_solve(pdg, B0s, Msss, ts, e8_ph, C_CELL, {'MH': 125.20}, True, 0.0, False)
    mu_lock = zs['mu_lock']
    g1_lk, g2_lk, g3_lk, Yu_lk, Yd_lk, Ye_lk, kap_lk, lam_lk = run_sm_rge_3L(
        g1_0, g2_0, g3_0, bnd_pdg['Yu0'], bnd_pdg['Yd0'], bnd_pdg['Ye0'], bnd_pdg['kap0'],
        bnd_pdg['mt_pole'], mu_lock, True, 0.0, 200, bnd_pdg['lam_mt']
    )
    tgt_lk = _extract_tgt(Yu_lk, Yd_lk, Ye_lk, kap_lk, bnd_pdg['vew'], bnd_pdg['vew'])
    g_lk = (g1_lk, g2_lk, g3_lk, lam_lk, float(la.svd(Yu_lk, compute_uv=False)[0]))

    ev_base = eval_lepton_custom(pdg, bnd_pdg, B0s, Msss, ts, mu_lock, tgt_lk, g_lk, calc_pole=True)
    blk_stats = {}
    for nm, M5, Msch in [('U', ev_base['U5'], ev_base['U_sch']),
                         ('D', ev_base['D5'], ev_base['D_sch']),
                         ('L', ev_base['L5'], ev_base['L_sch'])]:
        m33 = M5[:3, :3]
        n2_sch = float(la.svdvals(Msch)[0])
        n2_33 = float(la.svdvals(m33)[0])
        nf_sch = float(la.norm(Msch, 'fro'))
        nf_33 = float(la.norm(m33, 'fro'))
        c22 = abs(Msch[2, 2])
        xi_m = n2_sch / c22 if c22 > 1e-15 else 0.0
        blk_stats[nm] = dict(c22=float(c22), n2_sch=n2_sch, xi=xi_m, r2=n2_33 / n2_sch, rf=nf_33 / nf_sch)
        print(f"  {nm}_5: |M_sch[2,2]|={c22:.6e}, ||M_sch||_2={n2_sch:.6f}, xi_{nm.lower()}={xi_m:.6f} | "
              f"||M33||_2/||M_sch||_2={n2_33/n2_sch:.6f} | ||M33||_F/||M_sch||_F={nf_33/nf_sch:.6f}")

    print("  |L_5[:3,:3]| vs |L_sch| entries:")
    for r in range(3):
        print("    row", r, "L33:", " ".join(f"{abs(ev_base['L5'][r,c]):.5f}" for c in range(3)),
              "| L_sch:", " ".join(f"{abs(ev_base['L_sch'][r,c]):.5f}" for c in range(3)))

    xi_L_val = blk_stats['L']['xi']
    xi_D_val = blk_stats['D']['xi']
    schur_tests = [
        ('Baseline (xi_L=1, xi_D=1)', 1.0, 1.0),
        (f'xi_L = ||L_sch||_2/|L_sch[2,2]| = {xi_L_val:.4f}', xi_L_val, 1.0),
        (f'xi_D = ||D_sch||_2/|D_sch[2,2]| = {xi_D_val:.4f}', 1.0, xi_D_val),
        ('Both xi_L and xi_D applied', xi_L_val, xi_D_val),
    ]
    for tag, xl, xd in schur_tests:
        r = eval_lepton_custom(pdg, bnd_pdg, B0s, Msss, ts, mu_lock, tgt_lk, g_lk, xi_l=xl, xi_d=xd, calc_pole=False)
        print(f"  {tag:40s}: tau/b={r['tau_b']:.5f} (tgt={tgt_lk[7]:.5f}) | mu/e={r['mu_e']:.3f} | "
              f"tau/mu={r['tau_mu']:.4f} | Q_L={r['Q_L']:.6f} | chi2_17={r['chi2_17']:.2f}")

    # =========================================================================
    # PART C: Diagnostic Jacobian of Y_e at mu_lock (No Fitting)
    # =========================================================================
    print("\n=== PART C: DIAGNOSTIC JACOBIAN OF Y_e AT mu_lock (PRECISION SM RULER) ===")
    target_ratio = float(tgt_lk[7] / ev_base['tau_b'])
    print(f"  SM target @ mu_lock={mu_lock:.5e}: tau/b={tgt_lk[7]:.5f}, mu/e={tgt_lk[4]:.4f}, tau/mu={tgt_lk[5]:.4f} | needed scalar={target_ratio:.5f} (+{(target_ratio-1)*100:.3f}%)")

    # C.1 kappa_l / kappa_d
    print("  [C.1] kappa_l / kappa_d profile:")
    for km in (0.95, 1.0, 1.04, math.sqrt(1 + 1 / math.pi ** 2), target_ratio, 1.06, 1.10):
        r = eval_lepton_custom(pdg, bnd_pdg, B0s, Msss, ts, mu_lock, tgt_lk, g_lk, kappa_mult=km, calc_pole=False)
        print(f"    km={km:.5f}: tau/b={r['tau_b']:.5f} ({(r['tau_b']/tgt_lk[7]-1)*100:+6.2f}%) | mu/e={r['mu_e']:.4f} | tau/mu={r['tau_mu']:.4f} | Q_L={r['Q_L']:.6f} | chi2_17={r['chi2_17']:6.2f}")

    # C.2 xi_l
    print("  [C.2] xi_l (multiplier on L_sch) profile:")
    for xl in (0.8, 0.9, 1.0, 1.05, 1.1, 1.2):
        r = eval_lepton_custom(pdg, bnd_pdg, B0s, Msss, ts, mu_lock, tgt_lk, g_lk, xi_l=xl, calc_pole=False)
        print(f"    xi_l={xl:.3f}: tau/b={r['tau_b']:.5f} ({(r['tau_b']/tgt_lk[7]-1)*100:+6.2f}%) | mu/e={r['mu_e']:.4f} | tau/mu={r['tau_mu']:.4f} | Q_L={r['Q_L']:.6f} | chi2_17={r['chi2_17']:8.2f}")

    # C.3 w_l phase weight
    opt_wl = minimize_scalar(lambda w: eval_lepton_custom(pdg, bnd_pdg, B0s, Msss, ts, mu_lock, tgt_lk, g_lk, wl_ovr=w, calc_pole=False)['chi2_17'],
                             bounds=(0.1, 0.8), method='bounded')
    wl_g = ev_base['wl']
    print("  [C.3] w_l phase weight profile:")
    for tag, wv in [(f'1-w_d (Gauge-1.389)', wl_g), ('3:2 (0.40)', 0.40), ('E8 4:3 (3/7)', 3.0 / 7.0), ('w_l^opt (min chi2)', float(opt_wl.x))]:
        r = eval_lepton_custom(pdg, bnd_pdg, B0s, Msss, ts, mu_lock, tgt_lk, g_lk, wl_ovr=wv, calc_pole=False)
        print(f"    {tag:22s} ({wv:.5f}): tau/b={r['tau_b']:.5f} ({(r['tau_b']/tgt_lk[7]-1)*100:+6.2f}%) | mu/e={r['mu_e']:.4f} | tau/mu={r['tau_mu']:.4f} | Q_L={r['Q_L']:.6f} | chi2_17={r['chi2_17']:7.2f}")

    # C.4 p in N_sym(b,a)^p + flipped N_sym(a,b)
    print("  [C.4] p in N_sym(b,a)^p profile + flipped N_sym(a,b):")
    for tag, pval, flp in [('p=0.5', 0.5, False), ('p=0.9', 0.9, False), ('p=1.0 (base)', 1.0, False),
                           ('p=1.05', 1.05, False), ('p=1.1', 1.1, False), ('p=1.5', 1.5, False), ('FLIP (a,b)', 1.0, True)]:
        r = eval_lepton_custom(pdg, bnd_pdg, B0s, Msss, ts, mu_lock, tgt_lk, g_lk, p_nsym=pval, flip_nsym=flp, calc_pole=False)
        print(f"    {tag:14s}: tau/b={r['tau_b']:.5f} ({(r['tau_b']/tgt_lk[7]-1)*100:+6.2f}%) | mu/e={r['mu_e']:.4f} | tau/mu={r['tau_mu']:.4f} | Q_L={r['Q_L']:.6f} | chi2_17={r['chi2_17']:9.2f}")

    # Numerical Jacobian d ln(obs) / d param at baseline
    h_j = 1e-4
    jac = {}
    for pname, fn in [
        ('kappa_l/kappa_d', lambda v: eval_lepton_custom(pdg, bnd_pdg, B0s, Msss, ts, mu_lock, tgt_lk, g_lk, kappa_mult=1.0 + v, calc_pole=False)),
        ('xi_l', lambda v: eval_lepton_custom(pdg, bnd_pdg, B0s, Msss, ts, mu_lock, tgt_lk, g_lk, xi_l=1.0 + v, calc_pole=False)),
        ('w_l', lambda v: eval_lepton_custom(pdg, bnd_pdg, B0s, Msss, ts, mu_lock, tgt_lk, g_lk, wl_ovr=wl_g + v, calc_pole=False)),
        ('p_nsym', lambda v: eval_lepton_custom(pdg, bnd_pdg, B0s, Msss, ts, mu_lock, tgt_lk, g_lk, p_nsym=1.0 + v, calc_pole=False)),
    ]:
        rp, rm = fn(h_j), fn(-h_j)
        jac[pname] = {k: (math.log(rp[k] / rm[k]) / (2 * h_j)) for k in ('tau_b', 'mu_e', 'tau_mu')}
    print("  Numerical elasticities d(ln obs)/d(param):")
    for pn, jd in jac.items():
        print(f"    {pn:16s}: dln(tau/b)={jd['tau_b']:+8.4f}, dln(mu/e)={jd['mu_e']:+8.4f}, dln(tau/mu)={jd['tau_mu']:+8.4f}")

    # =========================================================================
    # PART D: Named Structural Origin Tests for ~1.053 Scalar on Y_e
    # =========================================================================
    print("\n=== PART D.1: 2HDM tan(beta)=pi ALGEBRA & 37-OBSERVABLE SCORECARD AT mu_lock ===")
    sb = math.pi / math.sqrt(1.0 + math.pi ** 2)
    cb = 1.0 / math.sqrt(1.0 + math.pi ** 2)
    inv_sb = 1.0 / sb
    print(f"  tan(beta)=pi={math.pi:.6f} | sin(beta)={sb:.6f} | cos(beta)={cb:.6f} | 1/sin(beta)={inv_sb:.6f}")

    res_lk_base = eval_at_scale(pdg, bnd_pdg, B0s, Msss, ts, e8_ph, mu=mu_lock, three_loop=True)
    with open(os.path.join(ROOT, 'sims', 'run2118', 'results.json')) as f:
        sp_zs = json.load(f)['part_b']['sp_zs']
    ev_isb = eval_lepton_custom(pdg, bnd_pdg, B0s, Msss, ts, mu_lock, tgt_lk, g_lk, kappa_mult=inv_sb, calc_pole=True)
    res_lk_isb = {'obs': dict(res_lk_base['obs'])}
    res_lk_isb['obs'].update({
        'm_e': ev_isb['me_p'], 'm_mu': ev_isb['mmu_p'], 'm_tau': ev_isb['mtau_p'],
        'mu_e': ev_isb['mu_e_p'], 'tau_mu': ev_isb['tau_mu_p'],
        'Q_L': float((ev_isb['me_p'] + ev_isb['mmu_p'] + ev_isb['mtau_p'])
                     / ((math.sqrt(ev_isb['me_p']) + math.sqrt(ev_isb['mmu_p']) + math.sqrt(ev_isb['mtau_p'])) ** 2)),
    })
    rows_base = build_37_tally(pdg, res_lk_base, sp_zs)
    rows_isb = build_37_tally(pdg, res_lk_isb, sp_zs)
    cnt_b = ([sum(1 for r in rows_base if abs(r['z_exp']) <= k) for k in (1, 2, 3)],
             [sum(1 for r in rows_base if abs(r['z_comb']) <= k) for k in (1, 2, 3)])
    cnt_i = ([sum(1 for r in rows_isb if abs(r['z_exp']) <= k) for k in (1, 2, 3)],
             [sum(1 for r in rows_isb if abs(r['z_comb']) <= k) for k in (1, 2, 3)])
    print(f"  Baseline chi2_17={ev_base['chi2_17']:.2f} | Tally: z_exp<={cnt_b[0]} z_comb<={cnt_b[1]}")
    print(f"  1/sin(b) chi2_17={ev_isb['chi2_17']:.2f} | Tally: z_exp<={cnt_i[0]} z_comb<={cnt_i[1]}")
    print(f"  {'Observable':18s} {'PDG26':>11s} {'Base(3/5)':>11s} {'1/sin(b)':>11s} {'Err%Base':>9s} {'Err%isb':>9s} {'z_eBase':>8s} {'z_eisb':>8s} {'z_cisb':>8s}")
    for rb, ri in zip(rows_base, rows_isb):
        print(f"  {rb['name']:18s} {rb['pdg']:11.5g} {rb['pred']:11.5g} {ri['pred']:11.5g} "
              f"{rb['err_pct']:+8.2f}% {ri['err_pct']:+8.2f}% {rb['z_exp']:+8.2f} {ri['z_exp']:+8.2f} {ri['z_comb']:+8.2f}")

    # D.2 Stage 2 & Stage 4 operator / vector norms
    print(f"\n=== PART D.2 & D.3: NAMED STRUCTURAL CANDIDATES VS TARGET {target_ratio:.5f} (@mu_lock) / 1.05638 (@1e16) ===")
    H25 = B_RAW['25']
    Hd = B_RAW['38'] + 0.125 * B_RAW['25']
    C8 = nl.d8['C8']
    C8_inv = la.inv(C8)
    P25 = C8_inv @ nl.ops['Q25']
    Pd = C8_inv @ (nl.ops['Q_K8inv'] + 0.125 * nl.ops['Q25'])
    v0 = ev_base['v0']
    v0_pcp = v0[Pcp_IDX]

    # Geometric mean of N_sym weights on nonzero entries of L5 vs D5
    ec5 = nl.get_pl(nl.d8['EC'], Pc + list(P0))
    lm10 = nl.get_pl(nl.d8['LM'], P10_ORD)
    qd5 = nl.get_pl(nl.d8['QDc'][0], Pc + list(P0))
    dc10 = nl.get_pl(nl.d8['DCc'][0], P10_ORD)
    def nsym_gmean(rows, cols, is_lep):
        ws = []
        for a in rows:
            ia = nl.INDEX[a]
            for b in cols:
                ib = nl.INDEX[b]
                if nl.INNER[ia, ib] != -1:
                    continue
                iL, iR = (ib, ia) if is_lep else (ia, ib)
                u = (ORB_U_SYM[iL] - ORB_U_SYM[iR]) / (1.0 - ORB_U_SYM[iL] * ORB_U_SYM[iR])
                ws.append(float((1.0 - u) / (1.0 + u)))
        return math.exp(sum(math.log(w) for w in ws) / len(ws)), len(ws)
    gm_L, nL = nsym_gmean(ec5, lm10, True)
    gm_D, nD = nsym_gmean(qd5, dc10, False)

    # H4 shell ratios on EC, LM, DC
    ec_u2 = sum(ORB_U_SYM[nl.INDEX[r]] ** 2 for r in ec5) / len(ec5)
    lm_u2 = sum(ORB_U_SYM[nl.INDEX[r]] ** 2 for r in lm10) / len(lm10)
    dc_u2 = sum(ORB_U_SYM[nl.INDEX[r]] ** 2 for r in dc10) / len(dc10)
    lm3_u2 = sum(ORB_U_SYM[nl.INDEX[r]] ** 2 for r in lm10[:3]) / 3.0
    dc3_u2 = sum(ORB_U_SYM[nl.INDEX[r]] ** 2 for r in dc10[:3]) / 3.0

    a1s, a2s, a3s = g1_lk ** 2 / (4 * math.pi), g2_lk ** 2 / (4 * math.pi), g3_lk ** 2 / (4 * math.pi)
    d0_lk = ev_base['delta0']
    wd_lk = ev_base['wd']
    M_cell = MP_VAL / C_CELL

    candidates = [
        ('1 / sin(beta) = sqrt(1+1/pi^2)', inv_sb),
        ('sqrt(1 + 1/8^2)', math.sqrt(1.0 + 1.0 / 64.0)),
        ('||H_25||_F / ||H_d||_F', float(la.norm(H25, 'fro') / la.norm(Hd, 'fro'))),
        ('Tr(P_25) / Tr(P_d)', float(np.trace(P25) / np.trace(Pd))),
        ('||v0|| / ||v0|Pcp||', float(la.norm(v0) / la.norm(v0_pcp))),
        ('1 / ||v0|Pcp||^2', float(1.0 / (la.norm(v0_pcp) ** 2))),
        ('1 / (1 - 1/M_1)', 1.0 / (1.0 - 1.0 / ev_base['M1'])),
        ('gmean(N_sym L5) / gmean(N_sym D5)', gm_L / gm_D),
        ('||L_5||_F / ||D_5||_F', float(la.norm(ev_base['L5'], 'fro') / la.norm(ev_base['D5'], 'fro'))),
        ('||L_5[:3,:3]||_F / ||D_5[:3,:3]||_F', float(la.norm(ev_base['L5'][:3, :3], 'fro') / la.norm(ev_base['D5'][:3, :3], 'fro'))),
        ('H4: sqrt(u2(LM)/u2(DC))', math.sqrt(lm_u2 / dc_u2)),
        ('H4: sqrt(u2(LM3)/u2(DC3))', math.sqrt(lm3_u2 / dc3_u2)),
        ('H4: sqrt(u2(EC)/u2(LM))', math.sqrt(ec_u2 / lm_u2)),
        ('1 + alpha_1 + alpha_2', 1.0 + a1s + a2s),
        ('1 / (1 - alpha_1 - alpha_2)', 1.0 / (1.0 - a1s - a2s)),
        ('1 + alpha_2 + alpha_3', 1.0 + a2s + a3s),
        ('1 / (1 - alpha_2 - alpha_3)', 1.0 / (1.0 - a2s - a3s)),
        ('exp(w_d * delta_0)', math.exp(wd_lk * d0_lk)),
        ('exp(delta_0)', math.exp(d0_lk)),
        ('1 + (3*a3/(4*pi))*ln(MP/mu_lock)', 1.0 + (3 * a3s / (4 * math.pi)) * math.log(MP_VAL / mu_lock)),
        ('1 + (3*a3/(4*pi))*ln(Mcell/mu_lk)', 1.0 + (3 * a3s / (4 * math.pi)) * math.log(M_cell / mu_lock)),
        ('1 + (3*a3/(4*pi))*pi^2', 1.0 + (3 * a3s / (4 * math.pi)) * (math.pi ** 2)),
    ]
    cand_rows = []
    for cname, cval in candidates:
        ev_c = eval_lepton_custom(pdg, bnd_pdg, B0s, Msss, ts, mu_lock, tgt_lk, g_lk, kappa_mult=cval, calc_pole=False)
        m_lk = (cval / target_ratio - 1.0) * 100.0
        m_16 = (cval / 1.05638 - 1.0) * 100.0
        cand_rows.append(dict(name=cname, val=cval, miss_lk_pct=m_lk, miss_16_pct=m_16, chi2_17=ev_c['chi2_17']))
        print(f"  {cname:35s}: val={cval:.6f} | vs lk({target_ratio:.5f})={m_lk:+6.2f}% | vs 1e16={m_16:+6.2f}% | chi2_17={ev_c['chi2_17']:8.2f}")

    out = dict(
        elapsed_s=round(time.time() - t0, 3),
        part_a=dict(ae_inv_b=ae_inv_b, buttazzo_diffs=dict(
            gp=(gp_b / but_ref['gp'] - 1) * 100, g2=(g2_b / but_ref['g2'] - 1) * 100,
            g3=(g3_b / but_ref['g3'] - 1) * 100, g3_nf6=(g3_b_nf6 / but_ref['g3'] - 1) * 100,
            yt_2L=(yt_b / but_ref['yt_2L'] - 1) * 100, yt_1L=(yt_b / but_ref['yt_1L'] - 1) * 100,
            lam=(bnd_but['lam_mt'] / but_ref['lam'] - 1) * 100,
        ), variants=partA_variants),
        part_b=dict(mu_lock=mu_lock, blk_stats=blk_stats),
        part_c=dict(target_ratio=target_ratio, jac=jac, wl_opt=float(opt_wl.x)),
        part_d=dict(cnt_base=cnt_b, cnt_isb=cnt_i, chi2_base=ev_base['chi2_17'], chi2_isb=ev_isb['chi2_17'],
                    candidates=cand_rows),
    )
    with open(os.path.join(HERE, 'results.json'), 'w') as f:
        json.dump(out, f, indent=2)
    print(f"\nSaved results.json | Runtime: {time.time() - t0:.2f}s")


if __name__ == '__main__':
    main()

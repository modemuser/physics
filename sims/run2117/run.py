"""Run 2117: Exact m_l(M_Z) Calibration & Four Physical Mechanisms for the -5.34% Lepton Offset."""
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

import sims.neu_lib as nl
from sims.run2054.run import (
    NAMES17, B_RAW, P0, Pc, P10_ORD, H_DN_ALL,
    mk_m_basis10, neu_solve_from_basis, _extract_tgt, eval_from_mats, score17,
)
from sims.run2057.run import SIGMA17_PDG, _make_tier1_ctx, _run_sm_nu_segment
from sims.run2113.run import load_pdg2026, _eig_sv
from sims.run2114.run import (
    run_qcd4_qed2, compute_delta_EW, run_sm_rge_3L, lepton_pole_to_mz_qed2,
    build_mt_boundary, eval_at_scale, build_37_tally,
)
from scripts.verify_0p_mass_identity import compute_e8_phase_ratio
from scripts.certify_paper_identity import RHO, eval_with_const
from sims.run2058.run import PHI_GOLD


def run_2hdm_type2_2L(g1, g2, g3, Yu, Yd, Ye, kap, lam5, mu0, mu1, nsteps=160):
    """Exact Type-II 2HDM 2-loop gauge/Yukawa + 1-loop quartic/Weinberg RGE (from run2087)."""
    k16 = 1.0 / (16.0 * math.pi ** 2)
    k16_2 = k16 * k16
    dt = math.log(mu1 / mu0) / nsteps
    Bg2H = ((104 / 25, 18 / 5, 44 / 5), (6 / 5, 8.0, 12.0), (11 / 10, 9 / 2, -26.0))

    def rhs(st):
        g1_, g2_, g3_, U, D, E, K, l1, l2, l3, l4, l5_ = st
        UU, DD, EE = U @ U.conj().T, D @ D.conj().T, E @ E.conj().T
        Tu, Td, Te = float(np.trace(UU).real), float(np.trace(DD).real), float(np.trace(EE).real)
        Tde = 3 * Td + Te
        g1_2, g2_2, g3_2 = g1_ * g1_, g2_ * g2_, g3_ * g3_
        dg1 = k16 * (21 / 5) * (g1_ ** 3) + k16_2 * (g1_ ** 3) * (Bg2H[0][0] * g1_2 + Bg2H[0][1] * g2_2 + Bg2H[0][2] * g3_2 - 17 / 10 * Tu - 1 / 2 * Td - 3 / 2 * Te)
        dg2 = k16 * (-3.0) * (g2_ ** 3) + k16_2 * (g2_ ** 3) * (Bg2H[1][0] * g1_2 + Bg2H[1][1] * g2_2 + Bg2H[1][2] * g3_2 - 3 / 2 * Tu - 3 / 2 * Td - 1 / 2 * Te)
        dg3 = k16 * (-7.0) * (g3_ ** 3) + k16_2 * (g3_ ** 3) * (Bg2H[2][0] * g1_2 + Bg2H[2][1] * g2_2 + Bg2H[2][2] * g3_2 - 2 * Tu - 2 * Td)
        dU = k16 * ((3 * Tu - (17 / 20 * g1_2 + 9 / 4 * g2_2 + 8 * g3_2)) * U + (1.5 * UU + 0.5 * DD) @ U)
        dD = k16 * ((Tde - (1 / 4 * g1_2 + 9 / 4 * g2_2 + 8 * g3_2)) * D + (1.5 * DD + 0.5 * UU) @ D)
        dE = k16 * ((Tde - (9 / 4 * g1_2 + 9 / 4 * g2_2)) * E + 1.5 * (EE @ E))
        dK = k16 * ((-3.0 * g2_2 + 4.0 * l2 + 6.0 * Tu) * K + 0.5 * (EE.T @ K + K @ EE))
        TrUU2, TrDD2, TrEE2 = float(np.trace(UU @ UU).real), float(np.trace(DD @ DD).real), float(np.trace(EE @ EE).real)
        TrUD = float(np.trace(UU @ DD).real)
        Yu4, Yd4 = 27 / 4 * TrUU2 - 3 / 2 * TrUD, 9 / 4 * (3 * TrDD2 + TrEE2) - 3 / 2 * TrUD
        Y2_u = (85 / 12 * g1_2 + 45 / 4 * g2_2 + 40 * g3_2) * Tu
        Y2_de = (25 / 12 * g1_2 + 45 / 4 * g2_2 + 40 * g3_2) * Td + (25 / 4 * g1_2 + 15 / 4 * g2_2) * Te
        lsq = l3 ** 2 + l3 * l4 + l4 ** 2 + 1.5 * l5_ ** 2
        Cu_g = 2087 / 600 * g1_2 ** 2 - 21 / 4 * g2_2 ** 2 - 108 * g3_2 ** 2 - 9 / 20 * g1_2 * g2_2 + 19 / 15 * g1_2 * g3_2 + 9 * g2_2 * g3_2 + 1.5 * l2 ** 2 + lsq
        Cd_g = -127 / 600 * g1_2 ** 2 - 21 / 4 * g2_2 ** 2 - 108 * g3_2 ** 2 - 27 / 20 * g1_2 * g2_2 + 31 / 15 * g1_2 * g3_2 + 9 * g2_2 * g3_2 + 1.5 * l1 ** 2 + lsq
        Ce_g = 1401 / 200 * g1_2 ** 2 - 21 / 4 * g2_2 ** 2 + 27 / 20 * g1_2 * g2_2 + 1.5 * l1 ** 2 + lsq
        dU += k16_2 * ((Cu_g + Y2_u - Yu4) * U + (1.5 * (UU @ UU) - 0.5 * (DD @ DD)
                     + (223 / 80 * g1_2 + 135 / 16 * g2_2 + 16 * g3_2 - 6 * l2 - 27 / 4 * Tu) * UU
                     + (1 / 16 * g1_2 + 3 / 16 * g2_2 - 5 / 4 * Tde) * DD) @ U)
        dD += k16_2 * ((Cd_g + Y2_de - Yd4) * D + (1.5 * (DD @ DD) - 0.5 * (UU @ UU)
                     + (187 / 80 * g1_2 + 135 / 16 * g2_2 + 16 * g3_2 - 6 * l1 - 9 / 4 * Tde) * DD
                     + (-53 / 80 * g1_2 + 3 / 16 * g2_2 - 15 / 4 * Tu) * UU) @ D)
        dE += k16_2 * ((Ce_g + Y2_de - Yd4) * E + (1.5 * (EE @ EE) + (387 / 80 * g1_2 + 135 / 16 * g2_2 - 6 * l1 - 9 / 4 * Tde) * EE))
        gg_p = 27 / 100 * g1_2 ** 2 + 9 / 10 * g1_2 * g2_2 + 9 / 4 * g2_2 ** 2
        gg_m = 27 / 100 * g1_2 ** 2 - 9 / 10 * g1_2 * g2_2 + 9 / 4 * g2_2 ** 2
        g_lin = 9 / 5 * g1_2 + 9 * g2_2
        T4de = 3 * TrDD2 + TrEE2
        dl1 = k16 * (12 * l1 ** 2 + 4 * l3 ** 2 + 4 * l3 * l4 + 2 * l4 ** 2 + 2 * l5_ ** 2 - g_lin * l1 + gg_p + 4 * Tde * l1 - 4 * T4de)
        dl2 = k16 * (12 * l2 ** 2 + 4 * l3 ** 2 + 4 * l3 * l4 + 2 * l4 ** 2 + 2 * l5_ ** 2 - g_lin * l2 + gg_p + 12 * Tu * l2 - 12 * TrUU2)
        dl3 = k16 * ((l1 + l2) * (6 * l3 + 2 * l4) + 4 * l3 ** 2 + 2 * l4 ** 2 + 2 * l5_ ** 2 - g_lin * l3 + gg_m + (6 * Tu + 2 * Tde) * l3 - 12 * TrUD)
        dl4 = k16 * (2 * (l1 + l2) * l4 + 8 * l3 * l4 + 4 * l4 ** 2 + 8 * l5_ ** 2 - g_lin * l4 + 9 / 5 * g1_2 * g2_2 + (6 * Tu + 2 * Tde) * l4 + 12 * TrUD)
        dl5 = k16 * ((2 * (l1 + l2) + 8 * l3 + 12 * l4 - g_lin + 6 * Tu + 2 * Tde) * l5_)
        return (dg1, dg2, dg3, dU, dD, dE, dK, dl1, dl2, dl3, dl4, dl5)

    st = (g1, g2, g3, Yu, Yd, Ye, kap) + tuple(lam5)
    for _ in range(nsteps):
        k1 = rhs(st)
        k2 = rhs(tuple(a + 0.5 * dt * b for a, b in zip(st, k1)))
        k3 = rhs(tuple(a + 0.5 * dt * b for a, b in zip(st, k2)))
        k4 = rhs(tuple(a + dt * b for a, b in zip(st, k3)))
        st = tuple(a + (dt / 6.0) * (b1 + 2 * b2 + 2 * b3 + b4) for a, b1, b2, b3, b4 in zip(st, k1, k2, k3, k4))
    return st


def eval_custom_0p(pdg, bnd, B0s, Msss, ts, e8_ph, mu, tgt, g_tup,
                   use_vd_for_L=False, tl_override=None, l_prefac=1.0, check_37=False):
    """Evaluate 0p model with optional structural modification to L_c / Y_e."""
    g1, g2, g3, lam, _ = g_tup
    delta0 = (g2 ** 2 + g3 ** 2) / 8.0
    chi2_0, m17_0, pulls0, pr0, f17_0, dck, info = eval_with_const(
        RHO, delta0, B0s, Msss, ts, g_tup, tgt, e8_ph, 'Gauge-1.389', 1.0, pdg['ckm']['d_ckm_deg']['val']
    )
    Uc, Dc, Lc0, Unu, evn = info['mats']
    v0, v8 = info['v0'], info['v8']
    M1, M2, wl, Phi = info['M1'], info['M2'], info['wl'], info['Phi']
    s10 = np.array([1.0 / M1, 1.0 / M2, 1.0])

    if not use_vd_for_L and tl_override is None and abs(l_prefac - 1.0) < 1e-14:
        Lc, chi2, m17, pulls, pr16 = Lc0, chi2_0, m17_0, pulls0, pr0
    else:
        vl = (v0 + (-1.0 / M1) * v8) if use_vd_for_L else v0
        if use_vd_for_L:
            vl = vl / la.norm(vl)
        TL = tl_override if tl_override is not None else ts['TL']
        L5 = np.tensordot(vl, TL, (0, 0))
        L_sch = L5[:3, 3:] @ la.pinv(L5[3:, 3:]) @ L5[3:, :3]
        Lc = l_prefac * (s10[:, None] * (L5[:3, :3] - np.exp(1j * wl * Phi) * L_sch))
        rn = neu_solve_from_basis(B0s, Msss, {'38': 1.0, '25': info['c25']})
        r21 = rn[2]
        m16, f16, pr16, dck, _ = eval_from_mats(Uc, Dc, Lc, Unu, r21, tgt, math.pi)
        m17, _ = score17(f16, dck, pdg['ckm']['d_ckm_deg']['val'])
        dt = math.log(dck / pdg['ckm']['d_ckm_deg']['val']) if dck > 5.0 else -5.0 - (5.0 - dck) / 50.0
        pulls = np.append(np.log(np.maximum(pr16 / tgt, 1e-12)) / SIGMA17_PDG[:16], dt / SIGMA17_PDG[16])
        chi2 = float(np.sum(pulls ** 2))

    # Run down to Mt for pole lepton masses
    sc = 3.0 / 5.0
    m_raw = np.sqrt(np.maximum(evn, 0.0))
    kap_u = Unu.conj() @ np.diag(m_raw / m_raw[2]) @ Unu.conj().T
    me_p = mmu_p = mtau_p = float('nan')
    try:
        _, _, _, Yu_Mt, Yd_Mt, Ye_Mt, kap_Mt, _ = run_sm_rge_3L(
            g1, g2, g3, sc * math.pi * Uc, sc * Dc, sc * Lc.conj().T, kap_u, mu, bnd['mt_pole'], True, 0.0, 140, lam
        )
        svE, _ = _eig_sv(Ye_Mt)
        vew = bnd['vew']
        dEW_l = bnd['dEW']['l']
        me_p = ((svE[0] * vew / (1.0 + dEW_l)) / bnd['mMt_qcd']['e']) * pdg['db']['e']['val']
        mmu_p = ((svE[1] * vew / (1.0 + dEW_l)) / bnd['mMt_qcd']['mu']) * pdg['db']['mu']['val']
        mtau_p = ((svE[2] * vew / (1.0 + dEW_l)) / bnd['mMt_qcd']['tau']) * pdg['db']['tau']['val']
    except OverflowError:
        pass
    pmns_c2 = float(np.sum(pulls[12:16] ** 2))
    return dict(
        chi2_17=chi2, max17=m17, pmns_chi2=pmns_c2,
        tau_b_pr=float(pr16[7]), tau_b_tg=float(tgt[7]),
        mu_e_gut=float(pr16[4]), tau_mu_gut=float(pr16[5]),
        me_p=me_p, mmu_p=mmu_p, mtau_p=mtau_p,
        mu_e_p=mmu_p / me_p, tau_mu_p=mtau_p / mmu_p,
        pulls=pulls, info=info,
    )


def main():
    t0 = time.time()
    print("=== PRE-RUN PREDICTIONS (run2117) ===")
    print("P1: Varying m_had in [0.14, 0.82] GeV changes 1/alpha_QED(MZ) (128.01 vs 128.76) but shifts m_e(MZ)")
    print("    by <0.02% and mu/e by 0.00% (stays 210.656) because m_had > m_mu. Instead, Huang-Zhou (2020)")
    print("    m_l^SM(MZ)=(0.48307, 101.766, 1728.56) matches run2114*(1+dEW_l(MZ)) to <0.02% while XZZ")
    print("    (0.48657, 102.718, 1746.17; mu/e=211.106) is 1L unresummed alpha_eff(MZ). Direct SM 2L RGE")
    print("    running MZ->Mt matches run2114 y_tau(Mt)=0.009990 to <0.15%, confirming tau/b(mu*)~1.66+-0.006.")
    print("P2: Intermediate Type-II 2HDM (tanb=pi) lowers tau/b(mu*) target, closing -5.34% around M_H2~10^11-10^13,")
    print("    but enhances y_b relative to y_t/y_s, creating >2s tension in b/t or b/s (chi2_17 > 15).")
    print("P3: Seesaw Y_nu above M_R=2.093e14 GeV (|Y_nu|~0.59 for m3=50.2 meV) shifts tau/b by ~-0.5% to -1.0%")
    print("    (10-20% of the -5.34% gap); |Y_nu|~1.5-2 needed for ~5% would distort mu/e, tau/mu by >0.2%.")
    print("P4: 1L SU(5) X,Y + T finite matching at M_X=M_T=mu* gives <1% (alpha_GUT/(4pi)=0.18%); +5.6% needs M_X<<mu*.")
    print("P5: Structural checks: L5(vd) shifts tau/b <0.5%; simple rational Hl fails mu/e or tau/mu; prefactor")
    print("    1/sin(beta)=sqrt(1+1/pi^2)=1.04943 (+4.94%) drops chi2_17 from ~135 to <12 & leptons to <-0.7%.\n")

    pdg = load_pdg2026()
    B0s, Msss, ts = _make_tier1_ctx()
    e8_ph = compute_e8_phase_ratio()
    bnd = build_mt_boundary(pdg, ms_2_nf3=True)
    mu_star = 7.92402e15  # self-consistent mu_{3/5} from run2114

    # =========================================================================
    # PART A: Exact m_l(M_Z) & tau/b(mu_*) Target Calibration
    # =========================================================================
    print("=== PART A: EXACT m_l(M_Z) & tau/b(mu_*) TARGET CALIBRATION ===")
    me_p, mmu_p, mtau_p = pdg['db']['e']['val'], pdg['db']['mu']['val'], pdg['db']['tau']['val']
    mz, mw, mh, mt, vgf = bnd['mz'], bnd['mw'], bnd['mh'], bnd['mt_pole'], bnd['v_gf']
    print("  1) Hadronic VP threshold scan in 2L QED (lepton_pole_to_mz_qed2):")
    for mh_had in (0.82, 0.50, 0.30, 0.20, 0.14):
        ml_q, ia_q = lepton_pole_to_mz_qed2(pdg, m_had=mh_had)
        dal_had_eff = 1.0 - 1.0 / (pdg['const']['alpha0_inv']['val'] * (1.0 / ia_q)) - 0.031498 - 0.007123
        print(f"     m_had={mh_had:.2f} GeV -> 1/a_QED(MZ)={ia_q:.4f} | e={ml_q['e']:.5f} mu={ml_q['mu']:.4f} "
              f"tau={ml_q['tau']:.3f} | mu/e={ml_q['mu']/ml_q['e']:.4f} tau/mu={ml_q['tau']/ml_q['mu']:.4f}")

    # 1L EW at MZ vs Mt & Huang-Zhou (2020) full SM vs XZZ (2007)
    dEW_l_mz, mdv_mz = compute_delta_EW(0.0, 0.0, -1.0, -0.5, mz, mt, mw, mz, mh, vgf, False)
    ml_qed_014, _ = lepton_pole_to_mz_qed2(pdg, m_had=0.14)
    ml_sm_mz = {k: v * (1.0 + dEW_l_mz) for k, v in ml_qed_014.items()}
    print(f"\n  2) 1L EW shifts: dEW_l(MZ)={dEW_l_mz*100:+.4f}% (mdv={mdv_mz*100:+.4f}%), "
          f"dEW_l(Mt)={bnd['dEW']['l']*100:+.4f}%, dEW_b(Mt)={bnd['dEW']['b']*100:+.4f}%, dEW_t(Mt)={bnd['dEW']['t']*100:+.4f}%")
    print(f"     SM m_l(MZ) [2L QED + dEW_l(MZ)]: e={ml_sm_mz['e']:.5f}, mu={ml_sm_mz['mu']:.4f}, tau={ml_sm_mz['tau']:.3f} "
          f"(mu/e={ml_sm_mz['mu']/ml_sm_mz['e']:.4f}) vs HZ20 (0.48307, 101.766, 1728.56)")

    # 1L unresummed Arason/XZZ formula vs XZZ (0.48657, 102.718, 1746.17)
    a_eff = 1.0 / 127.43
    ml_xzz_1L = {k: v * (1.0 - (a_eff / math.pi) * (1.0 + 1.5 * math.log(mz * 1e3 / v)))
                 for k, v in (('e', me_p), ('mu', mmu_p), ('tau', mtau_p))}
    print(f"     XZZ/AM 1L unresummed (1/a_eff=127.43): e={ml_xzz_1L['e']:.5f}, mu={ml_xzz_1L['mu']:.4f}, tau={ml_xzz_1L['tau']:.3f} "
          f"(mu/e={ml_xzz_1L['mu']/ml_xzz_1L['e']:.4f})")

    # Direct SM 2L RGE running MZ -> Mt vs run2114
    g1_MZ = math.sqrt(5 / 3) * math.sqrt(4 * math.pi * bnd['ae_mz'] / (1.0 - pdg['const']['s2w_ms_MZ']['val']))
    g2_MZ = math.sqrt(4 * math.pi * bnd['ae_mz'] / pdg['const']['s2w_ms_MZ']['val'])
    g3_MZ = math.sqrt(4 * math.pi * bnd['as_mz'])
    Ye_MZ_sm = np.diag([ml_sm_mz['e'], ml_sm_mz['mu'], ml_sm_mz['tau']]) * 1e-3 / bnd['vew']
    _, _, _, _, _, Ye_Mt_dir, _, _ = run_sm_rge_3L(
        g1_MZ, g2_MZ, g3_MZ, bnd['Yu0'], bnd['Yd0'], Ye_MZ_sm, bnd['kap0'], mz, mt, True, 0.0, 120, bnd['lam_mt']
    )
    ytau_dir = float(np.diag(Ye_Mt_dir).real[2])
    print(f"     Direct SM 2L RGE (MZ->Mt) y_tau(Mt)={ytau_dir:.6f} vs run2114={bnd['y_Mt']['tau']:.6f} "
          f"(diff={(ytau_dir/bnd['y_Mt']['tau']-1)*100:+.4f}%)")

    # Verified SM target tau/b(1e16) & tau/b(mu_*) with PDG26 1-sigma band
    g1_Mt, g2_Mt, g3_Mt = bnd['g_Mt']
    def get_sm_at(bnd_loc, mu_v):
        g1, g2, g3, Yu, Yd, Ye, kap, lam = run_sm_rge_3L(
            bnd_loc['g_Mt'][0], bnd_loc['g_Mt'][1], bnd_loc['g_Mt'][2],
            bnd_loc['Yu0'], bnd_loc['Yd0'], bnd_loc['Ye0'], bnd_loc['kap0'],
            bnd_loc['mt_pole'], mu_v, True, 0.0, 200, bnd_loc['lam_mt']
        )
        return _extract_tgt(Yu, Yd, Ye, kap, bnd_loc['vew'], bnd_loc['vew']), (g1, g2, g3, lam, float(la.svd(Yu, compute_uv=False)[0]))

    tgt_16, g_16 = get_sm_at(bnd, 1e16)
    tgt_st, g_st = get_sm_at(bnd, mu_star)
    # 1-sigma band from alpha_s and m_b
    bnd_as_p = build_mt_boundary(pdg, {'alpha_s_MZ': 0.1189})
    bnd_as_m = build_mt_boundary(pdg, {'alpha_s_MZ': 0.1171})
    bnd_mb_p = build_mt_boundary(pdg, {'b': 4.192})
    bnd_mb_m = build_mt_boundary(pdg, {'b': 4.180})
    # Note build_mt_boundary reads pdg['db']['b']['val'] directly, so pass modified pdg copy for mb
    def bnd_with_mb(mb_v):
        import copy
        p2 = copy.deepcopy(pdg)
        p2['db']['b']['val'] = mb_v
        return build_mt_boundary(p2, ms_2_nf3=True)
    sig_tb_as_16 = 0.5 * abs(get_sm_at(bnd_as_p, 1e16)[0][7] - get_sm_at(bnd_as_m, 1e16)[0][7])
    sig_tb_mb_16 = 0.5 * abs(get_sm_at(bnd_with_mb(4.192), 1e16)[0][7] - get_sm_at(bnd_with_mb(4.180), 1e16)[0][7])
    sig_tb_16 = math.hypot(sig_tb_as_16, sig_tb_mb_16)
    sig_tb_as_st = 0.5 * abs(get_sm_at(bnd_as_p, mu_star)[0][7] - get_sm_at(bnd_as_m, mu_star)[0][7])
    sig_tb_mb_st = 0.5 * abs(get_sm_at(bnd_with_mb(4.192), mu_star)[0][7] - get_sm_at(bnd_with_mb(4.180), mu_star)[0][7])
    sig_tb_st = math.hypot(sig_tb_as_st, sig_tb_mb_st)

    base_st = eval_custom_0p(pdg, bnd, B0s, Msss, ts, e8_ph, mu_star, tgt_st, g_st)
    base_16 = eval_custom_0p(pdg, bnd, B0s, Msss, ts, e8_ph, 1e16, tgt_16, g_16)
    print(f"\n  3) Exact SM target tau/b:")
    print(f"     @ 1e16: tau/b = {tgt_16[7]:.5f} +- {sig_tb_16:.5f} (as:{sig_tb_as_16:.5f}, mb:{sig_tb_mb_16:.5f}) | 0p pred = {base_16['tau_b_pr']:.5f} (need {tgt_16[7]/base_16['tau_b_pr']:.5f})")
    print(f"     @ mu_*: tau/b = {tgt_st[7]:.5f} +- {sig_tb_st:.5f} (as:{sig_tb_as_st:.5f}, mb:{sig_tb_mb_st:.5f}) | 0p pred = {base_st['tau_b_pr']:.5f} (need {tgt_st[7]/base_st['tau_b_pr']:.5f})")
    print(f"     0p pole lepton ratios (calibrated 2L QED): mu/e={base_st['mu_e_p']:.4f} vs PDG={mmu_p/me_p:.4f} ({(base_st['mu_e_p']/(mmu_p/me_p)-1)*100:+.3f}%), "
          f"tau/mu={base_st['tau_mu_p']:.4f} vs PDG={mtau_p/mmu_p:.4f} ({(base_st['tau_mu_p']/(mtau_p/mmu_p)-1)*100:+.3f}%)\n")

    # =========================================================================
    # PART B.1: Intermediate Type-II 2HDM (tanb = pi, M_H2 scan)
    # =========================================================================
    print("=== PART B.1: INTERMEDIATE TYPE-II 2HDM (tanb=pi, M_H2 SCAN -> mu_*) ===")
    tb = math.pi
    sb, cb = tb / math.sqrt(1.0 + tb ** 2), 1.0 / math.sqrt(1.0 + tb ** 2)
    mh2_list = [1e8, 1e10, 1e11, 1e12, 1e13, 1e14, 2.093e14, 1e15, 2e15, mu_star]
    r_2hdm = []
    for mh2 in mh2_list:
        if mh2 >= mu_star * 0.9999:
            tgt_h, g_h = tgt_st, g_st
        else:
            g1, g2, g3, Yu, Yd, Ye, kap, lam = run_sm_rge_3L(
                g1_Mt, g2_Mt, g3_Mt, bnd['Yu0'], bnd['Yd0'], bnd['Ye0'], bnd['kap0'], mt, mh2, True, 0.0, 120, bnd['lam_mt']
            )
            st2 = run_2hdm_type2_2L(g1, g2, g3, Yu / sb, Yd / cb, Ye / cb, kap, (2 * lam, 2 * lam, 2 * lam, 0.0, 0.0), mh2, mu_star, 140)
            g1, g2, g3, Yu2, Yd2, Ye2, kap = st2[:7]
            tgt_h = _extract_tgt(Yu2, Yd2, Ye2, kap, bnd['vew'] * sb, bnd['vew'] * cb)
            g_h = (g1, g2, g3, st2[8], float(la.svd(Yu2, compute_uv=False)[0]) * sb)
        delta0 = (g_h[1] ** 2 + g_h[2] ** 2) / 8.0
        c2, m17, pl, pr, _, _, info_h = eval_with_const(RHO, delta0, B0s, Msss, ts, g_h, tgt_h, e8_ph, 'Gauge-1.389', 1.0, pdg['ckm']['d_ckm_deg']['val'])
        sc_yt = g_h[4] / (math.pi * float(la.svdvals(info_h['mats'][0])[0]))
        r_2hdm.append(dict(mh2=mh2, chi2=c2, max17=m17, tau_b_tgt=float(tgt_h[7]), sc_yt=sc_yt,
                           pulls={NAMES17[i]: float(pl[i]) for i in (0, 1, 3, 4, 5, 6, 7, 9)}))
        print(f"  MH2={mh2:9.3e}: chi2={c2:6.2f} max17={m17:.4f}x | tgt tau/b={tgt_h[7]:.4f} (pred={pr[7]:.4f}) | "
              f"pulls: tau/b={pl[7]:+5.2f}s b/t={pl[6]:+5.2f}s b/s={pl[3]:+5.2f}s Vcb={pl[9]:+5.2f}s c/u={pl[0]:+5.2f}s t/c={pl[1]:+5.2f}s mu/e={pl[4]:+5.2f}s tau/mu={pl[5]:+5.2f}s")

    # =========================================================================
    # PART B.2: Stage-4 Neutrino Seesaw Threshold Running (M_R -> mu_*)
    # =========================================================================
    print("\n=== PART B.2: STAGE-4 NEUTRINO SEESAW THRESHOLD RUNNING (M_R=2.093e14 -> mu_*) ===")
    M_R = 2.093e14
    g1_mr, g2_mr, g3_mr, Yu_mr, Yd_mr, Ye_mr, kap_mr, lam_mr = run_sm_rge_3L(
        g1_Mt, g2_Mt, g3_Mt, bnd['Yu0'], bnd['Yd0'], bnd['Ye0'], bnd['kap0'], mt, M_R, True, 0.0, 140, bnd['lam_mt']
    )
    ek_mr, Unu_mr = np.linalg.eigh(0.5 * (kap_mr.conj().T @ kap_mr + (kap_mr.conj().T @ kap_mr).conj().T))
    # Stage-4 neutrino mass spectrum normalized to m3 = 50.2 meV
    c25_st = base_st['info']['c25']
    _, _, _, evn_s4 = neu_solve_from_basis(B0s, Msss, {'38': 1.0, '25': c25_st})
    m_s4 = np.sqrt(np.maximum(evn_s4, 0.0))
    mnu_mr_GeV = m_s4 * (50.2e-12 / m_s4[2])
    YN_ci = (math.sqrt(M_R) * np.sqrt(mnu_mr_GeV)[:, None] * Unu_mr.conj().T) / bnd['vew']
    r_nu = []
    for label, scale_yn in [('SM (Y_nu=0)', 0.0), ('Stage-4 CI (m3=50.2meV)', 1.0),
                           ('Boosted |Y_nu|~1.0', 1.0 / float(la.svdvals(YN_ci)[0])),
                           ('Boosted |Y_nu|~1.5', 1.5 / float(la.svdvals(YN_ci)[0])),
                           ('Boosted |Y_nu|~2.0', 2.0 / float(la.svdvals(YN_ci)[0]))]:
        YN0 = YN_ci * scale_yn
        kap0_seg = np.zeros((3, 3), np.complex128) if scale_yn > 0 else kap_mr / (bnd['vew'] ** 2)
        if scale_yn > 0:
            # match kappa = YN^T YN / M_R -> here run kappa + YN from M_R to mu_*
            kap0_seg = (YN_ci.T @ YN_ci) / M_R
        g1_u, g2_u, g3_u, Yu_u, Yd_u, Ye_u, _, kap_u, lam_u = _run_sm_nu_segment(
            g1_mr, g2_mr, g3_mr, Yu_mr, Yd_mr, Ye_mr, YN0 if scale_yn > 0 else None, kap0_seg, lam_mr, M_R, mu_star, True, 80
        )
        tgt_n = _extract_tgt(Yu_u, Yd_u, Ye_u, kap_u * (bnd['vew'] ** 2), bnd['vew'], bnd['vew'])
        g_n = (g1_u, g2_u, g3_u, lam_u, float(la.svd(Yu_u, compute_uv=False)[0]))
        d_tb = (tgt_n[7] / tgt_st[7] - 1.0) * 100.0
        d_me = (tgt_n[4] / tgt_st[4] - 1.0) * 100.0
        d_tm = (tgt_n[5] / tgt_st[5] - 1.0) * 100.0
        sv_n = float(la.svdvals(YN0)[0]) if scale_yn > 0 else 0.0
        ev_n = eval_custom_0p(pdg, bnd, B0s, Msss, ts, e8_ph, mu_star, tgt_n, g_n)
        r_nu.append(dict(label=label, max_Ynu=sv_n, tau_b_tgt=float(tgt_n[7]), d_tau_b_pct=d_tb,
                         d_mue_pct=d_me, d_taumu_pct=d_tm, chi2=ev_n['chi2_17']))
        print(f"  {label:26s}: max|Ynu|={sv_n:.4f} | tgt tau/b={tgt_n[7]:.5f} ({d_tb:+.3f}%) | "
              f"d(mu/e)={d_me:+.4f}% d(tau/mu)={d_tm:+.4f}% | chi2={ev_n['chi2_17']:.2f}")

    # =========================================================================
    # PART B.3: 1-Loop SU(5) Finite Threshold Matching (X, Y, T) at mu_*
    # =========================================================================
    print("\n=== PART B.3: 1-LOOP SU(5) FINITE THRESHOLD MATCHING (X,Y & T) AT mu_* ===")
    a23 = 0.5 * (g_st[1] ** 2 + g_st[2] ** 2) / (4 * math.pi)
    yt_st = g_st[4]
    k_a = a23 / (4 * math.pi)
    k_yt = (yt_st ** 2) / (16 * math.pi ** 2)
    # In MS-bar SU(5) -> SM matching at mu = mu_*:
    # y_b(mu_*) / y_tau(mu_*) = 1 + (a_GUT/(4*pi)) * [ 6*ln(M_X/mu_*) + c_V_fin ] + (y_t^2/(16*pi^2)) * [ 1.5*ln(M_T/mu_*) + c_T_fin ]
    # where c_V_fin ~ -2*(1/2) = -1 (or +2 depending on Landau/Feynman finite wf part; gauge-invariant pole-matched diff is O(1..3))
    # Thus y_tau(mu_*) / y_b(mu_*) - 1 = -(a_GUT/(4*pi))*(6*ln(M_X/mu_*) + c_V) - (y_t^2/(16*pi^2))*(1.5*ln(M_T/mu_*) + c_T)
    print(f"  a_23(mu*)={a23:.5f}, a_23/(4*pi)={k_a:.5f} ({k_a*100:.4f}%), yt^2/(16*pi^2)={k_yt:.5f} ({k_yt*100:.4f}%)")
    for tag, rX, rT in [('M_X=M_T=mu* (finite c_V~-1..+2)', 1.0, 1.0), ('M_X=3*mu*, M_T=mu*', 3.0, 1.0),
                        ('M_X=mu*/3, M_T=mu*', 1 / 3, 1.0), ('M_X=mu*/10, M_T=mu*/10', 0.1, 0.1)]:
        shift_log = (-6.0 * k_a * math.log(rX) - 1.5 * k_yt * math.log(rT)) * 100.0
        shift_fin_lo = (-6.0 * k_a * math.log(rX) - 1.5 * k_yt * math.log(rT) - 2.0 * k_a) * 100.0
        shift_fin_hi = (-6.0 * k_a * math.log(rX) - 1.5 * k_yt * math.log(rT) + 2.0 * k_a) * 100.0
        print(f"  {tag:34s}: log={shift_log:+.3f}% | w/ O(2) finite: [{shift_fin_lo:+.3f}%, {shift_fin_hi:+.3f}%]")
    need_lnX = -0.0564 / (6.0 * k_a)
    need_lnT = -0.0564 / (1.5 * k_yt)
    print(f"  Required for +5.64%: M_X/mu* = exp({need_lnX:.2f}) = {math.exp(need_lnX):.4e} (or M_T/mu* = {math.exp(need_lnT):.4e}) -> UNPHYSICAL (<< mu*)")

    # =========================================================================
    # PART B.4: Structural Stage 2-4 Checks on Y_e (Zero Fitting)
    # =========================================================================
    print("\n=== PART B.4: STRUCTURAL STAGE 2-4 CHECKS ON Y_e (ZERO FITTING) ===")
    ev_4a = eval_custom_0p(pdg, bnd, B0s, Msss, ts, e8_ph, mu_star, tgt_st, g_st, use_vd_for_L=True)
    print(f"  (4a) L_5(v_d): tau/b={ev_4a['tau_b_pr']:.5f} (vs {tgt_st[7]:.5f}, {(ev_4a['tau_b_pr']/tgt_st[7]-1)*100:+.2f}%) | "
          f"mu/e={ev_4a['mu_e_p']:.3f} tau/mu={ev_4a['tau_mu_p']:.3f} | pmns_chi2={ev_4a['pmns_chi2']:.3f} | chi2_17={ev_4a['chi2_17']:.2f}")

    # (4b) H_l = H_25 + c_l H_38 and H_25 + c_l H_18
    ec5 = nl.get_pl(nl.d8['EC'], Pc + list(P0))
    lm10 = nl.get_pl(nl.d8['LM'], P10_ORD)
    cal10 = [nl.L0[pr] for pr in P10_ORD]
    c_grid = [-1/2, -1/3, -1/4, -1/5, -1/6, -1/8, -1/10, -1/12, 1/12, 1/10, 1/8, 1/6, 1/5, 1/4, 1/3, 1/2]
    b4b_best = []
    for kname, H_add in (('H38', B_RAW['38']), ('H18', B_RAW['18'])):
        for cl in c_grid:
            Hl_new = (B_RAW['25'] + cl * H_add).conj()
            TL_new = mk_m_basis10(Hl_new, ec5, lm10, H_DN_ALL, 'N_sym', cal10, None, True)
            ev_b = eval_custom_0p(pdg, bnd, B0s, Msss, ts, e8_ph, mu_star, tgt_st, g_st, tl_override=TL_new)
            b4b_best.append((ev_b['chi2_17'], kname, cl, ev_b))
    b4b_best.sort(key=lambda x: x[0])
    print("  (4b) Top 6 Stage-2 H_l = H_25 + c_l H_k (out of 32 rationals):")
    for c2, kn, cl, ev_b in b4b_best[:6]:
        print(f"     H25 + ({cl:+.4f})*{kn}: chi2_17={c2:6.2f} | tau/b={ev_b['tau_b_pr']:.4f} ({(ev_b['tau_b_pr']/tgt_st[7]-1)*100:+.2f}%) | "
              f"mu/e_pole={ev_b['mu_e_p']:.3f} ({(ev_b['mu_e_p']/(mmu_p/me_p)-1)*100:+.2f}%) tau/mu_pole={ev_b['tau_mu_p']:.3f} ({(ev_b['tau_mu_p']/(mtau_p/mmu_p)-1)*100:+.2f}%) pmns={ev_b['pmns_chi2']:.2f}")

    # (4c) Exact existing geometric/GUT prefactors between Y_e and Y_d
    a1s, a2s, a3s = g_st[0]**2/(4*math.pi), g_st[1]**2/(4*math.pi), g_st[2]**2/(4*math.pi)
    d0 = (g_st[1]**2 + g_st[2]**2) / 8.0
    wd_g, wl_g = base_st['info']['wd'], base_st['info']['wl']
    prefacs = [
        ('baseline (1.0)', 1.0),
        ('1/sin(beta)=sqrt(1+1/pi^2)', math.sqrt(1.0 + 1.0 / math.pi ** 2)),
        ('1/cos(delta0)', 1.0 / math.cos(d0)),
        ('exp(delta0)', math.exp(d0)),
        ('exp(wd*delta0)', math.exp(wd_g * d0)),
        ('exp(wl*delta0)', math.exp(wl_g * d0)),
        ('1 + alpha_3', 1.0 + a3s),
        ('1 + (4/3)*alpha_3', 1.0 + (4.0 / 3.0) * a3s),
        ('1 + alpha_2 + alpha_3', 1.0 + a2s + a3s),
        ('1 + (alpha_2 + alpha_3)/2', 1.0 + 0.5 * (a2s + a3s)),
        ('1 + 2*delta0', 1.0 + 2.0 * d0),
    ]
    print("  (4c) Exact existing geometric/GUT prefactors on Y_e (zero new numbers):")
    r_4c = []
    for pname, pval in prefacs:
        ev_c = eval_custom_0p(pdg, bnd, B0s, Msss, ts, e8_ph, mu_star, tgt_st, g_st, l_prefac=pval)
        r_4c.append(dict(name=pname, fac=pval, chi2_17=ev_c['chi2_17'], max17=ev_c['max17'],
                         tau_b=ev_c['tau_b_pr'], me_p=ev_c['me_p'], mmu_p=ev_c['mmu_p'], mtau_p=ev_c['mtau_p']))
        print(f"     {pname:28s} (x{pval:.5f}): chi2_17={ev_c['chi2_17']:6.2f} max17={ev_c['max17']:.4f}x | "
              f"tau/b={ev_c['tau_b_pr']:.4f} ({(ev_c['tau_b_pr']/tgt_st[7]-1)*100:+.2f}%) | "
              f"m_e={ev_c['me_p']:.5f} ({(ev_c['me_p']/me_p-1)*100:+.2f}%) m_mu={ev_c['mmu_p']:.3f} ({(ev_c['mmu_p']/mmu_p-1)*100:+.2f}%) m_tau={ev_c['mtau_p']:.2f} ({(ev_c['mtau_p']/mtau_p-1)*100:+.2f}%)")

    # Full 37-obs tally for 1/sin(beta) using run2114 results.json sigma_pred for non-lepton + exact lepton
    with open(os.path.join(ROOT, 'sims', 'run2114', 'results.json')) as f:
        r2114 = json.load(f)
    inv_sb = math.sqrt(1.0 + 1.0 / math.pi ** 2)
    ev_isb = eval_custom_0p(pdg, bnd, B0s, Msss, ts, e8_ph, mu_star, tgt_st, g_st, l_prefac=inv_sb)
    rows_star = r2114['rows_star']
    upd_rows = []
    for r in rows_star:
        r2 = dict(r)
        if r['key'] == 'm_tau':
            r2['pred'] = ev_isb['mtau_p']
        elif r['key'] == 'm_mu':
            r2['pred'] = ev_isb['mmu_p']
        elif r['key'] == 'm_e':
            r2['pred'] = ev_isb['me_p']
        if r['key'] in ('m_tau', 'm_mu', 'm_e'):
            ref = pdg['db'][r['key'].split('_')[1]]
            ze, se = (r2['pred'] - ref['val']) / ref['ep'], ref['ep']
            r2['err_pct'] = (r2['pred'] / ref['val'] - 1.0) * 100.0
            r2['z_exp'] = ze
            r2['z_comb'] = (r2['pred'] - ref['val']) / math.hypot(se, r2['sp'])
        upd_rows.append(r2)
    cnt_exp = [sum(1 for r in upd_rows if abs(r['z_exp']) <= k) for k in (1, 2, 3)]
    cnt_cmb = [sum(1 for r in upd_rows if abs(r['z_comb']) <= k) for k in (1, 2, 3)]
    print(f"\n  37-obs tally with 1/sin(beta): z_exp <=1/2/3s: {cnt_exp[0]}/37, {cnt_exp[1]}/37, {cnt_exp[2]}/37 | "
          f"z_comb <=1/2/3s: {cnt_cmb[0]}/37, {cnt_cmb[1]}/37, {cnt_cmb[2]}/37")

    out_json = dict(
        elapsed_s=round(time.time() - t0, 3),
        partA=dict(ml_sm_mz=ml_sm_mz, ml_xzz_1L=ml_xzz_1L, ytau_dir=ytau_dir,
                   tgt_16_taub=float(tgt_16[7]), sig_tb_16=sig_tb_16,
                   tgt_st_taub=float(tgt_st[7]), sig_tb_st=sig_tb_st),
        partB1_2hdm=r_2hdm, partB2_seesaw=r_nu,
        partB4a_L5vd=dict(chi2=ev_4a['chi2_17'], tau_b=ev_4a['tau_b_pr'], pmns=ev_4a['pmns_chi2']),
        partB4b_top3=[(c2, kn, cl, ev['tau_b_pr'], ev['mu_e_p'], ev['tau_mu_p']) for c2, kn, cl, ev in b4b_best[:3]],
        partB4c_prefacs=r_4c,
        tally_inv_sinb=dict(raw=cnt_exp, comb=cnt_cmb),
    )
    with open(os.path.join(HERE, 'results.json'), 'w') as f:
        json.dump(out_json, f, indent=2)
    print(f"\nSaved results.json | Runtime: {time.time() - t0:.2f}s")


if __name__ == '__main__':
    main()

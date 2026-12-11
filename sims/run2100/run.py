"""Run 2100: Track 1 - Exact sc=3/5 Absolute Masses, Neutrino Suite, and Gauge Crossings."""
import os
for _v in ('OMP_NUM_THREADS', 'OPENBLAS_NUM_THREADS', 'MKL_NUM_THREADS',
           'VECLIB_MAXIMUM_THREADS', 'NUMEXPR_NUM_THREADS'):
    os.environ[_v] = '1'
import sys, math, time, warnings
sys.dont_write_bytecode = True
warnings.filterwarnings('ignore')

ROOT = os.path.dirname(os.path.dirname(os.path.dirname(os.path.abspath(__file__))))
if ROOT not in sys.path:
    sys.path.insert(0, ROOT)

import numpy as np
import scipy.linalg as la
from scipy.optimize import brentq

from scripts.verify_0p_mass_identity import evaluate_0p, load_sm_1e16_boundary, compute_e8_phase_ratio
from sims.run2054.run import _run_sm_rge, _extract_tgt, _ckm_pdg
from sims.run2057.run import MT_POLE, MZ_VAL, VEW_VAL, NUFIT24, _run_qcd3_mass, _make_tier1_ctx, compute_msbar_at_MZ_Mt

def _eig_sv(M):
    H = 0.5 * (M @ M.conj().T + (M @ M.conj().T).conj().T)
    ev, U = np.linalg.eigh(H)
    return np.sqrt(np.maximum(ev, 0.0)), U

def run_masses_low(Yu_Mt, Yd_Mt, Ye_Mt, mMt):
    """Run predicted Yukawa matrices at M_t down to PDG reference scales."""
    as_MZ, ae_MZ = 0.1180, 1.0 / 127.951
    as_mb5, ae_mb, _ = _run_qcd3_mass(as_MZ, 1.0, 0.0, ae_MZ, MZ_VAL, 4.183, 5)
    as_mb4 = as_mb5 * (1.0 - (11.0 / 72.0) * (as_mb5 / math.pi) ** 2)
    as_mt5, ae_mt, _ = _run_qcd3_mass(as_mb5, 1.0, 0.0, ae_mb, 4.183, MT_POLE, 5)
    svU, _ = _eig_sv(Yu_Mt); svD, _ = _eig_sv(Yd_Mt); svE, _ = _eig_sv(Ye_Mt)
    mMt_u, mMt_c, mMt_t = svU * VEW_VAL
    mMt_d, mMt_s, mMt_b = svD * VEW_VAL
    mMt_e, mMt_mu, mMt_tau = svE * VEW_VAL * 1000.0
    # Top pole via exact inverse of compute_msbar_at_MZ_Mt
    a_pi = as_mt5 / math.pi
    c_pole = 1.0 + (4.0/3.0)*a_pi + 10.90*(a_pi**2) + 107.1*(a_pi**3)
    mt_mt = 162.88
    for _ in range(4):
        _, _, f_t = _run_qcd3_mass(as_mt5, 1.0, 2/3, ae_MZ, mt_mt, MT_POLE, 6)
        mt_mt = mMt_t / f_t
    mt_pole_pred = (mt_mt - 0.55) * c_pole
    # mb(mb) in 5-flavor QCD
    mb_p = 4.183
    for _ in range(4):
        _, _, mb_p = _run_qcd3_mass(as_mt5, mMt_b, -1/3, ae_mt, MT_POLE, mb_p, 5)
    # mc(mc) in 4-flavor QCD (threshold at 4.183 GeV)
    _, _, mc_418 = _run_qcd3_mass(as_mt5, mMt_c, 2/3, ae_mt, MT_POLE, 4.183, 5)
    mc_p = 1.273
    for _ in range(4):
        _, _, mc_p = _run_qcd3_mass(as_mb4, mc_418, 2/3, ae_mb, 4.183, mc_p, 4)
    # u, d, s at 2 GeV
    light = {}
    for qn, mv, qe in [('u', mMt_u, 2/3), ('d', mMt_d, -1/3), ('s', mMt_s, -1/3)]:
        _, _, m418 = _run_qcd3_mass(as_mt5, mv, qe, ae_mt, MT_POLE, 4.183, 5)
        _, _, light[qn] = _run_qcd3_mass(as_mb4, m418, qe, ae_mb, 4.183, 2.0, 4)
    r_pole = np.array([0.51099895069, 105.6583755, 1776.93]) / np.array([mMt['e'], mMt['mu'], mMt['tau']])
    me_p, mmu_p, mtau_p = np.array([mMt_e, mMt_mu, mMt_tau]) * r_pole
    return dict(t=mt_pole_pred, b=mb_p, c=mc_p, s=light['s'], d=light['d'], u=light['u'],
                e=me_p, mu=mmu_p, tau=mtau_p), (svU[2], svE[2], mMt_t, mMt_tau)

def pmns_obs(Up, m_meV):
    s13 = float(abs(Up[0, 2])**2); c13 = max(1e-30, 1.0 - s13)
    s12 = float(abs(Up[0, 1])**2) / c13; s23 = float(abs(Up[1, 2])**2) / c13
    Qp = Up[0, 1] * Up[1, 2] * np.conj(Up[0, 2]) * np.conj(Up[1, 1])
    Jp = float(np.imag(Qp))
    t12, t23, t13 = [math.degrees(math.asin(math.sqrt(min(1.0, x)))) for x in (s12, s23, s13)]
    c12, c23 = math.sqrt(1.0 - s12), math.sqrt(1.0 - s23)
    s12r, s23r, s13r = math.sqrt(s12), math.sqrt(s23), math.sqrt(s13)
    sin_dp = max(-1.0, min(1.0, Jp / max(1e-30, s12r*c12*s23r*c23*c13*s13r)))
    cos_dp = (float(abs(Up[1, 0])**2) - (s12*c23**2 + c12**2*s23*s13)) / max(1e-30, 2*s12r*c12*s23r*c23*s13r)
    d_pmns = math.degrees(math.atan2(sin_dp, max(-1.0, min(1.0, cos_dp))))
    ue2 = np.abs(Up[0, :])**2
    m_beta = float(math.sqrt(np.sum(ue2 * (m_meV**2))))
    a = ue2 * m_meV
    g = np.linspace(0.0, 2.0 * math.pi, 180, endpoint=False)
    A2, A3 = np.meshgrid(g, g, indexing='ij')
    vals = np.abs(a[0] + a[1] * np.exp(1j * A2) + a[2] * np.exp(1j * A3))
    mbb_min, mbb_max = float(np.min(vals)), float(np.max(vals))
    mbb_min_exact = max(0.0, 2.0 * float(np.max(a)) - float(np.sum(a)))
    mbb_a0_pdg = float(abs(a[0] + a[1] + a[2] * np.exp(-2j * math.radians(d_pmns))))
    mbb_raw = float(abs(np.sum((Up[0, :]**2) * m_meV)))
    return dict(t12=t12, t23=t23, t13=t13, d_pmns=d_pmns, J=Jp, m_beta=m_beta,
                mbb_min=min(mbb_min, mbb_min_exact), mbb_max=float(np.sum(a)),
                mbb_a0_pdg=mbb_a0_pdg, mbb_raw=mbb_raw)

def sm_run_mu(mu, nsteps=240):
    _, mMt, qinfo = compute_msbar_at_MZ_Mt()
    V0 = _ckm_pdg(NUFIT24['Vus'], NUFIT24['Vcb'], NUFIT24['Vub'], math.radians(65.55))
    U0 = _ckm_pdg(math.sqrt(NUFIT24['s2_12']*(1-0.02203)), math.sqrt(0.561*(1-0.02203)), math.sqrt(0.02203), -math.pi/2)
    g1_MZ = math.sqrt(5/3) * math.sqrt(4*math.pi / (127.951*(1 - 0.23129)))
    g2_MZ = math.sqrt(4*math.pi / (127.951*0.23129)); g3_MZ = math.sqrt(4*math.pi * 0.1180)
    Yu0 = np.diag([mMt['u'], mMt['c'], mMt['t']]) / (VEW_VAL * 1000.0)
    Yd0 = V0 @ (np.diag([mMt['d'], mMt['s'], mMt['b']]) / (VEW_VAL * 1000.0))
    Ye0 = np.diag([mMt['e'], mMt['mu'], mMt['tau']]) / (VEW_VAL * 1000.0)
    kap0 = U0.conj() @ np.diag([0.001, math.sqrt(1e-6+NUFIT24['dm2_21']), math.sqrt(1e-6+NUFIT24['dm2_31'])]) @ U0.conj().T
    g1_Mt, g2_Mt, *_ = _run_sm_rge(g1_MZ, g2_MZ, g3_MZ, Yu0, Yd0, Ye0, kap0, MZ_VAL, MT_POLE, True, 60, 0.1260)
    g3_Mt = math.sqrt(4*math.pi * qinfo['as_Mt'])
    st = (g1_Mt, g2_Mt, g3_Mt, Yu0, Yd0, Ye0, kap0, 0.1260)
    return _run_sm_rge(*st[:7], MT_POLE, mu, True, nsteps, st[7]), st

def main():
    t0 = time.time()
    print("=== PRE-RUN PREDICTIONS (run2100) ===")
    print("P1 (Test 1): sc=3/5 with v_H=246.22 GeV predicts all 9 charged masses within ~10% of PDG, Q_L~0.6667; fail if >5% error on m_tau/y_t or >15% on light masses.")
    print("P2 (Test 2): NO neutrino spectrum with m1~1-10 meV, sum(m_nu)~60-80 meV (<120 Planck, near 72 DESI), RGE shifts ratios/angles <0.1%, M_ss_eff~1e14-1e15 GeV.")
    print("P3 (Test 3): SM couplings do not unify at a point; log10(mu12)~13.9, log10(mu13)~14.3, log10(mu23)~17.0; 0p at 1e16 beats mu12/mu13.\n")

    B0s, Msss, ts = _make_tier1_ctx()
    e8_ph = compute_e8_phase_ratio()
    tgt16, g16, mMt16, mt_ref16 = load_sm_1e16_boundary(1e16, 0.1180, MT_POLE)
    g1, g2, g3, lam16, yt16 = g16
    delta0 = (g2**2 + g3**2) / 8.0
    chi2, m17, pulls, pr16, f17, dck, info = evaluate_0p(delta0, B0s, Msss, ts, g16, tgt16, e8_ph, 'Gauge-1.389')
    Uc, Dc, Lc, Unu, evn = info['mats']

    # --- TEST 1 ---
    sc = 3.0 / 5.0
    Yu16, Yd16, Ye16 = sc * math.pi * Uc, sc * Dc, sc * Lc.conj().T
    kap16_u = Unu.conj() @ np.diag(np.sqrt(np.maximum(0.0, evn / evn[2]))) @ Unu.conj().T
    _, _, _, Yu_Mt, Yd_Mt, Ye_Mt, kap_Mt, _ = _run_sm_rge(g1, g2, g3, Yu16, Yd16, Ye16, kap16_u, 1e16, MT_POLE, True, 120, lam16)
    pred_m, (yt_Mt, ytau_Mt, mt_Mt_GeV, mtau_Mt_MeV) = run_masses_low(Yu_Mt, Yd_Mt, Ye_Mt, mMt16)
    pdg = dict(t=172.57, b=4.183, c=1.273, s=0.0935, d=0.00470, u=0.00216, e=0.51099895, mu=105.6583755, tau=1776.93)
    print("=== TEST 1: EXACT sc = 3/5 ZERO-SCALE ABSOLUTE MASSES ===")
    sc_yt = yt16 / (math.pi * float(la.svdvals(Uc)[0]))
    print(f"sc_fixed = {sc:.6f} vs sc_yt_norm = {sc_yt:.6f} (diff {(sc/sc_yt - 1)*100:+.3f}%)")
    for k in ('t', 'b', 'c', 's', 'd', 'u', 'tau', 'mu', 'e'):
        unit = 'GeV' if k in ('t', 'b', 'c', 's', 'd', 'u') else 'MeV'
        err = (pred_m[k] / pdg[k] - 1.0) * 100.0
        print(f"  m_{k:3s}: pred = {pred_m[k]:12.6g} {unit}  PDG = {pdg[k]:12.6g} {unit}  err = {err:+7.3f}%")
    ql = (pred_m['e'] + pred_m['mu'] + pred_m['tau']) / (math.sqrt(pred_m['e']) + math.sqrt(pred_m['mu']) + math.sqrt(pred_m['tau']))**2
    vH_t = math.sqrt(2.0) * (mt_ref16 / yt_Mt)
    vH_tau = math.sqrt(2.0) * ((mMt16['tau'] / 1000.0) / ytau_Mt)
    print(f"  Q_L(pole) = {ql:.6f} (2/3 = 0.666667, dev {(ql - 2/3)/(2/3)*100:+.4f}%)")
    print(f"  v_H(SM) = 246.22 GeV | v_H(pred from m_t, sc=3/5) = {vH_t:.3f} GeV ({(vH_t/246.22-1)*100:+.3f}%) | v_H(pred from m_tau, sc=3/5) = {vH_tau:.3f} GeV ({(vH_tau/246.22-1)*100:+.3f}%)\n")

    # --- TEST 2 ---
    print("=== TEST 2: NEUTRINO PREDICTION SUITE (10^16 GeV & M_t) ===")
    _, Ue16 = _eig_sv(Lc.conj().T)
    Up16 = Ue16.conj().T @ Unu
    m_raw16 = np.sqrt(np.maximum(evn, 0.0))
    m_eV16 = m_raw16 * math.sqrt(NUFIT24['dm2_31'] / (evn[2] - evn[0]))
    ek_Mt, Unu_Mt = np.linalg.eigh(0.5 * (kap_Mt.conj().T @ kap_Mt + (kap_Mt.conj().T @ kap_Mt).conj().T))
    _, Ue_Mt = _eig_sv(Ye_Mt)
    Up_Mt = Ue_Mt.conj().T @ Unu_Mt
    m_rawMt = np.sqrt(np.maximum(ek_Mt, 0.0))
    scale_Mt = math.sqrt(NUFIT24['dm2_31'] / (m_rawMt[2]**2 - m_rawMt[0]**2))
    m_eVMt = m_rawMt * scale_Mt
    m_eV16_atMtNorm = m_raw16 / m_raw16[2] * scale_Mt
    for tag, m_eV, Up in [("10^16 GeV (tree norm dm31)", m_eV16, Up16), ("M_t (2L-SM RGE norm dm31)", m_eVMt, Up_Mt)]:
        m_meV = m_eV * 1000.0
        dm21 = (m_eV[1]**2 - m_eV[0]**2) * 1e5
        obs = pmns_obs(Up, m_meV)
        Mss_eff = ((sc * VEW_VAL)**2) * math.sqrt(evn[2]) / (m_eV[2] * 1e-9)
        print(f"  [{tag}]")
        print(f"    m = ({m_meV[0]:.3f}, {m_meV[1]:.3f}, {m_meV[2]:.3f}) meV | sum = {np.sum(m_meV):.3f} meV (<120 Planck, <72 DESI)")
        print(f"    m1/m3 = {m_eV[0]/m_eV[2]:.5f}, m2/m3 = {m_eV[1]/m_eV[2]:.5f}, dm2_21 = {dm21:.4f}e-5 eV^2 (NuFIT 7.41)")
        print(f"    m_beta = {obs['m_beta']:.3f} meV | |m_bb| range = [{obs['mbb_min']:.3f}, {obs['mbb_max']:.3f}] meV (a=0 PDG: {obs['mbb_a0_pdg']:.3f}, raw Unu: {obs['mbb_raw']:.3f})")
        print(f"    angles = ({obs['t12']:.3f}, {obs['t23']:.3f}, {obs['t13']:.3f}) deg, d_PMNS = {obs['d_pmns']:.3f} deg, J_PMNS = {obs['J']:+.6e}")
        print(f"    M_ss_eff = {Mss_eff:.6e} GeV")
    print(f"  10^16 GeV scale matching dm31(M_t): m(1e16) = ({m_eV16_atMtNorm[0]*1e3:.3f}, {m_eV16_atMtNorm[1]*1e3:.3f}, {m_eV16_atMtNorm[2]*1e3:.3f}) meV, M_ss_eff = {((sc*VEW_VAL)**2)*math.sqrt(evn[2])/(m_eV16_atMtNorm[2]*1e-9):.6e} GeV\n")

    # --- TEST 3 ---
    print("=== TEST 3: GAUGE CROSSING SCALES ===")
    _, st_Mt = sm_run_mu(1e16, 120)
    def g_at(lg):
        r = _run_sm_rge(*st_Mt[:7], MT_POLE, 10.0**lg, True, 80, st_Mt[7])
        return r[0], r[1], r[2]
    lgs = np.linspace(13.0, 18.0, 11)
    gs = np.array([g_at(lg) for lg in lgs])
    def find_cross(i, j):
        diff = gs[:, i] - gs[:, j]
        k = int(np.where(diff[:-1] * diff[1:] <= 0)[0][0])
        return brentq(lambda lg: g_at(lg)[i] - g_at(lg)[j], lgs[k], lgs[k+1], xtol=1e-6)
    lg12, lg13, lg23 = find_cross(0, 1), find_cross(0, 2), find_cross(1, 2)
    for lbl, lg in [('mu_12 (g1=g2)', lg12), ('mu_13 (g1=g3)', lg13), ('mu_ref (1e16)', 16.0), ('mu_23 (g2=g3)', lg23)]:
        mu = 10.0**lg
        (g1m, g2m, g3m, Yum, Ydm, Yem, kapm, _), _ = sm_run_mu(mu, 240)
        tgtm = _extract_tgt(Yum, Ydm, Yem, kapm, VEW_VAL, VEW_VAL)
        gm = (g1m, g2m, g3m, 0.0, float(la.svdvals(Yum)[0]))
        dm = (g2m**2 + g3m**2) / 8.0
        c2, mx, _, _, _, _, inf = evaluate_0p(dm, B0s, Msss, ts, gm, tgtm, e8_ph, 'Gauge-1.389')
        scm = gm[4] / (math.pi * float(la.svdvals(inf['mats'][0])[0]))
        a1i, a2i, a3i = 4*math.pi/g1m**2, 4*math.pi/g2m**2, 4*math.pi/g3m**2
        print(f"  {lbl:14s}: log10={lg:.5f}, 1/a=({a1i:.3f},{a2i:.3f},{a3i:.3f}), chi2={c2:7.3f}, max17={mx:.4f}x, sc={scm:.6f}")
    print(f"\nRuntime: {time.time() - t0:.2f}s")

if __name__ == '__main__':
    main()

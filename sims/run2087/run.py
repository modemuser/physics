"""Run 2087: Consistent Type-II 2HDM (tanb = pi) Running & Unification Audit."""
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

import numpy as np, scipy.linalg as la
from scipy.optimize import least_squares
import sims.neu_lib as nl
from sims.run2054.run import NAMES17, neu_solve_from_basis, eval_from_mats, score17, _ckm_pdg, _run_sm_rge, _extract_tgt
from sims.run2057.run import MT_POLE, MZ_VAL, VEW_VAL, NUFIT24, SIGMA17_PDG, compute_msbar_at_MZ_Mt, get_sm_3L_Mt, _make_tier1_ctx
from sims.run2058.run import PHI_GOLD
from sims.run2059.run import LAM38_P6

LAM18 = nl.LAMS[18]
B0s, Msss, ts = _make_tier1_ctx()

def _d_ckm_from_yuk(Yu, Yd):
    _, Uu = np.linalg.eigh(0.5*(Yu@Yu.conj().T + (Yu@Yu.conj().T).conj().T))
    _, Ud = np.linalg.eigh(0.5*(Yd@Yd.conj().T + (Yd@Yd.conj().T).conj().T))
    V = Uu.conj().T @ Ud
    J = float(np.imag(V[0,1]*V[1,2]*np.conj(V[0,2])*np.conj(V[1,1])))
    V01, V12, V02, V10 = abs(V[0,1]), abs(V[1,2]), abs(V[0,2]), abs(V[1,0])
    c13 = math.sqrt(max(1e-30, 1 - V02**2))
    s12, s23 = min(1.0, V01/c13), min(1.0, V12/c13)
    c12, c23 = math.sqrt(max(1e-30, 1 - s12**2)), math.sqrt(max(1e-30, 1 - s23**2))
    sd = max(-1.0, min(1.0, J / max(1e-30, s12*c12*s23*c23*c13*c13*V02)))
    cd = max(-1.0, min(1.0, (V10**2 - (s12**2*c23**2 + c12**2*s23**2*V02**2)) / max(1e-30, 2*s12*c12*s23*c23*V02)))
    return math.degrees(math.atan2(sd, cd))

def run_2hdm_type2_2L(g1, g2, g3, Yu, Yd, Ye, kap, lam5, mu0, mu1, nsteps=180):
    """Exact Type-II 2HDM 2-loop gauge + 2-loop Yukawa + 1-loop quartic/Weinberg RGEs."""
    k16 = 1.0 / (16.0 * math.pi**2); k16_2 = k16 * k16
    dt = math.log(mu1 / mu0) / nsteps
    Bg2H = ((104/25, 18/5, 44/5), (6/5, 8.0, 12.0), (11/10, 9/2, -26.0))
    def rhs(st):
        g1_, g2_, g3_, U, D, E, K, l1, l2, l3, l4, l5_ = st
        UU, DD, EE = U @ U.conj().T, D @ D.conj().T, E @ E.conj().T
        Tu, Td, Te = float(np.trace(UU).real), float(np.trace(DD).real), float(np.trace(EE).real)
        Tde = 3*Td + Te
        g1_2, g2_2, g3_2 = g1_*g1_, g2_*g2_, g3_*g3_
        # 1-loop + 2-loop gauge (Machacek-Vaughn n_H = 2)
        dg1 = k16*(21/5)*(g1_**3) + k16_2*(g1_**3)*(Bg2H[0][0]*g1_2 + Bg2H[0][1]*g2_2 + Bg2H[0][2]*g3_2 - 17/10*Tu - 1/2*Td - 3/2*Te)
        dg2 = k16*(-3.0)*(g2_**3) + k16_2*(g2_**3)*(Bg2H[1][0]*g1_2 + Bg2H[1][1]*g2_2 + Bg2H[1][2]*g3_2 - 3/2*Tu - 3/2*Td - 1/2*Te)
        dg3 = k16*(-7.0)*(g3_**3) + k16_2*(g3_**3)*(Bg2H[2][0]*g1_2 + Bg2H[2][1]*g2_2 + Bg2H[2][2]*g3_2 - 2*Tu - 2*Td)
        # 1-loop Yukawas (Type-II: Phi2 -> u, Phi1 -> d,e) + Weinberg (Phi2)
        dU = k16*((3*Tu - (17/20*g1_2 + 9/4*g2_2 + 8*g3_2))*U + (1.5*UU + 0.5*DD)@U)
        dD = k16*((Tde  - (1/4*g1_2  + 9/4*g2_2 + 8*g3_2))*D + (1.5*DD + 0.5*UU)@D)
        dE = k16*((Tde  - (9/4*g1_2  + 9/4*g2_2))*E + 1.5*(EE@E))
        dK = k16*((-3.0*g2_2 + 4.0*l2 + 6.0*Tu)*K + 0.5*(EE.T@K + K@EE))
        # 2-loop Yukawa corrections (Machacek-Vaughn Type-II 2HDM, incl. quartics l1..l5)
        TrUU2, TrDD2, TrEE2 = float(np.trace(UU@UU).real), float(np.trace(DD@DD).real), float(np.trace(EE@EE).real)
        TrUD = float(np.trace(UU@DD).real)
        Yu4 = 27/4*TrUU2 - 3/2*TrUD
        Yd4 = 9/4*(3*TrDD2 + TrEE2) - 3/2*TrUD
        Y2_u = (85/12*g1_2 + 45/4*g2_2 + 40*g3_2)*Tu
        Y2_de = (25/12*g1_2 + 45/4*g2_2 + 40*g3_2)*Td + (25/4*g1_2 + 15/4*g2_2)*Te
        lsq = l3**2 + l3*l4 + l4**2 + 1.5*l5_**2
        Cu_g = 2087/600*g1_2**2 - 21/4*g2_2**2 - 108*g3_2**2 - 9/20*g1_2*g2_2 + 19/15*g1_2*g3_2 + 9*g2_2*g3_2 + 1.5*l2**2 + lsq
        Cd_g = -127/600*g1_2**2 - 21/4*g2_2**2 - 108*g3_2**2 - 27/20*g1_2*g2_2 + 31/15*g1_2*g3_2 + 9*g2_2*g3_2 + 1.5*l1**2 + lsq
        Ce_g = 1401/200*g1_2**2 - 21/4*g2_2**2 + 27/20*g1_2*g2_2 + 1.5*l1**2 + lsq
        dU += k16_2*((Cu_g + Y2_u - Yu4)*U + (1.5*(UU@UU) - 0.5*(DD@DD)
                     + (223/80*g1_2 + 135/16*g2_2 + 16*g3_2 - 6*l2 - 27/4*Tu)*UU
                     + (1/16*g1_2 + 3/16*g2_2 - 5/4*Tde)*DD)@U)
        dD += k16_2*((Cd_g + Y2_de - Yd4)*D + (1.5*(DD@DD) - 0.5*(UU@UU)
                     + (187/80*g1_2 + 135/16*g2_2 + 16*g3_2 - 6*l1 - 9/4*Tde)*DD
                     + (-53/80*g1_2 + 3/16*g2_2 - 15/4*Tu)*UU)@D)
        dE += k16_2*((Ce_g + Y2_de - Yd4)*E + (1.5*(EE@EE) + (387/80*g1_2 + 135/16*g2_2 - 6*l1 - 9/4*Tde)*EE))
        # 1-loop scalar quartics (V = l1/2 |H1|^4 + l2/2 |H2|^4 + l3 |H1|^2|H2|^2 + l4 |H1^H H2|^2 + l5/2 [(H1^H H2)^2+hc])
        gg_p = 27/100*g1_2**2 + 9/10*g1_2*g2_2 + 9/4*g2_2**2
        gg_m = 27/100*g1_2**2 - 9/10*g1_2*g2_2 + 9/4*g2_2**2
        g_lin = 9/5*g1_2 + 9*g2_2
        T4de = 3*TrDD2 + TrEE2
        dl1 = k16*(12*l1**2 + 4*l3**2 + 4*l3*l4 + 2*l4**2 + 2*l5_**2 - g_lin*l1 + gg_p + 4*Tde*l1 - 4*T4de)
        dl2 = k16*(12*l2**2 + 4*l3**2 + 4*l3*l4 + 2*l4**2 + 2*l5_**2 - g_lin*l2 + gg_p + 12*Tu*l2 - 12*TrUU2)
        dl3 = k16*((l1+l2)*(6*l3+2*l4) + 4*l3**2 + 2*l4**2 + 2*l5_**2 - g_lin*l3 + gg_m + (6*Tu+2*Tde)*l3 - 12*TrUD)
        dl4 = k16*(2*(l1+l2)*l4 + 8*l3*l4 + 4*l4**2 + 8*l5_**2 - g_lin*l4 + 9/5*g1_2*g2_2 + (6*Tu+2*Tde)*l4 + 12*TrUD)
        dl5 = k16*((2*(l1+l2) + 8*l3 + 12*l4 - g_lin + 6*Tu + 2*Tde)*l5_)
        return (dg1, dg2, dg3, dU, dD, dE, dK, dl1, dl2, dl3, dl4, dl5)
    st = (g1, g2, g3, Yu, Yd, Ye, kap) + tuple(lam5)
    for _ in range(nsteps):
        k1 = rhs(st)
        k2 = rhs(tuple(a + 0.5*dt*b for a, b in zip(st, k1)))
        k3 = rhs(tuple(a + 0.5*dt*b for a, b in zip(st, k2)))
        k4 = rhs(tuple(a + dt*b for a, b in zip(st, k3)))
        st = tuple(a + (dt/6.0)*(b1 + 2*b2 + 2*b3 + b4) for a, b1, b2, b3, b4 in zip(st, k1, k2, k3, k4))
    return st

# Precompute M_t boundary state once
_, mMt, qinfo = compute_msbar_at_MZ_Mt()
V0 = _ckm_pdg(NUFIT24['Vus'], NUFIT24['Vcb'], NUFIT24['Vub'], math.radians(NUFIT24['d_ckm']))
U0 = _ckm_pdg(math.sqrt(NUFIT24['s2_12']*(1-NUFIT24['s2_13'])),
              math.sqrt(NUFIT24['s2_23']*(1-NUFIT24['s2_13'])), math.sqrt(NUFIT24['s2_13']), -math.pi/2)
Yu_Mt = np.diag([mMt['u'], mMt['c'], mMt['t']]) / (VEW_VAL * 1000.0)
Yd_Mt = V0 @ (np.diag([mMt['d'], mMt['s'], mMt['b']]) / (VEW_VAL * 1000.0))
Ye_Mt = np.diag([mMt['e'], mMt['mu'], mMt['tau']]) / (VEW_VAL * 1000.0)
mnu0 = np.array([0.001, math.sqrt(0.001**2 + NUFIT24['dm2_21']), math.sqrt(0.001**2 + NUFIT24['dm2_31'])])
kap_Mt = U0.conj() @ np.diag(mnu0) @ U0.conj().T
g1_MZ = math.sqrt(5/3) * math.sqrt(4*math.pi / (127.951 * (1 - 0.23129)))
g2_MZ = math.sqrt(4*math.pi / (127.951 * 0.23129))
g3_MZ = math.sqrt(4*math.pi * 0.1180)
g1_Mt, g2_Mt, _, _, _, _, _, _ = _run_sm_rge(g1_MZ, g2_MZ, g3_MZ, Yu_Mt, Yd_Mt, Ye_Mt, kap_Mt, MZ_VAL, MT_POLE, True, 60, 0.1260)
g3_Mt = math.sqrt(4.0 * math.pi * qinfo['as_Mt'])

def evolve_target(MH2, mu, tb=math.pi, nsteps=180):
    """Run SM (n_H=1) from M_t to MH2, match Type-II 2HDM (tanb), run to mu."""
    if MH2 is None or mu <= MH2 * 1.0001:
        g1, g2, g3, Yu, Yd, Ye, kap, lam = _run_sm_rge(g1_Mt, g2_Mt, g3_Mt, Yu_Mt, Yd_Mt, Ye_Mt, kap_Mt, MT_POLE, mu, True, nsteps, 0.1260)
        tgt = _extract_tgt(Yu, Yd, Ye, kap, VEW_VAL, VEW_VAL)
        return tgt, _d_ckm_from_yuk(Yu, Yd), (g1, g2, g3, lam, float(la.svd(Yu, compute_uv=False)[0]), 0.0)
    if MH2 > MT_POLE * 1.0001:
        g1, g2, g3, Yu, Yd, Ye, kap, lam = _run_sm_rge(g1_Mt, g2_Mt, g3_Mt, Yu_Mt, Yd_Mt, Ye_Mt, kap_Mt, MT_POLE, MH2, True, 80, 0.1260)
    else:
        g1, g2, g3, Yu, Yd, Ye, kap, lam = g1_Mt, g2_Mt, g3_Mt, Yu_Mt, Yd_Mt, Ye_Mt, kap_Mt, 0.1260
    sb, cb = tb / math.sqrt(1.0 + tb**2), 1.0 / math.sqrt(1.0 + tb**2)
    vu, vd = VEW_VAL * sb, VEW_VAL * cb
    Yu2, Yd2, Ye2 = Yu / sb, Yd / cb, Ye / cb
    st = run_2hdm_type2_2L(g1, g2, g3, Yu2, Yd2, Ye2, kap, (2*lam, 2*lam, 2*lam, 0.0, 0.0), max(MH2, MT_POLE), mu, nsteps)
    g1, g2, g3, Yu2, Yd2, Ye2, kap = st[:7]
    tgt = _extract_tgt(Yu2, Yd2, Ye2, kap, vu, vd)
    return tgt, _d_ckm_from_yuk(Yu2, Yd2), (g1, g2, g3, st[8], float(la.svd(Yu2, compute_uv=False)[0]), float(la.svd(Yd2, compute_uv=False)[0]))

# 1. Verify 1-Higgs SM Benchmark FIRST
t0 = time.time()
tgt_ref, g_ref = get_sm_3L_Mt(1e16, True)
tgt_sm, dck_sm, g_sm = evolve_target(None, 1e16)
rel16 = np.abs(tgt_sm - tgt_ref) / tgt_ref * 100.0
rel_g = [abs(a-b)/abs(b)*100 for a, b in zip(g_sm[:5], g_ref)]
print(f"=== 1. Benchmark n_H=1 SM at 1e16 vs get_sm_3L_Mt(1e16, True) ===")
print(f"Max16 rel diff = {np.max(rel16):.6f}% ({NAMES17[int(np.argmax(rel16))]}) | d_ckm={dck_sm:.4f} vs {NUFIT24['d_ckm']} | max(g1..g3,lam,yt) diff = {max(rel_g):.6f}%")

# 2. Verify continuity of b/t at mu = MH2 and check conventions
MH2_CHK = 1e4
tgt_below, _, _ = evolve_target(None, MH2_CHK)
tgt_above, _, g_above = evolve_target(MH2_CHK, MH2_CHK * (1 + 1e-9))
bt_yuk_above = tgt_above[6] * math.pi  # (y_b / y_t) without cosb/sinb
print(f"\n=== 2. Continuity & Convention Check at MH2 = {MH2_CHK:.0e} GeV ===")
print(f"b/t below = {tgt_below[6]:.6f} | phys b/t above = {tgt_above[6]:.6f} (diff={abs(tgt_above[6]-tgt_below[6])/tgt_below[6]*100:.2e}%) | pure yuk y_b/y_t = {bt_yuk_above:.6f} (ratio={bt_yuk_above/tgt_below[6]:.4f}=pi)")

def eval_fit_model(tgt, M2, c25, xiu_or_norm, au_pi, ad_pi, e18=False, tanb_eval=math.pi):
    rn = neu_solve_from_basis(B0s, Msss, {'38': 1.0, '25': float(c25)})
    if rn is None:
        return None
    U10, Unu, r21, _ = rn
    v0, v8 = U10[:, 0], U10[:, 8]
    U5 = np.tensordot(np.conj(v0), ts['TU'], (0, 0))
    if abs(la.det(U5[3:5, 3:5])) < 1e-11:
        return None
    U_sch = U5[:3, 3:5] @ la.inv(U5[3:5, 3:5]) @ U5[3:5, :3]
    xiu = float(la.svdvals(U_sch)[0] / abs(U_sch[2, 2])) if xiu_or_norm is None else float(xiu_or_norm)
    M1 = M2**(1.0 + LAM18) if e18 else (PHI_GOLD**2) * (M2**2)
    B = LAM38_P6 / c25
    vd = v0 + (-1.0 / M1) * v8; vd /= la.norm(vd)
    D5 = np.tensordot(vd, ts['TD'], (0, 0)); L5 = np.tensordot(v0, ts['TL'], (0, 0))
    s10 = np.array([1.0/M1, 1.0/M2, 1.0], float); sdc = np.array([c25, 1.0/B, B], float)
    Uc = (s10[:,None]*s10[None,:]) * (U5[:3,:3] - xiu*np.exp(1j*au_pi*math.pi)*U_sch)
    Dc = (s10[:,None]*sdc[None,:]) * (D5[:3,:3] - np.exp(1j*ad_pi*math.pi)*D5[:3,3:]@la.pinv(D5[3:,3:])@D5[3:,:3])
    Lc = s10[:,None] * (L5[:3,:3] - np.exp(1j*(-au_pi-ad_pi)*math.pi)*L5[:3,3:]@la.pinv(L5[3:,3:])@L5[3:,:3])
    m16, f16, pr16, dck, _ = eval_from_mats(Uc, Dc, Lc, Unu, r21, tgt, tanb_eval)
    if m16 >= 1e8:
        return None
    m17, _ = score17(f16, dck, NUFIT24['d_ckm'])
    dt = math.log(dck / NUFIT24['d_ckm']) if dck > 5.0 else -5.0 - (5.0 - dck) / 50.0
    pulls = np.append(np.log(np.maximum(pr16 / tgt, 1e-12)) / SIGMA17_PDG[:16], dt / SIGMA17_PDG[16])
    return float(np.sum(pulls**2)), m17, pulls, B, xiu

def fit_one(tgt, mode, p0=None):
    # mode in ('5p_Std', '5p_E18', '4p_Std')
    is4 = (mode == '4p_Std'); e18 = (mode == '5p_E18')
    if p0 is None:
        p0 = [21.19, 0.5355, -0.5207, 0.3030] if is4 else [21.19, 0.5355, 13.98, -0.5207, 0.3030]
    lo = [8.0, 0.2, -0.95, -0.95] if is4 else [8.0, 0.2, 3.0, -0.95, -0.95]
    hi = [50.0, 0.9, 0.95, 0.95] if is4 else [50.0, 0.9, 35.0, 0.95, 0.95]
    p0 = np.clip(np.array(p0, float), np.array(lo)+1e-5, np.array(hi)-1e-5)
    def res_fn(p):
        out = eval_fit_model(tgt, p[0], p[1], None if is4 else p[2], p[-2], p[-1], e18)
        return np.ones(17)*1e3 if out is None else out[2]
    opt = least_squares(res_fn, p0, bounds=(lo, hi), max_nfev=260, ftol=1e-9, xtol=1e-9)
    out = eval_fit_model(tgt, opt.x[0], opt.x[1], None if is4 else opt.x[2], opt.x[-2], opt.x[-1], e18)
    wp = int(np.argmax(np.abs(out[2])))
    return opt.x, out[0], out[1], out[3], out[4], f"{NAMES17[wp]}({out[2][wp]:+.2f}s)"

# 3. Sweep MH2 and mu + exact M_U(a1=a2)
def find_mu_unif(MH2):
    lo, hi = 12.0, 16.0
    for _ in range(26):
        mid = 0.5 * (lo + hi)
        _, _, gi = evolve_target(MH2, 10.0**mid)
        if gi[0] > gi[1]: hi = mid
        else: lo = mid
    return 10.0**(0.5*(lo + hi))

MH2_LIST = [None, 1e12, 1e6, 1e3, MT_POLE]
MU_BASE = [1e14, 1e15, 1e16, 1e17, 1e18, 1e19]

print("\n=== 3. Gauge Unification M_U(a1=a2) & Scale Sweep (Type-II 2HDM tanb=pi vs SM) ===")
for MH2 in MH2_LIST:
    lbl = "SM (n_H=1)" if MH2 is None else f"2HDM MH2={MH2:.2e}"
    MU_U = find_mu_unif(MH2)
    _, _, gu = evolve_target(MH2, MU_U)
    a1u, a2u, a3u = 4*math.pi/gu[0]**2, 4*math.pi/gu[1]**2, 4*math.pi/gu[2]**2
    print(f"\n--- {lbl} | M_U={MU_U:.4e} GeV | a1^-1=a2^-1={a1u:.3f}, a3^-1={a3u:.3f} (Da3^-1={a3u-a1u:+.3f}) ---")
    scales = sorted(MU_BASE + [MU_U])
    tgts = {}
    for mu in scales:
        try:
            t, _, gi = evolve_target(MH2, mu)
            if np.all(np.isfinite(t)) and np.all(t > 0) and all(math.isfinite(x) for x in gi):
                tgts[mu] = (t, gi)
        except Exception:
            pass
    v_scales = [m for m in scales if m in tgts]
    # Show target flow at M_U, 1e16, max scale
    for m in [MU_U, 1e16, v_scales[-1]]:
        if m in tgts:
            t, gi = tgts[m]
            print(f"  tgt mu={m:.2e}: b/s={t[3]:.3f} b/t={t[6]:.5f} tau/b={t[7]:.4f} Vcb={t[9]:.5f} yt={gi[4]:.4f} yb={gi[5]:.4f} l2={gi[3]:.4f}")
    for mode in ('5p_Std', '5p_E18', '4p_Std'):
        res = {}; idx16 = v_scales.index(1e16)
        res[1e16] = fit_one(tgts[1e16][0], mode)
        pc = res[1e16][0]
        for i in range(idx16-1, -1, -1):
            res[v_scales[i]] = fit_one(tgts[v_scales[i]][0], mode, pc); pc = res[v_scales[i]][0]
        pc = res[1e16][0]
        for i in range(idx16+1, len(v_scales)):
            res[v_scales[i]] = fit_one(tgts[v_scales[i]][0], mode, pc); pc = res[v_scales[i]][0]
        best_mu = min(v_scales, key=lambda m: res[m][1])
        for tag, mu in [('1e16', 1e16), ('opt ', best_mu)]:
            x, chi2, m17, B, xiu, wp = res[mu]
            au_pi, ad_pi = x[-2], x[-1]; al_pi = -au_pi - ad_pi
            print(f"  [{mode:6s}@{tag} {mu:.2e}] chi2={chi2:7.3f} max17={m17:6.4f}x M2={x[0]:6.3f} c25={x[1]:7.5f} "
                  f"xiu={xiu:6.3f} au/pi={au_pi:+.4f} ad/al={ad_pi/al_pi:+.4f} M2/B={x[0]/B:6.4f} {wp}")

# Explicit double-counting convention check on 2HDM MH2=MT_POLE at 1e16
t_mt, _, _ = evolve_target(MT_POLE, 1e16)
t_yuk = t_mt.copy(); t_yuk[6] *= math.pi
_, c_phys, _, _, _, _ = fit_one(t_mt, '5p_Std')
o_yuk_1 = eval_fit_model(t_yuk, 21.19, 0.5355, 13.98, -0.5207, 0.3030, False, tanb_eval=1.0)
o_yuk_pi = eval_fit_model(t_yuk, 21.19, 0.5355, 13.98, -0.5207, 0.3030, False, tanb_eval=math.pi)
print(f"\n=== 4. Convention check (2HDM MH2=Mt at 1e16) ===")
print(f"5p_Std(tanb=pi) vs phys m_b/m_t: chi2={c_phys:.3f} | (tanb=1) vs y_b/y_t: chi2={fit_one(t_yuk, '5p_Std')[1] if False else eval_fit_model(t_yuk, *fit_one(t_mt, '5p_Std')[0], False, 1.0)[0]:.3f} | (tanb=pi) vs y_b/y_t (double-counted): chi2={o_yuk_pi[0]:.1f}")
print(f"Elapsed: {time.time()-t0:.2f}s")

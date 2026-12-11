"""Run 2091: Structural Origin Audit of B ~ 10.02 and Phi ~ 93.8 deg."""
import os
for _v in ('OMP_NUM_THREADS', 'OPENBLAS_NUM_THREADS', 'MKL_NUM_THREADS', 'VECLIB_MAXIMUM_THREADS', 'NUMEXPR_NUM_THREADS'):
    os.environ[_v] = '1'
import sys, math, time, warnings
sys.dont_write_bytecode = True; warnings.filterwarnings('ignore')
ROOT = os.path.dirname(os.path.dirname(os.path.dirname(os.path.abspath(__file__))))
if ROOT not in sys.path: sys.path.insert(0, ROOT)

import numpy as np, scipy.linalg as la
from scipy.optimize import least_squares
import sims.neu_lib as nl
from sims.run2054.run import NAMES17, P10_ORD, Pcp, CROSS, P0, B_RAW, neu_solve_from_basis, eval_from_mats, score17, _run_sm_rge
from sims.run2057.run import MT_POLE, VEW_VAL, NUFIT24, SIGMA17_PDG, _run_qcd3_mass, compute_msbar_at_MZ_Mt, get_sm_3L_Mt, _make_tier1_ctx
from sims.run2058.run import PHI_GOLD
from sims.run2059.run import LAM38_P6

t0 = time.time()
B0s, Msss, ts = _make_tier1_ctx()
tgt16, (g1, g2, g3, lamH, yt16) = get_sm_3L_Mt(1e16, True)
_, mMt_ref, qinfo = compute_msbar_at_MZ_Mt()
a1, a2, a3 = g1**2/(4*math.pi), g2**2/(4*math.pi), g3**2/(4*math.pi)
LAM18, LAM25, LAM38 = nl.LAMS[18], nl.LAMS[25], nl.LAMS[38]
C25_B10 = LAM38_P6 / 10.0

as_mt = qinfo['as_Mt']; cp = 1.0 + (4/3)*(as_mt/math.pi) + 10.90*(as_mt/math.pi)**2 + 107.1*(as_mt/math.pi)**3
_, _, MT_REF = _run_qcd3_mass(as_mt, MT_POLE/cp + 0.55, 2/3, 1/127.951, MT_POLE/cp + 0.55, MT_POLE, 6, 40)

def eval_pt(c25, phi_pi, m1_mode, m2_lam, wd):
    rn = neu_solve_from_basis(B0s, Msss, {'38': 1.0, '25': float(c25)})
    if rn is None: return None
    U10, Unu, r21, evn = rn; v0, v8 = U10[:, 0], U10[:, 8]
    U5 = np.tensordot(np.conj(v0), ts['TU'], (0, 0))
    if abs(la.det(U5[3:5, 3:5])) < 1e-11: return None
    U_sch = U5[:3, 3:5] @ la.inv(U5[3:5, 3:5]) @ U5[3:5, :3]
    xiu = float(la.svdvals(U_sch)[0] / abs(U_sch[2, 2]))
    B = LAM38_P6 / float(c25); M2 = B ** m2_lam
    M1 = (PHI_GOLD**2)*(M2**2) if m1_mode == 'Std' else M2**(1.0 + LAM18)
    vd = v0 + (-1.0 / M1) * v8; vd /= la.norm(vd)
    D5, L5 = np.tensordot(vd, ts['TD'], (0, 0)), np.tensordot(v0, ts['TL'], (0, 0))
    D_sch = D5[:3, 3:] @ la.pinv(D5[3:, 3:]) @ D5[3:, :3]
    L_sch = L5[:3, 3:] @ la.pinv(L5[3:, 3:]) @ L5[3:, :3]
    s10 = np.array([1.0/M1, 1.0/M2, 1.0]); sdc = np.array([float(c25), 1.0/B, B])
    wl = 1.0 - wd
    Uc = (s10[:,None]*s10[None,:])*(U5[:3,:3] - xiu*np.exp(-1j*phi_pi*math.pi)*U_sch)
    Dc = (s10[:,None]*sdc[None,:])*(D5[:3,:3] - np.exp(1j*wd*phi_pi*math.pi)*D_sch)
    Lc = s10[:,None]*(L5[:3,:3] - np.exp(1j*wl*phi_pi*math.pi)*L_sch)
    m16, f16, pr16, dck, dpm = eval_from_mats(Uc, Dc, Lc, Unu, r21, tgt16, math.pi)
    if m16 >= 1e8: return None
    m17, _ = score17(f16, dck, NUFIT24['d_ckm'])
    dt = math.log(dck/NUFIT24['d_ckm']) if dck > 5.0 else -5.0 - (5.0 - dck)/50.0
    pulls = np.append(np.log(np.maximum(pr16/tgt16, 1e-12))/SIGMA17_PDG[:16], dt/SIGMA17_PDG[16])
    return float(np.sum(pulls**2)), m17, pulls, pr16, dpm, (Uc, Dc, Lc, Unu, evn, v0, U5, U_sch)

def rge_mt_vh(mats):
    Uc, Dc, Lc, Unu, evn, *_ = mats
    kap = Unu.conj() @ np.diag(np.sqrt(np.maximum(0.0, evn*(NUFIT24['dm2_31']/max(1e-30, evn[2]-evn[0]))))) @ Unu.conj().T
    sc = yt16 / (la.svd(Uc, compute_uv=False)[0] * math.pi)
    H = lambda Y: np.sqrt(np.maximum(np.linalg.eigvalsh(0.5*(Y@Y.conj().T + (Y@Y.conj().T).conj().T)), 0.0))*VEW_VAL*1e3
    run_dn = lambda s: _run_sm_rge(g1, g2, g3, Uc*math.pi*s, Dc*s, (Lc*s).conj().T, kap, 1e16, MT_POLE, True, 90, lamH)
    _, _, _, _, _, Ye0, _, _ = run_dn(sc); vH = (math.sqrt(2.0)*VEW_VAL)*(mMt_ref['tau']/H(Ye0)[2])
    sc *= mMt_ref['tau']/H(Ye0)[2]
    for _ in range(2):
        _, _, _, Yu, _, Ye, _, _ = run_dn(sc); sc *= mMt_ref['tau']/H(Ye)[2]
    return MT_POLE * ((H(Yu)[2]/1000.0) / MT_REF), vH

def fit_box(fn, p0, lo, hi):
    opt = least_squares(lambda p: (lambda r: np.ones(17)*50.0 if r is None else r[2])(fn(p)),
                        p0, bounds=(lo, hi), ftol=1e-12, xtol=1e-12, gtol=1e-12, max_nfev=250)
    return opt.x, fn(opt.x)

def wp_str(pulls):
    i = int(np.argmax(np.abs(pulls))); return f"{NAMES17[i]}({pulls[i]:+.2f}s)"

rd_g, rl_g = 3.0*(a3 + (1/15)*a1), 2.0*(a2 + (3/20)*a1)
LAWS = [('Gauge-1.389', rd_g/(rd_g+rl_g)), ('E8-4:3', 4.0/7.0)]
M2S = [('lam38', LAM38), ('lam25', LAM25)]
M1S = ['Std', 'E18']

print(f"SM@1e16: a1={a1:.6f}, a2={a2:.6f}, a3={a3:.6f} | lam38^6={LAM38_P6:.6f}, c25(B=10)={C25_B10:.6f}")
print(f"Laws: Gauge-1.389 wd={LAWS[0][1]:.5f} (wd/wl={LAWS[0][1]/(1-LAWS[0][1]):.4f}), E8-4:3 wd={LAWS[1][1]:.5f}")

print("\n=== 1. SIMULTANEOUS 2p (c25, Phi) & B=10 (1p Phi, dof=16) AUDIT ===")
print(f"{'Combo':<24s} | {'2p_chi2':>7s} {'B_2p':>7s} {'sigB':>6s} {'pull10':>7s} {'Phi2p/pi':>8s} | {'1pB10_c2':>8s} {'max17':>7s} {'worst':<15s} {'Mt':>7s} {'vH':>7s} {'Phi1p/pi':>8s} {'PMNS_c2':>7s}")
win2, win_mats = None, None
for m1 in M1S:
    for m2n, m2l in M2S:
        for ln, wd in LAWS:
            tag = f"{m1}/{m2n}/{ln}"
            x2, r2 = fit_box(lambda p: eval_pt(p[0], p[1], m1, m2l, wd), [0.540, 0.522], [0.40, 0.35], [0.65, 0.70])
            if win2 is None or r2[0] < win2[0]: win2 = (r2[0], tag, r2, x2[0])
            J = np.column_stack([(eval_pt(x2[0]+(1e-6 if j==0 else 0), x2[1]+(1e-6 if j==1 else 0), m1, m2l, wd)[2] -
                                  eval_pt(x2[0]-(1e-6 if j==0 else 0), x2[1]-(1e-6 if j==1 else 0), m1, m2l, wd)[2])/2e-6 for j in range(2)])
            B2p = LAM38_P6 / x2[0]; sigB = B2p * (math.sqrt(float(la.inv(J.T @ J)[0, 0])) / x2[0]); pull10 = (B2p - 10.0) / sigB
            x1, r1 = fit_box(lambda p: eval_pt(C25_B10, p[0], m1, m2l, wd), [x2[1]], [0.35], [0.70])
            mt1, vh1 = rge_mt_vh(r1[5]); pm_c2 = float(np.sum(r1[2][12:16]**2))
            if win_mats is None or r1[0] < win_mats[0]: win_mats = (r1[0], tag, r1)
            print(f"{tag:<24s} | {r2[0]:7.3f} {B2p:7.4f} {sigB:6.4f} {pull10:+6.2f}s {x2[1]:8.5f} | {r1[0]:8.3f} {r1[1]:7.4f} {wp_str(r1[2]):<15s} {mt1:7.3f} {vh1:7.2f} {x1[0]:8.5f} {pm_c2:7.3f}")

print("\n=== 2. QUARTER-TURN Phi = pi/2 (90.0 deg): 1p (c25 free, dof=16) & 0p (B=10, dof=17) ===")
print(f"{'Combo':<24s} | {'1p_chi2':>8s} {'max17':>7s} {'B_1p':>7s} {'worst_1p':<16s} | {'0p_chi2':>8s} {'max17':>7s} {'worst_0p':<16s} {'2nd_0p':<16s}")
for m1 in M1S:
    for m2n, m2l in M2S:
        for ln, wd in LAWS:
            tag = f"{m1}/{m2n}/{ln}"
            x1q, r1q = fit_box(lambda p: eval_pt(p[0], 0.5, m1, m2l, wd), [0.540], [0.40], [0.65])
            r0q = eval_pt(C25_B10, 0.5, m1, m2l, wd); ord0 = np.argsort(np.abs(r0q[2]))[::-1]
            s1, s2 = f"{NAMES17[ord0[0]]}({r0q[2][ord0[0]]:+.1f}s)", f"{NAMES17[ord0[1]]}({r0q[2][ord0[1]]:+.1f}s)"
            print(f"{tag:<24s} | {r1q[0]:8.2f} {r1q[1]:7.4f} {LAM38_P6/x1q[0]:7.4f} {wp_str(r1q[2]):<16s} | {r0q[0]:8.2f} {r0q[1]:7.4f} {s1:<16s} {s2:<16s}")

print("\n=== 3. CLEAN 1-LOOP 10^16 GeV SM SHIFTS OF pi/2 (0p at B=10 & 1p c25 free) ===")
sm_shifts = [("pi/2*(1+2*a1)", 0.5*(1+2*a1)), ("pi/2*(1+2*a2)", 0.5*(1+2*a2)), ("pi/2*(1+2*a3)", 0.5*(1+2*a3)), ("pi/2*(1+a2)", 0.5*(1+a2)), ("pi/2*(1+a1)", 0.5*(1+a1))]
for snm, phi_pi in sm_shifts:
    print(f"--- {snm}: Phi/pi = {phi_pi:.6f} ({phi_pi*180:.3f} deg) ---")
    for m1 in M1S:
        for m2n, m2l in M2S:
            for ln, wd in LAWS:
                r = eval_pt(C25_B10, phi_pi, m1, m2l, wd)
                v = "PASS" if (r[0] < 10.0 and r[1] < 1.03) else ("MARG" if r[0] < 20.0 else "FAIL")
                x1s, r1s = fit_box(lambda p: eval_pt(p[0], phi_pi, m1, m2l, wd), [0.540], [0.40], [0.65])
                v1 = "PASS" if (r1s[0] < 10.0 and r1s[1] < 1.03) else ("MARG" if r1s[0] < 20.0 else "FAIL")
                print(f"  {m1+'/'+m2n+'/'+ln:<24s}: 0p:{v:4s} c2={r[0]:7.2f} m17={r[1]:.4f} {wp_str(r[2]):<15s} | 1p:{v1:4s} c2={r1s[0]:7.2f} m17={r1s[1]:.4f} B={LAM38_P6/x1s[0]:.4f} {wp_str(r1s[2])}")

print("\n=== 3b. INTRINSIC E8 COMPLEX ANGLES AT B=10 (ZERO FITTING) ===")
_, wtag, wr = win_mats; Uc_w, Dc_w, Lc_w, Unu_w, evn_w, v0_w, U5_w, Usch_w = wr[5]
e8_angs = [
    ("arg(U_sch[2,2])", np.angle(Usch_w[2,2])/math.pi), ("pi/2+arg(U_sch[2,2])", 0.5+np.angle(Usch_w[2,2])/math.pi),
    ("pi/2-arg(U_sch[2,2])", 0.5-np.angle(Usch_w[2,2])/math.pi), ("|arg(det U5[:3,:3])|", abs(np.angle(la.det(U5_w[:3,:3])))/math.pi),
    ("pi/2+|arg det U5_33|", 0.5+abs(np.angle(la.det(U5_w[:3,:3])))/math.pi), ("arg(det U5[3:5,3:5])", np.angle(la.det(U5_w[3:5,3:5]))/math.pi),
    ("|arg(det U5)|", abs(np.angle(la.det(U5_w)))/math.pi), ("arg(eig U_sch)[0]", np.angle(la.eigvals(Usch_w))[0]/math.pi),
    ("|arg(eig Mss)| (pure i)", float(np.mean(np.abs(np.angle(la.eigvals(Msss['38']+C25_B10*Msss['25'])))))/math.pi),
]
for k in ('18', '25', '38'):
    nz = la.eigvals(B_RAW[k]); nz = nz[np.abs(nz) > 1e-10]
    print(f"  H_{k} nz={len(nz)}, max|im|={np.max(np.abs(nz.imag)):.2e}, ang/pi={np.unique(np.round(np.angle(nz)/math.pi, 6))}")
for enm, ang_pi in e8_angs:
    r = eval_pt(C25_B10, ang_pi, 'Std', LAM38, LAWS[0][1])
    v = "PASS" if (r is not None and r[0] < 10.0 and r[1] < 1.03) else "FAIL"
    print(f"  {enm:<26s}: angle/pi={ang_pi:+.6f} | Std/lam38/Gauge 0p: {v} chi2={r[0]:9.2f} max17={r[1]:.4f} wp={wp_str(r[2])}")

print(f"\n=== 4. NEUTRINO & HIGGS WEIGHTS CHECK ===")
for lbl, r_chk, c_chk in [("2p_win ("+win2[1]+")", win2[2], win2[3]), (f"1p(B=10) ({wtag})", wr, C25_B10)]:
    Mss_c, v0_c, pm_p = Msss['38'] + c_chk * Msss['25'], r_chk[5][5], r_chk[2][12:16]
    w_cp, w_cr, w_p0 = float(np.sum(np.abs(v0_c[:3])**2)), float(np.sum(np.abs(v0_c[3:9])**2)), float(abs(v0_c[9])**2)
    print(f"  [{lbl}] c25={c_chk:.6f} B={LAM38_P6/c_chk:.4f} | cond(Mss)={np.linalg.cond(Mss_c):.3f}")
    print(f"    v0: P_cp={w_cp:.6f}, CR={w_cr:.6f}, P_0={w_p0:.6f} | PMNS chi2={np.sum(pm_p**2):.4f}, d_pmns={r_chk[4]:.2f} deg")
    print(f"    PMNS obs: " + ", ".join(f"{NAMES17[i]}={r_chk[3][i]:.5f}({r_chk[2][i]:+.2f}s)" for i in range(12, 16)))
print(f"\nElapsed: {time.time() - t0:.2f}s")

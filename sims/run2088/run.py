"""Run 2088: Scale Unification Bridge Between M_2 and B = lam38^6 / c25."""
import os
for _v in ('OMP_NUM_THREADS', 'OPENBLAS_NUM_THREADS', 'MKL_NUM_THREADS', 'VECLIB_MAXIMUM_THREADS', 'NUMEXPR_NUM_THREADS'):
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
from physics import e8
from sims.run2054.run import NAMES17, P0, Pc, Pcp, PERM10, B_RAW, neu_solve_from_basis, eval_from_mats, score17, _run_sm_rge
from sims.run2057.run import MT_POLE, VEW_VAL, NUFIT24, SIGMA17_PDG, _run_qcd3_mass, compute_msbar_at_MZ_Mt, get_sm_3L_Mt, _make_tier1_ctx
from sims.run2058.run import PHI_GOLD
from sims.run2059.run import LAM38_P6
from sims.run2061.run import _place_idxs

t0 = time.time()
B0s, Msss, ts = _make_tier1_ctx()
tgt16, (g1_16, g2_16, g3_16, lam_16, yt_16) = get_sm_3L_Mt(1e16, True)
_, mMt_ref, qinfo = compute_msbar_at_MZ_Mt()
d8, R8 = nl.d8, nl.d8['R_ARR']
LAMS = {N: nl._salem(N) for N in (13, 14, 18, 25, 38)}
DIST = dict(nl.DIST); DIST[14] = nl.LAMS[13] * nl.LAMS[14]
SQRT = {k: math.sqrt(v) for k, v in DIST.items()}

def eval_full(M2_fn, xiu_mode, c25, au_pi, ad_pi, xiu_val, m1_exp):
    rn = neu_solve_from_basis(B0s, Msss, {'38': 1.0, '25': float(c25)})
    if rn is None: return None
    U10, Unu, r21, evn = rn; v0, v8 = U10[:, 0], U10[:, 8]
    U5 = np.tensordot(np.conj(v0), ts['TU'], (0, 0))
    if abs(la.det(U5[3:5, 3:5])) < 1e-11: return None
    U_sch = U5[:3, 3:5] @ la.inv(U5[3:5, 3:5]) @ U5[3:5, :3]
    xiu = float(la.svdvals(U_sch)[0] / abs(U_sch[2, 2])) if xiu_mode == '4p' else float(xiu_val)
    B = LAM38_P6 / float(c25)
    D5_0, D5_8 = np.tensordot(v0, ts['TD'], (0, 0)), np.tensordot(v8, ts['TD'], (0, 0))
    if callable(M2_fn) and getattr(M2_fn, '_dyn', False):
        M2 = M2_fn(B, U_sch, D5_0, D5_8, m1_exp)
    else:
        M2 = M2_fn(B) if callable(M2_fn) else float(M2_fn)
    if not (2.0 < M2 < 200.0): return None
    M1 = (PHI_GOLD ** 2) * (M2 ** 2) if m1_exp == 'std' else (M2 ** float(m1_exp))
    vd = v0 + (-1.0 / M1) * v8; vd /= la.norm(vd)
    D5 = np.tensordot(vd, ts['TD'], (0, 0)); L5 = np.tensordot(v0, ts['TL'], (0, 0))
    D_sch = D5[:3, 3:] @ la.pinv(D5[3:, 3:]) @ D5[3:, :3]
    L_sch = L5[:3, 3:] @ la.pinv(L5[3:, 3:]) @ L5[3:, :3]
    s10 = np.array([1.0 / M1, 1.0 / M2, 1.0]); sdc = np.array([c25, 1.0 / B, B])
    Uc = (s10[:, None] * s10[None, :]) * (U5[:3, :3] - xiu * np.exp(1j * au_pi * math.pi) * U_sch)
    Dc = (s10[:, None] * sdc[None, :]) * (D5[:3, :3] - np.exp(1j * ad_pi * math.pi) * D_sch)
    Lc = s10[:, None] * (L5[:3, :3] - np.exp(-1j * (au_pi + ad_pi) * math.pi) * L_sch)
    m16, f16, pr16, dck, _ = eval_from_mats(Uc, Dc, Lc, Unu, r21, tgt16, math.pi)
    if m16 >= 1e8: return None
    m17, _ = score17(f16, dck, NUFIT24['d_ckm'])
    dt = math.log(dck / NUFIT24['d_ckm']) if dck > 5.0 else -5.0 - (5.0 - dck) / 50.0
    pulls = np.append(np.log(np.maximum(pr16 / tgt16, 1e-12)) / SIGMA17_PDG[:16], dt / SIGMA17_PDG[16])
    return float(np.sum(pulls ** 2)), m17, pulls, M1, M2, B, float(c25), xiu, (Uc, Dc, Lc, Unu, evn), (U_sch, D_sch)

def mt_pole(mats):
    Uc, Dc, Lc, Unu, evn = mats
    kap = Unu.conj() @ np.diag(np.sqrt(np.maximum(0.0, evn * (NUFIT24['dm2_31'] / max(1e-30, evn[2] - evn[0]))))) @ Unu.conj().T
    sc = yt_16 / (la.svd(Uc, compute_uv=False)[0] * math.pi)
    H = lambda Y: np.sqrt(np.maximum(np.linalg.eigvalsh(0.5 * (Y @ Y.conj().T + (Y @ Y.conj().T).conj().T)), 0.0)) * VEW_VAL * 1e3
    for _ in range(2):
        _, _, _, Yu, _, Ye, _, _ = _run_sm_rge(g1_16, g2_16, g3_16, Uc * math.pi * sc, Dc * sc, (Lc * sc).conj().T, kap, 1e16, MT_POLE, True, 90, lam_16)
        sc *= mMt_ref['tau'] / H(Ye)[2]
    mt_ms = H(Yu)[2] / 1000.0
    as_mt = qinfo['as_Mt']; cp = 1.0 + (4/3)*(as_mt/math.pi) + 10.90*(as_mt/math.pi)**2 + 107.1*(as_mt/math.pi)**3
    _, _, mt_ref = _run_qcd3_mass(as_mt, MT_POLE/cp + 0.55, 2/3, 1/127.951, MT_POLE/cp + 0.55, MT_POLE, 6, 40)
    return MT_POLE * (mt_ms / mt_ref)

def fit_box(fn, p0, lo, hi):
    opt = least_squares(lambda p: (lambda r: np.ones(17) * 50.0 if r is None else r[2])(fn(p)),
                        p0, bounds=(lo, hi), ftol=1e-11, xtol=1e-11, gtol=1e-11, max_nfev=300)
    return opt.x, fn(opt.x)

def fit_jac_5p(m1_exp):
    p0 = [21.1925, 0.53547, 13.9763, -0.52073, 0.30303]
    fn = lambda p: eval_full(p[0], 'free', p[1], p[3], p[4], p[2], m1_exp)
    x, r = fit_box(fn, p0, [10., 0.2, 4., -1., -1.], [40., 0.9, 30., 1., 1.])
    J = np.zeros((17, 5))
    for j in range(5):
        h = 1e-6 * max(0.05, abs(x[j])); xp, xm = x.copy(), x.copy(); xp[j] += h; xm[j] -= h
        J[:, j] = (fn(xp)[2] - fn(xm)[2]) / (2.0 * h)
    cov = la.inv(J.T @ J); sig = np.sqrt(np.diag(cov))
    # 4p intrinsic xiu
    x4, r4 = fit_box(lambda p: eval_full(p[0], '4p', p[1], p[2], p[3], 0.0, m1_exp),
                     [x[0], x[1], x[3], x[4]], [10., 0.2, -1., -1.], [40., 0.9, 1., 1.])
    return x, sig, cov, r, r4

# Exact tower invariants from E8..E38
C18 = np.array(nl.pl.spacetime.cartan(18), float)
ev18, V18 = np.linalg.eig(nl.pl.cox_f(C18, nl.pl.std_ord(18)))
im = int(np.argmax(ev18.real)); inm = int(np.argmin(np.abs(ev18 - 1.0 / ev18[im].real)))
vp, vm = V18[:, im].real, V18[:, inm].real; vp /= la.norm(vp); vm /= float(vp @ C18 @ vm)
km_d, kp_d = (C18 @ vp)[:8], (C18 @ vm)[:8]
m12 = np.array([r for r in nl.S20_L if d8['places'][r] == ('1', '2')], float)[0]
if float(m12 @ km_d) < 0: km_d, kp_d = -km_d, -kp_d
km_a, kp_a = R8 @ km_d, R8 @ kp_d
km_w = (km_a + km_a[PERM10] + km_a[PERM10[PERM10]]) / 3.0
kp_w = (kp_a + kp_a[PERM10] + kp_a[PERM10[PERM10]]) / 3.0
m23 = np.array([r for r in nl.S20_L if d8['places'][r] == ('2', '3')], float)[0]
m13 = np.array([r for r in nl.S20_L if d8['places'][r] == ('1', '3')], float)[0]
idx_QU = [_place_idxs(d8['QUc'][c], Pc) for c in range(3)]
idx_DC = [_place_idxs(d8['DCc'][c], Pcp) for c in range(3)]
idx_EC, idx_LM = _place_idxs(d8['EC'], Pc), _place_idxs(d8['LM'], Pcp)
r_wave = {
    'r13/23_S20_km': abs(float((m13 @ km_d) / (m23 @ km_d))),
    'r13/12_S20_kp': abs(float((m13 @ kp_d) / (m12 @ kp_d))),
    'r13/23_QU_W10': float((km_w[idx_QU[0][0][0]] - km_w[idx_QU[0][2][0]]) / (km_w[idx_QU[0][1][0]] - km_w[idx_QU[0][2][0]])),
    'r31/21_QU_W10': float((kp_w[idx_QU[0][2][0]] - kp_w[idx_QU[0][0][0]]) / (kp_w[idx_QU[0][1][0]] - kp_w[idx_QU[0][0][0]])),
    'r13/23_DC_W10': float((km_w[idx_DC[0][0][0]] - km_w[idx_DC[0][2][0]]) / (km_w[idx_DC[0][1][0]] - km_w[idx_DC[0][2][0]])),
    'r13/23_EC_W10': float((km_w[idx_EC[0][0]] - km_w[idx_EC[2][0]]) / (km_w[idx_EC[1][0]] - km_w[idx_EC[2][0]])),
}

# M_{4X} adjoint norms (at 5p_A c25=0.535538 and bare)
m4X_set = {r for r in nl.S20_L if d8['places'][r] in (('4', 'X'), ('X', '4'))}
def m4x_mats(c25_val):
    Hm = B_RAW['38'].conj() + c25_val * B_RAW['25'].conj()
    M20_w, M20_b, Mss_w, Mss_b = np.zeros((20,20), np.complex128), np.zeros((20,20)), np.zeros((20,20), np.complex128), np.zeros((20,20))
    L20 = nl.L0_L + nl.LB0_L
    for i, a in enumerate(L20):
        ia = d8['INDEX'][a]
        for j, b in enumerate(L20):
            ib = d8['INDEX'][b]
            if d8['INNER'][ia, ib] != -1: continue
            s = e8.neg(nl.add(a, b))
            if s in m4X_set:
                w = nl.SQRT[nl.mir_of(a, 'max_place')] * nl.SQRT[nl.mir_of(b, 'max_place')]
                cb = nl.eps(a, b) * nl.sgm(s); M20_b[i, j] += cb; M20_w[i, j] += cb * Hm[ia, ib] * w
    for i, j, a, b, s in nl.NEU_M:
        if s in m4X_set:
            ia, ib = d8['INDEX'][a], d8['INDEX'][b]
            w = nl.SQRT[nl.mir_of(a, 'max_place')] * nl.SQRT[nl.mir_of(b, 'max_place')]
            cb = nl.eps(a, b) * nl.sgm(s); Mss_b[i, j] += cb; Mss_w[i, j] += cb * Hm[ia, ib] * w
    return M20_w, Mss_w, M20_b, Mss_b

print("=== BASELINES (5p_A and 4p intrinsic xi_u) ===")
base = {}
for mkey, m1e in [('std', 'std'), ('e18', 1.0 + LAMS[18])]:
    x5, s5, cov5, r5, r4 = fit_jac_5p(m1e)
    base[mkey] = (x5, s5, cov5, r5, r4)
    wp5, wp4 = int(np.argmax(np.abs(r5[2]))), int(np.argmax(np.abs(r4[2])))
    print(f"[{mkey:3s} 5p_A] chi2={r5[0]:.4f} max17={r5[1]:.4f}x wp={NAMES17[wp5]}({r5[2][wp5]:+.2f}s) Mt={mt_pole(r5[8]):.3f} | M2={r5[4]:.4f}+/-{s5[0]:.4f} B={r5[5]:.4f} c25={r5[6]:.5f}+/-{s5[1]:.5f} xiu={r5[7]:.4f}")
    print(f"[{mkey:3s} 4p  ] chi2={r4[0]:.4f} max17={r4[1]:.4f}x wp={NAMES17[wp4]}({r4[2][wp4]:+.2f}s) Mt={mt_pole(r4[8]):.3f} | M2={r4[4]:.4f} B={r4[5]:.4f} c25={r4[6]:.5f} xiu={r4[7]:.5f}")

x5s, _, cov5s, r5s, _ = base['std']
B5, M2_5 = r5s[5], r5s[4]
U_sch5, D_sch5 = r5s[9]
M20w, Mssw, M20b, Mssb = m4x_mats(r5s[6])
B0_5 = B0s['38'] + r5s[6] * B0s['25']; Mss_5 = Msss['38'] + r5s[6] * Msss['25']

def tension_5p(fn_M2_of_B, cov=cov5s, x=x5s):
    B_of = lambda q: LAM38_P6 / q[1]
    res0 = x[0] - fn_M2_of_B(B_of(x))
    g = np.zeros(5)
    for j in range(5):
        h = 1e-6 * max(0.05, abs(x[j])); xp, xm = x.copy(), x.copy(); xp[j] += h; xm[j] -= h
        g[j] = ((xp[0] - fn_M2_of_B(B_of(xp))) - (xm[0] - fn_M2_of_B(B_of(xm)))) / (2.0 * h)
    sig_f = math.sqrt(float(g @ cov @ g))
    return fn_M2_of_B(B_of(x)), res0 / sig_f

# Build candidate list (strictly tower invariants only)
cands = []
for N in (13, 14, 18, 25, 38):
    lnN = LAMS[N]
    cands.append((f"B^lam_{N} (lam={lnN:.6f})", lambda B, e=lnN: B ** e, 'std_e18_N', N))
    cands.append((f"B^(1+lam_{N})", lambda B, e=1.0+lnN: B ** e, 'std_e18', N))
    cands.append((f"D({N})={DIST[N]:.4f}", lambda B, v=DIST[N]: v, 'std_e18', N))
    cands.append((f"sqrt(D({N}))={SQRT[N]:.4f}", lambda B, v=SQRT[N]: v, 'std_e18', N))
    cands.append((f"B^sqrt(D({N}))", lambda B, e=SQRT[N]: B ** e, 'std_e18', N))
cands.append((f"B^sqrt(D18/D13)={SQRT[18]/SQRT[13]:.5f}", lambda B, e=SQRT[18]/SQRT[13]: B ** e, 'std_e18', 18))

mult_invs = [
    ("sqrt(D18)", SQRT[18]), ("sqrt(D18/D13)", SQRT[18]/SQRT[13]), ("D(13)", DIST[13]), ("D(18)", DIST[18]),
    *[(f"1+lam_{N}", 1.0 + LAMS[N]) for N in (13, 18, 25, 38)],
    *[(k, v) for k, v in r_wave.items()],
    ("||U_sch||2/||D_sch||2", float(la.svdvals(U_sch5)[0] / la.svdvals(D_sch5)[0])),
    ("||U_sch||F/||D_sch||F", float(la.norm(U_sch5) / la.norm(D_sch5))),
    ("||M4X_20b||2/||M4X_ssb||2", float(la.svdvals(M20b)[0] / la.svdvals(Mssb)[0])),
    ("||M4X_20w||2/||M4X_ssw||2", float(la.svdvals(M20w)[0] / la.svdvals(Mssw)[0])),
    ("||M4X_20w||F/||M4X_ssw||F", float(la.norm(M20w) / la.norm(Mssw))),
    ("||B0||2/||M4X_20w||2", float(la.svdvals(B0_5)[0] / la.svdvals(M20w)[0])),
    ("||Mss||2/||M4X_ssw||2", float(la.svdvals(Mss_5)[0] / la.svdvals(Mssw)[0])),
]
for nm, kv in mult_invs:
    cands.append((f"{nm}*B (k={kv:.5f})", lambda B, k=kv: k * B, 'std_e18', None))

def dyn_usch_dsch(B, Us, D5_0, D5_8, m1e):
    # Dynamic ||U_sch||_2 / ||D_sch||_2 using 1-step M1 estimate
    M2g = (float(la.svdvals(Us)[0]) / float(la.svdvals(D5_0[:3,3:]@la.pinv(D5_0[3:,3:])@D5_0[3:,:3])[0])) * B
    M1g = (PHI_GOLD**2)*(M2g**2) if m1e == 'std' else M2g**float(m1e)
    D5 = D5_0 + (-1.0/M1g)*D5_8; D5 /= math.sqrt(1.0 + 1.0/(M1g*M1g))
    Ds = D5[:3, 3:] @ la.pinv(D5[3:, 3:]) @ D5[3:, :3]
    return float(la.svdvals(Us)[0] / la.svdvals(Ds)[0]) * B
dyn_usch_dsch._dyn = True
cands.append(("dyn(||Usch||2/||Dsch||2)*B", dyn_usch_dsch, 'std_e18', None))

print(f"\n=== ALL TOWER BRIDGE CANDIDATES vs 5p_A (M2={M2_5:.4f}, B={B5:.4f}, lnM2/lnB={math.log(M2_5)/math.log(B5):.5f}, M2/B={M2_5/B5:.5f}) ===")
shortlist = []
for nm, fn, tag, Ntag in cands:
    m2p, sig_t = tension_5p((lambda B: B * (la.svdvals(U_sch5)[0]/la.svdvals(D_sch5)[0])) if getattr(fn, '_dyn', False) else fn)
    print(f"  {nm:34s}: M2_pred={m2p:9.4f}  5p_tension={sig_t:+8.2f}s")
    if abs(sig_t) < 12.0 or (tag == 'std_e18_N'):
        shortlist.append((nm, fn, tag, Ntag, sig_t))

print("\n=== FULL 17-OBSERVABLE FITS (4p_scale & 3p_scale) FOR CLEAN CANDIDATES ===")
for nm, fn, tag, Ntag, sig_t in shortlist:
    m1_list = [('std', 'std'), ('e18', 1.0 + LAMS[18])]
    if tag == 'std_e18_N' and Ntag != 18:
        m1_list.append((f'e{Ntag}', 1.0 + LAMS[Ntag]))
    for mnm, m1e in m1_list:
        _, r4s = fit_box(lambda p: eval_full(fn, 'free', p[0], p[2], p[3], p[1], m1e),
                         [0.5355, 13.98, -0.5207, 0.3030], [0.2, 4., -1., -1.], [0.9, 30., 1., 1.])
        _, r3s = fit_box(lambda p: eval_full(fn, '4p', p[0], p[1], p[2], 0.0, m1e),
                         [0.5355, -0.5207, 0.3030], [0.2, -1., -1.], [0.9, 1., 1.])
        for kind, rr, dof in [('4p_scale', r4s, 13), ('3p_scale', r3s, 14)]:
            if rr is None:
                print(f"  [{nm:24s} | {mnm:3s} | {kind}] FAILED_EVAL"); continue
            wp = int(np.argmax(np.abs(rr[2])))
            mtp = mt_pole(rr[8]) if rr[0] < 35.0 else float('nan')
            verd = "PASS" if (rr[0] < 12.0 and rr[1] < 1.05 and abs(sig_t) < 2.5) else ("MARG" if rr[0] < 20.0 else "FAIL")
            print(f"  [{nm:24s} | {mnm:3s} | {kind}] {verd:4s} chi2={rr[0]:7.3f} (/{dof}={rr[0]/dof:.3f}) max17={rr[1]:.4f}x wp={NAMES17[wp]}({rr[2][wp]:+.2f}s) Mt={mtp:6.2f} | c25={rr[6]:.5f} B={rr[5]:.4f} M2={rr[4]:.4f} M1={rr[3]:.1f} xiu={rr[7]:.4f}")

print(f"\nDONE in {time.time() - t0:.2f}s")

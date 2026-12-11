"""Run 2075: 17-Observable + Mt Pole + v_H + Koide Audit & 50-Trial +-15% Null Control."""
import os
for _v in ('OMP_NUM_THREADS', 'OPENBLAS_NUM_THREADS', 'MKL_NUM_THREADS', 'VECLIB_MAXIMUM_THREADS', 'NUMEXPR_NUM_THREADS'):
    os.environ[_v] = '1'
import sys, math, time, warnings
sys.dont_write_bytecode = True
warnings.filterwarnings('ignore')
ROOT = os.path.dirname(os.path.dirname(os.path.dirname(os.path.abspath(__file__))))
if ROOT not in sys.path: sys.path.insert(0, ROOT)
import numpy as np, scipy.linalg as la
from scipy.optimize import least_squares
import sims.neu_lib as nl
from sims.run2054.run import NAMES17, Pcp, sym_op, neu_solve_from_basis, eval_from_mats, score17, _run_sm_rge
from sims.run2057.run import MT_POLE, MZ_VAL, VEW_VAL, NUFIT24, SIGMA17_PDG, _run_qcd3_mass, compute_msbar_at_MZ_Mt, get_sm_3L_Mt, _make_tier1_ctx
from sims.run2058.run import PHI_GOLD
from sims.run2059.run import LAM38_P6

t0 = time.time()
d8, R8 = nl.d8, nl.d8['R_ARR']
C18 = np.array(nl.pl.spacetime.cartan(18), float)
ev18, V18 = np.linalg.eig(nl.pl.cox_f(C18, nl.pl.std_ord(18)))
im = int(np.argmax(ev18.real)); lam18 = float(ev18[im].real)
inm = int(np.argmin(np.abs(ev18 - 1.0 / lam18)))
vp, vm = V18[:, im].real, V18[:, inm].real; vm /= float(vp @ C18 @ vm)
dL23 = abs(float(np.array([r for r in nl.S20_L if d8['places'][r] == ('1', '2')], float)[0] @ (C18 @ vm)[:8]))
C13, _, PR13 = nl.ops['pockets'][13]
M13 = (R8 @ (C13 @ PR13)[:8, :8] @ R8.T).real; dM13 = M13 - sym_op(M13).real
idx_DC = np.array([[nl.INDEX[r] for p in Pcp for r in d8['DCc'][c] if d8['places'][r] == p] for c in range(3)])
D_mn = np.abs(np.diag(dM13)[idx_DC]).mean(axis=0); D_step = float(D_mn[0] - D_mn[2])

B0s, Msss, ts = _make_tier1_ctx()
tgt_16, (g1_16, g2_16, g3_16, lam_16, yt_16) = get_sm_3L_Mt(1e16, True)
_, mMt_ref, qinfo = compute_msbar_at_MZ_Mt()
a2_16 = (g2_16**2) / (4.0 * math.pi); d_a2 = (3.0 / 8.0) * a2_16
r_pole_Mt = np.array([0.51099895069, 105.6583755, 1776.93]) / np.array([mMt_ref['e'], mMt_ref['mu'], mMt_ref['tau']])

def make_c25_entry(c25):
    rn = neu_solve_from_basis(B0s, Msss, {'38': 1.0, '25': float(c25)})
    U10, Unu, r21, evn = rn; v0, v8 = U10[:, 0], U10[:, 8]
    U5 = np.tensordot(np.conj(v0), ts['TU'], (0, 0)); L5 = np.tensordot(v0, ts['TL'], (0, 0))
    return (U5[:3,:3], U5[:3,3:5]@la.inv(U5[3:5,3:5])@U5[3:5,:3], L5[:3,:3], L5[:3,3:]@la.pinv(L5[3:,3:])@L5[3:,:3],
            np.tensordot(v0, ts['TD'], (0, 0)), np.tensordot(v8, ts['TD'], (0, 0)), Unu, r21, evn, v0)

C1528, CS3 = 15.0 / 28.0, math.sqrt(3.0) / (2.0 * PHI_GOLD)
CACHE = {C1528: make_c25_entry(C1528), CS3: make_c25_entry(CS3)}

def eval_fast(centry, M1, M2, xiu, c25, au_pi, ad_pi, al_pi, tgt=tgt_16, dck_ref=NUFIT24['d_ckm']):
    U33, Usch, L33, Lsch, D5_0, D5_8, Unu, r21, evn, v0 = centry
    cd = -1.0 / M1; D5 = (D5_0 + cd * D5_8) / math.sqrt(1.0 + cd * cd)
    Dsch = D5[:3, 3:] @ la.pinv(D5[3:, 3:]) @ D5[3:, :3]
    s10 = np.array([1.0 / M1, 1.0 / M2, 1.0])
    sdc = np.array([c25, 1.0, 1.0]) * np.exp(-(math.log(LAM38_P6 / c25) / D_step) * (D_mn - D_mn[0]))
    Uc = (s10[:, None] * s10[None, :]) * (U33 - xiu * np.exp(1j * au_pi * math.pi) * Usch)
    Dc = (s10[:, None] * sdc[None, :]) * (D5[:3, :3] - np.exp(1j * ad_pi * math.pi) * Dsch)
    Lc = s10[:, None] * (L33 - np.exp(1j * al_pi * math.pi) * Lsch)
    _, f16, pr16, dck, dpm = eval_from_mats(Uc, Dc, Lc, Unu, r21, tgt, math.pi)
    m17, f17 = score17(f16, dck, dck_ref)
    dt = math.log(dck / dck_ref) if dck > 5.0 else -5.0 - (5.0 - dck) / 50.0
    pulls = np.append(np.log(np.maximum(pr16 / tgt, 1e-12)) / SIGMA17_PDG[:16], dt / SIGMA17_PDG[16])
    return float(np.sum(pulls**2)), m17, pulls, pr16, f17, dck, dpm, (Uc, Dc, Lc, Unu, evn, v0)

def mt_pole_from_msbar(mt_Mt_GeV):
    as_mt = qinfo['as_Mt']; c_p = 1.0 + (4/3)*(as_mt/math.pi) + 10.90*(as_mt/math.pi)**2 + 107.1*(as_mt/math.pi)**3
    _, _, mt_at_ref = _run_qcd3_mass(as_mt, MT_POLE/c_p + 0.55, 2/3, 1/127.951, MT_POLE/c_p + 0.55, MT_POLE, 6, 40)
    return MT_POLE * (mt_Mt_GeV / mt_at_ref)

def rge_audit(mats):
    Uc, Dc, Lc, Unu, evn, v0 = mats
    kap = Unu.conj() @ np.diag(np.sqrt(np.maximum(0.0, evn * (NUFIT24['dm2_31'] / max(1e-30, evn[2] - evn[0]))))) @ Unu.conj().T
    sc_yt = yt_16 / (la.svd(Uc, compute_uv=False)[0] * math.pi)
    run_dn = lambda sc: _run_sm_rge(g1_16, g2_16, g3_16, Uc*math.pi*sc, Dc*sc, (Lc*sc).conj().T, kap, 1e16, MT_POLE, True, 120, lam_16)
    H = lambda Y: np.sqrt(np.maximum(np.linalg.eigvalsh(0.5 * (Y @ Y.conj().T + (Y @ Y.conj().T).conj().T)), 0.0)) * VEW_VAL * 1e3
    _, _, _, Yu0, Yd0, Ye0, _, _ = run_dn(sc_yt); mL0 = H(Ye0)
    vH_from_tau = (math.sqrt(2.0) * VEW_VAL) * (mMt_ref['tau'] / mL0[2])
    sc = sc_yt * (mMt_ref['tau'] / mL0[2])
    for _ in range(2):
        _, _, _, Yu, Yd, Ye, _, _ = run_dn(sc); sc *= (mMt_ref['tau'] / H(Ye)[2])
    _, _, _, Yu, Yd, Ye, _, _ = run_dn(sc)
    mU, mD, mL = H(Yu), H(Yd), H(Ye)
    mt_pole = mt_pole_from_msbar(mU[2] / 1000.0)
    koide = lambda m: float(np.sum(m) / (np.sum(np.sqrt(m)) ** 2))
    Q_16 = koide(np.sort(la.svdvals(Lc))); Q_Mt = koide(mL); Q_pole = koide(mL * r_pole_Mt)
    p = {'u':mU[0],'c':mU[1],'t':mU[2],'d':mD[0],'s':mD[1],'b':mD[2],'e':mL[0],'mu':mL[1],'tau':mL[2]}
    errs = {k: (p[k]/mMt_ref[k]-1.0)*100.0 for k in p}; wk = max(errs, key=lambda k: abs(errs[k]))
    v0_w = (float(np.sum(np.abs(v0[:3])**2)), float(np.sum(np.abs(v0[3:9])**2)), float(abs(v0[9])**2))
    return mt_pole, (mt_pole/MT_POLE-1.0)*100.0, vH_from_tau, (vH_from_tau/(math.sqrt(2)*VEW_VAL)-1.0)*100.0, Q_16, Q_Mt, Q_pole, f"{wk}({errs[wk]:+.2f}%)", v0_w

def ph_532(Phi, d=d_a2): return -Phi, (0.6 - d) * Phi, (0.4 + d) * Phi
M1_94 = math.exp(9.0 * math.pi / 4.0); M2_94 = M1_94 ** (1.0 / (1.0 + lam18))
c_598 = (59.0 / 8.0) * math.log(PHI_GOLD); M2_598 = math.exp(c_598 * dL23); M1_598 = M2_598 ** (1.0 + lam18)

# Fit 1p, 2p, 5p_A
o1_A = least_squares(lambda p: eval_fast(CACHE[C1528], M1_94, M2_94, 14.0, C1528, *ph_532(p[0]))[2], [25/48], bounds=([0.3],[0.7]), max_nfev=80)
o1_B = least_squares(lambda p: eval_fast(CACHE[C1528], M1_598, M2_598, 14.0, C1528, *ph_532(p[0]))[2], [25/48], bounds=([0.3],[0.7]), max_nfev=80)
o2_MP = least_squares(lambda p: eval_fast(CACHE[C1528], p[0], p[0]**(1/(1+lam18)), 14.0, C1528, *ph_532(p[1]))[2], [M1_94, 25/48], bounds=([800,0.3],[1800,0.7]), max_nfev=100)
o2_Mc = least_squares(lambda p: eval_fast(CACHE[C1528], p[0], math.exp(p[1]*dL23), 14.0, C1528, *ph_532(25/48))[2], [M1_94, c_598], bounds=([800,2.5],[1800,4.5]), max_nfev=100)
o5 = least_squares(lambda p: eval_fast(make_c25_entry(p[2]), (PHI_GOLD**2)*(p[0]**2), p[0], p[1], p[2], p[3], p[4], -p[3]-p[4])[2],
                   [21.1925, 13.9763, 0.53547, -0.52073, 0.30303], bounds=([15,8,0.4,-0.8,0.1],[30,22,0.7,-0.2,0.5]), max_nfev=180)

models = [
    ("0p_M1=e9pi4_15/28", 0, (CACHE[C1528], M1_94, M2_94, 14.0, C1528, *ph_532(25/48))),
    ("0p_c=59/8lnphi_15/28", 0, (CACHE[C1528], M1_598, M2_598, 14.0, C1528, *ph_532(25/48))),
    ("0p_M1=e9pi4_s3/2phi", 0, (CACHE[CS3], M1_94, M2_94, 14.0, CS3, *ph_532(25/48))),
    ("0p_c=59/8lnphi_s3/2phi", 0, (CACHE[CS3], M1_598, M2_598, 14.0, CS3, *ph_532(25/48))),
    ("1p_PhiFree_M1=e9pi4", 1, (CACHE[C1528], M1_94, M2_94, 14.0, C1528, *ph_532(float(o1_A.x[0])))),
    ("1p_PhiFree_c=59/8lnphi", 1, (CACHE[C1528], M1_598, M2_598, 14.0, C1528, *ph_532(float(o1_B.x[0])))),
    ("2p_(M1,Phi4X)_E18", 2, (CACHE[C1528], float(o2_MP.x[0]), float(o2_MP.x[0])**(1/(1+lam18)), 14.0, C1528, *ph_532(float(o2_MP.x[1])))),
    ("2p_(M1,c)_Q13", 2, (CACHE[C1528], float(o2_Mc.x[0]), math.exp(float(o2_Mc.x[1])*dL23), 14.0, C1528, *ph_532(25/48))),
    ("5p_A_baseline", 5, (make_c25_entry(o5.x[2]), (PHI_GOLD**2)*(o5.x[0]**2), o5.x[0], o5.x[1], o5.x[2], o5.x[3], o5.x[4], -o5.x[3]-o5.x[4])),
]

print(f"=== PART 1: 17-Observable + Mt Pole + v_H + Koide Audit (a2_16={a2_16:.6f}, d=3/8*a2={d_a2:.6f}) ===")
real_scores = {}
for nm, k, args in models:
    c2, m17, pulls, pr16, f17, dck, dpm, mats = eval_fast(*args)
    real_scores[nm] = (c2, m17)
    mtp, mt_pct, vH, vH_pct, q16, qmt, qpl, wms, v0w = rge_audit(mats)
    dof = 17 - k; wp = int(np.argmax(np.abs(pulls)))
    print(f"\n[{nm}] k={k} chi2={c2:.3f} (/{dof}={c2/dof:.3f}) max17={m17:.4f} wp={NAMES17[wp]}({pulls[wp]:+.2f}s)")
    print(f"  Mt_pole={mtp:.3f}GeV({mt_pct:+.2f}%) | v_H={vH:.2f}GeV({vH_pct:+.2f}%) | max_m@Mt={wms} | Q_L(16,Mt,pole)=({q16:.5f},{qmt:.5f},{qpl:.5f}) | d_pmns={dpm:.1f}deg")
    print(f"  params: M1={args[1]:.3f} M2={args[2]:.5f}(c={math.log(args[2])/dL23:.5f}) xiu={args[3]:.3f} c25={args[4]:.5f} a/pi=({args[5]:.5f},{args[6]:.5f},{args[7]:.5f}) | v0_w(Pcp,CR,P0)={tuple(round(x,4) for x in v0w)}")
    if nm in ("0p_M1=e9pi4_15/28", "0p_c=59/8lnphi_15/28", "1p_PhiFree_M1=e9pi4", "2p_(M1,Phi4X)_E18", "2p_(M1,c)_Q13", "5p_A_baseline"):
        for i in range(17):
            pv = pr16[i] if i < 16 else dck; tv = tgt_16[i] if i < 16 else NUFIT24['d_ckm']
            print(f"    {NAMES17[i]:6s}: pred={pv:10.5g}  tgt={tv:10.5g}  ratio={f17[i]:.4f}x  pull={pulls[i]:+6.2f}s")

print("\n=== AD-HOC vs DERIVED CONSTANTS AUDIT ===")
print("  DERIVED: E18 Coxeter exp 1+lam18=2.315914; dL23=0.860042; Q13.brk_mean=(8/63)*[4,3,5]; Q25.DC2 c25=15/28; 5=3+2 mirror phase split")
print("  EMPIRICAL/AD-HOC: M1=exp(9*pi/4) (0.0033% spectral hit); c=59/8*ln(phi) (0.0051% hit); xi_u=14; tanb=pi; cd=-1/M1; d=(3/8)*alpha_2(1e16); Phi_4X=25*pi/48")

print("\n=== PART 2: 50-Trial +-15% Scrambled-Universe Null Control (seed=42) ===")
rng = np.random.default_rng(42)
n_trials = 50; res_null = {'0p_M1': [], '0p_c598': [], '2p_MP': [], '2p_Mc': []}
for k in range(n_trials):
    eps = rng.uniform(-0.15, 0.15, size=17); t_u = tgt_16 * (1.0 + eps[:16]); d_u = NUFIT24['d_ckm'] * (1.0 + eps[16])
    r0A = eval_fast(CACHE[C1528], M1_94, M2_94, 14.0, C1528, *ph_532(25/48), t_u, d_u)
    r0B = eval_fast(CACHE[C1528], M1_598, M2_598, 14.0, C1528, *ph_532(25/48), t_u, d_u)
    res_null['0p_M1'].append((r0A[0], r0A[1])); res_null['0p_c598'].append((r0B[0], r0B[1]))
    bMP, bMc = (1e9, 1e9), (1e9, 1e9)
    for st in ([M1_94, 25/48], [float(rng.uniform(950, 1450)), float(rng.uniform(0.40, 0.62))]):
        o = least_squares(lambda p: eval_fast(CACHE[C1528], p[0], p[0]**(1/(1+lam18)), 14.0, C1528, *ph_532(p[1]), t_u, d_u)[2], st, bounds=([700,0.25],[2000,0.75]), max_nfev=45)
        ev = eval_fast(CACHE[C1528], o.x[0], o.x[0]**(1/(1+lam18)), 14.0, C1528, *ph_532(o.x[1]), t_u, d_u)
        if ev[0] < bMP[0]: bMP = (ev[0], ev[1])
    for st in ([M1_94, c_598], [float(rng.uniform(950, 1450)), float(rng.uniform(3.2, 3.9))]):
        o = least_squares(lambda p: eval_fast(CACHE[C1528], p[0], math.exp(p[1]*dL23), 14.0, C1528, *ph_532(25/48), t_u, d_u)[2], st, bounds=([700,2.5],[2000,4.5]), max_nfev=45)
        ev = eval_fast(CACHE[C1528], o.x[0], math.exp(o.x[1]*dL23), 14.0, C1528, *ph_532(25/48), t_u, d_u)
        if ev[0] < bMc[0]: bMc = (ev[0], ev[1])
    res_null['2p_MP'].append(bMP); res_null['2p_Mc'].append(bMc)

for key, rnm in [('0p_M1', '0p_M1=e9pi4_15/28'), ('0p_c598', '0p_c=59/8lnphi_15/28'), ('2p_MP', '2p_(M1,Phi4X)_E18'), ('2p_Mc', '2p_(M1,c)_Q13')]:
    c2s = np.array([x[0] for x in res_null[key]]); m17s = np.array([x[1] for x in res_null[key]])
    rc2, rm17 = real_scores[rnm]; kh_c2 = int(np.sum(c2s <= rc2)); kh_m17 = int(np.sum(m17s <= rm17))
    print(f"  {rnm:24s}: real(chi2={rc2:5.2f}, max17={rm17:.4f}) | null chi2[min={c2s.min():.1f}, p10={np.percentile(c2s,10):.1f}, med={np.median(c2s):.1f}, max={c2s.max():.1f}] | hits(chi2<=real)={kh_c2}/50, hits(m17<=real)={kh_m17}/50 -> {'PASS' if kh_c2==0 and kh_m17==0 else 'FAIL'}")
print(f"\nElapsed: {time.time() - t0:.2f}s")

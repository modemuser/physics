"""Run 2092: Round-Number Hypothesis (B0=10, Phi0=pi/2) + Single Observer Shift."""
import os
for _v in ('OMP_NUM_THREADS', 'OPENBLAS_NUM_THREADS', 'MKL_NUM_THREADS', 'VECLIB_MAXIMUM_THREADS', 'NUMEXPR_NUM_THREADS'):
    os.environ[_v] = '1'
import sys, math, time, warnings
sys.dont_write_bytecode = True; warnings.filterwarnings('ignore')
ROOT = os.path.dirname(os.path.dirname(os.path.dirname(os.path.abspath(__file__))))
if ROOT not in sys.path: sys.path.insert(0, ROOT)
import numpy as np, scipy.linalg as la
from scipy.optimize import least_squares
from scipy.interpolate import CubicSpline
import sims.neu_lib as nl
from sims.run2054.run import NAMES17, P10_ORD, eval_from_mats, neu_solve_from_basis, score17, _run_sm_rge
from sims.run2057.run import MT_POLE, VEW_VAL, NUFIT24, SIGMA17_PDG, _run_qcd3_mass, compute_msbar_at_MZ_Mt, get_sm_3L_Mt, _make_tier1_ctx
from sims.run2058.run import PHI_GOLD
from sims.run2059.run import LAM38_P6

t0 = time.time()
B0s, Msss, ts = _make_tier1_ctx()
tgt16, (g1_16, g2_16, g3_16, lam_16, yt_16) = get_sm_3L_Mt(1e16, True)
_, mMt_ref, qinfo = compute_msbar_at_MZ_Mt()
a1, a2, a3 = g1_16**2 / (4.0 * math.pi), g2_16**2 / (4.0 * math.pi), g3_16**2 / (4.0 * math.pi)
LAM18, LAM25, LAM38 = nl._salem(18), nl._salem(25), nl._salem(38)
r_pole_Mt = np.array([0.51099895069, 105.6583755, 1776.93]) / np.array([mMt_ref['e'], mMt_ref['mu'], mMt_ref['tau']])
as_mt = qinfo['as_Mt']; c_p = 1.0 + (4/3)*(as_mt/math.pi) + 10.90*(as_mt/math.pi)**2 + 107.1*(as_mt/math.pi)**3
_, _, MT_REF = _run_qcd3_mass(as_mt, MT_POLE/c_p + 0.55, 2/3, 1/127.951, MT_POLE/c_p + 0.55, MT_POLE, 6, 40)

def e8_c8_ratio():
    d8 = nl.d8; W, C8 = np.array(d8['W'], float), np.array(d8['C8'], float)
    evW, VW = la.eig(W); Vinv = la.inv(VW)
    angs = np.round(np.abs(np.angle(evW)) / math.pi, 6)
    P_W = {a: sum(np.outer(VW[:, k], Vinv[k, :]) for k in np.where(angs == a)[0]).real for a in np.unique(angs)}
    dc = nl.get_pl(d8['DCc'][0], P10_ORD); lm = nl.get_pl(d8['LM'], P10_ORD)
    p3 = [a for a in P_W if abs(a - 2.0/3.0) < 1e-4][0]; p2 = [a for a in P_W if abs(a - 1.0) < 1e-4][0]
    wd_r = sum(float(np.array(r) @ C8 @ P_W[p3] @ np.array(r)) for r in dc)
    wl_r = sum(float(np.array(r) @ C8 @ P_W[p2] @ np.array(r)) for r in lm)
    return wd_r / (wd_r + wl_r), wl_r / (wd_r + wl_r)
wd_g, wl_g = 3.0 * (a3 + a1 / 15.0), 2.0 * (a2 + 3.0 * a1 / 20.0)
PHASES = {'Gauge-1.389': (wd_g / (wd_g + wl_g), wl_g / (wd_g + wl_g)), 'E8-4:3': e8_c8_ratio()}
COMBOS = [(m1, m2n, m2l, ln) for m1 in ('Std', 'E18') for m2n, m2l in (('lam38', LAM38), ('lam25', LAM25)) for ln in ('Gauge-1.389', 'E8-4:3')]
def eval_pt(B, phi_pi, m1_mode, m2_exp, wd, wl, tgt=tgt16, dck_ref=NUFIT24['d_ckm'], sc3=(1.0, 1.0, 1.0)):
    c25 = LAM38_P6 / float(B); rn = neu_solve_from_basis(B0s, Msss, {'38': 1.0, '25': c25})
    if rn is None: return None
    U10, Unu, r21, evn = rn; v0, v8 = U10[:, 0], U10[:, 8]
    U5 = np.tensordot(np.conj(v0), ts['TU'], (0, 0))
    if abs(la.det(U5[3:5, 3:5])) < 1e-11: return None
    U_sch = U5[:3, 3:5] @ la.inv(U5[3:5, 3:5]) @ U5[3:5, :3]
    xiu = float(la.svdvals(U_sch)[0] / abs(U_sch[2, 2])); M2 = float(B) ** m2_exp
    if not (2.0 < M2 < 200.0): return None
    M1 = (PHI_GOLD**2) * (M2**2) if m1_mode == 'Std' else M2**(1.0 + LAM18)
    vd = v0 + (-1.0 / M1) * v8; vd /= la.norm(vd)
    D5, L5 = np.tensordot(vd, ts['TD'], (0, 0)), np.tensordot(v0, ts['TL'], (0, 0))
    D_sch, L_sch = D5[:3, 3:] @ la.pinv(D5[3:, 3:]) @ D5[3:, :3], L5[:3, 3:] @ la.pinv(L5[3:, 3:]) @ L5[3:, :3]
    s10 = np.array([1.0/M1, 1.0/M2, 1.0]); sdc = np.array([c25, 1.0/B, B])
    Uc = sc3[0] * (s10[:,None]*s10[None,:]) * (U5[:3,:3] - xiu * np.exp(-1j*phi_pi*math.pi) * U_sch)
    Dc = sc3[1] * (s10[:,None]*sdc[None,:]) * (D5[:3,:3] - np.exp(1j*wd*phi_pi*math.pi) * D_sch)
    Lc = sc3[2] * s10[:,None] * (L5[:3,:3] - np.exp(1j*wl*phi_pi*math.pi) * L_sch)
    m16, f16, pr16, dck, dpm = eval_from_mats(Uc, Dc, Lc, Unu, r21, tgt, math.pi)
    if m16 >= 1e8: return None
    m17, f17 = score17(f16, dck, dck_ref)
    dt = math.log(dck / dck_ref) if dck > 5.0 else -5.0 - (5.0 - dck) / 50.0
    pulls = np.append(np.log(np.maximum(pr16 / tgt, 1e-12)) / SIGMA17_PDG[:16], dt / SIGMA17_PDG[16])
    return float(np.sum(pulls**2)), m17, pulls, pr16, f17, dck, dpm, c25, (Uc, Dc, Lc, Unu, evn)

def rge_audit(mats):
    Uc, Dc, Lc, Unu, evn = mats
    kap = Unu.conj() @ np.diag(np.sqrt(np.maximum(0.0, evn * (NUFIT24['dm2_31'] / max(1e-30, evn[2] - evn[0]))))) @ Unu.conj().T
    sc = yt_16 / (la.svd(Uc, compute_uv=False)[0] * math.pi)
    run_dn = lambda s: _run_sm_rge(g1_16, g2_16, g3_16, Uc*math.pi*s, Dc*s, (Lc*s).conj().T, kap, 1e16, MT_POLE, True, 90, lam_16)
    H = lambda Y: np.sqrt(np.maximum(np.linalg.eigvalsh(0.5*(Y@Y.conj().T + (Y@Y.conj().T).conj().T)), 0.0)) * VEW_VAL * 1e3
    _, _, _, _, _, Ye0, _, _ = run_dn(sc); vH = (math.sqrt(2.0) * VEW_VAL) * (mMt_ref['tau'] / H(Ye0)[2])
    sc *= mMt_ref['tau'] / H(Ye0)[2]
    for _ in range(2):
        _, _, _, Yu, _, Ye, _, _ = run_dn(sc); sc *= mMt_ref['tau'] / H(Ye)[2]
    mL = H(Ye) * r_pole_Mt
    return MT_POLE * ((H(Yu)[2]/1000.0) / MT_REF), vH, float(np.sum(mL) / (np.sum(np.sqrt(mL))**2))

def fit1(fn, p0, lo, hi, max_nfev=120):
    opt = least_squares(lambda p: (lambda r: np.ones(17)*50.0 if r is None else r[2])(fn(p)), p0, bounds=(lo, hi), ftol=1e-11, xtol=1e-11, gtol=1e-11, max_nfev=max_nfev)
    return opt.x, fn(opt.x)
print("=== TEST 1: SINGLE OBSERVER TILT (dof=16, exact B0=10, Phi0=pi/2) ===")
laws1 = [('1a_Lorentz', lambda d: (10.0/math.cos(d), 0.5 + d/math.pi, d, math.sin(d))),
         ('1b_Hyperb',  lambda e: (10.0*math.cosh(e), 0.5 + e/math.pi, e, math.tanh(e))),
         ('1c_B13',     lambda e: (10.0*math.cosh(e), 0.5 + math.asin(math.tanh(e))/math.pi, math.asin(math.tanh(e)), math.tanh(e)))]
lor_winners = []
for lname, map_fn in laws1:
    print(f"\n--- {lname} ---\n{'Combo':<23s} | {'chi2':>7s} {'c2/16':>6s} {'max17':>7s} {'worst':<15s} | {'ang_rad':>9s} {'ang_deg':>8s} {'v_obs':>8s} {'B':>8s} {'c25':>8s} | {'Mt_pole':>7s} {'v_H':>6s} {'QL_pole':>8s}")
    for m1, m2n, m2l, ph in COMBOS:
        wd, wl = PHASES[ph]; tag = f"{m1}/{m2n}/{ph}"
        x, r = fit1(lambda p: (lambda B, pp, *_: eval_pt(B, pp, m1, m2l, wd, wl))(*map_fn(p[0])), [0.065], [-0.45], [0.45])
        B, pp, ang_r, v_obs = map_fn(x[0]); chi2, m17, pulls, pr16, f17, dck, dpm, c25, mats = r
        mtp, vH, qpl = rge_audit(mats); wp = int(np.argmax(np.abs(pulls)))
        print(f"{tag:<23s} | {chi2:7.4f} {chi2/16:6.4f} {m17:7.4f} {NAMES17[wp]}({pulls[wp]:+.2f}s) | {ang_r:+9.6f} {math.degrees(ang_r):+8.4f} {v_obs:+8.6f} {B:8.5f} {c25:8.6f} | {mtp:7.3f} {vH:6.2f} {qpl:8.6f}")
        if lname == '1a_Lorentz': lor_winners.append((chi2, m17, tag, m1, m2l, ph, x[0], r, B, pp, ang_r, v_obs, mtp, vH, qpl))
lor_winners.sort(key=lambda z: z[0])
print("\n=== TOP 2 LORENTZ 1p WINNERS: FULL 17-OBSERVABLE PULL TABLES ===")
for chi2, m17, tag, m1, m2l, ph, d_opt, r, B, pp, ang_r, v_obs, mtp, vH, qpl in lor_winners[:2]:
    _, _, pulls, pr16, f17, dck, dpm, c25, _ = r
    print(f"\n[{tag}] chi2={chi2:.4f} (chi2/16={chi2/16:.4f}), max17={m17:.4f}x, delta={ang_r:+.6f} rad ({math.degrees(ang_r):+.4f} deg), v_obs={v_obs:+.6f}, B={B:.5f}, c25={c25:.6f}, Mt={mtp:.3f}, vH={vH:.2f}, QL={qpl:.6f}, d_pmns={dpm:.2f} deg")
    for i in range(17):
        pv, tv = (pr16[i], tgt16[i]) if i < 16 else (dck, NUFIT24['d_ckm'])
        print(f"  {NAMES17[i]:6s}: pred={pv:10.5g}  tgt={tv:10.5g}  ratio={f17[i]:.4f}x  pull={pulls[i]:+6.2f}s")

print("\n=== TEST 2: OBSERVER HEIGHT mu_obs IN log10(mu) in [15.5, 16.5] (B0=10, Phi0=pi/2) ===")
lm_grid = np.linspace(15.5, 16.5, 17)
tgts_grid = np.array([get_sm_3L_Mt(10.0**lm, True)[0] for lm in lm_grid])
tgt_cs = CubicSpline(lm_grid, tgts_grid, axis=0)
print(f"{'Combo':<23s} | {'1p_mu_c2':>8s} {'m17':>6s} {'log10mu':>7s} {'worst_1p':<15s} | {'2p_c2':>7s} {'m17':>6s} {'delta_deg':>9s} {'log10mu':>7s} {'exact_c2':>8s} {'worst_2p'}")
for m1, m2n, m2l, ph in COMBOS:
    wd, wl = PHASES[ph]; tag = f"{m1}/{m2n}/{ph}"
    x_m, r_m = fit1(lambda p: eval_pt(10.0, 0.5, m1, m2l, wd, wl, tgt=tgt_cs(p[0])), [16.0], [15.5], [16.5], 80)
    r_m_ex = eval_pt(10.0, 0.5, m1, m2l, wd, wl, tgt=get_sm_3L_Mt(10.0**x_m[0], True)[0])
    wp_m = int(np.argmax(np.abs(r_m_ex[2])))
    x_2, r_2 = fit1(lambda p: eval_pt(10.0/math.cos(p[0]), 0.5+p[0]/math.pi, m1, m2l, wd, wl, tgt=tgt_cs(p[1])), [0.065, 16.0], [-0.45, 15.5], [0.45, 16.5], 120)
    r_2_ex = eval_pt(10.0/math.cos(x_2[0]), 0.5+x_2[0]/math.pi, m1, m2l, wd, wl, tgt=get_sm_3L_Mt(10.0**x_2[1], True)[0])
    wp_2 = int(np.argmax(np.abs(r_2_ex[2])))
    print(f"{tag:<23s} | {r_m_ex[0]:8.2f} {r_m_ex[1]:6.3f} {x_m[0]:7.4f} {NAMES17[wp_m]}({r_m_ex[2][wp_m]:+.1f}s) | {r_2[0]:7.3f} {r_2_ex[1]:6.4f} {math.degrees(x_2[0]):+9.4f} {x_2[1]:7.4f} {r_2_ex[0]:8.4f} {NAMES17[wp_2]}({r_2_ex[2][wp_2]:+.2f}s)")

print("\n=== TEST 3: DIRECT MERCATOR MODEM BOOST u_obs IN PART 3a (B=10, Phi=pi/2 fixed) ===")
u0 = 0.15; f0 = (1.0 - u0)/(1.0 + u0)
print(f"Algebraic check (u_L(+)u_obs, u_R(-)u_obs): modem ratio = ((1-u)/(1+u))^2 = {f0**2:.6f}; uniform across U,D,L cancels identically.")
r0_ref = eval_pt(10.0, 0.5, 'Std', LAM38, *PHASES['Gauge-1.389'])
r0_uni = eval_pt(10.0, 0.5, 'Std', LAM38, *PHASES['Gauge-1.389'], sc3=(f0**2, f0**2, f0**2))
print(f"Uniform chiral check on Std/lam38/Gauge: chi2(u=0)={r0_ref[0]:.6f}, chi2(u=0.15)={r0_uni[0]:.6f}, |diff|={abs(r0_ref[0]-r0_uni[0]):.2e}")
print(f"{'Combo':<23s} | {'0p_B10_c2':>9s} | {'QL_asym_c2':>10s} {'u_obs':>7s} | {'LepOnly_c2':>10s} {'u_obs':>7s} | {'UpOnly_c2':>10s} {'u_obs':>7s}")
for m1, m2n, m2l, ph in COMBOS:
    wd, wl = PHASES[ph]; tag = f"{m1}/{m2n}/{ph}"
    r0 = eval_pt(10.0, 0.5, m1, m2l, wd, wl)
    sc_fn = lambda u: (1.0 - u) / (1.0 + u)
    x_qa, r_qa = fit1(lambda p: eval_pt(10.0, 0.5, m1, m2l, wd, wl, sc3=(sc_fn(p[0]), sc_fn(p[0]), 1.0/sc_fn(p[0]))), [0.0], [-0.9], [0.9], 60)
    x_lo, r_lo = fit1(lambda p: eval_pt(10.0, 0.5, m1, m2l, wd, wl, sc3=(1.0, 1.0, sc_fn(p[0]))), [0.0], [-0.9], [0.9], 60)
    x_uo, r_uo = fit1(lambda p: eval_pt(10.0, 0.5, m1, m2l, wd, wl, sc3=(sc_fn(p[0]), 1.0, 1.0)), [0.0], [-0.9], [0.9], 60)
    print(f"{tag:<23s} | {r0[0]:9.2f} | {r_qa[0]:10.2f} {x_qa[0]:+7.4f} | {r_lo[0]:10.2f} {x_lo[0]:+7.4f} | {r_uo[0]:10.2f} {x_uo[0]:+7.4f}")

print("\n=== TEST 4: 50-TRIAL +-15% SCRAMBLED-UNIVERSE NULL CONTROL (seed=42, max_nfev=30, dof=16) ===")
t_n0 = time.time(); rng = np.random.default_rng(42); top2 = lor_winners[:2]
null_res = {z[2]: [] for z in top2}
for _ in range(50):
    eps = rng.uniform(-0.15, 0.15, size=17)
    t_u, d_u = tgt16 * (1.0 + eps[:16]), NUFIT24['d_ckm'] * (1.0 + eps[16])
    for _, _, tag, m1, m2l, ph, d_opt, *_ in top2:
        wd, wl = PHASES[ph]
        _, rn = fit1(lambda p: eval_pt(10.0/math.cos(p[0]), 0.5+p[0]/math.pi, m1, m2l, wd, wl, t_u, d_u), [d_opt], [-0.45], [0.45], 30)
        null_res[tag].append((rn[0], rn[1]))
for rc2, rm17, tag, *_ in top2:
    c2s = np.array([z[0] for z in null_res[tag]]); m17s = np.array([z[1] for z in null_res[tag]])
    print(f"  {tag:<23s}: real(chi2={rc2:.4f}, m17={rm17:.4f}) | null chi2[min={c2s.min():.2f}, p10={np.percentile(c2s,10):.2f}, med={np.median(c2s):.2f}, max={c2s.max():.2f}] | hits(c2<=real)={int(np.sum(c2s<=rc2))}/50, hits(m17<=real)={int(np.sum(m17s<=rm17))}/50")
print(f"\nNull elapsed: {time.time()-t_n0:.2f}s | Total elapsed: {time.time()-t0:.2f}s")

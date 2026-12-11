"""Run 2090: Simultaneous 2-Parameter (dof=15) Unification of xi_u, B-Scale, and One-Angle Phase."""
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
from sims.run2054.run import NAMES17, P10_ORD, Pc, P0, neu_solve_from_basis, eval_from_mats, score17, _run_sm_rge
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

def e8_c8_ratio():
    d8 = nl.d8; W, C8 = np.array(d8['W'], float), np.array(d8['C8'], float)
    evW, VW = la.eig(W); Vinv = la.inv(VW)
    angs = np.round(np.abs(np.angle(evW)) / math.pi, 6)
    P_W = {a: sum(np.outer(VW[:, k], Vinv[k, :]) for k in np.where(angs == a)[0]).real for a in np.unique(angs)}
    dc = nl.get_pl(d8['DCc'][0], P10_ORD); lm = nl.get_pl(d8['LM'], P10_ORD)
    p3 = [a for a in P_W if abs(a - 2.0 / 3.0) < 1e-4][0]
    p2 = [a for a in P_W if abs(a - 1.0) < 1e-4][0]
    wd_r = sum(float(np.array(r) @ C8 @ P_W[p3] @ np.array(r)) for r in dc)
    wl_r = sum(float(np.array(r) @ C8 @ P_W[p2] @ np.array(r)) for r in lm)
    return wd_r, wl_r

wd_g, wl_g = 3.0 * (a3 + a1 / 15.0), 2.0 * (a2 + 3.0 * a1 / 20.0)
wd_e, wl_e = e8_c8_ratio()
PHASES = {
    'Gauge-1.389': (wd_g / (wd_g + wl_g), wl_g / (wd_g + wl_g)),
    'E8-4:3':      (wd_e / (wd_e + wl_e), wl_e / (wd_e + wl_e)),
}

def eval_2p(c25, phi_pi, m1_mode, m2_exp, wd, wl, tgt=tgt16, dck_ref=NUFIT24['d_ckm']):
    rn = neu_solve_from_basis(B0s, Msss, {'38': 1.0, '25': float(c25)})
    if rn is None: return None
    U10, Unu, r21, evn = rn; v0, v8 = U10[:, 0], U10[:, 8]
    U5 = np.tensordot(np.conj(v0), ts['TU'], (0, 0))
    if abs(la.det(U5[3:5, 3:5])) < 1e-11: return None
    U_sch = U5[:3, 3:5] @ la.inv(U5[3:5, 3:5]) @ U5[3:5, :3]
    xiu = float(la.svdvals(U_sch)[0] / abs(U_sch[2, 2]))
    B = LAM38_P6 / float(c25)
    M2 = B ** m2_exp
    if not (2.0 < M2 < 200.0): return None
    M1 = (PHI_GOLD ** 2) * (M2 ** 2) if m1_mode == 'Std' else M2 ** (1.0 + LAM18)
    vd = v0 + (-1.0 / M1) * v8; vd /= la.norm(vd)
    D5, L5 = np.tensordot(vd, ts['TD'], (0, 0)), np.tensordot(v0, ts['TL'], (0, 0))
    D_sch = D5[:3, 3:] @ la.pinv(D5[3:, 3:]) @ D5[3:, :3]
    L_sch = L5[:3, 3:] @ la.pinv(L5[3:, 3:]) @ L5[3:, :3]
    s10 = np.array([1.0 / M1, 1.0 / M2, 1.0]); sdc = np.array([c25, 1.0 / B, B])
    au_pi, ad_pi, al_pi = -phi_pi, wd * phi_pi, wl * phi_pi
    Uc = (s10[:, None] * s10[None, :]) * (U5[:3, :3] - xiu * np.exp(1j * au_pi * math.pi) * U_sch)
    Dc = (s10[:, None] * sdc[None, :]) * (D5[:3, :3] - np.exp(1j * ad_pi * math.pi) * D_sch)
    Lc = s10[:, None] * (L5[:3, :3] - np.exp(1j * al_pi * math.pi) * L_sch)
    m16, f16, pr16, dck, dpm = eval_from_mats(Uc, Dc, Lc, Unu, r21, tgt, math.pi)
    if m16 >= 1e8: return None
    m17, f17 = score17(f16, dck, dck_ref)
    dt = math.log(dck / dck_ref) if dck > 5.0 else -5.0 - (5.0 - dck) / 50.0
    pulls = np.append(np.log(np.maximum(pr16 / tgt, 1e-12)) / SIGMA17_PDG[:16], dt / SIGMA17_PDG[16])
    return float(np.sum(pulls ** 2)), m17, pulls, pr16, f17, dck, dpm, B, M2, M1, xiu, (Uc, Dc, Lc, Unu, evn)

def rge_audit(mats):
    Uc, Dc, Lc, Unu, evn = mats
    kap = Unu.conj() @ np.diag(np.sqrt(np.maximum(0.0, evn * (NUFIT24['dm2_31'] / max(1e-30, evn[2] - evn[0]))))) @ Unu.conj().T
    sc_yt = yt_16 / (la.svd(Uc, compute_uv=False)[0] * math.pi)
    run_dn = lambda sc: _run_sm_rge(g1_16, g2_16, g3_16, Uc*math.pi*sc, Dc*sc, (Lc*sc).conj().T, kap, 1e16, MT_POLE, True, 120, lam_16)
    H = lambda Y: np.sqrt(np.maximum(np.linalg.eigvalsh(0.5 * (Y @ Y.conj().T + (Y @ Y.conj().T).conj().T)), 0.0)) * VEW_VAL * 1e3
    _, _, _, _, _, Ye0, _, _ = run_dn(sc_yt)
    vH = (math.sqrt(2.0) * VEW_VAL) * (mMt_ref['tau'] / H(Ye0)[2])
    sc = sc_yt * (mMt_ref['tau'] / H(Ye0)[2])
    for _ in range(2):
        _, _, _, _, _, Ye, _, _ = run_dn(sc); sc *= (mMt_ref['tau'] / H(Ye)[2])
    _, _, _, Yu, _, Ye, _, _ = run_dn(sc)
    as_mt = qinfo['as_Mt']; c_p = 1.0 + (4/3)*(as_mt/math.pi) + 10.90*(as_mt/math.pi)**2 + 107.1*(as_mt/math.pi)**3
    _, _, mt_ref = _run_qcd3_mass(as_mt, MT_POLE/c_p + 0.55, 2/3, 1/127.951, MT_POLE/c_p + 0.55, MT_POLE, 6, 40)
    mt_pole = MT_POLE * ((H(Yu)[2] / 1000.0) / mt_ref)
    mL = H(Ye) * r_pole_Mt
    Q_pole = float(np.sum(mL) / (np.sum(np.sqrt(mL)) ** 2))
    return mt_pole, vH, Q_pole

def fit_2p(m1_mode, m2_exp, wd, wl, p0=(0.535, 0.52), max_nfev=250, tgt=tgt16, dck_ref=NUFIT24['d_ckm']):
    opt = least_squares(lambda p: (lambda r: np.ones(17)*50.0 if r is None else r[2])(eval_2p(p[0], p[1], m1_mode, m2_exp, wd, wl, tgt, dck_ref)),
                        p0, bounds=([0.25, 0.15], [0.85, 0.95]), ftol=1e-11, xtol=1e-11, gtol=1e-11, max_nfev=max_nfev)
    return opt.x, eval_2p(opt.x[0], opt.x[1], m1_mode, m2_exp, wd, wl, tgt, dck_ref)

print("=== SETUP CONSTANTS ===")
print(f"LAM38={LAM38:.8f}, LAM25={LAM25:.8f}, LAM18={LAM18:.8f}, 1+LAM18={1+LAM18:.8f}, LAM38^6={LAM38_P6:.8f}")
for nm, (wd, wl) in PHASES.items():
    print(f"Phase {nm:12s}: wd={wd:.6f}, wl={wl:.6f}, wd/wl={wd/wl:.6f}")

print("\n=== MAIN 2-PARAMETER MODELS (dof = 15, M2 = B^lam38) ===")
main_specs = [('Std', 'Gauge-1.389'), ('E18', 'Gauge-1.389'), ('Std', 'E8-4:3'), ('E18', 'E8-4:3')]
results = []
for m1_mode, ph_name in main_specs:
    wd, wl = PHASES[ph_name]
    x, r = fit_2p(m1_mode, LAM38, wd, wl)
    chi2, m17, pulls, pr16, f17, dck, dpm, B, M2, M1, xiu, mats = r
    mtp, vH, qpl = rge_audit(mats)
    wp = int(np.argmax(np.abs(pulls)))
    tag = f"2p({m1_mode}, {ph_name})"
    results.append((chi2, m17, tag, m1_mode, ph_name, x))
    print(f"\n[{tag}] chi2={chi2:.4f}, chi2/15={chi2/15:.4f}, max17={m17:.4f}x, worst={NAMES17[wp]}({pulls[wp]:+.2f}s)")
    print(f"  Mt_pole={mtp:.3f} GeV ({(mtp/MT_POLE-1)*100:+.2f}%), v_H={vH:.2f} GeV ({(vH/(math.sqrt(2)*VEW_VAL)-1)*100:+.2f}%), Q_L(pole)={qpl:.6f}")
    print(f"  c25={x[0]:.6f}, B={B:.5f}, M2={M2:.5f}, M1={M1:.3f}, xi_u={xiu:.5f}, Phi/pi={x[1]:.6f} ({x[1]*180:.3f} deg)")
    for i in range(17):
        pv = pr16[i] if i < 16 else dck; tv = tgt16[i] if i < 16 else NUFIT24['d_ckm']
        print(f"  {NAMES17[i]:6s}: pred={pv:10.5g}  tgt={tv:10.5g}  ratio={f17[i]:.4f}x  pull={pulls[i]:+6.2f}s")

print("\n=== LAM25 VARIANTS (M2 = B^lam25, dof = 15) ===")
for m1_mode, ph_name in main_specs:
    wd, wl = PHASES[ph_name]
    x, r = fit_2p(m1_mode, LAM25, wd, wl)
    chi2, m17, pulls, _, _, _, _, B, M2, M1, xiu, mats = r
    mtp, vH, qpl = rge_audit(mats); wp = int(np.argmax(np.abs(pulls)))
    print(f"  2p_lam25({m1_mode:3s}, {ph_name:11s}): chi2={chi2:6.3f} (/15={chi2/15:.3f}) max17={m17:.4f}x wp={NAMES17[wp]}({pulls[wp]:+.2f}s) Mt={mtp:.2f} vH={vH:.2f} QL={qpl:.5f} | c25={x[0]:.5f} B={B:.3f} M2={M2:.4f} M1={M1:.1f} xiu={xiu:.4f} Phi/pi={x[1]:.5f}({x[1]*180:.2f}d)")

print("\n=== 50-TRIAL +-15% SCRAMBLED-UNIVERSE NULL CONTROL (seed=42, max_nfev=35) ===")
results.sort(key=lambda t: t[0])
top2 = results[:2]
t_null0 = time.time()
rng = np.random.default_rng(42)
null_data = {t[2]: [] for t in top2}
for _ in range(50):
    eps = rng.uniform(-0.15, 0.15, size=17)
    t_u = tgt16 * (1.0 + eps[:16]); d_u = NUFIT24['d_ckm'] * (1.0 + eps[16])
    for rc2, rm17, tag, m1_mode, ph_name, x0 in top2:
        wd, wl = PHASES[ph_name]
        _, rn = fit_2p(m1_mode, LAM38, wd, wl, p0=x0, max_nfev=35, tgt=t_u, dck_ref=d_u)
        null_data[tag].append((rn[0], rn[1]))
for rc2, rm17, tag, *_ in top2:
    c2s = np.array([z[0] for z in null_data[tag]]); m17s = np.array([z[1] for z in null_data[tag]])
    hc, hm = int(np.sum(c2s <= rc2)), int(np.sum(m17s <= rm17))
    print(f"  {tag:24s}: real(chi2={rc2:.3f}, m17={rm17:.4f}) | null chi2[min={c2s.min():.2f}, p10={np.percentile(c2s,10):.2f}, med={np.median(c2s):.2f}, max={c2s.max():.2f}] | hits(chi2<=real)={hc}/50, hits(m17<=real)={hm}/50")
print(f"\nNull elapsed: {time.time()-t_null0:.2f}s | Total elapsed: {time.time()-t0:.2f}s")

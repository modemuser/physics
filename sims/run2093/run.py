"""Run 2093: Zero-Parameter (dof=17) Gauge-Tilt Audit, Null Control, and PDG/Scale Sensitivity."""
import os
for _v in ('OMP_NUM_THREADS', 'OPENBLAS_NUM_THREADS', 'MKL_NUM_THREADS', 'VECLIB_MAXIMUM_THREADS', 'NUMEXPR_NUM_THREADS'):
    os.environ[_v] = '1'
import sys, math, time, warnings
sys.dont_write_bytecode = True; warnings.filterwarnings('ignore')
ROOT = os.path.dirname(os.path.dirname(os.path.dirname(os.path.abspath(__file__))))
if ROOT not in sys.path: sys.path.insert(0, ROOT)
import numpy as np, scipy.linalg as la
import sims.neu_lib as nl
from sims.run2054.run import NAMES17, P10_ORD, eval_from_mats, neu_solve_from_basis, score17, _run_sm_rge, _ckm_pdg, _extract_tgt
from sims.run2057.run import MT_POLE, MZ_VAL, VEW_VAL, NUFIT24, SIGMA17_PDG, _run_qcd3_mass, compute_msbar_at_MZ_Mt, get_sm_3L_Mt, _make_tier1_ctx
from sims.run2058.run import PHI_GOLD
from sims.run2059.run import LAM38_P6

t0 = time.time()
B0s, Msss, ts = _make_tier1_ctx()
LAM18, LAM38 = nl._salem(18), nl._salem(38)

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
E8_PH = e8_c8_ratio()

def sm_3L_shifted(mu=1e16, as_MZ=0.1180, mt_pole=MT_POLE):
    ae_MZ = 1.0 / 127.951
    as_mb5, ae_mb, _ = _run_qcd3_mass(as_MZ, 1.0, 0.0, ae_MZ, MZ_VAL, 4.183, 5)
    as_mb4 = as_mb5 * (1.0 - (11.0 / 72.0) * (as_mb5 / math.pi)**2)
    as_2GeV, ae_2, _ = _run_qcd3_mass(as_mb4, 1.0, 0.0, ae_mb, 4.183, 2.0, 4)
    as_mc, ae_mc, _ = _run_qcd3_mass(as_mb4, 1.0, 0.0, ae_mb, 4.183, 1.273, 4)
    _, _, mu_mb = _run_qcd3_mass(as_2GeV, 0.00216, 2/3, ae_2, 2.0, 4.183, 4)
    _, _, md_mb = _run_qcd3_mass(as_2GeV, 0.00470, -1/3, ae_2, 2.0, 4.183, 4)
    _, _, ms_mb = _run_qcd3_mass(as_2GeV, 0.0935, -1/3, ae_2, 2.0, 4.183, 4)
    _, _, mc_mb = _run_qcd3_mass(as_mc, 1.273, 2/3, ae_mc, 1.273, 4.183, 4)
    mMt = {qn: _run_qcd3_mass(as_mb5, m_mb, qe, ae_mb, 4.183, mt_pole, 5)[2] * 1000.0
           for qn, m_mb, qe in [('u', mu_mb, 2/3), ('c', mc_mb, 2/3), ('d', md_mb, -1/3), ('s', ms_mb, -1/3), ('b', 4.183, -1/3)]}
    as_mt = _run_qcd3_mass(as_MZ, 1.0, 0.0, ae_MZ, MZ_VAL, mt_pole, 5)[0]
    a_pi = as_mt / math.pi
    c_pole = 1.0 + (4/3)*a_pi + 10.90*(a_pi**2) + 107.1*(a_pi**3)
    mt_mt = mt_pole / c_pole + 0.55
    _, _, mt_at_Mt = _run_qcd3_mass(as_mt, mt_mt, 2/3, ae_MZ, mt_mt, mt_pole, 6)
    mMt['t'] = mt_at_Mt * 1000.0
    for ln, ml_mz in [('e', 0.48657), ('mu', 102.718), ('tau', 1746.24)]:
        mMt[ln] = _run_qcd3_mass(as_mt, ml_mz/1000.0, -1.0, ae_MZ, MZ_VAL, mt_pole, 5)[2] * 1000.0
    V0 = _ckm_pdg(NUFIT24['Vus'], NUFIT24['Vcb'], NUFIT24['Vub'], math.radians(65.55))
    U0 = _ckm_pdg(math.sqrt(NUFIT24['s2_12']*(1-0.02203)), math.sqrt(0.561*(1-0.02203)), math.sqrt(0.02203), -math.pi/2)
    g1_MZ = math.sqrt(5/3) * math.sqrt(4*math.pi / (127.951 * (1 - 0.23129)))
    g2_MZ = math.sqrt(4*math.pi / (127.951 * 0.23129)); g3_MZ = math.sqrt(4*math.pi * as_MZ)
    Yu0 = np.diag([mMt['u'], mMt['c'], mMt['t']]) / (VEW_VAL * 1000.0)
    Yd0 = V0 @ (np.diag([mMt['d'], mMt['s'], mMt['b']]) / (VEW_VAL * 1000.0))
    Ye0 = np.diag([mMt['e'], mMt['mu'], mMt['tau']]) / (VEW_VAL * 1000.0)
    kap0 = U0.conj() @ np.diag([0.001, math.sqrt(1e-6+NUFIT24['dm2_21']), math.sqrt(1e-6+NUFIT24['dm2_31'])]) @ U0.conj().T
    g1_Mt, g2_Mt, *_ = _run_sm_rge(g1_MZ, g2_MZ, g3_MZ, Yu0, Yd0, Ye0, kap0, MZ_VAL, mt_pole, True, 60, 0.1260)
    g3_Mt = math.sqrt(4*math.pi * as_mt)
    g1, g2, g3, Yu, Yd, Ye, kap, lam = _run_sm_rge(g1_Mt, g2_Mt, g3_Mt, Yu0, Yd0, Ye0, kap0, mt_pole, mu, True, 240, 0.1260)
    return _extract_tgt(Yu, Yd, Ye, kap, VEW_VAL, VEW_VAL), (g1, g2, g3, lam, float(la.svd(Yu, compute_uv=False)[0])), mMt, as_mt, mt_at_Mt

def eval_0p(delta, m1_mode, ph_mode, g_tup, tgt, dck_ref=NUFIT24['d_ckm']):
    g1, g2, g3 = g_tup[:3]
    a1, a2, a3 = g1**2/(4*math.pi), g2**2/(4*math.pi), g3**2/(4*math.pi)
    if ph_mode == 'Gauge-1.389':
        wd_g, wl_g = 3.0*(a3 + a1/15.0), 2.0*(a2 + 3.0*a1/20.0); wd, wl = wd_g/(wd_g+wl_g), wl_g/(wd_g+wl_g)
    else:
        wd, wl = E8_PH
    B = 10.0 / math.cos(delta); phi_pi = 0.5 + delta / math.pi; c25 = LAM38_P6 / B
    rn = neu_solve_from_basis(B0s, Msss, {'38': 1.0, '25': c25})
    U10, Unu, r21, evn = rn; v0, v8 = U10[:, 0], U10[:, 8]
    U5 = np.tensordot(np.conj(v0), ts['TU'], (0, 0))
    U_sch = U5[:3, 3:5] @ la.inv(U5[3:5, 3:5]) @ U5[3:5, :3]
    xiu = float(la.svdvals(U_sch)[0] / abs(U_sch[2, 2])); M2 = B ** LAM38
    M1 = (PHI_GOLD**2)*(M2**2) if m1_mode == 'Std' else M2**(1.0 + LAM18)
    vd = v0 + (-1.0/M1)*v8; vd /= la.norm(vd)
    D5, L5 = np.tensordot(vd, ts['TD'], (0, 0)), np.tensordot(v0, ts['TL'], (0, 0))
    D_sch, L_sch = D5[:3, 3:] @ la.pinv(D5[3:, 3:]) @ D5[3:, :3], L5[:3, 3:] @ la.pinv(L5[3:, 3:]) @ L5[3:, :3]
    s10 = np.array([1.0/M1, 1.0/M2, 1.0]); sdc = np.array([c25, 1.0/B, B])
    Uc = (s10[:,None]*s10[None,:]) * (U5[:3,:3] - xiu * np.exp(-1j*phi_pi*math.pi) * U_sch)
    Dc = (s10[:,None]*sdc[None,:]) * (D5[:3,:3] - np.exp(1j*wd*phi_pi*math.pi) * D_sch)
    Lc = s10[:,None] * (L5[:3,:3] - np.exp(1j*wl*phi_pi*math.pi) * L_sch)
    m16, f16, pr16, dck, dpm = eval_from_mats(Uc, Dc, Lc, Unu, r21, tgt, math.pi)
    m17, f17 = score17(f16, dck, dck_ref)
    dt = math.log(dck / dck_ref) if dck > 5.0 else -5.0 - (5.0 - dck)/50.0
    pulls = np.append(np.log(np.maximum(pr16 / tgt, 1e-12)) / SIGMA17_PDG[:16], dt / SIGMA17_PDG[16])
    return float(np.sum(pulls**2)), m17, pulls, pr16, f17, dck, dpm, B, c25, (Uc, Dc, Lc, Unu, evn)

def rge_audit(mats, g_tup, mMt, mt_ref, mu=1e16, mt_pole=MT_POLE):
    g1, g2, g3, lam, yt = g_tup; Uc, Dc, Lc, Unu, evn = mats
    r_pole = np.array([0.51099895069, 105.6583755, 1776.93]) / np.array([mMt['e'], mMt['mu'], mMt['tau']])
    kap = Unu.conj() @ np.diag(np.sqrt(np.maximum(0.0, evn*(NUFIT24['dm2_31']/max(1e-30, evn[2]-evn[0]))))) @ Unu.conj().T
    sc = yt / (la.svd(Uc, compute_uv=False)[0] * math.pi)
    run_dn = lambda s: _run_sm_rge(g1, g2, g3, Uc*math.pi*s, Dc*s, (Lc*s).conj().T, kap, mu, mt_pole, True, 90, lam)
    H = lambda Y: np.sqrt(np.maximum(np.linalg.eigvalsh(0.5*(Y@Y.conj().T + (Y@Y.conj().T).conj().T)), 0.0)) * VEW_VAL * 1e3
    _, _, _, _, _, Ye0, _, _ = run_dn(sc); vH = (math.sqrt(2.0)*VEW_VAL) * (mMt['tau']/H(Ye0)[2])
    sc *= mMt['tau'] / H(Ye0)[2]
    for _ in range(2):
        _, _, _, Yu, _, Ye, _, _ = run_dn(sc); sc *= mMt['tau'] / H(Ye)[2]
    mL = H(Ye) * r_pole
    return mt_pole * ((H(Yu)[2]/1000.0) / mt_ref), vH, float(np.sum(mL) / (np.sum(np.sqrt(mL))**2))

tgt16, g16, mMt16, as_mt16, mt_ref16 = sm_3L_shifted(1e16, 0.1180, MT_POLE)
tgt_ref, g_ref = get_sm_3L_Mt(1e16, True)
assert np.max(np.abs(tgt16 - tgt_ref)) < 1e-12 and np.max(np.abs(np.array(g16) - np.array(g_ref))) < 1e-12
g1_16, g2_16, g3_16 = g16[:3]
a1_16, a2_16, a3_16 = g1_16**2/(4*math.pi), g2_16**2/(4*math.pi), g3_16**2/(4*math.pi)
print("=== TASK 1: ZERO-PARAMETER (dof=17) GAUGE-TILT AUDIT AT 10^16 GeV ===")
print(f"g_i(1e16): g1={g1_16:.8f}, g2={g2_16:.8f}, g3={g3_16:.8f}")
print(f"a_i(1e16): a1={a1_16:.8f}, a2={a2_16:.8f}, a3={a3_16:.8f}, 1/a_i=({1/a1_16:.4f}, {1/a2_16:.4f}, {1/a3_16:.4f})")

DELTAS = [
    ('pi*a3',           lambda a1,a2,a3: math.pi*a3),
    ('pi*a2',           lambda a1,a2,a3: math.pi*a2),
    ('pi*sqrt(a2*a3)',  lambda a1,a2,a3: math.pi*math.sqrt(a2*a3)),
    ('pi*(a2+a3)/2',    lambda a1,a2,a3: math.pi*(a2+a3)/2.0),
    ('pi*a1 [ctrl]',    lambda a1,a2,a3: math.pi*a1),
]
rows = []
print(f"\n{'Delta Law':<16s} {'Model':<16s} | {'chi2':>8s} {'c2/17':>6s} {'max17':>7s} {'worst':<15s} | {'Mt_pole':>7s} {'v_H':>6s} {'QL_pole':>8s} {'d_deg':>7s} {'B':>8s}")
for dname, dfn in DELTAS:
    dval = dfn(a1_16, a2_16, a3_16)
    for m1m in ('Std', 'E18'):
        for phm in ('Gauge-1.389', 'E8-4:3'):
            res = eval_0p(dval, m1m, phm, g16, tgt16)
            chi2, m17, pulls, pr16, f17, dck, dpm, B, c25, mats = res
            mtp, vH, qpl = rge_audit(mats, g16, mMt16, mt_ref16)
            wp = int(np.argmax(np.abs(pulls))); tag = f"{m1m}/{phm}"
            print(f"{dname:<16s} {tag:<16s} | {chi2:8.4f} {chi2/17:6.4f} {m17:7.4f} {NAMES17[wp]}({pulls[wp]:+.2f}s) | {mtp:7.3f} {vH:6.2f} {qpl:8.6f} {math.degrees(dval):7.4f} {B:8.5f}")
            rows.append((chi2, m17, dname, tag, m1m, phm, dval, res, mtp, vH, qpl))

rows.sort(key=lambda r: r[0])
print("\n=== TOP 2 ZERO-PARAMETER WINNERS: FULL 17-OBSERVABLE PULL TABLES ===")
for chi2, m17, dname, tag, m1m, phm, dval, res, mtp, vH, qpl in rows[:2]:
    _, _, pulls, pr16, f17, dck, dpm, B, c25, _ = res
    print(f"\n[{dname} | {tag}] chi2={chi2:.4f} (chi2/17={chi2/17:.4f}), max17={m17:.4f}x, delta={dval:.6f} rad ({math.degrees(dval):.4f} deg), B={B:.5f}, c25={c25:.6f}, Mt={mtp:.3f}, vH={vH:.2f}, QL={qpl:.6f}, d_pmns={dpm:.2f} deg")
    for i in range(17):
        pv, tv = (pr16[i], tgt16[i]) if i < 16 else (dck, NUFIT24['d_ckm'])
        print(f"  {NAMES17[i]:6s}: pred={pv:10.5g}  tgt={tv:10.5g}  ratio={f17[i]:.4f}x  pull={pulls[i]:+6.2f}s")

print("\n=== TASK 2: 50-TRIAL +-15% SCRAMBLED-UNIVERSE NULL CONTROL (seed=42, 0p pure eval) ===")
t_n0 = time.time(); rng = np.random.default_rng(42)
null_specs = [('pi*a3', math.pi*a3_16), ('pi*(a2+a3)/2', math.pi*(a2_16+a3_16)/2.0)]
eps_all = rng.uniform(-0.15, 0.15, size=(50, 17))
for dname, dval in null_specs:
    rc2, rm17, *_ = eval_0p(dval, 'Std', 'Gauge-1.389', g16, tgt16)
    out_n = [eval_0p(dval, 'Std', 'Gauge-1.389', g16, tgt16*(1+eps[:16]), NUFIT24['d_ckm']*(1+eps[16]))[:2] for eps in eps_all]
    c2s, m17s = np.array([z[0] for z in out_n]), np.array([z[1] for z in out_n])
    print(f"  0p(Std,lam38,Gauge-1.389,{dname:<13s}): real(chi2={rc2:.4f}, m17={rm17:.4f}) | null chi2[min={c2s.min():.2f}, p10={np.percentile(c2s,10):.2f}, med={np.median(c2s):.2f}, max={c2s.max():.2f}] | hits(chi2<=real)={int(np.sum(c2s<=rc2))}/50, hits(m17<=real)={int(np.sum(m17s<=rm17))}/50")
print(f"  Null elapsed: {time.time()-t_n0:.3f}s")

print("\n=== TASK 3: SCALE (mu) & PDG +-1sigma INPUT SENSITIVITY ON 0p (Std/lam38/Gauge-1.389 & E18/lam38/Gauge-1.389) ===")
def show_sens(label, mu, as_mz, mt_p):
    tg, gt, mM, _, mtr = sm_3L_shifted(mu, as_mz, mt_p)
    a1, a2, a3 = [g**2/(4*math.pi) for g in gt[:3]]
    vals = []
    for m1m in ('Std', 'E18'):
        for dn, dv in (('pi*a3', math.pi*a3), ('pi*(a2+a3)/2', math.pi*(a2+a3)/2.0)):
            r = eval_0p(dv, m1m, 'Gauge-1.389', gt, tg)
            vals.append(f"{m1m}/{dn}={r[0]:.4f}(m17={r[1]:.4f})")
    print(f"  {label:<24s} | " + " | ".join(vals))

for lmu in (15.90, 15.95, 16.00, 16.05, 16.10):
    show_sens(f"mu=10^{lmu:.2f} GeV", 10.0**lmu, 0.1180, MT_POLE)
print("  --- PDG +-1sigma shifts at mu=1e16 ---")
for lbl, as_mz, mtp in [("baseline (0.1180,172.57)", 0.1180, MT_POLE),
                       ("as_MZ - 0.0009 (0.1171)", 0.1171, MT_POLE), ("as_MZ + 0.0009 (0.1189)", 0.1189, MT_POLE),
                       ("Mt - 0.30 GeV (172.27)",  0.1180, MT_POLE-0.30), ("Mt + 0.30 GeV (172.87)",  0.1180, MT_POLE+0.30)]:
    show_sens(lbl, 1e16, as_mz, mtp)
print(f"\nTotal elapsed: {time.time()-t0:.2f}s")

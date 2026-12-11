"""Run 2094: delta = pi*alpha anatomy, Std vs E18 M1 mechanism, T38^6/(10,6) counts, and 0p ledger."""
import os
for _v in ('OMP_NUM_THREADS', 'OPENBLAS_NUM_THREADS', 'MKL_NUM_THREADS', 'VECLIB_MAXIMUM_THREADS', 'NUMEXPR_NUM_THREADS'):
    os.environ[_v] = '1'
import sys, math, cmath, time, warnings
from collections import Counter
sys.dont_write_bytecode = True; warnings.filterwarnings('ignore')
ROOT = os.path.dirname(os.path.dirname(os.path.dirname(os.path.abspath(__file__))))
if ROOT not in sys.path: sys.path.insert(0, ROOT)
import numpy as np, scipy.linalg as la
from scipy.optimize import least_squares
import sims.neu_lib as nl
from sims.run2054.run import NAMES17, P0, Pcp, CROSS, eval_from_mats, neu_solve_from_basis, score17
from sims.run2057.run import NUFIT24, SIGMA17_PDG, get_sm_3L_Mt, _make_tier1_ctx
from sims.run2058.run import PHI_GOLD
from sims.run2059.run import LAM38, LAM38_P6

t0 = time.time()
B0s, Msss, ts = _make_tier1_ctx()
tgt16, (g1_16, g2_16, g3_16, lam_16, yt_16) = get_sm_3L_Mt(1e16, True)
a1, a2, a3 = g1_16**2 / (4.0 * math.pi), g2_16**2 / (4.0 * math.pi), g3_16**2 / (4.0 * math.pi)
gY_16 = math.sqrt(3.0 / 5.0) * g1_16; aY = 0.6 * a1
wd_g, wl_g = 3.0 * (a3 + a1 / 15.0), 2.0 * (a2 + 3.0 * a1 / 20.0)
WD, WL = wd_g / (wd_g + wl_g), wl_g / (wd_g + wl_g)
LAM18 = nl._salem(18)

def eval_pt(B, phi_pi, m1_mode='Std', p_m1=None):
    c25 = LAM38_P6 / float(B); rn = neu_solve_from_basis(B0s, Msss, {'38': 1.0, '25': c25})
    U10, Unu, r21, _ = rn; v0, v8 = U10[:, 0], U10[:, 8]
    U5 = np.tensordot(np.conj(v0), ts['TU'], (0, 0))
    U_sch = U5[:3, 3:5] @ la.inv(U5[3:5, 3:5]) @ U5[3:5, :3]
    xiu = float(la.svdvals(U_sch)[0] / abs(U_sch[2, 2])); M2 = float(B) ** LAM38
    M1 = (PHI_GOLD**2)*(M2**2) if m1_mode == 'Std' else (M2**(1.0+LAM18) if m1_mode == 'E18' else M2**float(p_m1))
    vd = v0 + (-1.0 / M1) * v8; vd /= la.norm(vd)
    D5, L5 = np.tensordot(vd, ts['TD'], (0, 0)), np.tensordot(v0, ts['TL'], (0, 0))
    D_sch, L_sch = D5[:3, 3:] @ la.pinv(D5[3:, 3:]) @ D5[3:, :3], L5[:3, 3:] @ la.pinv(L5[3:, 3:]) @ L5[3:, :3]
    s10, sdc = np.array([1.0/M1, 1.0/M2, 1.0]), np.array([c25, 1.0/B, B])
    Uc = (s10[:,None]*s10[None,:]) * (U5[:3,:3] - xiu * np.exp(-1j*phi_pi*math.pi) * U_sch)
    Dc = (s10[:,None]*sdc[None,:]) * (D5[:3,:3] - np.exp(1j*WD*phi_pi*math.pi) * D_sch)
    Lc = s10[:,None] * (L5[:3,:3] - np.exp(1j*WL*phi_pi*math.pi) * L_sch)
    _, f16, pr16, dck, _ = eval_from_mats(Uc, Dc, Lc, Unu, r21, tgt16, math.pi)
    m17, _ = score17(f16, dck, NUFIT24['d_ckm'])
    dt = math.log(dck / NUFIT24['d_ckm'])
    pulls = np.append(np.log(np.maximum(pr16 / tgt16, 1e-12)) / SIGMA17_PDG[:16], dt / SIGMA17_PDG[16])
    return float(np.sum(pulls**2)), m17, pulls, pr16, dck, M1, M2

print("=== 1. DELTA = g^2/4 = pi*alpha & 10*(i - tan delta) ANATOMY (10^16 GeV) ===")
print(f"SM 10^16: g1(GUT)={g1_16:.6f} (gY={gY_16:.6f}), g2={g2_16:.6f}, g3={g3_16:.6f}")
print(f"pi*alpha: pi*a1={math.pi*a1:.6f}, pi*aY={math.pi*aY:.6f}, pi*a2={math.pi*a2:.6f}, pi*a3={math.pi*a3:.6f}, (g2^2+g3^2)/8={0.125*(g2_16**2+g3_16**2):.6f}")
opt_std = least_squares(lambda p: eval_pt(10.0/math.cos(p[0]), 0.5+p[0]/math.pi, 'Std')[2], [0.065], bounds=([-0.45],[0.45]), ftol=1e-12, xtol=1e-12, gtol=1e-12)
d_opt = float(opt_std.x[0]); r_std = eval_pt(10.0/math.cos(d_opt), 0.5+d_opt/math.pi, 'Std')
h = 1e-5; p_p = eval_pt(10.0/math.cos(d_opt+h), 0.5+(d_opt+h)/math.pi, 'Std'); p_m = eval_pt(10.0/math.cos(d_opt-h), 0.5+(d_opt-h)/math.pi, 'Std')
sig_gn = 1.0 / float(la.norm((p_p[2] - p_m[2]) / (2*h))); sig_curv = 1.0 / math.sqrt(0.5 * (p_p[0] - 2*r_std[0] + p_m[0]) / (h*h))
print(f"1p Std fit: delta={d_opt:+.6f} +/- {sig_gn:.6f} (curv {sig_curv:.6f}) rad = {math.degrees(d_opt):+.4f} deg | chi2={r_std[0]:.4f}")
for nm, dv in [('pi*a3', math.pi*a3), ('pi*a2', math.pi*a2), ('(g2^2+g3^2)/8', 0.125*(g2_16**2+g3_16**2)), ('pi*a1(GUT)', math.pi*a1), ('pi*aY', math.pi*aY), ('0 (0p B0=10)', 0.0)]:
    r0 = eval_pt(10.0/math.cos(dv), 0.5+dv/math.pi, 'Std'); wp = int(np.argmax(np.abs(r0[2])))
    print(f"  {nm:<15s}: val={dv:.6f}, diff={(d_opt-dv)/sig_gn:+7.3f}s | 0p chi2={r0[0]:8.4f}, max17={r0[1]:.4f}, worst={NAMES17[wp]}({r0[2][wp]:+.2f}s)")
z_c = 10.0 * (1j - math.tan(d_opt))
print(f"Complex check 10*(i-tan d): |z|-10/cos(d)={abs(z_c)-10/math.cos(d_opt):.2e}, arg(z)-(pi/2+d)={cmath.phase(z_c)-(0.5*math.pi+d_opt):.2e}")
for nm, dv in [('d_opt', d_opt), ('pi*a3', math.pi*a3)]:
    b_sec, b_q, b_ch = 10.0/math.cos(dv), 10.0*(1.0 + 0.5*dv*dv), 10.0*math.cosh(dv)
    c_sec, c_q, c_ch = [eval_pt(b, 0.5+dv/math.pi, 'Std')[0] for b in (b_sec, b_q, b_ch)]
    print(f"  O(d^4) @ {nm:<5s}: sec={b_sec:.8f}(c2={c_sec:.4f}), 1+d2/2={b_q:.8f}(dB={b_q-b_sec:+.2e},c2={c_q:.4f}), cosh={b_ch:.8f}(dB={b_ch-b_sec:+.2e},c2={c_ch:.4f})")

print("\n=== 2A. STD (phi^2 M2^2) VS E18 (M2^(1+lam18)) MECHANISM ===")
opt_e18 = least_squares(lambda p: eval_pt(10.0/math.cos(p[0]), 0.5+p[0]/math.pi, 'E18')[2], [0.066], ftol=1e-12, xtol=1e-12, gtol=1e-12)
d_e18 = float(opt_e18.x[0]); r_e18 = eval_pt(10.0/math.cos(d_e18), 0.5+d_e18/math.pi, 'E18')
opt_2p = least_squares(lambda p: eval_pt(10.0/math.cos(p[0]), 0.5+p[0]/math.pi, 'pm1', p[1])[2], [d_opt, 2.315], ftol=1e-12, xtol=1e-12, gtol=1e-12)
r_2p = eval_pt(10.0/math.cos(opt_2p.x[0]), 0.5+opt_2p.x[0]/math.pi, 'pm1', opt_2p.x[1])
r_e18_at_std = eval_pt(10.0/math.cos(d_opt), 0.5+d_opt/math.pi, 'E18')
p_std = math.log(r_std[5]) / math.log(r_std[6])
print(f"Std 1p: M2={r_std[6]:.5f}, M1={r_std[5]:.3f}, lnM1/lnM2=2+2ln(phi)/ln(M2)={p_std:.6f}, chi2={r_std[0]:.4f}, max17={r_std[1]:.4f}")
print(f"E18 1p: M2={r_e18[6]:.5f}, M1={r_e18[5]:.3f}, lnM1/lnM2=1+lam18         ={1+LAM18:.6f}, chi2={r_e18[0]:.4f}, max17={r_e18[1]:.4f}")
print(f"2p free: delta={opt_2p.x[0]:+.6f}, lnM1/lnM2={opt_2p.x[1]:.6f}, chi2={r_2p[0]:.4f} (diff from Std={opt_2p.x[1]-p_std:+.6f}, from E18={opt_2p.x[1]-(1+LAM18):+.6f})")
dp = (1+LAM18) - p_std
print(f"Fixed-delta shift (p_M1 +{dp:.6f}, dM1/M1={r_e18_at_std[5]/r_std[5]-1:+.4%}): chi2 {r_std[0]:.4f}->{r_e18_at_std[0]:.4f}")
for idx in [4, 1, 0, 8, 5, 6]:
    print(f"  {NAMES17[idx]:<6s}: Std={r_std[2][idx]:+6.2f}s | E18@d_std={r_e18_at_std[2][idx]:+6.2f}s | E18_1p={r_e18[2][idx]:+6.2f}s | d(pull)/dp_M1={(r_e18_at_std[2][idx]-r_std[2][idx])/dp:+7.1f}s")
d8 = nl.d8; m_map = {d8['places'][r]: np.array(r, float) for r in nl.S20_L}
m12, m23, m13 = m_map[('1','2')], m_map[('2','3')], m_map[('1','3')]
for N in (17, 18, 19):
    CN = np.array(nl.pl.spacetime.cartan(N), float); TN = nl.pl.cox_f(CN, nl.pl.std_ord(N))
    ev, V = np.linalg.eig(TN); im = int(np.argmax(ev.real)); lamN = float(ev[im].real)
    inm = int(np.argmin(np.abs(ev - 1.0/lamN))); vp, vm = V[:, im].real, V[:, inm].real
    vm /= float(vp @ CN @ vm); kmN, kpN = (CN @ vp)[:8], (CN @ vm)[:8]
    rN = least_squares(lambda p: eval_pt(10.0/math.cos(p[0]), 0.5+p[0]/math.pi, 'pm1', 1+lamN)[2], [0.068], ftol=1e-11, xtol=1e-11)
    rr = eval_pt(10.0/math.cos(rN.x[0]), 0.5+rN.x[0]/math.pi, 'pm1', 1+lamN)
    print(f"  E{N}: lam={lamN:.6f}, 1+lam={1+lamN:.6f} | km(m13)/km(m23)={float(m13@kmN)/float(m23@kmN):.6f} | kp(m13)/kp(m12)={float(m13@kpN)/float(m12@kpN):.6f} | 1p chi2={rr[0]:6.2f}, mu/e={rr[2][4]:+.2f}s")

print("\n=== 2B. T38^6, W^5/W^6, AND (6 gluons, 6 CROSS, 10 L0) ===")
C38, T38, PR38 = nl.ops['pockets'][38]; T38_6 = np.linalg.matrix_power(T38, 6)
for nm, M, cyc_n in [('T38', T38, 30), ('T38^6', T38_6, 5)]:
    ev = np.linalg.eigvals(M); uc = [e for e in ev if abs(abs(e)-1) < 1e-6]
    n_cyc = sum(abs(e**cyc_n - 1) < 1e-6 for e in uc)
    print(f"{nm:<5s}: real=({max(ev.real):.6f}, {min(ev.real):.6f}), |S^1|={len(uc)} ({n_cyc} exact Phi_{cyc_n} + {len(uc)-n_cyc} Salem S^1)")
W = d8['W']; W5 = np.linalg.matrix_power(W, 5); W6 = np.linalg.matrix_power(W, 6)
def orb_counts(M, subset):
    seen, lens, closed = set(), [], True; sset = set(subset)
    for r in subset:
        if r in seen: continue
        cur, k = r, 0
        while cur not in seen:
            seen.add(cur); cur = tuple(int(round(x)) for x in (M @ np.array(cur, float))); k += 1
            if cur not in sset: closed = False
        lens.append(k)
    return dict(sorted(Counter(lens).items())), closed
gluons = [r for r in d8['ROOTS'] if d8['TL'][r].kind == 'gluon']
L0_all = [nl.L0[p] for p in nl.PAIRS] + [nl.LB0[p] for p in nl.PAIRS]
L0_cr = [nl.L0[p] for p in CROSS] + [nl.LB0[p] for p in CROSS]
print(f"Counts: |gluons|={len(gluons)}, |CROSS|={len(CROSS)} ({len(L0_cr)} L0+LB0), |L0_pairs|={len(nl.PAIRS)} ({len(L0_all)}), |Pcp|={len(Pcp)}, |P0|={len([P0])}")
for nm, sub in [('all240', d8['ROOTS']), ('gluons(6)', gluons), ('L0+LB0(20)', L0_all), ('CROSS(12)', L0_cr)]:
    print(f"  {nm:<10s}: W={orb_counts(W,sub)}, W^5={orb_counts(W5,sub)}, W^6={orb_counts(W6,sub)}")
kp, km = nl.ops['kp'], nl.ops['km']
for nm, idxs in [('gluons(6)', [nl.INDEX[r] for r in gluons]), ('CROSS_L0(6)', [nl.INDEX[nl.L0[p]] for p in CROSS]),
                 ('Pcp_L0(3)', [nl.INDEX[nl.L0[p]] for p in Pcp]), ('P0_L0(1)', [nl.INDEX[nl.L0[P0]]])]:
    e38 = np.zeros((len(idxs), 38)); e38[:, :8] = d8['R_ARR'][idxs]
    print(f"  {nm:<11s}: mean|kp|={np.mean(np.abs(kp[idxs])):.5f}, mean|km|={np.mean(np.abs(km[idxs])):.5f}, ||T38e||={np.mean(la.norm(e38@T38.T,axis=1)):.4f}, ||T38^6e||={np.mean(la.norm(e38@T38_6.T,axis=1)):.4f}")

print("\n=== 3. HONEST PUT-IN VS PROVEN LEDGER FOR 0p EQUATION ===")
for cat, desc in [
    ("(a) PROVEN (src/python/physics/spine)", "E8 240 roots, C8, eps0/sgm0, std_ord(8) W^30=I; tick_frame {1,2,3,4,X} + P0={4,X} -> U5,D5,L5,B0,Mss"),
    ("(a) PROVEN (src/python/physics/spine)", "Pcp 3-gen chiral split, Q_K8inv=H38, Q25+iQ25J25=H25, W^10 Z3-symmetrizer, lam38 Salem root"),
    ("(a) PROVEN (src/python/physics/spine)", "Type-I seesaw G20i -> v0=U10[:,0], v8=U10[:,8], Unu, r21; Schur U_sch,D_sch,L_sch; xiu=||U_sch||_2/|U_sch[2,2]|"),
    ("(a) PROVEN (SM input)",   "3-loop QCD + 2-loop SM RGE running from 10^16 GeV to MZ/Mt (get_sm_3L_Mt) -> g1,g2,g3, targets"),
    ("(b) STRUCTURAL LAW (unproven)", "B0 = 10, Phi0 = pi/2  [combined z = 10*(i - tan delta) = (10/cos delta)*exp(i*(pi/2+delta))]"),
    ("(b) STRUCTURAL LAW (unproven)", "delta = pi*alpha_3 = g3^2/4 = +0.069781 (vs delta_1p = +0.069490 +/- 0.001881, -0.154 sigma)"),
    ("(b) STRUCTURAL LAW (unproven)", "B * c25 = lam38^6; M2 = B^lam38; s10=(1/M1,1/M2,1), sdc=(c25,1/B,B); c_d = -1/M1"),
    ("(b) STRUCTURAL LAW (unproven)", "M1 = phi^2 * M2^2 (Std) [vs M2^(1+lam18) in E18]; tan(beta) = pi; gauge phase weights (wd,wl)"),
    ("(c) FREE PARAMETERS",           "0 fitted parameters (once delta = pi*alpha_3 is fixed at 10^16 GeV)"),
]:
    print(f"  {cat:<30s} | {desc}")
print(f"\nElapsed: {time.time()-t0:.2f}s")

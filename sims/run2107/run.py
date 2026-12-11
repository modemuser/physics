"""Run 2107: Item 3A — E8 cubic selection rule, universal v_H, and Stage-2 (-1/3, +1/8) origin."""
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
from physics import e8
from sims.run2054.run import P0, Pc, Pcp, P10_ORD, NAMES17, B_RAW, H_UP_ALL, H_DN_ALL, build_tensors_c0, neu_solve_from_basis, eval_from_mats, score17
from sims.run2057.run import NUFIT24, SIGMA17_PDG, _make_tier1_ctx
from sims.run2058.run import PHI_GOLD
from scripts.verify_0p_mass_identity import load_sm_1e16_boundary

t0 = time.time()
B0s, Msss, ts = _make_tier1_ctx()
tgt16, g16, _, _ = load_sm_1e16_boundary(1e16, 0.1180, 172.57)
g1, g2, g3 = g16[:3]
a1, a2, a3 = g1**2 / (4 * math.pi), g2**2 / (4 * math.pi), g3**2 / (4 * math.pi)
delta = (g2**2 + g3**2) / 8.0
wd, wl = 3.0 * (a3 + a1 / 15.0), 2.0 * (a2 + 3.0 * a1 / 20.0)
WD, WL = wd / (wd + wl), wl / (wd + wl)
B, Phi = 10.0 / math.cos(delta), math.pi / 2.0 + delta
LAM38 = nl._salem(38)
RHO = (0.5 + math.sqrt(23.0 / 108.0))**(1/3) + (0.5 - math.sqrt(23.0 / 108.0))**(1/3)
for _ in range(4): RHO -= (RHO**3 - RHO - 1.0) / (3.0 * RHO**2 - 1.0)

print("=== PRE-RUN PREDICTIONS ===")
print("P1: v_0 sits >90% in Pcp where TU[:3,:3] has nonzero INNER=-1 entries & TD[:3,:3] is absent except P0, lifting U/D ~34x; v_8 reverses this.")
print("P2: Universal v_H = norm(v_0 - v_8/M1) in U+D+L shifts chi2 by <0.5 vs D-only baseline at both lam38 and rho (max17 < 1.03x).")
print("P3: Gram-Schmidt ratios on active/Schur roots match (-1/3, +1/8) within ~10%, and 1-sigma rho fits enclose (-1/3, +1/8).")

def make_ctx(lam):
    c25 = (lam**6) / B
    U10, Unu, r21, _ = neu_solve_from_basis(B0s, Msss, {'38': 1.0, '25': c25})
    M2 = B**lam; M1 = (PHI_GOLD**2) * (M2**2)
    return U10[:, 0], U10[:, 8], Unu, r21, c25, M2, M1

def eval_cfg(ctx, TU, TD, TL, u_mode='0', d_mode='H', l_mode='0'):
    v0, v8, Unu, r21, c25, M2, M1 = ctx
    vH = (v0 - (1.0 / M1) * v8); vH /= la.norm(vH)
    pick = lambda m: vH if m == 'H' else v0
    U5 = np.tensordot(np.conj(pick(u_mode)), TU, (0, 0))
    D5 = np.tensordot(pick(d_mode), TD, (0, 0)); L5 = np.tensordot(pick(l_mode), TL, (0, 0))
    U_sch = U5[:3, 3:5] @ la.inv(U5[3:5, 3:5]) @ U5[3:5, :3]
    xi_u = float(la.svdvals(U_sch)[0] / abs(U_sch[2, 2]))
    D_sch = D5[:3, 3:] @ la.pinv(D5[3:, 3:]) @ D5[3:, :3]; L_sch = L5[:3, 3:] @ la.pinv(L5[3:, 3:]) @ L5[3:, :3]
    s10, sdc = np.array([1.0/M1, 1.0/M2, 1.0]), np.array([c25, 1.0/B, B])
    Uc = (s10[:, None] * s10[None, :]) * (U5[:3, :3] - xi_u * np.exp(-1j * Phi) * U_sch)
    Dc = (s10[:, None] * sdc[None, :]) * (D5[:3, :3] - np.exp(1j * WD * Phi) * D_sch)
    Lc = s10[:, None] * (L5[:3, :3] - np.exp(1j * WL * Phi) * L_sch)
    _, f16, pr16, dck, _ = eval_from_mats(Uc, Dc, Lc, Unu, r21, tgt16, math.pi)
    m17, _ = score17(f16, dck, NUFIT24['d_ckm'])
    dt = math.log(dck / NUFIT24['d_ckm']) if dck > 5.0 else -5.0 - (5.0 - dck) / 50.0
    pulls = np.append(np.log(np.maximum(pr16 / tgt16, 1e-12)) / SIGMA17_PDG[:16], dt / SIGMA17_PDG[16])
    return float(np.sum(pulls**2)), m17, pulls, float(np.sum(pulls[12:16]**2)), (Uc, Dc, Lc, U5, U_sch)

print("\n=== TEST 1: E8 CUBIC SELECTION RULE ACROSS 10 PAIRS ===")
ctx_l = make_ctx(LAM38); v0, v8, _, _, c25_l, M2_l, M1_l = ctx_l
qu5 = nl.get_pl(nl.d8['QUc'][0], Pc + list(P0)); uc5 = nl.get_pl(nl.d8['UCc'][0], Pc + list(P0))
qd5 = nl.get_pl(nl.d8['QDc'][0], Pc + list(P0)); dc10 = nl.get_pl(nl.d8['DCc'][0], P10_ORD)
ec5 = nl.get_pl(nl.d8['EC'], Pc + list(P0)); lm10 = nl.get_pl(nl.d8['LM'], P10_ORD)
cnt_in = lambda r, c, H: sum(1 for a in r for b in c if nl.INNER[nl.INDEX[a], nl.INDEX[b]] == -1 and e8.neg(nl.add(a, b)) == H)
print(" k | pair       | grp | |v0|^2  | |v8|^2  | TU3(n)   | TU_all  | TD3(n)   | TD_all  | TL3(n)   | TL_all")
for k, pr in enumerate(nl.PAIRS):
    grp = 'Pcp' if pr in Pcp else ('P0' if pr == P0 else 'CR')
    nu, nd, nlc = cnt_in(qu5[:3], uc5[:3], nl.LB0[pr]), cnt_in(qd5[:3], dc10[:3], nl.L0[pr]), cnt_in(ec5[:3], lm10[:3], nl.L0[pr])
    print(f"{k:2d} | {str(pr):10s} | {grp:3s} | {abs(v0[k])**2:7.5f} | {abs(v8[k])**2:7.5f} | "
          f"{la.norm(ts['TU'][k,:3,:3]):5.2f}({nu}) | {la.norm(ts['TU'][k]):7.3f} | "
          f"{la.norm(ts['TD'][k,:3,:3]):5.2f}({nd}) | {la.norm(ts['TD'][k]):7.3f} | "
          f"{la.norm(ts['TL'][k,:3,:3]):5.2f}({nlc}) | {la.norm(ts['TL'][k]):7.3f}")

vH_l = (v0 - v8 / M1_l); vH_l /= la.norm(vH_l)
U3_0, U3_8 = np.tensordot(np.conj(v0), ts['TU'], (0,0))[:3,:3], np.tensordot(np.conj(v8), ts['TU'], (0,0))[:3,:3]
D3_0, D3_8, D3_H = np.tensordot(v0, ts['TD'], (0,0))[:3,:3], np.tensordot(v8, ts['TD'], (0,0))[:3,:3], np.tensordot(vH_l, ts['TD'], (0,0))[:3,:3]
L3_0, L3_8 = np.tensordot(v0, ts['TL'], (0,0))[:3,:3], np.tensordot(v8, ts['TL'], (0,0))[:3,:3]
print(f"Pre-Stage-3 3x3: ||U3(v0*)||={la.norm(U3_0):.5f}, ||D3(v0)||={la.norm(D3_0):.5f} (U/D={la.norm(U3_0)/la.norm(D3_0):.3f}x), ||D3(vH)||={la.norm(D3_H):.5f} (U/D_H={la.norm(U3_0)/la.norm(D3_H):.3f}x), ||L3(v0)||={la.norm(L3_0):.5f}")
print(f"v8/v0 (pre-St3): U3={la.norm(U3_8)/la.norm(U3_0):.4f}, D3={la.norm(D3_8)/la.norm(D3_0):.4f}, L3={la.norm(L3_8)/la.norm(L3_0):.4f}")
_, _, _, _, (Uc0, Dc0, Lc0, _, _) = eval_cfg(ctx_l, ts['TU'], ts['TD'], ts['TL'], '0', '0', '0')
_, _, _, _, (UcH, DcH, LcH, _, _) = eval_cfg(ctx_l, ts['TU'], ts['TD'], ts['TL'], 'H', 'H', 'H')
s10, sdc = np.array([1.0/M1_l, 1.0/M2_l, 1.0]), np.array([c25_l, 1.0/B, B])
def st3_mat(v, sec):
    M5 = np.tensordot(np.conj(v) if sec=='U' else v, ts['T'+sec], (0, 0))
    M_sch = M5[:3, 3:] @ la.pinv(M5[3:, 3:]) @ M5[3:, :3]
    if sec == 'U':
        xi = float(la.svdvals(M_sch)[0] / abs(M_sch[2, 2])) if abs(M_sch[2,2]) > 1e-12 else 0.0
        return (s10[:,None]*s10[None,:]) * (M5[:3,:3] - xi * np.exp(-1j*Phi) * M_sch)
    return ((s10[:,None]*sdc[None,:]) if sec=='D' else s10[:,None]) * (M5[:3,:3] - np.exp(1j*(WD if sec=='D' else WL)*Phi) * M_sch)
Uc8, Dc8, Lc8 = st3_mat(v8, 'U'), st3_mat(v8, 'D'), st3_mat(v8, 'L')
print(f"Post-Stage-3 (v0): ||Uc||={la.norm(Uc0):.5f}, ||Dc||={la.norm(Dc0):.5f}, ||Lc||={la.norm(Lc0):.5f}")
print(f"v8/v0 (post-St3): Uc={la.norm(Uc8)/la.norm(Uc0):.4f}, Dc={la.norm(Dc8)/la.norm(Dc0):.4f}, Lc={la.norm(Lc8)/la.norm(Lc0):.4f}")
print(f"v_H vs v_0 rel shift: Uc={la.norm(UcH-Uc0)/la.norm(Uc0):.3e}, Dc={la.norm(DcH-Dc0)/la.norm(Dc0):.3e}, Lc={la.norm(LcH-Lc0)/la.norm(Lc0):.3e}")

print("\n=== TEST 2: UNIVERSAL HIGGS VACUUM v_H = norm(v_0 - v_8/M_1) ===")
for tag, lam in [('lam38', LAM38), ('rho', RHO)]:
    ctx = make_ctx(lam); _, _, p_a, _, _ = eval_cfg(ctx, ts['TU'], ts['TD'], ts['TL'], '0', 'H', '0')
    print(f"[{tag}]")
    for lbl, um, dm, lm in [('(a) D only (base)', '0','H','0'), ('(b) U+D', 'H','H','0'), ('(c) D+L', '0','H','H'), ('(d) U+D+L', 'H','H','H')]:
        c, m, p, pm, _ = eval_cfg(ctx, ts['TU'], ts['TD'], ts['TL'], um, dm, lm)
        wi = int(np.argmax(np.abs(p))); dp = p - p_a; top3 = np.argsort(-np.abs(dp))[:3]
        sh = ", ".join(f"{NAMES17[i]}:{dp[i]:+.4f}s" for i in top3)
        print(f"  {lbl:18s}: chi2={c:8.4f} max17={m:.4f}x worst={NAMES17[wi]}({p[wi]:+.3f}s) PMNS={pm:.4f} | top3=[{sh}]")

print("\n=== TEST 3: ORIGIN & PINNING OF STAGE-2 (-1/3, +1/8) ===")
act_idx = lambda rows, cols, Hs: sorted({(nl.INDEX[a], nl.INDEX[b]) for a in rows for b in cols if nl.INNER[nl.INDEX[a], nl.INDEX[b]] == -1 and e8.neg(nl.add(a, b)) in Hs})
proj = lambda A, B, idxs: (lambda a, b: np.vdot(b, a) / np.vdot(b, b))(A.ravel() if idxs is None else np.array([A[i,j] for i,j in idxs]), B.ravel() if idxs is None else np.array([B[i,j] for i,j in idxs]))
H25, H18, H38 = B_RAW['25'], B_RAW['18'], B_RAW['38']
H25c, H18c, H38c = H25.conj(), H18.conj(), H38.conj()
for nm, idxs in [('all_240x240', None), ('U5_active', act_idx(qu5, uc5, H_UP_ALL)), ('D5_active', act_idx(qd5, dc10, H_DN_ALL)),
                 ('U_Schur_3:5', act_idx(qu5[3:5], uc5[3:5], H_UP_ALL)), ('D_Schur_3:5', act_idx(qd5[3:5], dc10[3:5], H_DN_ALL))]:
    ru, rd = proj(H25, H18, idxs), proj(H38, H25, idxs)
    print(f"  [{nm:11s}] <H18,H25>/<H18,H18>={ru.real:+.5f}{ru.imag:+.5f}j (GS c={-ru.real:+.5f}) | <H25,H38>/<H25,H25>={rd.real:+.5f}{rd.imag:+.5f}j (GS c={-rd.real:+.5f})")

ctx_r = make_ctx(RHO)
TU25, TU18 = build_tensors_c0(H25c, H38c, H25c)['TU'], build_tensors_c0(H18c, H38c, H25c)['TU']
TD25 = build_tensors_c0(H25c, H25c, H25c)['TD']; TD38 = ts['TD'] - 0.125 * TD25
opt_u = least_squares(lambda x: eval_cfg(ctx_r, TU25 + x[0]*TU18, ts['TD'], ts['TL'], '0','H','0')[2], [-1.0/3.0])
opt_d = least_squares(lambda x: eval_cfg(ctx_r, ts['TU'], TD38 + x[0]*TD25, ts['TL'], '0','H','0')[2], [0.125])
sig_u, sig_d = float(1.0 / la.norm(opt_u.jac[:, 0])), float(1.0 / la.norm(opt_d.jac[:, 0]))
c_base = eval_cfg(ctx_r, ts['TU'], ts['TD'], ts['TL'], '0','H','0')[0]
print(f"  rho 1D fit c_u18: {opt_u.x[0]:+.6f} +- {sig_u:.6f} (chi2_opt={float(np.sum(opt_u.fun**2)):.4f}, at -1/3={c_base:.4f}, pull={(opt_u.x[0]+1/3)/sig_u:+.2f}s)")
print(f"  rho 1D fit c_d25: {opt_d.x[0]:+.6f} +- {sig_d:.6f} (chi2_opt={float(np.sum(opt_d.fun**2)):.4f}, at +1/8={c_base:.4f}, pull={(opt_d.x[0]-0.125)/sig_d:+.2f}s)")
for cu in [-0.36, -0.35, -1/3, -0.32, -0.30, -0.25]:
    U5t = np.tensordot(np.conj(ctx_r[0]), TU25 + cu*TU18, (0, 0))
    Us = U5t[:3, 3:5] @ la.inv(U5t[3:5, 3:5]) @ U5t[3:5, :3]
    print(f"  c_u18={cu:+.5f}: |det(U5[3:5,3:5])|={abs(la.det(U5t[3:5,3:5])):.6f}, ||U_sch||={la.norm(Us):.5f}, xi_u={la.svdvals(Us)[0]/abs(Us[2,2]):.5f}")
print(f"Runtime: {time.time()-t0:.2f}s")

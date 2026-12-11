"""Run 2077: Cartan Adjoint Operator Origin of Z10 = exp(-c * k_-(E18))."""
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
import sims.neu_lib as nl
from physics import labels
from sims.run2054.run import P0, Pc, Pcp, PERM10
from sims.run2059.run import LAM38_P6
from sims.run2060.run import FIVE_PHI3
from sims.run2061.run import _place_idxs

t0 = time.time()
d8 = nl.d8
R8, C8 = d8['R_ARR'], d8['C8']
C8i = np.linalg.inv(C8)

# 1. Exact E18 Coxeter eigenvectors in std_ord(18): <vp, C18 vm> = 1, ||vp||_2 = 1
C18 = np.array(nl.pl.spacetime.cartan(18), dtype=np.float64)
T18 = nl.pl.cox_f(C18, nl.pl.std_ord(18))
ev18, V18 = np.linalg.eig(T18)
im = int(np.argmax(ev18.real))
lam18 = float(ev18[im].real)
inm = int(np.argmin(np.abs(ev18 - 1.0 / lam18)))
vp = V18[:, im].real; vp /= np.linalg.norm(vp)
vm = V18[:, inm].real; vm /= float(vp @ C18 @ vm)
km_dual, kp_dual = (C18 @ vp)[:8], (C18 @ vm)[:8]
m12 = np.array([r for r in nl.S20_L if d8['places'][r] == ('1', '2')], float)[0]
if float(m12 @ km_dual) < 0:
    vp, vm, km_dual, kp_dual = -vp, -vm, -km_dual, -kp_dual
hm, hp = C8i @ km_dual, C8i @ kp_dual

km_all, kp_all = R8 @ km_dual, R8 @ kp_dual
km_all_w10 = (km_all + km_all[PERM10] + km_all[PERM10[PERM10]]) / 3.0
kp_all_w10 = (kp_all + kp_all[PERM10] + kp_all[PERM10[PERM10]]) / 3.0
print(f"=== E18 Spectrum: lam18 = {lam18:.10f}, 1+lam18 = {1+lam18:.10f}, <vp,C18 vm> = {float(vp @ C18 @ vm):.10f} ===")

# 2. Orthogonal R^8 Decomposition: SU(3)_c + SU(2)_L + U(1)_Y + SU(5)_gen
CS5, CSB5 = np.array(labels.CS5, float) / 5.0, np.array(labels.CSB5, float) / 5.0
def orth_basis(M):
    U, S, _ = np.linalg.svd(M @ C8 @ M.T)
    k = S > 1e-10
    return (np.diag(1.0 / np.sqrt(S[k])) @ U[:, k].T) @ M

B_c = orth_basis(np.array([CS5[0] - CS5[1], CS5[1] - CS5[2]]))
B_L = orth_basis(np.array([CS5[3] - CS5[4]]))
B_Y = orth_basis(np.array([2*(CS5[0]+CS5[1]+CS5[2]) - 3*(CS5[3]+CS5[4])]))
B_G = orth_basis(CSB5)
assert np.max(np.abs(np.vstack([B_c, B_L, B_Y, B_G]) @ C8 @ np.vstack([B_c, B_L, B_Y, B_G]).T - np.eye(8))) < 1e-11

print("\n=== [2] Orthogonal R^8 Cartan Decomposition of h_{18} = k_-(E18)|_8 & k_+(E18)|_8 ===")
for nm, h, kd in [("h_- (lam^-1)", hm, km_dual), ("h_+ (lam^+1)", hp, kp_dual)]:
    nt = math.sqrt(float(h @ C8 @ h))
    nc, nL, nY, nG = [float(np.linalg.norm(B @ kd)) for B in (B_c, B_L, B_Y, B_G)]
    print(f"{nm}: ||h||_C8={nt:.8f} | SU(3)_c={nc:.8f} ({(nc/nt)**2*100:5.2f}%) | "
          f"SU(2)_L={nL:.8f} ({(nL/nt)**2*100:5.2f}%) | U(1)_Y={nY:.8f} ({(nY/nt)**2*100:5.2f}%) | "
          f"SU(5)_gen={nG:.8f} ({(nG/nt)**2*100:5.2f}%) | SM_tot={((nc*nc+nL*nL+nY*nY)/nt**2)*100:5.2f}%")
    print(f"  y_SM(c0,c1,c2,L0,L1)={np.round(CS5@kd,8)} | y_gen(1,2,3,4,X)={np.round(CSB5@kd,8)}")

# 3. Signed inner products across ALL 240 E8 roots
print("\n=== [1] Exact SIGNED <k_-(E18), r> and <k_+(E18), r> across all 240 E8 roots ===")
for sec, pools, pls in [("Q_u(c,p)", d8['QUc'], Pc+list(P0)), ("Q_d(c,p)", d8['QDc'], Pc+list(P0)),
                        ("u^c(c,p)", d8['UCc'], Pc+list(P0)), ("e^c(p)", [d8['EC']], Pc+list(P0)),
                        ("d^c(c,ij)", d8['DCc'], Pcp+[P0]), ("L_-(ij)", [d8['LM']], Pcp+[P0])]:
    print(f"\nSector {sec}:")
    for ci, pool in enumerate(pools):
        idxs = [ii[0] for ii in _place_idxs(pool, pls)]
        vms, vps = [float(km_all[i]) for i in idxs], [float(kp_all[i]) for i in idxs]
        rm = (vms[0] - vms[2]) / (vms[1] - vms[2])
        rp = (vps[2] - vps[0]) / (vps[1] - vps[0])
        print(f"  c={ci}: km={[round(x,6) for x in vms]} (r13/23={rm:.6f}) | kp={[round(x,6) for x in vps]} (r31/21={rp:.6f})")

print("\nL^0 (10 pairs):")
for pr in nl.PAIRS:
    i = d8['INDEX'][d8['L0'][pr]]
    print(f"  L0{pr}: km={km_all[i]:+.8f}, kp={kp_all[i]:+.8f}")

m23 = np.array([r for r in nl.S20_L if d8['places'][r] == ('2', '3')], float)[0]
m13 = np.array([r for r in nl.S20_L if d8['places'][r] == ('1', '3')], float)[0]
print(f"\nS20 movers: km(12,23,13)=({float(m12@km_dual):+.8f}, {float(m23@km_dual):+.8f}, {float(m13@km_dual):+.8f}) r13/23={float(m13@km_dual)/float(m23@km_dual):.8f}")
print(f"            kp(12,23,13)=({float(m12@kp_dual):+.8f}, {float(m23@kp_dual):+.8f}, {float(m13@kp_dual):+.8f}) r13/12={float(m13@kp_dual)/float(m12@kp_dual):.8f}")
for gkind in ("gluon", "W", "X"):
    gi = [i for i, r in enumerate(d8['ROOTS']) if d8['TL'][r].kind == gkind]
    print(f"Gauge {gkind:5s} ({len(gi):2d}): km=[{min(km_all[gi]):+.6f},{max(km_all[gi]):+.6f}] (W10_max={max(abs(km_all_w10[gi])):.2e}) | kp=[{min(kp_all[gi]):+.6f},{max(kp_all[gi]):+.6f}]")
print(f"Total E8 roots checked: {sum(len([r for r in d8['ROOTS'] if d8['TL'][r].kind == k]) for k in set(d8['TL'][r].kind for r in d8['ROOTS']))}")

# 4. Simultaneous predictions on 10, d^c, L & Yukawa join invariance
M2_ref, c25_ref = FIVE_PHI3, 15.0 / 28.0
B_ref = LAM38_P6 / c25_ref
s10_ref = np.array([1.0 / (((1.0 + math.sqrt(5.0))**2 / 4.0) * (M2_ref**2)), 1.0/M2_ref, 1.0])
sdc_ref = np.array([c25_ref, 1.0/B_ref, B_ref])
idx_QU, idx_UC = [_place_idxs(d8['QUc'][c], Pc) for c in range(3)], [_place_idxs(d8['UCc'][c], Pc) for c in range(3)]
idx_EC, idx_DC, idx_LM = _place_idxs(d8['EC'], Pc), [_place_idxs(d8['DCc'][c], Pcp) for c in range(3)], _place_idxs(d8['LM'], Pcp)

k_qu_w = np.array([km_all_w10[idx_QU[0][p][0]] for p in range(3)])
k_uc_w = np.array([km_all_w10[idx_UC[0][p][0]] for p in range(3)])
k_ec_w = np.array([km_all_w10[idx_EC[p][0]] for p in range(3)])
k_dc_w = np.array([km_all_w10[idx_DC[0][p][0]] for p in range(3)])
k_lm_w = np.array([km_all_w10[idx_LM[p][0]] for p in range(3)])
t_m = math.log(M2_ref) / (k_qu_w[1] - k_qu_w[2])

print("\n=== [3] Simultaneous Predictions of exp(-t * <h18, r>) (W10-avg vs raw c=0,1,2) ===")
for nm, kv in [("Q_u", k_qu_w), ("u^c", k_uc_w), ("e^c", k_ec_w), ("d^c", k_dc_w), ("L_-", k_lm_w)]:
    print(f"  W10 {nm:3s}: k_-={np.round(kv,8)}, diffs={np.round(kv[:2]-kv[2],8)}, pred_rel={np.round(np.exp(-t_m*(kv-kv[2])),6)}")
print(f"  Ref s10={np.round(s10_ref,6)} | sdc/sdc[2]={np.round(sdc_ref/sdc_ref[2],6)} | sL=[1,1,1]")
print(f"  SM offsets at t_-={t_m:.6f}: u^c/Q_u={math.exp(-t_m*(k_uc_w[2]-k_qu_w[2])):.4f}, Q_u/e^c={math.exp(-t_m*(k_qu_w[2]-k_ec_w[2])):.4f}, d^c/L_-={math.exp(-t_m*(k_dc_w[2]-k_lm_w[2])):.4f}")
for c in range(3):
    kq_c, kd_c = np.array([km_all[idx_QU[c][p][0]] for p in range(3)]), np.array([km_all[idx_DC[c][p][0]] for p in range(3)])
    print(f"  raw c={c}: Q_u/Q3_W10={np.round(np.exp(-t_m*(kq_c-k_qu_w[2])),4)} | dc/dc3_W10={np.round(np.exp(-t_m*(kd_c-k_dc_w[2])),4)}")
max_jm = max(abs(float((R8[ia] + R8[ib] + R8[ih]) @ km_dual)) for ia, ib, ih, _ in d8['PAIRS_M1'])
max_jp = max(abs(float((R8[ia] + R8[ib] + R8[ih]) @ kp_dual)) for ia, ib, ih, _ in d8['PAIRS_M1'])
print(f"Yukawa join invariance max|<h, a+b+h>| ({len(d8['PAIRS_M1'])} triples): km={max_jm:.2e}, kp={max_jp:.2e}")

# 5. Canonical normalizations of h18 (no rational p/q fishing)
print("\n=== [4] Canonical Normalizations of h_{18} ===")
k_qu_wp = np.array([kp_all_w10[idx_QU[0][p][0]] for p in range(3)])
t_p = math.log(M2_ref) / (k_qu_wp[1] - k_qu_wp[0])
for lbl, t, h, kd in [("h_-", t_m, hm, km_dual), ("h_+", t_p, hp, kp_dual)]:
    nC8, n2, nG = math.sqrt(float(h @ C8 @ h)), float(np.linalg.norm(h)), float(np.linalg.norm(B_G @ kd))
    print(f"{lbl}: t={t:+.8f} | |t|*||h||_C8={abs(t)*nC8:.8f} (||h||_C8={nC8:.8f}) | |t|*||h||_2={abs(t)*n2:.8f} | |t|*||h||_gen={abs(t)*nG:.8f}")
ln_D18, ln_D38 = sum(math.log(nl.LAMS[j]) for j in range(13, 19)), sum(math.log(nl.LAMS[j]) for j in range(13, 39))
print(f"<h_-, h_+>_C8={float(hm@C8@hp):+.8f} | ln(lam18)={math.log(lam18):.8f}, ln D(18)={ln_D18:.8f}, ln D(38)={ln_D38:.8f}, ln(M2_ref)={math.log(M2_ref):.8f}")
print(f"DONE in {time.time()-t0:.2f}s")

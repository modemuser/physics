#!/usr/bin/env python3
"""B5 TheDecidingCalculation: full 120 distinct roots (100 matter + 40 Higgs sharing 20 L)
+ 100 mirror roots + 8 safe SM singlets, with walk convention (two hands distinct, B2(b)).
Tree level + Schur complement integration of O(1) massive modes -> light 3x3 up, down, lepton."""
import sys, json, collections, itertools, time
sys.dont_write_bytecode = True
ROOT = "<local-path>"
sys.path.insert(0, ROOT + "/sims/batch9")
sys.path.insert(0, ROOT + "/sims/batch7")
import numpy as np
import sympy as sp
from fractions import Fraction as Fr
from pathlib import Path
import lib_batch9 as ln9
import lib_hinge as lh

D = Path(__file__).resolve().parent
OUT = []; RES = {}
def say(*a):
    s = " ".join(str(x) for x in a); print(s, flush=True); OUT.append(s)
T0 = time.time()

R = np.array(ln9.ROOTS, dtype=np.int64); N = 240
C = ln9.C8.astype(np.int64); I8 = np.eye(8, dtype=np.int64)
PR = R @ C @ R.T
IDX = {tuple(int(v) for v in r): i for i, r in enumerate(R)}
NEG = np.array([IDX[tuple(-int(v) for v in r)] for r in R])
def rid(v): return IDX.get(tuple(int(x) for x in v))
def refl(r): r = np.asarray(r, dtype=np.int64); return I8 - np.outer(r, C @ r)
def mpow(M, k):
    o = I8.copy()
    for _ in range(k): o = M @ o
    return o

# Exact 248-state E8 Lie bracket & Killing form
ad = np.zeros((248, 248, 248), dtype=np.int64)
for ia, r in enumerate(ln9.ROOTS):
    for (row, col_, val) in lh.ad_root_sparse(tuple(int(x) for x in r)):
        ad[ia, row, col_] = int(val)
for i in range(8):
    ei = I8[i]
    for ib, r in enumerate(R):
        ad[240 + i, ib, ib] = int(r @ C @ ei)
K = np.einsum('ikm,jmk->ij', ad, ad, dtype=np.int64)
def T_trilin(a, b, h):
    return int(ad[a, :, b] @ K[:, h]) // 60 # Chevalley normalized (+-1 or 0)

LA = ln9.RA['labels']; KIND = [l['kind'] for l in LA]; Qch = [l['Q'] for l in LA]
Y5 = [[int(5 * v) for v in l['yp']] for l in LA]
def involved(v5):
    a = set(abs(x) for x in v5)
    if all(x == 0 for x in v5): return ()
    if 5 in a: return tuple(i for i in range(5) if abs(v5[i]) == 5)
    if 4 in a: return tuple(i for i in range(5) if abs(v5[i]) == 4)
    if 3 in a: return tuple(i for i in range(5) if abs(v5[i]) == 3)
SET = [involved(y) for y in Y5]

# W and W7^4
S = {k: refl(I8[k - 1]) for k in range(1, 9)}
def word(ws, sth):
    M = I8.copy()
    for k in ws: M = (sth if k == 0 else S[k]) @ M
    return M
def perm(M): return np.array([IDX[tuple(int(v) for v in (M @ r))] for r in R], dtype=np.int64)

TH7 = np.array([2, 2, 3, 4, 3, 2, 1, 0])
W7 = word([4, 2, 3, 5, 1, 6, 7, 0], refl(TH7))
W74 = mpow(W7, 4)
W74p = perm(W74)
W = ln9.W_MAT.astype(np.int64)
Wp = perm(W)

# Anomaly helper (Reading A)
def clockset(M, n):
    Pm = sum(mpow(M, k) for k in range(n))
    return [i for i in range(N) if not (Pm @ R[i]).any()]
def chain(Sx):
    Sx = sorted(Sx); a = Sx[0]; b = [x for x in Sx if PR[a, x] == -1][0]; return a, b
a_c, b_c = chain(clockset(W, 3))
gam_i = [i for i in range(N) if (W @ R[i] == -R[i]).all()][0]

def anom_A(S_):
    tot = dict(su3_3=Fr(0), su3_2_u1=Fr(0), su2_2_u1=Fr(0), u1_3=Fr(0), grav=Fr(0), w=Fr(0))
    for s in S_:
        x = int(PR[s, a_c]) + 2 * int(PR[s, b_c]); y = LA[s]['Y']; t = int(PR[s, gam_i])
        tot['su3_3'] += Fr(x**3, -6); tot['su3_2_u1'] += y * Fr(x*x, 6)
        tot['su2_2_u1'] += y * Fr(t*t, 2); tot['u1_3'] += y**3; tot['grav'] += y; tot['w'] += Fr(t*t, 2)
    tot['witten_odd'] = int(tot['w']) % 2; del tot['w']
    return {k: str(v) for k, v in tot.items()}, all(v == 0 for v in tot.values())

# Distinct roots check:
MAT_A = [i for i in range(N) if KIND[i] in ('Q', 'u^c', 'd^c', 'L', 'e^c')]
HIGGS_A = [i for i in range(N) if KIND[i] in ('L', 'Lbar')]
UNION_MH = sorted(set(MAT_A) | set(HIGGS_A))
say(f"Counts: matter={len(MAT_A)}, higgs={len(HIGGS_A)}, overlap={len(set(MAT_A) & set(HIGGS_A))}, distinct union={len(UNION_MH)}")
assert len(MAT_A) == 100 and len(HIGGS_A) == 40 and len(UNION_MH) == 120

TRIPLE45 = [i for i in MAT_A if SET[i] and set(SET[i]) <= {0, 1, 2}]
FIFTYFIVE = [i for i in MAT_A if SET[i] and not set(SET[i]) <= {0, 1, 2}]
NEG_MA = [int(NEG[i]) for i in MAT_A]
ALL200 = MAT_A + NEG_MA
assert len(TRIPLE45) == 45 and len(FIFTYFIVE) == 55 and len(set(ALL200)) == 200

# Identify the 8 safe SM singlets (never touch 45 in a+b+c=0)
def touches_45(c_idx):
    for x in TRIPLE45:
        if rid(-(R[c_idx] + R[x])) is not None:
            return True
    return False

safe_singlets = [i for i in range(N)
                 if LA[i]['col'] == '1' and LA[i]['wk'] == '1' and LA[i]['Y'] == 0 and not touches_45(i)]
say(f"Safe SM singlets ({len(safe_singlets)}):")
for s in safe_singlets:
    inv_w74 = (W74p[s] == s)
    say(f"  root {s:3}: kind={KIND[s]:12s} places={SET[s]} W7^4-fixed={inv_w74} W7^4->root {W74p[s]}")

# Also check WHICH of the 120 distinct (or 200) roots are paired by:
# (a) {3,4} Higgs (L^0_{34}, Lbar^0_{34})
# (b) {0,1,2} triangle Higgs (Lbar^0_{tri}, L^0_{tri})
# (c) safe singlets: W7^4-fixed {r_{3,4}, r_{4,3}} vs all 8 safe singlets!
h34 = [i for i in HIGGS_A if SET[i] == (3, 4) and Qch[i] == 0]
htri = [i for i in HIGGS_A if set(SET[i]) <= {0, 1, 2} and Qch[i] == 0]
h_all_Lbar0_tri = [i for i in htri if KIND[i] == 'Lbar']
h_all_L0_tri = [i for i in htri if KIND[i] == 'L']
safe_w74 = [s for s in safe_singlets if W74p[s] == s]

say(f"\nh34 neutral ({len(h34)}): {[(i, KIND[i]) for i in h34]}")
say(f"htri neutral ({len(htri)}): Lbar^0={len(h_all_Lbar0_tri)}, L^0={len(h_all_L0_tri)}")
say(f"safe_w74 ({len(safe_w74)}): {[(s, KIND[s], SET[s]) for s in safe_w74]}")

# Build the exact 200x200 walk mass matrix (Psi_L on ALL200, Psi_R on ALL200):
# M_{ab} = sum_v v_h T_trilin(ALL200[a], ALL200[b], h)
# Wait: also check if Psi_L is MAT_A (100) and Psi_R is MAT_A (100) vs ALL200 (200) x ALL200 (200)!
# Notice: safe singlets pair 55 (in MAT_A) with -55 (in NEG_MA), so they live on ALL200 x ALL200!
# Let's check: does h34 ONLY pair MAT_A with MAT_A and NEG_MA with NEG_MA?
# Wait: L^0_{34} + Q + d^c = 0 has Q, d^c in MAT_A! What about -Q, -d^c? Those pair with Lbar^0_{34}!
# What about L^0_{34} coupling a in MAT_A with b in NEG_MA? Let's check!
cross_h34 = [(KIND[a], SET[a], KIND[b], SET[b], KIND[h]) for a in MAT_A for b in NEG_MA for h in h34 if rid(-(R[a]+R[b])) == h]
say(f"h34 couplings between MAT_A (100) and NEG_MA (-100): {len(cross_h34)} {cross_h34[:4]}")

# Let's define an exact symbolic and numeric Schur-complement analyzer on ALL200!
# Split ALL200 into:
#   - L_set: TRIPLE45 (45)  [and its mirror -TRIPLE45 (45) -> wait: check if -TRIPLE45 gets mass from Lbar^0_{34}!]
#   - H_set: FIFTYFIVE (55) union NEG_FF (-55) [110 states]
# Wait: does -TRIPLE45 get mass from h34 + safe singlets?!
# Let's check! h34 = {L^0_{34}, Lbar^0_{34}}.
# For a in TRIPLE45, h = L^0_{34}: -(a + L^0_{34}) is in TRIPLE45 (e.g. Q_0 + L^0_{34} + d^c_{12} = 0)!
# What about -( (-a) + Lbar^0_{34} )? Since (-a) + (-b) + (-h) = 0, and -L^0_{34} = Lbar^0_{34}?!
# WAIT A SECOND! Is -L^0_{34} == Lbar^0_{34}?! Let's check!
say(f"Is NEG[L^0_34] == Lbar^0_34? {NEG[h34[0]] in h34 and NEG[h34[0]] != h34[0]}")

# Let's check ALL couplings on ALL200 for:
# Case 1: h34 + safe_w74 (the 2 W_7^4-invariant safe singlets r_{3,4}, r_{4,3})
# Case 2: h34 + ALL 8 safe singlets
# Case 3: h34 + h_tri (Lbar^0 on triangle) + safe_w74
# Case 4: h34 + h_tri (Lbar^0 on triangle) + ALL 8 safe singlets
# Also test Batch 14 B1's 81-root W_7-invariant set!

def analyze_vevs(name, vev_dict):
    """Build exact 200x200 matrix M on ALL200 (walk convention: M[a, b] couples Psi_L[a] to Psi_R[b])."""
    M = np.zeros((200, 200), dtype=float)
    pos = {r: idx for idx, r in enumerate(ALL200)}
    for ia, a in enumerate(ALL200):
        for ib, b in enumerate(ALL200):
            h = rid(-(R[a] + R[b]))
            if h is not None and h in vev_dict:
                M[ia, ib] += vev_dict[h] * T_trilin(a, b, h)
    # Check light vs heavy: split indices into TRIPLE45, -TRIPLE45, FIFTYFIVE, -FIFTYFIVE
    idx_45  = list(range(0, 45)) # wait: ALL200 order! Let's use explicit index sets
    idx_T45 = [pos[r] for r in TRIPLE45]
    idx_N45 = [pos[int(NEG[r])] for r in TRIPLE45]
    idx_55  = [pos[r] for r in FIFTYFIVE]
    idx_N55 = [pos[int(NEG[r])] for r in FIFTYFIVE]
    idx_H   = idx_55 + idx_N55
    idx_L   = idx_T45 + idx_N45

    M_H = M[np.ix_(idx_H, idx_H)]
    M_L = M[np.ix_(idx_L, idx_L)]
    M_LH = M[np.ix_(idx_L, idx_H)]
    M_HL = M[np.ix_(idx_H, idx_L)]

    sv_full = np.linalg.svd(M, compute_uv=False)
    sv_H = np.linalg.svd(M_H, compute_uv=False)
    rank_full = int(np.sum(sv_full > 1e-9))
    rank_H = int(np.sum(sv_H > 1e-9))
    max_LH = float(np.max(np.abs(M_LH))) if M_LH.size else 0.0
    max_HL = float(np.max(np.abs(M_HL))) if M_HL.size else 0.0

    # Check which roots in MAT_A (100) and ALL200 (200) have zero row/col norm (strictly massless)
    zero_rows_200 = [ALL200[i] for i in range(200) if np.linalg.norm(M[i, :]) < 1e-9]
    zero_cols_200 = [ALL200[j] for j in range(200) if np.linalg.norm(M[:, j]) < 1e-9]
    # Check anomaly of zero_rows in MAT_A and in ALL200:
    zero_in_MA = [r for r in zero_rows_200 if r in set(MAT_A)]
    anom_zMA, free_zMA = anom_A(zero_in_MA)
    anom_55_rem = [r for r in FIFTYFIVE if np.linalg.norm(M[pos[r], :]) < 1e-9]

    # Schur complement if M_H is invertible (or pseudoinverse on nonzero H subspace):
    if rank_H == len(idx_H):
        M_eff_L = M_L - M_LH @ np.linalg.inv(M_H) @ M_HL
    else:
        M_eff_L = M_L - M_LH @ np.linalg.pinv(M_H, rcond=1e-9) @ M_HL

    # Extract 3x3 effective matrices on TRIPLE45 (Q_u, u^c; Q_d, d^c; e^c, L) from M_eff_L[:45, :45] (and check off-diag to -45!)
    max_L_to_NL = float(np.max(np.abs(M_eff_L[:45, 45:])))
    M_45 = M_eff_L[:45, :45]
    # Check singular values on up (Q_u in 45 vs u^c in 45), down (Q_d in 45 vs d^c in 45), lept (e^c in 45 vs L in 45)
    t45_pos = {r: k for k, r in enumerate(TRIPLE45)}
    def sub_sv(rs, cs):
        if not rs or not cs: return []
        sub = M_45[np.ix_([t45_pos[r] for r in rs], [t45_pos[c] for c in cs])]
        return [round(float(x), 6) for x in np.sort(np.linalg.svd(sub, compute_uv=False))[::-1]]

    Qu = [r for r in TRIPLE45 if KIND[r] == 'Q' and Qch[r] == Fr(2, 3)]
    uc = [r for r in TRIPLE45 if KIND[r] == 'u^c']
    Qd = [r for r in TRIPLE45 if KIND[r] == 'Q' and Qch[r] == Fr(-1, 3)]
    dc = [r for r in TRIPLE45 if KIND[r] == 'd^c']
    ec = [r for r in TRIPLE45 if KIND[r] == 'e^c']
    Le = [r for r in TRIPLE45 if KIND[r] == 'L' and Qch[r] == -1]
    L0 = [r for r in TRIPLE45 if KIND[r] == 'L' and Qch[r] == 0]

    sv_up = sub_sv(Qu, uc)
    sv_dn = sub_sv(Qd, dc)
    sv_lp = sub_sv(ec, Le)

    say(f"\n--- {name} ---")
    say(f"  200x200 rank = {rank_full}/200; H (55+-55, 110x110) rank = {rank_H}/110; max|M_LH|={max_LH:.4g}, max|M_HL|={max_HL:.4g}")
    say(f"  Zero rows in MAT_A: {len(zero_in_MA)} (anomaly-free: {free_zMA}, sums={anom_zMA}); massless in 55: {len(anom_55_rem)}")
    say(f"  max|M_eff(45, -45)| = {max_L_to_NL:.4g}")
    say(f"  Effective sv on 45: up (9x9)={sv_up[:9]}; down (9x9)={sv_dn[:9]}; lept (3x3)={sv_lp}")
    return dict(
        rank_200=rank_full, rank_H=rank_H, max_LH=max_LH, max_HL=max_HL,
        zero_in_MA=len(zero_in_MA), free_zero_MA=free_zMA, massless_in_55=len(anom_55_rem),
        max_L_to_NL=max_L_to_NL, sv_up=sv_up, sv_dn=sv_dn, sv_lp=sv_lp,
    )

# Run the cases!
# 1. Fixed link {3,4} alone (c_34 = 0.1)
RES["case1_h34_only"] = analyze_vevs("Case 1: h34 only (v=0.1)", {h: 0.1 for h in h34})

# 2. Fixed link {3,4} + W7^4-fixed safe singlets (r_34, r_43, v_S = 1.0)
v2 = {h: 0.1 for h in h34}
for s in safe_w74: v2[s] = 1.0
RES["case2_h34_plus_w74_singlets"] = analyze_vevs("Case 2: h34 (0.1) + W7^4-safe singlets (1.0)", v2)

# 3. Fixed link {3,4} + ALL 8 safe singlets (v_S = 1.0, varied weights to avoid accidental cancellations)
v3 = {h: 0.1 for h in h34}
for k, s in enumerate(safe_singlets): v3[s] = 1.0 + 0.17 * k
RES["case3_h34_plus_all8_singlets"] = analyze_vevs("Case 3: h34 (0.1) + all 8 safe singlets (~1.0)", v3)

# 4. Fixed link {3,4} + triangle Lbar^0 (equal 0.15) + all 8 safe singlets
v4 = dict(v3)
for h in h_all_Lbar0_tri: v4[h] = 0.15
RES["case4_h34_triLbar_all8"] = analyze_vevs("Case 4: h34 (0.1) + tri Lbar^0 (0.15) + all 8 safe singlets", v4)

# 5. Fixed link {3,4} + ALL triangle neutral Higgs (Lbar^0 + L^0) + all 8 safe singlets (generic unequal weights)
v5 = dict(v3)
for k, h in enumerate(htri): v5[h] = 0.07 * (1.0 + 0.23 * k)
RES["case5_h34_alltri_all8"] = analyze_vevs("Case 5: h34 (0.1) + all tri neutral H + all 8 safe singlets", v5)

# 6. Wait: what if we turn on ALL neutral Higgs (34 + tri + cross pairs {p, q} connecting triple to {3,4}) + all 8 safe singlets?!
# Let's check if cross-pair Higgs {0,3}, {1,3}, {2,3}, {0,4}, {1,4}, {2,4} induce Schur-complement M_LH != 0 that splits M_down != M_lept!
h_cross = [i for i in HIGGS_A if Qch[i] == 0 and i not in h34 and i not in htri]
v6 = dict(v4)
for k, h in enumerate(h_cross): v6[h] = 0.05 * (1.0 + 0.13 * k)
RES["case6_all_neutral_H_plus_all8"] = analyze_vevs("Case 6: ALL 20 neutral H (34=0.1, tri=0.15, cross~0.05) + all 8 safe singlets", v6)

# 7. Exact symbolic check of Case 4 (h34 = v, tri Lbar^0 = u, W7^4 safe singlets = S, cross safe singlets = S_c):
# Check analytically WHY M_LH = 0 (or != 0) when only h34, htri, safe singlets are on!
pos200 = {r: idx for idx, r in enumerate(ALL200)}
idx_T45 = [pos200[r] for r in TRIPLE45]
idx_N45 = [pos200[int(NEG[r])] for r in TRIPLE45]
idx_55  = [pos200[r] for r in FIFTYFIVE]
idx_N55 = [pos200[int(NEG[r])] for r in FIFTYFIVE]

def check_cross(hlist, label):
    cnt = 0
    examples = []
    for a in TRIPLE45 + [int(NEG[r]) for r in TRIPLE45]:
        for b in FIFTYFIVE + [int(NEG[r]) for r in FIFTYFIVE]:
            h = rid(-(R[a] + R[b]))
            if h is not None and h in hlist:
                cnt += 1
                if len(examples) < 6:
                    examples.append((KIND[a], SET[a], KIND[b], SET[b], KIND[h], SET[h]))
    say(f"  Cross couplings (45+-45) <-> (55+-55) via {label}: {cnt} {examples[:3]}")
    return cnt

say("\n=== Exact cross-coupling check (45 union -45) <-> (55 union -55) ===")
RES["cross_h34"] = check_cross(h34, "h34")
RES["cross_htri"] = check_cross(htri, "htri")
RES["cross_safe8"] = check_cross(safe_singlets, "all 8 safe singlets")
RES["cross_hcross"] = check_cross(h_cross, "cross-pair Higgs {0..2}x{3..4}")

# 8. Also check Batch 14 B1's 81-root W_7-invariant set! Which of the 81 roots pair under h34 + safe singlets?
# Reconstruct 81-root W_7-invariant set directly as W_7 orbits of {Q, u^c, d^c, L, e^c} in B1:
W7p = perm(W7)
orbs_W7 = []
seen_o = set()
for i in range(N):
    if i in seen_o: continue
    o = [i]
    cur = int(W7p[i])
    while cur != i:
        o.append(cur); cur = int(W7p[cur])
    seen_o |= set(o); orbs_W7.append(o)
# In Batch 14 B1: the 81-root set has 3 net generations (sizes 48 + 30 + 3 = 81).
# Let's list W_7 orbits of sizes 48, 30, 3 (or check which SM-closed W_7 blocks give anomaly-free 3 generations)!
# Wait: 81 roots = Q(18+? VL), u^c, d^c, L, e^c! Let's check exact W_7 orbits and whether any safe singlet or neutral Higgs preserves W_7!
w7_fixed_roots = [i for i in range(N) if W7p[i] == i]
say(f"\nRoots fixed by W_7 (all 240): {len(w7_fixed_roots)} -> {[(i, KIND[i], SET[i], str(Qch[i])) for i in w7_fixed_roots]}")
w7_fixed_higgs = [i for i in HIGGS_A if W7p[i] == i and Qch[i] == 0]
say(f"Neutral Higgs fixed by W_7: {w7_fixed_higgs}")

json.dump(RES, open(D / "results.json", "w"), indent=1, default=str)
(D / "out.txt").write_text("\n".join(OUT) + "\n")
say(f"Done in {time.time()-T0:.1f}s")

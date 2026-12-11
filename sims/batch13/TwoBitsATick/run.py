"""B11 TwoBitsATick: joint tabulation of g = <W alpha, theta> and b_gamma = -<alpha, gamma> = -2 T_3,
exact charge decomposition of g, and exploratory 4+4 E16 tick-walk in Readings A and B."""
import collections, json, math, os, sys, time
from fractions import Fraction as F
import numpy as np

HERE = os.path.dirname(os.path.abspath(__file__))
ROOT = "<local-path>"
sys.path.insert(0, ROOT + "/sims/batch9")
sys.path.insert(0, ROOT + "/sims/batch7")
sys.path.insert(0, ROOT + "/sims/run1660")
import lib_batch9 as ln9
import lib_hinge as LH
import lib1659 as L59

t0 = time.time()
lines = []
def say(*a):
    s = f"[{time.time()-t0:5.2f}s] " + " ".join(str(x) for x in a)
    print(s, flush=True); lines.append(s)

R = np.array(ln9.ROOTS, dtype=np.int64)
C8 = ln9.C8.astype(np.int64)
PR = R @ C8 @ R.T
IDX = {tuple(int(x) for x in r): i for i, r in enumerate(R)}
W = ln9.W_MAT.astype(np.int64)
H = ln9.H0_MAT.astype(np.int64)
th = np.array(ln9.THETA8, dtype=np.int64)
gamA = np.array([-1, -2, -2, -3, -2, -2, -1, -1], dtype=np.int64)
assert (W @ gamA == -gamA).all()

# Exact g_8 from HubLessConjugateToTick.lean (via sims/batch12/Six...) or reading batch12 B6:
import re, contextlib, io
src37 = open(ROOT + "/sims/run1837/run.py").read()
ns37 = {"__name__": "r37", "__file__": ROOT + "/sims/run1837/run.py"}
with contextlib.redirect_stdout(io.StringIO()):
    exec(src37.split("# order and spectrum")[0], ns37)
Sm = [np.rint(m).astype(np.int64) for m in ns37["Sm"]]
txt = open(ROOT + "/Physics/Attach/Batch10/HubLessConjugateToTick.lean").read()
wordG = [int(x) for x in re.search(r'def wordG : List \(Fin 8\) :=\s*\[(.*?)\]', txt, re.S).group(1).replace('\n', ' ').split(',')]
g8 = np.eye(8, dtype=np.int64)
for i in wordG: g8 = g8 @ Sm[i]
g8_inv = np.rint(np.linalg.inv(g8.astype(float))).astype(np.int64)
assert (g8 @ W @ g8_inv == H).all()

gamB = g8 @ gamA   # -alpha_2 in Frame B
thB = g8 @ th
assert tuple(gamB.tolist()) == (0, -1, 0, 0, 0, 0, 0, 0)

LA = ln9.RA["labels"]
LB = ln9.RB["labels"]

# 1. Compute both bits in Reading A (W, theta, gamma) and Reading B (H, theta_B, -alpha_2) + raw (H, theta):
say("=== 1. Both bits on all 240 roots (Reading A & Reading B) ===")
rows_240 = []
joint_A = collections.Counter()
joint_B = collections.Counter()
gA_hist = collections.Counter()
bA_hist = collections.Counter()
gB_hist = collections.Counter()
bB_hist = collections.Counter()
cell_kindsA = collections.defaultdict(collections.Counter)
cell_classesB = collections.defaultdict(collections.Counter)

# Also check b_A == -2 * T3_A (and b_B == -2 * T3_B) identically across all 240 roots:
def to_f(x):
    return F(int(round(float(x) * 6)), 6) if not isinstance(x, str) else F(x)

T3_mismatch_A = 0
T3_mismatch_B = 0
g8_perm = [IDX[tuple((g8 @ R[i]).tolist())] for i in range(240)]

T3_pos_mismatch_A = 0
for i in range(240):
    r = R[i]
    gA = int((W @ r) @ C8 @ th)
    bA = -int(r @ C8 @ gamA) # Note gamA = -[1,2,2,3,2,2,1,1] has W*gamA=-gamA
    gB = int((H @ r) @ C8 @ thB)
    bB = -int(r @ C8 @ gamB)  # = <r, alpha_2> = 2 * T3_B
    gB_raw_th = int((H @ r) @ C8 @ th)
    t3a_val = F(str(LA[i]["T3"]))
    t3b_val = F(str(LB[i]["T3"]))
    if bA != int(-2 * t3a_val): T3_mismatch_A += 1
    if bA != int(+2 * t3a_val): T3_pos_mismatch_A += 1
    if bB != int(2 * t3b_val): T3_mismatch_B += 1
    gA_hist[gA] += 1; bA_hist[bA] += 1
    gB_hist[gB] += 1; bB_hist[bB] += 1
    joint_A[(gA, bA)] += 1
    joint_B[(gB, bB)] += 1
    cell_kindsA[(gA, bA)][LA[i]["kind"]] += 1
    cell_classesB[(gB, bB)][LB[i]["cls"]] += 1
    rows_240.append(dict(
        idx=i, root=r.tolist(), gA=gA, bA=bA, gB=gB, bB=bB, gB_raw_theta=gB_raw_th,
        kindA=LA[i]["kind"], clsB=LB[i]["cls"],
        Y_A=str(F(str(LA[i]["Y"]))), Y_old=str(F(str(LB[i]["Y"]))),
    ))

Yv_by_idx = [F(str(LB[i]["Y"])) for i in range(240)]
say(f"  T3 consistency check: A (-2*T3_A vs bA) mismatches = {T3_mismatch_A}/240, (+2*T3_A vs bA) = {T3_pos_mismatch_A}/240; B (+2*T3_B vs bB) = {T3_mismatch_B}/240")
say(f"  Reading A histograms: gA={dict(sorted(gA_hist.items()))}, bA={dict(sorted(bA_hist.items()))}")
say(f"  Reading B histograms: gB={dict(sorted(gB_hist.items()))}, bB={dict(sorted(bB_hist.items()))}")
say(f"  Joint histogram (g, b) Reading A == Reading B? {joint_A == joint_B}:")
for k in sorted(joint_A.keys()):
    say(f"    (g={k[0]:+d}, b={k[1]:+d}): count={joint_A[k]:3d} | A_kinds={dict(sorted(cell_kindsA[k].items()))}")
    say(f"                  B_cls  ={dict(sorted(cell_classesB[k].items()))}")

# 2. Express g as a rational combination of charges (colour, T_3, Y, copy/place numbers cT):
say("\n=== 2. Exact charge expression for g_A = <W r, theta> and g_B = <H r, theta_B> ===")
import sympy as sp
C8_sp = sp.Matrix(C8.tolist())
R_sp = sp.Matrix(R.tolist())

# Build canonical dual weight vectors v in Q^8 (such that charge(r) = (r^T C8 v)):
# Reading A:
#   colA_1 = a1A, colA_2 = a2A (two roots of C_A)
#   T3_A = -gamA / 2  => -2 T3_A = b_A
#   Y_A vector: solve R_sp * C8_sp * yA_vec == [F(LA[i]['Y']) for i in range(240)]
def solve_dual_vec(vals_240):
    M = R_sp[:8, :] * C8_sp # use first 8 simple roots (R[0..7]? Check indices of simple roots!)
    # Actually find indices of 8 simple roots in R:
    sr_idx = [IDX[tuple(int(x == k) for x in range(8))] for k in range(8)]
    M_sr = sp.Matrix([R[i].tolist() for i in sr_idx]) * C8_sp
    rhs = sp.Matrix([vals_240[i] for i in sr_idx])
    vec = M_sr.LUsolve(rhs)
    # Verify on all 240 roots:
    chk = R_sp * C8_sp * vec
    assert all(chk[i, 0] == vals_240[i] for i in range(240))
    return vec

yA_vals = [sp.Rational(str(LA[i]["Y"])) for i in range(240)]
yA_vec = solve_dual_vec(yA_vals)
yold_vals = [sp.Rational(Yv_by_idx[i].numerator, Yv_by_idx[i].denominator) for i in range(240)]
yold_vec = solve_dual_vec(yold_vals)

# Check exact inner product <W^-1 theta, -gamA>:
a1A_sp = sp.Matrix([1, 1, 2, 2, 1, 1, 1, 0])
a2A_sp = sp.Matrix([1, 1, 1, 2, 2, 1, 1, 1])
gamA_sp = sp.Matrix(gamA.tolist())
# Compute orthogonal projection onto complement of {C_A, gamma, Y_A} -> Wait, C_A (dim 2) + gamma (dim 1) + Y_A (dim 1) = 4 dims!
# Complement of those 4 dims is the 4-dim space spanned by the 5 places cT_A[0..4]!
# From B9 out.txt: copy 1..3 + place_10: find unique 5-cycle under W^6!
r_vec_gA = sp.Matrix((np.linalg.inv(W.astype(float)).T @ (C8 @ th)).tolist()) # wait exact rational:
W_sp = sp.Matrix(W.tolist())
Winv_th = W_sp.inv() * sp.Matrix(th.tolist())
assert (R_sp * C8_sp * Winv_th)[0, 0] == int((W @ R[0]) @ C8 @ th)
gA_vals = [int((W @ R[i]) @ C8 @ th) for i in range(240)]
assert all((R_sp * C8_sp * Winv_th)[i, 0] == gA_vals[i] for i in range(240))

# Build copy indicator vectors on copies 1..4 in Reading B and pull back to A:
# Notice in A and B, each copy k=1..4 gives a linear functional? Wait: cT_A[0..4] (rank 4) spans the other 4 dims!
# Read cT_A[0..4] directly by matching B9's run.py exact construction:
# In B9: place roots or W^6 orbit of simple coweights:
# Let's check span of [a1A, a2A, T3_A, yA] (4 charges WITHOUT cT) first!
sm_vecs_A = sp.Matrix.hstack(a1A_sp, a2A_sp, -gamA_sp / 2, yA_vec) # 8 x 4
# Project Winv_th onto sm_vecs_A wrt C8 inner product (Gram M = sm^T C8 sm):
G_sm = sm_vecs_A.T * C8_sp * sm_vecs_A
c_sm = G_sm.LUsolve(sm_vecs_A.T * C8_sp * Winv_th)
sm_proj = sm_vecs_A * c_sm
rem_A = Winv_th - sm_proj
say(f"  Projection of W^-1 theta onto (C_A[1], C_A[2], T3_A, Y_A):")
say(f"    coeffs = {[str(x) for x in c_sm]}")
say(f"    <rem_A, rem_A> = {sp.simplify((rem_A.T * C8_sp * rem_A)[0, 0])} (non-zero => g is NOT in span of (colour, T_3, Y_A) alone!)")

cT_A_raw = [tuple(x) for x in ln9.RA["c_turn"]]
cT_B_raw = [tuple(sum(F(int(g8[r_i, j])) * cT_A_raw[m][j] for j in range(8)) for r_i in range(8)) for m in range(5)]
cT_A_sp = [sp.Matrix([sp.Rational(x.numerator, x.denominator) for x in v]) for v in cT_A_raw]
cT_B_sp = [sp.Matrix([sp.Rational(x.numerator, x.denominator) for x in v]) for v in cT_B_raw]

# Check full 8-dim span (a1A, a2A, T3_A, yA, cT_A[0..3]) — should be EXACT with zero residual!
full_A = sp.Matrix.hstack(a1A_sp, a2A_sp, -gamA_sp / 2, yA_vec, *cT_A_sp[:4])
assert full_A.rank() == 8
coeffs_full_A = full_A.LUsolve(Winv_th)
assert (full_A * coeffs_full_A == Winv_th)
# Also symmetric zero-sum coefficients on cT_A[0..4] (by subtracting mean of c_0..c_4 since sum cT_m = 0!):
cT_part = list(coeffs_full_A[4:]) + [sp.Integer(0)]
mean_cT = sum(cT_part) / 5
cT_sym_A = [c - mean_cT for c in cT_part]
say(f"  Exact decomposition of W^-1 theta in Reading A (with zero-sum place coefficients):")
say(f"    C_A = ({coeffs_full_A[0]}, {coeffs_full_A[1]}), T3_A = {coeffs_full_A[2]}, Y_A = {coeffs_full_A[3]}")
say(f"    cT_A[0..4] = {[str(x) for x in cT_sym_A]} (sum = {sum(cT_sym_A)})")
# Check Reading B: H^-1 theta_B in (C_B1, C_B2, T3_B, Y_H=g8(Y_A), cT_B[0..4]) AND with Y_old!
a1B_sp = sp.Matrix([1, 0, 0, 0, 0, 0, 0, 0])
a2B_sp = sp.Matrix([0, 0, 1, 0, 0, 0, 0, 0])
H_sp = sp.Matrix(H.tolist())
Hinv_thB = H_sp.inv() * sp.Matrix(thB.tolist())
yH_vec = sp.Matrix(g8.tolist()) * yA_vec
full_B_YH = sp.Matrix.hstack(a1B_sp, a2B_sp, sp.Matrix([0, 1, 0, 0, 0, 0, 0, 0]) / 2, yH_vec, *cT_B_sp[:4])
c_B_YH = full_B_YH.LUsolve(Hinv_thB)
cTB_sym = [x - sum(list(c_B_YH[4:]) + [sp.Integer(0)]) / 5 for x in list(c_B_YH[4:]) + [sp.Integer(0)]]
full_B_Yold = sp.Matrix.hstack(a1B_sp, a2B_sp, sp.Matrix([0, 1, 0, 0, 0, 0, 0, 0]) / 2, yold_vec, *cT_B_sp[:4])
c_B_Yold = full_B_Yold.LUsolve(Hinv_thB)
cTB_old_sym = [x - sum(list(c_B_Yold[4:]) + [sp.Integer(0)]) / 5 for x in list(c_B_Yold[4:]) + [sp.Integer(0)]]
say(f"  Exact decomposition of H^-1 theta_B in Reading B (using Y_H): C_B=({c_B_YH[0]}, {c_B_YH[1]}), T3_B={c_B_YH[2]}, Y_H={c_B_YH[3]}, cT_B={[str(x) for x in cTB_sym]}")
say(f"  Exact decomposition of H^-1 theta_B in Reading B (using Y_old): C_B=({c_B_Yold[0]}, {c_B_Yold[1]}), T3_B={c_B_Yold[2]}, Y_old={c_B_Yold[3]}, cT_B={[str(x) for x in cTB_old_sym]}")
# Also check copy numbers sum on copies 1..4 for gA / gB!
# What is W^t values over a 30-tick day for both bits?
say("\n=== 3. Per-day (30-tick W/H ring) sums of both bits ===")
# Compute ring partition of 240 roots under W:
W_perm = [IDX[tuple((W @ R[i]).tolist())] for i in range(240)]
seen_r = set(); rings_30 = []
for i in range(240):
    if i in seen_r: continue
    cyc = []; cur = i
    while cur not in seen_r:
        seen_r.add(cur); cyc.append(cur); cur = W_perm[cur]
    rings_30.append(cyc)
ring_len_counts = dict(collections.Counter(len(c) for c in rings_30))
say(f"  W ring lengths on 240 roots: {ring_len_counts}")
ring_sums = collections.Counter()
ring_alt_sums = collections.Counter()
for cyc in rings_30:
    sg_sum = sum(rows_240[idx_r]["gA"] for idx_r in cyc)
    sb_sum = sum(rows_240[idx_r]["bA"] for idx_r in cyc)
    sg_alt = sum(((-1)**t) * rows_240[idx_r]["gA"] for t, idx_r in enumerate(cyc))
    sb_alt = sum(((-1)**t) * rows_240[idx_r]["bA"] for t, idx_r in enumerate(cyc))
    ring_sums[(len(cyc), sg_sum, sb_sum)] += 1
    ring_alt_sums[(len(cyc), abs(sg_alt), abs(sb_alt))] += 1
say(f"  Per-ring un-alternating sums (L, sum_g, sum_b): {dict(ring_sums)}")
say(f"  Per-ring alternating sums (L, |sum (-1)^t g|, |sum (-1)^t b|): {dict(sorted(ring_alt_sums.items()))}")

# 4. 4 + 4 link E16 tick-walk (Exploratory):
# Use the canonical 8-wire E16 walk (4 links L + 4 links R) with step U(q) = M(m) diag(V_L(a * q), V_R(b * q))
# where (a, b) = (b_gamma, b_gamma) for gamma-bit alone vs (b_gamma, g_theta) for both bits!
# Also compare lagged R (S_8 V_R S_8) vs unlagged!
say("\n=== 4. 4+4 E16 tick-walk with gamma bit alone vs both bits (g, b) ===")
Z8 = np.zeros((8, 8), dtype=complex)
S8f = np.array(L59.S8, float)
Revf = np.array(L59.Rev, float)
def u_half_scaled(G, qv, scale, cs=False):
    sq = scale * np.asarray(qv, float)
    A = L59.A_(sq, G); B = L59.B_(sq, G)
    U = Revf @ L59.blk(A, B) @ S8f
    return S8f @ U @ S8f if cs else U

def walk_props(a_val, b_val, m_val=0.3, lagged=False):
    # Track branches near +m_val (excluding eigenvalues near +-pi when m=0, and avoiding q<->-q sorting kinks via positive-q Vandermonde):
    Mm_f = np.cos(m_val) * np.eye(16) - 1j * np.sin(m_val) * np.block([[Z8, L59.T1.T], [L59.T1, Z8]])
    qs = np.array([0.004, 0.008, 0.012, 0.016])
    V = np.vstack([qs**0, qs**1, qs**2, qs**3]).T
    Vinv = np.linalg.inv(V)
    res_ax = {}
    for ax_n, ax_v in [("100", (1,0,0)), ("110", (1,1,0)), ("111", (1,1,1))]:
        nv = np.array(ax_v, float) / math.sqrt(sum(x*x for x in ax_v))
        def get_rest_oms(eps_v):
            qv = eps_v * nv
            UL = u_half_scaled(L59.L, qv, a_val, False)
            UR = u_half_scaled(L59.R, qv, b_val, lagged)
            U16 = Mm_f @ np.block([[UL, Z8], [Z8, UR]])
            # Eigenphases -angle(e) closest to +m_val (for m=0 there are 10 at 0 and 6 at +-pi; for m=0.3 there are 5 near +m, 5 near -m, 6 near +-pi):
            angs = np.array([-float(np.angle(e)) for e in np.linalg.eigvals(U16)])
            d_m = np.abs(((angs - m_val + math.pi) % (2 * math.pi)) - math.pi)
            keep_n = 10 if m_val == 0.0 else 5
            idx_k = np.argsort(d_m)[:keep_n]
            oms = m_val + (((angs[idx_k] - m_val + math.pi) % (2 * math.pi)) - math.pi)
            return np.sort(oms)
        Ymat = np.array([get_rest_oms(eps_v) - m_val for eps_v in qs])
        uniq_c1 = []
        uniq_c2 = []
        for bi in range(Ymat.shape[1]):
            cs = Vinv @ Ymat[:, bi]
            uniq_c1.append(round(float(cs[1]), 5))
            uniq_c2.append(round(float(cs[2]), 5))
        res_ax[ax_n] = {
            "c1_unique": sorted(set(uniq_c1)),
            "c2_unique": sorted(set(uniq_c2)),
        }
    return res_ax

# Test all distinct (|b_gamma|, |g_theta|) pairs occurring in the 240 roots, PLUS gamma-only (a=b_gamma, b=b_gamma) and (a=b_gamma, b=0):
pair_mags = sorted({(abs(b), abs(g)) for (g, b) in joint_A.keys()})
walk_table = []
# First gamma-bit alone:
say("  [Gamma bit alone on both 4-link halves: (a, b) = (|b_gamma|, |b_gamma|)]")
for bg_mag in (0, 1, 2):
    w0 = walk_props(bg_mag, bg_mag, m_val=0.0, lagged=False)
    wm = walk_props(bg_mag, bg_mag, m_val=0.3, lagged=False)
    wl = walk_props(bg_mag, bg_mag, m_val=0.3, lagged=True)
    cnt = sum(joint_A[(g, b)] for (g, b) in joint_A if abs(b) == bg_mag)
    say(f"    |b_gam|={bg_mag} ({cnt:3d} roots): m=0 speeds[100]={w0['100']['c1_unique']} | m=0.3 unlag c1={wm['100']['c1_unique']}, c2={wm['100']['c2_unique']} | lag c1={wl['100']['c1_unique']}, c2[100]={wl['100']['c2_unique']}, c2[111]={wl['111']['c2_unique']}")
    walk_table.append({"mode": "gamma_both", "b": bg_mag, "g": bg_mag, "roots": cnt, "m0": w0, "m03_unlag": wm, "m03_lag": wl})

say("  [Gamma on L_4, nothing on R_4: (|b_gamma|, 0)]")
for bg_mag in (1, 2):
    w0 = walk_props(bg_mag, 0, m_val=0.0, lagged=False)
    wm = walk_props(bg_mag, 0, m_val=0.3, lagged=False)
    wl = walk_props(bg_mag, 0, m_val=0.3, lagged=True)
    cnt = sum(joint_A[(g, b)] for (g, b) in joint_A if abs(b) == bg_mag)
    say(f"    (|b_gam|={bg_mag}, 0) ({cnt:3d} roots): m=0 speeds[100]={w0['100']['c1_unique']} | m=0.3 unlag c1[100]={wm['100']['c1_unique']} (DRIFTS!), lag c1={wl['100']['c1_unique']}, c2[100]={wl['100']['c2_unique']}")
    walk_table.append({"mode": "gamma_L_only", "b": bg_mag, "g": 0, "roots": cnt, "m0": w0, "m03_unlag": wm, "m03_lag": wl})

say("  [Both bits on 4+4 links: (|b_gamma|, |g_theta|) across all occurring cells]")
for (bg_mag, gg_mag) in pair_mags:
    w0 = walk_props(bg_mag, gg_mag, m_val=0.0, lagged=False)
    wm = walk_props(bg_mag, gg_mag, m_val=0.3, lagged=False)
    wl = walk_props(bg_mag, gg_mag, m_val=0.3, lagged=True)
    cnt = sum(joint_A[(g, b)] for (g, b) in joint_A if abs(b) == bg_mag and abs(g) == gg_mag)
    say(f"    (|b|={bg_mag}, |g|={gg_mag}) ({cnt:3d} roots): m=0 speeds[100]={w0['100']['c1_unique']} | m=0.3 unlag c1[100]={wm['100']['c1_unique']} | lag c1[100]={wl['100']['c1_unique']}, c2[100]={wl['100']['c2_unique']}, c2[111]={wl['111']['c2_unique']}")
    walk_table.append({"mode": "both_4_plus_4", "b": bg_mag, "g": gg_mag, "roots": cnt, "m0": w0, "m03_unlag": wm, "m03_lag": wl})

RES = dict(
    T3_mismatch_A=T3_mismatch_A,
    T3_mismatch_B=T3_mismatch_B,
    joint_hist={f"({g},{b})": cnt for (g, b), cnt in sorted(joint_A.items())},
    joint_kindsA={f"({g},{b})": dict(sorted(cell_kindsA[(g, b)].items())) for (g, b) in sorted(joint_A.keys())},
    joint_classesB={f"({g},{b})": dict(sorted(cell_classesB[(g, b)].items())) for (g, b) in sorted(joint_B.keys())},
    charge_fit_A_sm_only_residual=str(sp.simplify((rem_A.T * C8_sp * rem_A)[0, 0])),
    charge_fit_A_full=dict(
        C_A=[str(coeffs_full_A[0]), str(coeffs_full_A[1])],
        T3_A=str(coeffs_full_A[2]), Y_A=str(coeffs_full_A[3]),
        cT_A=[str(x) for x in cT_sym_A],
    ),
    charge_fit_B_YH=dict(
        C_B=[str(c_B_YH[0]), str(c_B_YH[1])],
        T3_B=str(c_B_YH[2]), Y_H=str(c_B_YH[3]),
        cT_B=[str(x) for x in cTB_sym],
    ),
    charge_fit_B_Yold=dict(
        C_B=[str(c_B_Yold[0]), str(c_B_Yold[1])],
        T3_B=str(c_B_Yold[2]), Y_old=str(c_B_Yold[3]),
        cT_B=[str(x) for x in cTB_old_sym],
    ),
    W_ring_lengths=ring_len_counts,
    ring_sums={str(k): v for k, v in ring_sums.items()},
    ring_alt_sums={str(k): v for k, v in ring_alt_sums.items()},
    walk_4_plus_4=walk_table,
    table_240=rows_240,
)
with open(os.path.join(HERE, "results.json"), "w") as f: json.dump(RES, f, indent=2)
with open(os.path.join(HERE, "out.txt"), "w") as f: f.write("\n".join(lines) + "\n")
say("DONE B11.")

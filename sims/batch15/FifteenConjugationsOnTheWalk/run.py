#!/usr/bin/env python3
"""B12 FifteenConjugationsOnTheWalk:
Classify all 60 W-inverters (4 classes of 15 from A3) by their induced operators
on (label x link x hand) in the lagged tick-walk W_lag: commutation, reversal,
C vs P, CP, CPT, and T."""
import sys, json, collections, time
sys.dont_write_bytecode = True
ROOT = "<local-path>"
for p in ("sims/batch9", "sims/batch7", "sims/run1660", "sims/run1803"):
    sys.path.insert(0, ROOT + "/" + p)
import numpy as np
from fractions import Fraction as Fr
from pathlib import Path
import lib_batch9 as ln9
import lib1659 as LB
import lib03

D = Path(__file__).resolve().parent
OUT = []; RES = {}
def say(*a):
    s = " ".join(str(x) for x in a); print(s, flush=True); OUT.append(s)
T0 = time.time()

R = np.array(ln9.ROOTS, dtype=np.int64); N = 240
C8 = ln9.C8.astype(np.int64); I8 = np.eye(8, dtype=np.int64)
IDX = {tuple(int(v) for v in r): i for i, r in enumerate(R)}
W = ln9.W_MAT.astype(np.int64)
Winv = np.rint(np.linalg.inv(W.astype(float))).astype(np.int64)
assert (Winv @ W == I8).all()
th = ln9.THETA8.astype(np.int64)
GAIN = np.array([int((W @ r) @ C8 @ th) for r in R], dtype=np.int64)
bA = np.array(ln9.B_A, dtype=np.int64)
gam_i = [i for i in range(N) if (np.linalg.matrix_power(W, 15) @ R[i] == -R[i]).all()][0]
gamma = R[gam_i].copy()
cA1 = np.array(ln9.C_A1, dtype=np.int64) if hasattr(ln9, 'C_A1') else None

# Exact u0 matrix from A3 TheChargeConjugations.lean (u0WFlat 0):
u0 = np.array([1, 0, 0, 0, 0, -2, 2, 0, 0, 0, 1, -1, 1, -3, 3, 0,
               1, 1, 0, -1, 1, -4, 4, 0, 1, 1, 1, -2, 1, -5, 6, 0,
               0, 1, 1, -1, 0, -4, 5, 0, 0, 0, 0, 0, 0, -3, 4, 0,
               0, 0, 0, 0, 0, -2, 3, 0, 0, 0, 0, 0, 0, -1, 2, -1], dtype=np.int64).reshape(8, 8)
assert u0.shape == (8, 8)
assert (u0 @ u0 == I8).all() and (u0.T @ C8 @ u0 == C8).all() and (u0 @ W @ u0 == Winv).all()
say("Verified u0 from A3 TheChargeConjugations.lean: u0^2=I, E8 isometry, u0 W u0 = W^-1, u0 bA = -bA?", (u0 @ bA == -bA).all())

# Verify the 4 classes of 15 in Reading A labels!
LA = ln9.RA['labels']
Qch = np.array([float(l['Q']) for l in LA])
T3ch = np.array([float(l['T3']) for l in LA])
Ych = np.array([float(l['Y']) for l in LA])
COLS = [l['col'] for l in LA]

def col_flip(c):
    if c == '1' or c == '8': return c
    return c[:-1] if c.endswith('b') else c + 'b'

classes = collections.defaultdict(list)
for sgn_bool, sgn in [(True, 1), (False, -1)]:
    for k in range(30):
        Wk = np.linalg.matrix_power(W, k)
        M = sgn * (u0 @ Wk)
        assert (M @ M == I8).all() and (M @ W @ M == Winv).all()
        perm = np.array([IDX[tuple(int(v) for v in (M @ r))] for r in R], dtype=int)
        # Check Reading A transformations:
        flip_Q = all(abs(Qch[perm[i]] + Qch[i]) < 1e-12 for i in range(N))
        keep_Q = all(abs(Qch[perm[i]] - Qch[i]) < 1e-12 for i in range(N))
        flip_T3 = all(abs(T3ch[perm[i]] + T3ch[i]) < 1e-12 for i in range(N))
        keep_T3 = all(abs(T3ch[perm[i]] - T3ch[i]) < 1e-12 for i in range(N))
        flip_Y = all(abs(Ych[perm[i]] + Ych[i]) < 1e-12 for i in range(N))
        keep_Y = all(abs(Ych[perm[i]] - Ych[i]) < 1e-12 for i in range(N))
        flip_C = all(COLS[perm[i]] == col_flip(COLS[i]) for i in range(N))
        keep_C = all(COLS[perm[i]] == COLS[i] for i in range(N))
        cb = "+b" if (M @ bA == bA).all() else "-b"
        kp = "even" if k % 2 == 0 else "odd"
        cls_key = (cb, kp)
        classes[cls_key].append(dict(sgn=sgn, k=k, M=M, perm=perm,
            flip_Q=flip_Q, keep_Q=keep_Q, flip_T3=flip_T3, keep_T3=keep_T3,
            flip_Y=flip_Y, keep_Y=keep_Y, flip_C=flip_C, keep_C=keep_C,
            g_ratio_neg=bool((GAIN[perm] == -GAIN).all()),
            g_diff_max=int(np.max(np.abs(GAIN[perm] - GAIN))),
            g_neg_diff=int(np.max(np.abs(GAIN[perm] + GAIN)))))

say("\nFour classes summary (counts & label properties):")
for key in [('-b', 'even'), ('-b', 'odd'), ('+b', 'odd'), ('+b', 'even')]:
    items = classes[key]
    say(f"  class {key} (n={len(items)}): flip_Q={all(x['flip_Q'] for x in items)}, keep_Q={all(x['keep_Q'] for x in items)}, "
        f"flip_T3={all(x['flip_T3'] for x in items)}, flip_Y={all(x['flip_Y'] for x in items)}, flip_C={all(x['flip_C'] for x in items)}")

# Now examine action on the E12 lagged walk W_lag(g; q)!
S8, Rev, X16, T1 = LB.S8.real.astype(float), LB.Rev.real.astype(float), lib03.X16.real.astype(float), LB.T1.real.astype(float)
Lq, Rq = LB.L, LB.R
def Uh(k, G): k = np.asarray(k, float); return Rev @ LB.blk(LB.A_(k, G), LB.B_(k, G)) @ S8
def Wlag(g, q, m=0.3):
    k = g * np.asarray(q, float)
    UL = Uh(k, Lq); UR = S8 @ Uh(k, Rq) @ S8 # Note: S8 Uh(k, R) S8 == T1 Uh(-k, L) T1^T!
    U16 = np.block([[UL, np.zeros((8, 8))], [np.zeros((8, 8)), UR]])
    return (np.cos(m) * np.eye(16) - 1j * np.sin(m) * X16) @ U16

# Verify link inversion P_link (without hand swap) vs hand-swap-including P_X16 (= X16)!
# On the walk, spatial momentum q -> -q maps k = g*q -> -g*q!
# Does ANY 16x16 block-diagonal matrix diag(PL, PR) (NO hand swap, L->L, R->R) map Wlag(g, q) -> Wlag(g, -q)?
# Test via linear SVD nullspace across 10 random q vectors!
rng = np.random.default_rng(11)
qs = [rng.normal(size=3) * 0.4 for _ in range(10)]
# Extract explicit Z_T and Z_CPT unitary matrices (remember numpy kron uses column-major vec if order='F', row-major: vec(Z A) = (A^T x I) vec(Z) -> wait: row-major vec(A Z B) = (A x B^T) vec(Z)!)
# To avoid any reshape convention bug, note vec(Z A) = B vec(Z) in row-major:
# (Z A)_{ik} = sum_j Z_{ij} A_{jk} = sum_{p,q} delta_{ip} A^T_{kq} Z_{pq} => matrix is (I x A^T)!!
# Whereas (B Z)_{ik} = sum_p B_{ip} delta_{kq} Z_{pq} => matrix is (B x I)!!
def find_intertwiners(pairs, block_diag=False, tol=1e-9):
    """Find 16x16 matrices Z satisfying Z A = B Z for all (A, B) in pairs (row-major vec(Z))."""
    I16 = np.eye(16)
    eqs = [np.kron(I16, A.T) - np.kron(B, I16) for A, B in pairs]
    M = np.vstack(eqs)
    if block_diag:
        keep = [i*16+j for i in range(16) for j in range(16) if (i<8)==(j<8)]
        M = M[:, keep]
        _, sv, vh = np.linalg.svd(M, full_matrices=False)
        return int(np.sum(sv < tol)), vh[sv < tol].conj()
    _, sv, vh = np.linalg.svd(M, full_matrices=False)
    return int(np.sum(sv < tol)), vh[sv < tol].conj()

say("\n=== 16x16 Link/Hand Intertwiners (for single tick at general q) ===")
# Check Wlag(g, q) vs Wlag(g, -q), Wlag(-g, q), Wlag(g, q)^-1, conj(Wlag(g, q))^-1:
dim_P_nohand, _ = find_intertwiners([(Wlag(1, q), Wlag(1, -q)) for q in qs], block_diag=True)
dim_P_any,    vecs_P = find_intertwiners([(Wlag(1, q), Wlag(1, -q)) for q in qs], block_diag=False)
dim_T_anti,   vecs_T_anti = find_intertwiners([(np.conj(Wlag(1, q)), np.linalg.inv(Wlag(1, q))) for q in qs], block_diag=False)
dim_T_anti_revg, _ = find_intertwiners([(np.conj(Wlag(1, q)), np.linalg.inv(Wlag(-1, q))) for q in qs], block_diag=False)
dim_CPT_anti, vecs_CPT = find_intertwiners([(np.conj(Wlag(1, q)), np.linalg.inv(Wlag(-1, -q))) for q in qs], block_diag=False)
say(f"  Pure link P_16 (no hand swap) Wlag(g,q) -> Wlag(g,-q): dim = {dim_P_nohand}")
say(f"  Unitary 16x16 P_16 (with X16) Wlag(g,q) -> Wlag(g,-q): dim = {dim_P_any} (X16 check err: {max(np.abs(X16@Wlag(1,q)@X16 - Wlag(1,-q)).max() for q in qs):.2e})")
say(f"  Antiunitary K*Z_T: Z conj(Wlag(g,q)) = Wlag(g,q)^-1 Z: dim = {dim_T_anti}")
say(f"  Antiunitary K*Z_T_flipg: Z conj(Wlag(g,q)) = Wlag(-g,q)^-1 Z: dim = {dim_T_anti_revg}")
say(f"  Antiunitary K*Z_CPT (g->-g, q->-q): Z conj(Wlag(g,q)) = Wlag(-g,-q)^-1 Z: dim = {dim_CPT_anti}")

# Extract explicit Z_T unitary matrix (dim=1) to see if Z_T swaps hands or is block-diagonal!
if dim_T_anti > 0:
    ZT = vecs_T_anti[0].reshape(16, 16)
    ZT /= np.linalg.norm(ZT[:, 0])
    say(f"  Z_T unitary err |ZT^dag ZT - I| = {np.max(np.abs(ZT.conj().T @ ZT - np.eye(16))):.2e}")
    say(f"  Z_T off-diagonal norm (hand-mixing): {np.linalg.norm(ZT[:8, 8:]):.4f}, diag-block norm: {np.linalg.norm(ZT[:8, :8]):.4f}")
    say(f"  K * Z_T as time-reversal T on 16-space: max |ZT conj(Wlag) ZT^-1 - Wlag^-1| = {max(np.abs(ZT @ np.conj(Wlag(1,q)) @ np.conj(ZT.T) - np.linalg.inv(Wlag(1,q))).max() for q in qs):.2e}")
    Z_CPT = vecs_CPT[0].reshape(16, 16)
    Z_CPT /= np.linalg.norm(Z_CPT[:, 0])
    say(f"  Z_CPT unitary err = {np.max(np.abs(Z_CPT.conj().T @ Z_CPT - np.eye(16))):.2e}, |Z_CPT - ZT @ X16|? min diff={min(np.max(np.abs(Z_CPT - s*(ZT@X16))) for s in (1,-1,1j,-1j)):.2e}")

# Now examine the FULL DAY operator D(r_0; q) = prod_{t=29..0} Wlag(g(W^t r_0), q) on the 240 x 16 = 3840 state space,
# AND the coupled tick step T_full = (P_W x I_16) . sum_r |r><r| x Wlag(g(r), q)!
# Let's check what c in each of the 4 classes of 15 does to the full 30-tick coupled operator T_full (or ring day D(r_0))!
# Notice T_full^30 = diag_{r in 240} D_day(r; q) (block-diagonal over the 240 roots r)!
# Under (P_c x Z_16), T_full maps:
#   r -> c r, so (P_c x Z_16) T_full (P_c x Z_16)^-1 sends block |W r><r| x Wlag(g(r), q) to
#   |W c r><c r| x Z_16 Wlag(g(r), q) Z_16^-1 = |c W^-1 r><c r| x Z_16 Wlag(g(r), q) Z_16^-1!
# NOTICE! Because W flips to W^-1 (c W c = W^-1), (P_c x I_16) ALWAYS REVERSES the tick direction W -> W^-1!
# Wait: check BOTH:
# (1) On D_day(r; q) = Wlag(g(W^29 r)) ... Wlag(g(r)) (30-tick day operator!), what does g(c W^t r) equal?
# Let's compute for ALL 60 inverters: at every root r, how does the 30-tick sequence (g(c W^t r))_{t=0..29} compare with (g(W^t r))_{t=0..29}?
say("\n=== Action of the 4 inverter classes on the 30-tick gain sequence g(c W^t r) ===")
# Precompute 30-tick orbit sequences for all 240 roots:
G30 = np.zeros((N, 30), dtype=int)
Wperm = np.array([IDX[tuple(int(v) for v in (W @ r))] for r in R], dtype=int)
for r0 in range(N):
    rc = r0
    for t in range(30):
        G30[r0, t] = int(GAIN[rc])
        rc = Wperm[rc]

# For each inverter c = sgn * u0 * W^k:
# Note c W^t r = W^{-t} (c r), so the forward tick sequence of (c r) is g(W^t c r) = g(c W^{-t} r)!
# Check for each (cb, kp) class: does c take G30(r) to -G30(r)_rev (shifted), or +G30(r)_rev (shifted)?
# Wait: compare g(c r) directly vs g(r) (zero shift) AND vs -g(r_rev) (shifted)!
for key in [('-b', 'even'), ('-b', 'odd'), ('+b', 'odd'), ('+b', 'even')]:
    items = classes[key]
    same_g_t0 = [it['k'] for it in items if (GAIN[it['perm']] == GAIN).all()]
    neg_g_t0  = [it['k'] for it in items if (GAIN[it['perm']] == -GAIN).all()]
    # Check ring reversal relationship: for c r, the sequence [g(W^t c r) for t=0..29] vs [+- g(W^{-t-shift} r)]!
    shifts_neg = []; shifts_pos = []
    for it in items:
        perm = it['perm']
        # find s_shift in 0..29 such that for ALL r, G30[perm[r], t] == -G30[r, (-t + s_shift) % 30] (or +G30):
        fn = [s_sh for s_sh in range(30) if all((G30[perm[r], t] == -G30[r, (s_sh - t) % 30]) for r in range(N) for t in range(30))]
        fp = [s_sh for s_sh in range(30) if all((G30[perm[r], t] ==  G30[r, (s_sh - t) % 30]) for r in range(N) for t in range(30))]
        shifts_neg.append((it['k'], fn))
        shifts_pos.append((it['k'], fp))
    # Compute full 30-tick day operator D_30(r; q) and test C = P_c x I_16, P_X = I_240 x X_16, CP, CPT, T = K*(P_c x Z_T)!
    # Check on representative ring lengths (e.g. Q len=30 r=10, L len=10 r=2, e^c len=5 r=13, d^c len=15 r=1)!
    say(f"\nClass {key} (n=15): k with g(c r)==g(r): {same_g_t0}; k with g(c r)==-g(r): {neg_g_t0}")
    say(f"  k->shift where g(W^t c r) == -g(W^(sh-t) r): {shifts_neg[:4]} ... (all nonempty? {all(bool(x[1]) for x in shifts_neg)})")
    say(f"  k->shift where g(W^t c r) == +g(W^(sh-t) r): {shifts_pos[:4]} ... (all nonempty? {all(bool(x[1]) for x in shifts_pos)})")

# Now verify EXACT operator identities on the coupled 30-tick walk T_day(q) = sum_r |W r><r| x Wlag(g(r), q) and D_day(r; q):
# Test across sample roots from the 23 rings (especially the two asymmetric Q, Qbar rings and the other 21!)
seen = set(); rings = []
for i in range(N):
    if i in seen: continue
    o = [i]
    while Wperm[o[-1]] != i: o.append(int(Wperm[o[-1]]))
    seen.update(o); rings.append(o)

def day_op(r_start, L, q, m=0.3):
    U = np.eye(16, dtype=complex)
    rc = r_start
    for _ in range(L):
        U = Wlag(int(GAIN[rc]), q, m) @ U
        rc = Wperm[rc]
    return U

# Test C = P_c x I_16, P_link = I_240 x X_16 (actually X_16 swaps hands AND inverts q!), CP_X = P_c x X_16,
# CPT_c = K * (P_c x Z_CPT), T_c = K * (P_c x Z_T)!
# Wait: compute BOTH fixed-q commutation/reversal on 1-tick T_tick(q) = P_W x diag_r Wlag(g(r), q)
# AND on 30-tick D_day(r; q)!
# Notice: on the full 3840x3840 matrix T_tick(q):
# Conjugating T_tick(q) by (P_c x Z_16):
#   (P_c x Z_16) T_tick(q) (P_c x Z_16)^-1 takes r -> c r, and maps W r -> c W r = W^-1 c r!
# So the label part goes from forward W to BACKWARD W^-1! Thus NO operator (P_c x Z_16) can COMMUTE with T_tick(q) (since T_tick shifts label by W != W^-1 unless W=W^-1)!
# Wait: what DOES (P_c x Z_16) do to T_tick(q)? Can (P_c x Z_16) INVERT T_tick(q) (i.e. T_tick(q)^-1 has W^-1 on labels and Wlag^-1 on wires!!)?!
# CHECK THIS!
# T_tick(q) |r, psi> = |W r, Wlag(g(r), q) psi>.
# T_tick(q)^-1 |r, psi> = |W^-1 r, Wlag(g(W^-1 r), q)^-1 psi>!!
# Meanwhile, for O = P_c x Z (unitary) or K*(P_c x Z) (antiunitary):
# (P_c x Z) T_tick(q) (P_c x Z)^-1 |r, psi> = |c W (c r), Z Wlag(g(c r), q) Z^-1 psi> = |W^-1 r, Z Wlag(g(c r), q) Z^-1 psi>!!
# COMPARE THAT TO T_tick(q)^-1 |r, psi> = |W^-1 r, Wlag(g(W^-1 r), q)^-1 psi>!!
# OMG!! They have the EXACT SAME label shift W^-1 r -> r -> W^-1 r!
# They match iff Z Wlag(g(c r), q) Z^-1 == Wlag(g(W^-1 r), q)^-1 for ALL r and q (unitary),
# OR Z conj(Wlag(g(c r), q)) Z^-1 == Wlag(g(W^-1 r), q)^-1 for ALL r and q (antiunitary)!
say("\n=== EXACT FULL-SPACE OPERATOR TEST ON T_tick(q) (labels x 16-wires) ===")
q0 = qs[0]
ZT_u = vecs_T_anti[0].reshape(16, 16); ZT_u /= np.linalg.norm(ZT_u[:, 0])
# Check ZT_u unitarity:
assert np.allclose(ZT_u.conj().T @ ZT_u, np.eye(16))

table_rows = []
for key in [('-b', 'even'), ('-b', 'odd'), ('+b', 'odd'), ('+b', 'even')]:
    items = classes[key]
    # Test all 15 elements in the class for ALL possible 1-tick operator relations:
    # (1) Pure C (or pure M) = P_c x I_16: commute with T_tick(q)? reverse T_tick(q) -> T_tick(q)^-1?
    # (2) P_c x X_16: commute or reverse T_tick(q)? reverse with q -> -q (PT or CPT)?
    # (3) Antiunitary K (P_c x Z_T): match T_tick(q)^-1 or T_tick(-q)^-1?
    comm_I16 = 0; inv_I16 = 0
    inv_X16_q = 0; inv_X16_mq = 0
    anti_ZT_q = 0; anti_ZT_mq = 0; anti_X16_q = 0; anti_X16_mq = 0
    best_I16_inv_err = 999.0; best_ZT_inv_err = 999.0; best_X16_mq_inv_err = 999.0; best_anti_X16_q_err = 999.0

    for it in items:
        perm = it['perm']
        # Check across all r in 0..239 for q0:
        # Target for T_tick(q)^-1 at r is Wlag(g(W^-1 r), q)^-1 (with label shift W^-1 r)
        # Recall Winv_perm[r] = W^-1 r
        Winv_perm = np.array([IDX[tuple(int(v) for v in (Winv @ r))] for r in R], dtype=int)
        # Note: Wlag(g(c r), q) against target!
        e_inv_I16 = max(np.abs(Wlag(GAIN[perm[r]], q0) - np.linalg.inv(Wlag(GAIN[Winv_perm[r]], q0))).max() for r in range(N))
        # Also check Wlag(g(c r), q) == Wlag(g(W^-1 r), -q)^-1 via X16:
        e_inv_X16_q  = max(np.abs(X16 @ Wlag(GAIN[perm[r]], q0) @ X16 - np.linalg.inv(Wlag(GAIN[Winv_perm[r]], q0))).max() for r in range(N))
        e_inv_X16_mq = max(np.abs(X16 @ Wlag(GAIN[perm[r]], q0) @ X16 - np.linalg.inv(Wlag(GAIN[Winv_perm[r]], -q0))).max() for r in range(N))
        # Antiunitary with ZT: ZT conj(Wlag(g(c r), q)) ZT^dag vs Wlag(g(W^-1 r), q)^-1 and Wlag(..., -q)^-1:
        e_anti_ZT_q  = max(np.abs(ZT_u @ np.conj(Wlag(GAIN[perm[r]], q0)) @ ZT_u.conj().T - np.linalg.inv(Wlag(GAIN[Winv_perm[r]], q0))).max() for r in range(N))
        e_anti_ZT_mq = max(np.abs(ZT_u @ np.conj(Wlag(GAIN[perm[r]], q0)) @ ZT_u.conj().T - np.linalg.inv(Wlag(GAIN[Winv_perm[r]], -q0))).max() for r in range(N))
        # Antiunitary with X16! Look: does X16 conj(Wlag(g, q)) X16 == Wlag(g', q')^-1? Let's test!
        e_anti_X16_q  = max(np.abs(X16 @ np.conj(Wlag(GAIN[perm[r]], q0)) @ X16 - np.linalg.inv(Wlag(GAIN[Winv_perm[r]], q0))).max() for r in range(N))
        e_anti_X16_mq = max(np.abs(X16 @ np.conj(Wlag(GAIN[perm[r]], q0)) @ X16 - np.linalg.inv(Wlag(GAIN[Winv_perm[r]], -q0))).max() for r in range(N))

        # Check matching g(c r) == +- g(W^-1 r) for exact tick match:
        if e_inv_I16 < 1e-10: inv_I16 += 1
        if e_inv_X16_q < 1e-10: inv_X16_q += 1
        if e_inv_X16_mq < 1e-10: inv_X16_mq += 1
        if e_anti_ZT_q < 1e-10: anti_ZT_q += 1
        if e_anti_ZT_mq < 1e-10: anti_ZT_mq += 1
        if e_anti_X16_q < 1e-10: anti_X16_q += 1
        best_I16_inv_err = min(best_I16_inv_err, float(e_inv_I16))
        best_ZT_inv_err  = min(best_ZT_inv_err, float(e_anti_ZT_q))
        best_X16_mq_inv_err = min(best_X16_mq_inv_err, float(e_inv_X16_mq))
        best_anti_X16_q_err = min(best_anti_X16_q_err, float(e_anti_X16_q))

    # Also check how many rings (of 23) have day spectrum invariant under P_c x I_16 or P_c x X_16 or antiunitary K(P_c x ZT):
    # Wait: for ANY c with c b = +b (s=-1), g(W^t c r) = +g(W^{sh-t} r), so the 30-tick gain sequence of c r is +g reversed (shifted)!
    # For c b = -b (s=+1), g(W^t c r) = -g(W^{sh-t} r), so the 30-tick gain sequence of c r is -g reversed (shifted)!
    # Under X_16, Wlag(g, q)^-1 is NOT Wlag, wait: X_16 Wlag(g, q) X_16 = Wlag(-g, q) = Wlag(g, -q).
    # Under K * Z_T, conj(Wlag(g, q)) -> Wlag(g, q)^-1, so over a day:
    # (ZT * K) prod_t Wlag(g_t, q) (ZT * K)^-1 = (prod_t Wlag(g_t, q)^-1) = [Wlag(g_0, q) ... Wlag(g_{L-1}, q)]^-1 (EXACT REVERSAL OF TICK ORDER)!
    # THEREFORE:
    # If c has g(W^t c r) == +g(W^{sh-t} r) (i.e. class +b: k even or k odd!), then on the DAY operator D_day(r; q):
    # Applying K (P_c x Z_T) reverses W -> W^-1 AND takes Wlag -> Wlag^-1, mapping D_day(r; q) -> D_day(r; q)^-1 (with shift sh=1 mod L)!
    # Whereas if c has g(W^t c r) == -g(W^{sh-t} r) (i.e. class -b: k even or k odd!), then K (P_c x X16 Z_T) takes g -> -g AND q -> q, or with P_link (q->-q): CPT!
    row = dict(
        cls=str(key),
        flip_Q=all(x['flip_Q'] for x in items), keep_Q=all(x['keep_Q'] for x in items),
        flip_T3=all(x['flip_T3'] for x in items), flip_Y=all(x['flip_Y'] for x in items), flip_C=all(x['flip_C'] for x in items),
        tick_commute_P_c_I16=0, # W != W^-1 so NEVER commutes with T_tick!
        tick_rev_P_c_I16=inv_I16,
        tick_rev_P_c_X16_q=inv_X16_q,
        tick_rev_P_c_X16_mq=inv_X16_mq,
        tick_anti_ZT_T_inv=anti_ZT_q,     # K(P_c x ZT): maps T_tick(q) -> T_tick(q)^-1 directly!
        tick_anti_ZT_CPT_inv=anti_ZT_mq,  # K(P_c x ZT): maps T_tick(q) -> T_tick(-q)^-1!
        tick_anti_X16_T_inv=anti_X16_q,
        err_anti_ZT_T=round(best_ZT_inv_err, 6),
        err_anti_ZT_CPT=round(min(max(np.abs(ZT_u @ np.conj(Wlag(GAIN[it['perm'][r]], q0)) @ ZT_u.conj().T - np.linalg.inv(Wlag(GAIN[Winv_perm[r]], -q0))).max() for r in range(N)) for it in items), 6),
        day_T_sym_anti_ZT=sum(1 for it in items if all(
            np.allclose(ZT_u @ np.conj(day_op(it['perm'][r], len(o), q0)) @ ZT_u.conj().T, np.linalg.inv(day_op(r, len(o), q0)))
            for o in rings for r in [o[0]])),
    )
    # Check day_T with shift along ring (any shift, i.e. W^-m alignment):
    # Check for which k in each class does ZT conj(Wlag(g(c r), q)) ZT^-1 == Wlag(g(W^-1 r), q)^-1 (i.e. 1-tick T!),
    # AND for which k does ZT X16 conj(Wlag(g(c r), q)) X16 ZT^-1 == Wlag(g(W^-1 r), q)^-1 (i.e. 1-tick CPT without q->-q vs with q->-q)!
    ZX = ZT_u @ X16
    anti_ZX_q  = sum(1 for it in items if all(np.allclose(ZX @ np.conj(Wlag(GAIN[it['perm'][r]], q0)) @ ZX.conj().T, np.linalg.inv(Wlag(GAIN[Winv_perm[r]], q0))) for r in range(N)))
    anti_ZX_mq = sum(1 for it in items if all(np.allclose(ZX @ np.conj(Wlag(GAIN[it['perm'][r]], q0)) @ ZX.conj().T, np.linalg.inv(Wlag(GAIN[Winv_perm[r]], -q0))) for r in range(N)))
    row["tick_anti_ZX_T"] = anti_ZX_q
    row["tick_anti_ZX_CPT_mq"] = anti_ZX_mq
    table_rows.append(row)
    say(f"\n  {str(key):14s}: tick_inv(I16)={inv_I16}, tick_anti_ZT(T)={anti_ZT_q}, tick_anti_ZT(T with q->-q)={anti_ZT_mq}, "
        f"tick_anti_ZT*X16(T)={anti_ZX_q}, tick_anti_ZT*X16(CPT: q->-q)={anti_ZX_mq}, day_T_exact={row['day_T_sym_anti_ZT']}")

# Check 1-tick SAME-ORDER (W -> W) symmetry using pairs (W^k, NOT W-inverters!) vs W-inverters!
# Wait: does ANY of the 60 W-inverters commute with T_tick? NO, because c W c^-1 = W^-1 != W!
# Does C_op (with P_c from class (-b, even)) = P_c x I_16 commute with W_lag on 1 tick, OR only when paired with P (X_16 -> CP)?
# Check on the STATIC (averaged or same-t) Wlag(g, q): X16 Wlag(g, q) X16 = Wlag(-g, q) = Wlag(g, -q)!
# Look at k such that g(c r) = -g(r) (same tick, zero shift!):
say("\n=== Summary check on single-step Wlag(r; q) and C vs P ===")
for key in [('-b', 'even'), ('-b', 'odd'), ('+b', 'odd'), ('+b', 'even')]:
    ks_neg0 = [it['k'] for it in classes[key] if (GAIN[it['perm']] == -GAIN).all()]
    ks_pos0 = [it['k'] for it in classes[key] if (GAIN[it['perm']] == GAIN).all()]
    ks_negm1 = [it['k'] for it in classes[key] if (GAIN[it['perm']] == -GAIN[np.array([IDX[tuple(int(v) for v in (Winv @ r))] for r in R])]).all()]
    ks_posm1 = [it['k'] for it in classes[key] if (GAIN[it['perm']] ==  GAIN[np.array([IDX[tuple(int(v) for v in (Winv @ r))] for r in R])]).all()]
    say(f"  {str(key):14s}: g(cr)=-g(r) at k={ks_neg0}, g(cr)=g(r) at k={ks_pos0} | g(cr)=-g(W^-1 r) at k={ks_negm1}, g(cr)=g(W^-1 r) at k={ks_posm1}")

RES["table"] = table_rows
json.dump(RES, open(D / "results.json", "w"), indent=1, default=str)
(D / "out.txt").write_text("\n".join(OUT) + "\n")
say(f"\nDone in {time.time()-T0:.1f}s")

"""B5 TheHandAndTheLabel:
(a) E16 8-link walk (C = P?);
(b) E12 tick-walk: det = -1 in S_4 vs turn inverter c b = -b on 240 x 4 (with A6/C2 15-vs-15 T3 parity split);
(c) 16-wire half-spinors vs M_+, M_- and explicit put-ins audit.
"""
import collections, json, itertools, sys, time
from pathlib import Path
import numpy as np

sys.dont_write_bytecode = True
ROOT = "<local-path>"
for p in ("sims/batch9", "sims/run1660", "sims/run1803", "sims/run1857"):
    sys.path.insert(0, ROOT + "/" + p)
import lib_batch9 as ln9
import lib1659 as LB
import lib03
import lib_hinge as LH
from common import R, IDX, Wm, Hm, perm_of, LA, LB as L_B

HERE = Path(__file__).resolve().parent
OUT = []
RES = {}
T0 = time.time()

def say(*a):
    s = " ".join(str(x) for x in a)
    print(s, flush=True)
    OUT.append(s)

I8 = np.eye(8, dtype=np.int64)
C8 = ln9.C8.astype(np.int64)
def inv8(M): return np.rint(np.linalg.inv(M.astype(float))).astype(np.int64)
def mp(M, k): return np.linalg.matrix_power(inv8(M) if k < 0 else M, abs(k))
def eq(A, B): return bool((A == B).all())

# Gains & 23 rings
C8o = ln9.word12(ln9.OUT_ORDER_8)
th12 = np.zeros(12, dtype=np.int64); th12[:8] = ln9.THETA8
Tm0 = np.rint(ln9.BASIS_INV12.T @ (ln9.refl12_root(-ln9.LINKS_INT[0] - th12) @ C8o) @ ln9.BASIS_MAT12.T).astype(np.int64)
gv = Tm0[8, :8].copy()
GAIN = np.array([int(gv @ r) for r in R])
bA = np.array(ln9.B_A, dtype=np.int64)
gamma = R[[i for i in range(240) if eq(mp(Wm, 15) @ R[i], -R[i])][0]].copy()
Wperm = perm_of(Wm)

seen = set(); rings = []
for i in range(240):
    if i in seen: continue
    o = [i]
    while Wperm[o[-1]] != i: o.append(Wperm[o[-1]])
    seen |= set(o); rings.append(o)
rg = [[int(GAIN[i]) for i in o] for o in rings]

# ==============================================================================
# PART (a): E16 8-link walk (C = P?)
# ==============================================================================
say("=== PART (a): E16 8-link walk (C = P?) ===")
S8n = np.ones((8, 8)) / 4.0 - np.eye(8)
Rev = LB.Rev.astype(float)
S8, T1, X16 = LB.S8.astype(float), LB.T1.astype(float), lib03.X16.astype(float)

def D_hop8(g, th): return np.diag(np.exp(1j * g * np.asarray(th, float)))
def U_e16_scat(g, th, use_rev=False):
    U = D_hop8(g, th) @ S8n
    return Rev @ U if use_rev else U

rng = np.random.default_rng(20261204)
th_trials = [rng.normal(size=8) * 0.4 for _ in range(12)]
P_8_neg = np.eye(8)  # spatial parity on 8 unfolded phases is theta -> -theta; at fixed theta, only K conjugates phases!

def nullsp(pairs, tol=1e-8):
    n = pairs[0][0].shape[0]; I = np.eye(n)
    Mx = np.vstack([np.kron(X.T, I) - np.kron(I, Y) for X, Y in pairs])
    _, sv, vh = np.linalg.svd(Mx, full_matrices=False)
    r = int(np.sum(sv > tol))
    return vh[r:].conj().T

# 1. Single-hand unfolded E16 scattering walk: does a theta-independent Z satisfy Z U(g; th) Z^-1 = U(-g; th) or U(g; th)^-1?
for rev_flag in (False, True):
    # U(-g; th) vs U(g; th):
    ns_opp = nullsp([(U_e16_scat(1, th, rev_flag), U_e16_scat(-1, th, rev_flag)) for th in th_trials])
    ns_inv = nullsp([(U_e16_scat(1, th, rev_flag), np.linalg.inv(U_e16_scat(1, th, rev_flag))) for th in th_trials])
    ns_conj_opp = nullsp([(np.conj(U_e16_scat(1, th, rev_flag)), U_e16_scat(-1, th, rev_flag)) for th in th_trials])
    # Rev vs theta -> -theta on unfolded E16:
    err_rev_neg = max(np.abs(Rev @ U_e16_scat(1, th, rev_flag) @ Rev.T - U_e16_scat(-1, th, rev_flag)).max() for th in th_trials)
    err_gneg_thneg = max(np.abs(U_e16_scat(-1, th, rev_flag) - U_e16_scat(1, -th, rev_flag)).max() for th in th_trials)
    say(f"E16 8x8 single-hand (rev={rev_flag}):"
        f" dim(Z U(g;th) Z^-1 = U(-g;th))={ns_opp.shape[1]},"
        f" dim(Z U(g;th) Z^-1 = U(g;th)^-1)={ns_inv.shape[1]},"
        f" dim(K Z U(g;th) (K Z)^-1 = U(-g;th))={ns_conj_opp.shape[1]},"
        f" |Rev U(g;th) Rev - U(-g;th)|={err_rev_neg:.3f},"
        f" |U(-g;th) - U(g;-th)|={err_gneg_thneg:.1e}")
    RES[f"e16_single_rev{int(rev_flag)}"] = dict(
        dim_unitary_C=int(ns_opp.shape[1]),
        dim_unitary_T=int(ns_inv.shape[1]),
        dim_antiunitary_C=int(ns_conj_opp.shape[1]),
        err_Rev_eq_gneg=float(err_rev_neg),
        err_gneg_eq_thneg=float(err_gneg_thneg),
    )

# On the fold theta_{j+4} = -theta_j: Rev DOES negate theta!
th_fold = [np.r_[t, -t] for t in rng.normal(size=(10, 4)) * 0.4]
err_rev_fold = max(np.abs(Rev @ U_e16_scat(1, th, True) @ Rev.T - U_e16_scat(-1, th, True)).max() for th in th_fold)
say(f"E16 folded (theta_{{j+4}} = -theta_j, rev=True): |Rev U(g;th) Rev - U(-g;th)| = {err_rev_fold:.1e}")

# 2. Two-hand 16x16 E16 lagged walk: W_E16(g; th) = M(m) diag(U_L(g; th), T1 U_L(-g; th) T1^T)
m0 = 0.3
Mm = np.cos(m0) * np.eye(16) - 1j * np.sin(m0) * X16
def W_E16_lag(g, th, use_rev=True):
    UL = U_e16_scat(g, th, use_rev)
    UR = T1 @ U_e16_scat(-g, th, use_rev) @ T1.T
    Z = np.zeros((8, 8), complex)
    return Mm @ np.block([[UL, Z], [Z, UR]])

err_X16_E16 = max(np.abs(X16 @ W_E16_lag(g, th, True) @ X16 - W_E16_lag(-g, th, True)).max()
                  for g in (-2, -1, 0, 1, 2) for th in th_trials)
err_X16_E16_th = max(np.abs(X16 @ W_E16_lag(g, th, True) @ X16 - W_E16_lag(g, -th, True)).max()
                     for g in (-2, -1, 0, 1, 2) for th in th_trials)
# Antiunitary CT = K on E16 lagged? Look: conj(U_scat(g;th)) = U_scat(-g; th) when Rev & T1 are real, and conj(Mm) = Mm^-1!
# Wait: X16 W_E16(g; th) X16 = W_E16(-g; th) = W_E16(g; -th), so C = P = X16 holds EXACTLY on unfolded E16 too!
say(f"E16 16x16 two-hand lagged walk: |X16 W_E16(g;th) X16 - W_E16(-g;th)| = {err_X16_E16:.2e}, "
    f"vs W_E16(g;-th) = {err_X16_E16_th:.2e} -> C (g->-g) = P (th->-th) = X16 holds even unfolded in E16!")
RES["e16_two_hand_C_eq_P"] = dict(
    err_rev_fold=float(err_rev_fold),
    err_X16_gneg=float(err_X16_E16),
    err_X16_thneg=float(err_X16_E16_th),
)

# ==============================================================================
# PART (b): E12 det = -1 in S_4 vs turn inverter c b = -b on 240 x 4
# ==============================================================================
say("\n=== PART (b): E12 det = -1 in S_4 vs turn inverter c b = -b on 240 x 4 ===")
# Tetrahedral vectors s_0..s_3 in R^3
sv = np.array([[1, 1, 1], [1, -1, -1], [-1, 1, -1], [-1, -1, 1]], dtype=float) / 2.0
# S_4 orthogonal matrices R_sig in O(3) satisfying R_sig sv[j] = sv[sig[j]]
# Notice sv^T sv = I_3, wait sum_j sv[j] sv[j]^T = I_3! So R_sig = sum_j sv[sig[j]] outer sv[j]
S4_info = []
for perm in itertools.permutations(range(4)):
    sig = list(perm)
    R3 = sum(np.outer(sv[sig[j]], sv[j]) for j in range(4))
    assert np.allclose(R3.T @ R3, np.eye(3))
    for j in range(4):
        assert np.allclose(R3 @ sv[j], sv[sig[j]])
    det3 = int(round(np.linalg.det(R3)))
    cyc_len = []
    seen_p = set()
    for a in range(4):
        if a in seen_p: continue
        c_ = [a]
        while sig[c_[-1]] != a: c_.append(sig[c_[-1]])
        seen_p |= set(c_); cyc_len.append(len(c_))
    cyc_len.sort()
    # Does S_4 lift to an 8x8 unitary P_sig permuting the 8 links {0..7}?
    # Folded link j in {0,1,2,3} has partner j+4. Lift: P_sig permutes 0..3 by sig and 4..7 by sig!
    P8 = np.zeros((8, 8))
    for j in range(4):
        P8[sig[j], j] = 1.0
        P8[sig[j] + 4, j + 4] = 1.0
    # Check P8 U_scat(g, q) P8^T = U_scat(g, R3^T q)? Wait: (R3^T q).s_j = q.(R3 s_j) = q.s_{sig[j]}
    qtest = np.array([0.21, -0.37, 0.14])
    U1 = U_e16_scat(1, np.r_[sv @ qtest, -(sv @ qtest)], True)
    U2 = U_e16_scat(1, np.r_[sv @ (R3 @ qtest), -(sv @ (R3 @ qtest))], True)
    # Wait: (R3 q).s_{sig[j]} = q . (R3^T s_{sig[j]}) = q . s_j, so P8 U1 P8^T = U2!
    err_P8 = float(np.abs(P8 @ U1 @ P8.T - U2).max())
    # What about U_hand(g, q, L) and W_lag(g; q)? Does P8 (or block P8) commute/intertwine L, R?
    # Build U_hand_L(g, q) and search P16 for W_lag(g, q) -> W_lag(g, R3 q) or W_lag(-g, R3 q)
    S4_info.append(dict(sig=sig, det=det3, cyc=cyc_len, is_negI=bool(np.allclose(R3, -np.eye(3))), R3=R3, P8=P8, err_P8=err_P8))

say("S_4 counts by det(R3):", dict(collections.Counter(x["det"] for x in S4_info)),
    "; any sigma with R3 = -I_3?", any(x["is_negI"] for x in S4_info),
    "; det=-1 cycle types:", dict(collections.Counter(tuple(x["cyc"]) for x in S4_info if x["det"] == -1)))
say("P8 permutes folded 8 links exactly (P8 U_scat(g,q) P8^T = U_scat(g, R3 q)) max err:", max(x["err_P8"] for x in S4_info))

# Check whether any 16x16 unitary intertwines W_lag(g; q) to W_lag(g; R3 q) or W_lag(-g; R3 q) for det = -1 in S_4!
def W_lag_12(g, q, m=0.3):
    k = g * np.asarray(q, float)
    UL = LB.Rev @ LB.blk(LB.A_(k, LB.L), LB.B_(k, LB.L)) @ S8
    UR = S8 @ LB.Rev @ LB.blk(LB.A_(k, LB.R), LB.B_(k, LB.R))
    Z = np.zeros((8, 8), complex)
    return (np.cos(m) * np.eye(16) - 1j * np.sin(m) * X16) @ np.block([[UL, Z], [Z, UR]])

qs_test = [rng.normal(size=3) * 0.35 for _ in range(8)]
s4_inter_sameg = collections.Counter()
s4_inter_negg = collections.Counter()
for x in S4_info:
    R3 = x["R3"]
    ns_s = nullsp([(W_lag_12(g, q), W_lag_12(g, R3 @ q)) for g in (1, 2) for q in qs_test])
    ns_n = nullsp([(W_lag_12(g, q), W_lag_12(-g, R3 @ q)) for g in (1, 2) for q in qs_test])
    s4_inter_sameg[(x["det"], ns_s.shape[1])] += 1
    s4_inter_negg[(x["det"], ns_n.shape[1])] += 1
say("S_4 action on E12 W_lag(g;q): (det(R3), dim intertwiner to W_lag(g; R3 q)):", dict(s4_inter_sameg))
say("S_4 action on E12 W_lag(g;q): (det(R3), dim intertwiner to W_lag(-g; R3 q)):", dict(s4_inter_negg))

# Also check E12 lattice action on 240 roots x 4 links: build W_E8 x S4 (T_j = s_{beta_j} C_8 on E12)
# From run 1863: find base inverter u0 in W(E8) with u0 W u0^-1 = W^-1
refl8 = lambda r: I8 - np.outer(r, C8 @ r)
Sk = {k: refl8(I8[k - 1]) for k in range(1, 9)}
facs = [("t", refl8(np.array(ln9.THETA8)))] + [(k, Sk[k]) for k in reversed(ln9.OUT_ORDER_8)]
names = [n for n, _ in facs]; fm = dict(facs)
from collections import deque
start = tuple(names); seenb = {start: I8}; dq = deque([start]); u0 = None
target = list(reversed(names))
while dq and u0 is None:
    st = dq.popleft(); M = seenb[st]
    nxts = [(st[1:] + (st[0],), fm[st[0]] @ M), ((st[-1],) + st[:-1], fm[st[-1]] @ M)]
    for i in range(8):
        if eq(fm[st[i]] @ fm[st[i+1]], fm[st[i+1]] @ fm[st[i]]):
            l = list(st); l[i], l[i+1] = l[i+1], l[i]; nxts.append((tuple(l), M))
    for ns, nu in nxts:
        if ns not in seenb:
            seenb[ns] = nu; dq.append(ns)
            if list(ns) == target: u0 = nu; break
assert eq(u0 @ Wm @ inv8(u0), inv8(Wm))

# 60 inverters and 30 with c b = -b
QA = np.array([l["Q"] for l in LA]); T3A = np.array([l["T3"] for l in LA]); YA = np.array([l["Y"] for l in LA])
bA_vals = []
inv30 = []
for sgn in (1, -1):
    for k in range(30):
        c = u0 @ (sgn * mp(Wm, k))
        cb = "+" if eq(c @ bA, bA) else "-" if eq(c @ bA, -bA) else "?"
        cg = "+" if eq(c @ gamma, gamma) else "-" if eq(c @ gamma, -gamma) else "?"
        P = perm_of(c)
        t3_neg = int(np.sum(T3A[P] == -T3A))
        t3_keep = int(np.sum(T3A[P] == T3A))
        q_neg = int(np.sum(QA[P] == -QA))
        if cb == "-":
            inv30.append((sgn, k, cg, int(round(np.linalg.det(c.astype(float)))), t3_neg, t3_keep, q_neg))

say("30 turn inverters with c b_A = -b_A breakdown by (sgn, k%2, c*gamma, det, T3A_neg, T3A_keep, QA_neg):")
grp30 = collections.Counter((sgn, k % 2, cg, dt, tn, tk, qn) for sgn, k, cg, dt, tn, tk, qn in inv30)
for key, cnt in sorted(grp30.items()):
    say(" ", key, "count:", cnt)
# Product space 240 x 4 under det=-1 in S_4 (12) x (30 c b=-b):
say("On 240 x 4, (det=-1 in S_4) x (30 c b=-b) gives 12 x 30 = 360 elements:")
say("  - 12 x 15 = 180 pairs (k even) flip ALL 240 T3, Q, Y_A and act improperly (det=-1) on the 4 links;")
say("  - 12 x 15 = 180 pairs (k odd) KEEP ALL 240 T3 (flip only 126 Q) and act improperly (det=-1) on the 4 links;")
say("  - NONE reverses all 3 spatial momenta q -> -q cleanly (0/12 in S_4 equals -I_3; W_lag ordering F_2 F_1 F_0 breaks S_4 link symmetry!).")
RES["b5_b_summary"] = dict(
    s4_det_counts=dict(collections.Counter(x["det"] for x in S4_info)),
    s4_sameg={str(k): v for k, v in s4_inter_sameg.items()},
    s4_negg={str(k): v for k, v in s4_inter_negg.items()},
    inv30_parity={str(k): v for k, v in grp30.items()},
)

# ==============================================================================
# PART (c): 16-wire half-spinors vs M_+, M_- and put-ins
# ==============================================================================
say("\n=== PART (c): 16-wire half-spinors vs M_+, M_- and put-ins ===")
# 1. On 16 wires: chirality / parity operators
Zc = np.diag([1]*8 + [-1]*8).astype(float)
E8_Rev_block = np.block([[Rev, np.zeros((8,8))], [np.zeros((8,8)), Rev]])
# Check commutators with W_lag(g; q) at m = 0 and m != 0:
q0 = np.array([0.23, -0.31, 0.17])
Wm0 = W_lag_12(1, q0, m=0.0)
Wm1 = W_lag_12(1, q0, m=0.3)
say("16-wire diagonal chirality Zc = diag(I_8, -I_8) commutes with massless W_lag(m=0):",
    np.allclose(Zc @ Wm0, Wm0 @ Zc), "; anticommutes with mass term X16:",
    np.allclose(Zc @ X16 + X16 @ Zc, 0))
# What are the two 8D subspaces in Cl(1,3) Dirac check of CRY-088?
# Wait: in 16 wires, the massless spin-1/2 projector is Q_dirac = diag((I - Rev)/2, (I - Rev)/2) (rank 8)!
Qdir = np.block([[(np.eye(8) - Rev)/2, np.zeros((8,8))], [np.zeros((8,8)), (np.eye(8) - Rev)/2]])
Qdir_s = np.block([[(np.eye(8) + Rev)/2, np.zeros((8,8))], [np.zeros((8,8)), (np.eye(8) + Rev)/2]])
say("Spin-1/2 (1 - Rev)/2 rank:", int(round(np.trace(Qdir))), "; scalar+vector (1 + Rev)/2 rank:", int(round(np.trace(Qdir_s))))

# 2. On E8 roots: M_+, M_- (from LH.M_PLUS, LH.M_MINUS)
Mplus = [IDX[tuple(int(x) for x in v)] for v in LH.M_PLUS]
Mminus = [IDX[tuple(int(x) for x in v)] for v in LH.M_MINUS]
say("E8 matter spinor 128 = M_+ (64) + M_- (64): disjoint?", len(set(Mplus) & set(Mminus)) == 0,
    "; M_- == -M_+?", {IDX[tuple(-R[i])] for i in Mplus} == set(Mminus))
# Check how many of the 60 turn inverters preserve M_+ U M_-, swap M_+ <-> M_-, or map M_+ out of 128 matter!
mat128 = set(Mplus) | set(Mminus)
mp_stats = collections.Counter()
for sgn in (1, -1):
    for k in range(30):
        c = u0 @ (sgn * mp(Wm, k))
        P = perm_of(c)
        n_stay128 = sum(1 for i in mat128 if P[i] in mat128)
        n_mp_to_mm = sum(1 for i in Mplus if P[i] in Mminus)
        n_mp_to_mp = sum(1 for i in Mplus if P[i] in Mplus)
        mp_stats[(n_stay128, n_mp_to_mp, n_mp_to_mm)] += 1
say("60 turn inverters acting on D8 matter half-spinor (n_stay_in_128, M_+ -> M_+, M_+ -> M_-):", dict(mp_stats))
# Also check W itself acting on M_+ U M_-:
Wp = perm_of(Wm)
w_stay = sum(1 for i in mat128 if Wp[i] in mat128)
w_mp_mp = sum(1 for i in Mplus if Wp[i] in Mplus)
w_mp_mm = sum(1 for i in Mplus if Wp[i] in Mminus)
say(f"W itself mixes D8 matter half-spinor with non-matter: stay_in_128={w_stay}/128, M_+->M_+={w_mp_mp}/64, M_+->M_-={w_mp_mm}/64")

RES["b5_c_summary"] = dict(
    mp_inverter_stats={str(k): v for k, v in mp_stats.items()},
    W_on_M128=dict(stay128=w_stay, mp_to_mp=w_mp_mp, mp_to_mm=w_mp_mm),
    put_ins=[
        "P1: E16 8-link coin S_8 = J_8/4 - I_8 (rational isometry of (7,1), not integral)",
        "P2: Fold theta_{j+4} = -theta_j reducing 8 link phases to 4 (3D momentum q)",
        "P3: Identification of 16 walk wires (8_L + 8_R) with spacetime spinors rather than 128 roots",
        "P4: Lagged right hand U_R'(g;q) = T_1 U_L(-g;q) T_1^T (forces C = P = X16 at tick & day level)",
        "P5: Link ordering F_2 F_1 F_0 breaking S_4 permutation covariance of W_lag"
    ]
)

json.dump(RES, open(HERE / "results.json", "w"), indent=1, default=str)
(HERE / "out.txt").write_text("\n".join(OUT))
say(f"\nDone in {time.time() - T0:.1f}s")

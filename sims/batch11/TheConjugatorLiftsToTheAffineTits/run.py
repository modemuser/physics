"""B8 TheConjugatorLiftsToTheAffineTits: lifting 40-reflection wordG to 248 (Tits group) and E12."""
import contextlib
import io
import json
import os
import sys
import time
from collections import Counter
import numpy as np

HERE = os.path.dirname(os.path.abspath(__file__))
ROOT_DIR = "<local-path>"
sys.path.insert(0, ROOT_DIR + "/sims/batch9")
import lib_batch9 as ln9

t0 = time.time()
lines = []
def say(*a):
    s = f"[{time.time()-t0:6.2f}s] " + " ".join(str(x) for x in a)
    print(s, flush=True)
    lines.append(s)

# 1. Exact 248 integer matrices NS[0..7] and Wh from run1837/run.py
src37 = open(ROOT_DIR + "/sims/run1837/run.py").read()
head37 = src37.split("# order and spectrum")[0]
ns37 = {"__name__": "r1837_head", "__file__": ROOT_DIR + "/sims/run1837/run.py"}
with contextlib.redirect_stdout(io.StringIO()):
    exec(head37, ns37)

CM = ns37["CM"].astype(np.int64)
R = ns37["R"].astype(np.int64)
idx = ns37["idx"]
ad = ns37["ad"]
ADm = ns37["ADm"]
NS = [np.rint(m).astype(np.int64) for m in ns37["NS"]]
Wh = np.rint(ns37["Wh"]).astype(np.int64)   # exact integer lift w^ on 248
W = ns37["W"].astype(np.int64)
Sm = [np.rint(m).astype(np.int64) for m in ns37["Sm"]]

# Exact 40-reflection wordG from HubLessConjugateToTick.lean (0-based simple nodes 0..7):
wordG = [3, 4, 5, 6, 2, 3, 4, 5, 1, 3, 4, 2, 3, 0, 2, 1, 3, 4, 5, 6, 7, 4, 3, 2, 1, 3, 4, 5, 6, 2, 3, 4, 5, 3, 4, 3, 0, 2, 1, 0]
assert len(wordG) == 40

# Check application order: g_8 = S[w_0] ... S[w_39] (reversed loop when multiplying left, same as Lean foldl/mul)
g8_L = np.eye(8, dtype=np.int64)
for i in wordG:
    g8_L = g8_L @ Sm[i]
g8_R = np.eye(8, dtype=np.int64)
for i in reversed(wordG):
    g8_R = Sm[i] @ g8_R
assert (g8_L == g8_R).all()

g8 = g8_L
g8_inv = np.rint(np.linalg.inv(g8.astype(float))).astype(np.int64)
H0_mat = ln9.H0_MAT.astype(np.int64)
assert (g8 @ W @ g8_inv == H0_mat).all(), "g8 W g8^-1 != H0"
say("Verified 8x8 wordG: g8 W g8^-1 == H0 exact (det g8 = %d)." % round(np.linalg.det(g8.astype(float))))

# 2. Lift g^ on 248 states & compare against h^ (HUB_LESS_8 lift of H0):
g_hat = np.eye(248, dtype=np.int64)
for i in wordG:
    g_hat = g_hat @ NS[i]
g_hat_inv = np.rint(np.linalg.inv(g_hat.astype(float))).astype(np.int64)
assert (g_hat @ g_hat_inv == np.eye(248, dtype=np.int64)).all()
assert (g_hat[240:, 240:] == g8).all()

# Verify g_hat is an EXACT automorphism of e8 (248):
gf = g_hat.astype(float); gi = g_hat_inv.astype(float)
auto_g = max(float(np.abs(gf @ ad[i] @ gi - ADm(gf[:, i])).max()) for i in range(248))
say(f"Built 248x248 g^ (length 40): automorphism residual = {auto_g:.3e}")

# Lift H0 via HUB_LESS_8 = [4,3,2,1,5,6,7,8] (1-based) -> two conventions in TickAsTheWalksI vs linear order:
# In TickAsTheWalksI lines 73-75: H0_248 = I; for k1 in ln9.HUB_LESS_8: H0_248 = NS[k1 - 1] @ H0_248
h_hat = np.eye(248, dtype=np.int64)
for k1 in ln9.HUB_LESS_8:
    h_hat = NS[k1 - 1] @ h_hat
h_hat_inv = np.rint(np.linalg.inv(h_hat.astype(float))).astype(np.int64)
assert (h_hat[240:, 240:] == H0_mat).all()
hf = h_hat.astype(float); hi = h_hat_inv.astype(float)
auto_h = max(float(np.abs(hf @ ad[i] @ hi - ADm(hf[:, i])).max()) for i in range(248))
say(f"Built 248x248 h^ (HUB_LESS_8): automorphism residual = {auto_h:.3e}, order of h^ = {next(k for k in range(1,61) if (np.linalg.matrix_power(h_hat, k)==np.eye(248,dtype=np.int64)).all())}")

# 3. Torus element D_torus = (g^ Wh g^^{-1}) h^^{-1}
w_conj = g_hat @ Wh @ g_hat_inv
D_torus = w_conj @ h_hat_inv
cartan_is_I8 = bool((D_torus[240:, 240:] == np.eye(8, dtype=np.int64)).all() and not D_torus[:240, 240:].any() and not D_torus[240:, :240].any())
is_diag_240 = bool((D_torus == np.diag(np.diag(D_torus))).all())
diag_vals = np.diag(D_torus)[:240]
say(f"D_torus = (g^ w^ g^^-1) h^^-1: Cartan == I_8? {cartan_is_I8}, diagonal on all 248? {is_diag_240}, vals set: {sorted(set(diag_vals.tolist()))}")

# Extract coweight mod 2 vector mu (s_alpha = (-1)^{<mu, alpha>}):
# Wait: on simple roots a = 0..7, s_{alpha_a} = (-1)^{mu_a} where mu_a in {0, 1} is the simple-root exponent!
simple_idx = [idx[tuple(int(x) for x in np.eye(8, dtype=int)[a])] for a in range(8)]
mu_simple = [0 if diag_vals[simple_idx[a]] == 1 else 1 for a in range(8)]
# Check if (-1)^{R[r] . mu_simple} matches ALL 240 roots!
matches_coweight_mod2 = all(diag_vals[r] == (-1 if int(R[r] @ np.array(mu_simple)) % 2 else 1) for r in range(240))
say(f"Coweight mod 2 exponent mu (simple-root pairing <mu, alpha_i> mod 2) = {mu_simple}, exact match all 240 roots? {matches_coweight_mod2}")

# Convert mu_simple to Cartan coordinates c_mu in (1/2) Z^8 via CM^{-1} mu_simple (mod 2 Z^8)!
CM_inv_int = np.rint(np.linalg.inv(CM.astype(float))).astype(np.int64)  # det(E8) = 1 -> exact integer!
assert (CM @ CM_inv_int == np.eye(8, dtype=np.int64)).all()
coweight_in_Q = (CM_inv_int @ np.array(mu_simple)) % 2

# Check D_torus on the 112 ODD states of Frame B (defined by <alpha, alpha_2> mod 2 == 1, or h^^{30} == -1)!
# Wait: compare h^^{30} vs (-1)^{<alpha, alpha_2>} first!
h30 = np.linalg.matrix_power(h_hat, 30)
w30 = np.linalg.matrix_power(Wh, 30)
w30_conj = g_hat @ w30 @ g_hat_inv
assert (w30_conj == np.linalg.matrix_power(w_conj, 30)).all()

# Compare w30 against (-1)^f (Frame A) and h30 against (-1)^{<alpha, alpha_2>} (Frame B):
b_A = ln9.B_A.astype(np.int64)
alpha2 = np.array([0, 1, 0, 0, 0, 0, 0, 0], dtype=np.int64)  # node 2 (index 1)!
gamma_A = ln9.GAMMA0.astype(np.int64)                        # [1,2,2,3,2,2,1,1]

w30_diag = np.diag(w30)[:240]
w30c_diag = np.diag(w30_conj)[:240]
h30_diag = np.diag(h30)[:240]

f_A_signs = np.array([-1 if int(R[r] @ CM @ b_A) % 2 else 1 for r in range(240)])
gam_A_signs = np.array([-1 if int(R[r] @ CM @ gamma_A) % 2 else 1 for r in range(240)])
a2_B_signs = np.array([-1 if int(R[r] @ CM @ alpha2) % 2 else 1 for r in range(240)])

say("30th-power parity checks on all 240 roots:")
say("  w^30 == (-1)^f_A? mismatch count =", int((w30_diag != f_A_signs).sum()))
say("  w^30 == (-1)^{<., gamma_A>}? mismatch count =", int((w30_diag != gam_A_signs).sum()))
say("  h^30 == (-1)^{<., alpha_2>}? mismatch count =", int((h30_diag != a2_B_signs).sum()))
say("  g^ w^30 g^^-1 == h^30? mismatch count =", int((w30c_diag != h30_diag).sum()))
say("  g^ w^30 g^^-1 == (-1)^{<., alpha_2>}? mismatch count =", int((w30c_diag != a2_B_signs).sum()))

# Also check WHICH 112 odd roots (<alpha, alpha_2> odd in Frame B, equiv <g8^-1 alpha, gamma_A> odd in Frame A!)
odd_B = [r for r in range(240) if a2_B_signs[r] == -1]
assert len(odd_B) == 112
odd_B_torus_signs = Counter(int(diag_vals[r]) for r in odd_B)
even_B_torus_signs = Counter(int(diag_vals[r]) for r in range(240) if a2_B_signs[r] == 1)
say(f"D_torus on the 112 odd root vectors (Frame B, 56 pairs): {dict(odd_B_torus_signs)} (truly nontrivial on odd roots!)")
say(f"D_torus on the 128 even root vectors: {dict(even_B_torus_signs)}")

# 4. Can inverting a subset of simple lifts NS[i] -> NS[i]^{-1} in wordG (or in h_hat) kill D_torus?!
# Flipping NS[i] -> NS[i]^{-1} conjugates or multiplies left/right by (-1)^{h_i} in T_2(E8),
# which overall shifts g^ -> (-1)^nu g^ (or h^ -> (-1)^rho h^), shifting D_torus by (-1)^{(I - H0) nu - rho} mod 2!
# Wait: since h^ can ALSO choose any word lifts in T_2(E8) OR only varying signs inside wordG:
# Let's check exact linear algebra over F_2 for BOTH:
#   (i) varying signs inside wordG alone (im(I - H0) over F_2): can (I - H0) nu == mu_simple mod 2?
#   (ii) varying signs inside HUB_LESS_8 alone (what partial products of H0 hit inside F_2^8): can it hit mu_simple?
I_minus_H0_mod2 = ((np.eye(8, dtype=np.int64) - H0_mat.T) % 2) # pairing transform on mu_simple (covector!)
# Notice: if g^ -> (-1)^{<nu, alpha>} g^ (left-mult by torus vector nu in Z_2^8):
#   Then g^ Wh g^^-1 -> (-1)^nu (g^ Wh g^^-1) (-1)^{-nu} = (-1)^{nu - H0^{-T}?}. Wait: let's test literally by direct multiplication on 248!
# Any prefix product P_t(NS) inside wordG maps alpha_k -> simple covector shift: compute the 40 possible perturbations M_t (where t-th step uses NS[i]^{-1})!
pert_vecs = []
for t_pos in range(len(wordG)):
    gt = np.eye(248, dtype=np.int64)
    for idx_pos, i_val in enumerate(wordG):
        mat = NS[i_val].T if False else (np.rint(np.linalg.inv(NS[i_val].astype(float))).astype(np.int64) if idx_pos == t_pos else NS[i_val])
        gt = gt @ mat
    # Compare gt with g_hat: diff = gt @ g_hat_inv (torus sign element (-1)^{nu_t}!)
    df = gt @ g_hat_inv
    # And effect on (gt Wh gt^-1) (g_hat Wh g_hat^-1)^-1:
    dt = (gt @ Wh @ np.rint(np.linalg.inv(gt.astype(float))).astype(np.int64)) @ np.rint(np.linalg.inv(w_conj.astype(float))).astype(np.int64)
    d_mu = [0 if dt[simple_idx[a], simple_idx[a]] == 1 else 1 for a in range(8)]
    pert_vecs.append(d_mu)

# Also compute F_2 rank of pert_vecs (40 x 8) and test if mu_simple is in F_2 span of pert_vecs!
def f2_solve(rows, target):
    M = np.array(rows, dtype=np.int64) % 2
    t = np.array(target, dtype=np.int64) % 2
    # Gauss elimination on M.T | t:
    A = np.column_stack([M.T, t]) % 2  # 8 x (k + 1)
    r_idx = 0
    k = M.shape[0]
    for c in range(k):
        if r_idx >= 8: break
        piv = next((r for r in range(r_idx, 8) if A[r, c] == 1), None)
        if piv is None: continue
        A[[r_idx, piv]] = A[[piv, r_idx]]
        for r in range(8):
            if r != r_idx and A[r, c] == 1:
                A[r] = (A[r] + A[r_idx]) % 2
        r_idx += 1
    can_solve = all(A[r, k] == 0 for r in range(r_idx, 8))
    return r_idx, can_solve

rank_wordG_flips, wordG_flip_can_kill = f2_solve(pert_vecs, mu_simple)
say(f"Flipping NS[i]->NS[i]^-1 inside wordG (40 positions): F2 span rank = {rank_wordG_flips}/8, can cancel D_torus? {wordG_flip_can_kill}")

# What about flipping lifts in h_hat (8 positions of HUB_LESS_8)?
pert_h = []
for t_pos in range(len(ln9.HUB_LESS_8)):
    ht = np.eye(248, dtype=np.int64)
    for idx_pos, k1 in enumerate(ln9.HUB_LESS_8):
        mat = np.rint(np.linalg.inv(NS[k1 - 1].astype(float))).astype(np.int64) if idx_pos == t_pos else NS[k1 - 1]
        ht = mat @ ht
    # New D_torus = w_conj @ ht^{-1} = D_torus @ (h_hat @ ht^{-1})
    dh = h_hat @ np.rint(np.linalg.inv(ht.astype(float))).astype(np.int64)
    d_mu = [0 if dh[simple_idx[a], simple_idx[a]] == 1 else 1 for a in range(8)]
    pert_h.append(d_mu)
rank_h_flips, h_flip_can_kill = f2_solve(pert_h, mu_simple)
say(f"Flipping NS[k]->NS[k]^-1 inside h_hat (8 positions): F2 span rank = {rank_h_flips}/8, can cancel D_torus? {h_flip_can_kill}")
if h_flip_can_kill:
    # Find explicit subset of h_hat flips that cancels D_torus completely!
    for mask in range(1 << 8):
        ht = np.eye(248, dtype=np.int64)
        for idx_pos, k1 in enumerate(ln9.HUB_LESS_8):
            mat = np.rint(np.linalg.inv(NS[k1 - 1].astype(float))).astype(np.int64) if ((mask >> idx_pos) & 1) else NS[k1 - 1]
            ht = mat @ ht
        if (ht == w_conj).all():
            say(f"  EXACT match g^ Wh g^^-1 == h^_invmask at mask={bin(mask)} (inverted nodes: {[ln9.HUB_LESS_8[p] for p in range(8) if (mask>>p)&1]})!")
            break

# 5. E12 extension (4 links added): g_12 in W(E12), links n_1..n_4, and Frame A vs Frame B ticks T_j
say("\n== 5. Extension of wordG to E12 (4 links added) ==")
C12 = ln9.C12.astype(np.int64)
G12_sp = ln9.G_SPLIT12.astype(np.int64)
B12 = ln9.BASIS_MAT12.astype(np.int64)
B12_inv = ln9.BASIS_INV12.astype(np.int64)
S12_sim = [ln9.refl12_simple(k).astype(np.int64) for k in range(1, 13)]

g12_sim = np.eye(12, dtype=np.int64)
for i in wordG:
    g12_sim = g12_sim @ S12_sim[i]
g12_sim_inv = np.rint(np.linalg.inv(g12_sim.astype(float))).astype(np.int64)

# Convert to split coordinates (e_1..e_8, n_1..n_4): M_split = B12_inv.T @ M_simple @ B12.T
g12_sp = B12_inv.T @ g12_sim @ B12.T
say("g12 on E12 (split coords e1..e8, n1..n4):")
say("  Does g12[:8, :8] == g8?", bool((g12_sp[:8, :8] == g8).all()))
say("  Does g12 fix L (n1..n4) pointwise? M[8:, 8:]==I4 & M[:8, 8:]==0:", bool((g12_sp[8:, 8:] == np.eye(4)).all() and not g12_sp[:8, 8:].any() and not g12_sp[8:, :8].any()))

# Check T_j (outward split ticks) conjugated by g12_sp:
c8_12 = np.eye(12, dtype=np.int64); c8_12[:8, :8] = ln9.C8_OUT.astype(np.int64)
th12 = np.zeros(12, dtype=np.int64); th12[:8] = ln9.THETA8
def refl_sp(r): return np.eye(12, dtype=np.int64) - np.outer(r, G12_sp @ r)
T_A = [refl_sp(-np.eye(12, dtype=np.int64)[:, 8+j] - th12) @ c8_12 for j in range(4)]
g12_sp_inv = np.rint(np.linalg.inv(g12_sp.astype(float))).astype(np.int64)
T_B_conj = [g12_sp @ T_A[j] @ g12_sp_inv for j in range(4)]

# Compute g8(theta), g8(b_A), and action of T_B_conj[0] on n_1..n_4:
g8_theta = g8 @ ln9.THETA8.astype(np.int64)
g8_bA = g8 @ (-ln9.B_A.astype(np.int64))
say("g8(theta) =", g8_theta.tolist(), "g8(bPos_A) =", g8_bA.tolist())
say("Compare <alpha, g8(bPos_A)> mod 2 == <alpha, alpha_2> mod 2? mismatch =",
    int(sum(1 for r in range(240) if (int(R[r] @ CM @ g8_bA) % 2) != (int(R[r] @ CM @ alpha2) % 2))))
say("On E12, (g12 T_1 g12^-1)(n_1..n_4):", [T_B_conj[0][:, 8+k].tolist() for k in range(4)])

# Compare Frame A (W, (-1)^f_A) vs Frame B (H0, (-1)^<.,alpha_2>) numbers on the 248 and odd 112:
# Check Frame A vs Frame B root charges and odd-state eigenvalues:
RES = dict(
    wordG_len=len(wordG),
    auto_g_hat=auto_g,
    auto_h_hat=auto_h,
    D_torus_cartan_is_I8=cartan_is_I8,
    D_torus_is_diag=is_diag_240,
    mu_simple=mu_simple,
    coweight_in_Q_mod2=coweight_in_Q.tolist(),
    odd_B_torus_signs={str(k): int(v) for k, v in odd_B_torus_signs.items()},
    even_B_torus_signs={str(k): int(v) for k, v in even_B_torus_signs.items()},
    w30_eq_fA_mismatch=int((w30_diag != f_A_signs).sum()),
    h30_eq_a2_mismatch=int((h30_diag != a2_B_signs).sum()),
    w30conj_eq_h30_mismatch=int((w30c_diag != h30_diag).sum()),
    w30conj_eq_a2_mismatch=int((w30c_diag != a2_B_signs).sum()),
    rank_wordG_flips=rank_wordG_flips,
    wordG_flip_can_cancel_Dtorus=wordG_flip_can_kill,
    rank_h_flips=rank_h_flips,
    h_flip_can_cancel_Dtorus=h_flip_can_kill,
    g12_fixes_L_pointwise=bool((g12_sp[8:, 8:] == np.eye(4)).all() and not g12_sp[:8, 8:].any() and not g12_sp[8:, :8].any()),
    g8_theta=g8_theta.tolist(),
    g8_bPos=g8_bA.tolist(),
)
with open(os.path.join(HERE, "results.json"), "w") as f:
    json.dump(RES, f, indent=2)
with open(os.path.join(HERE, "out.txt"), "w") as f:
    f.write("\n".join(lines) + "\n")
say("DONE B8.")

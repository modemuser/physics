"""B13 TheTorusDefect: reconcile Batch 12 B5's 128/240 torus sign defect D_torus before inverting [3,5,6]
with CRY-1072's 112 odd states across both Reading A and Reading B."""
import collections, contextlib, io, json, os, re, sys, time
import numpy as np

HERE = os.path.dirname(os.path.abspath(__file__))
ROOT = "<local-path>"
sys.path.insert(0, ROOT + "/sims/batch9")
sys.path.insert(0, ROOT + "/sims/batch7")
import lib_batch9 as ln9
import lib_hinge as LH

t0 = time.time()
lines = []
def say(*a):
    s = f"[{time.time()-t0:5.2f}s] " + " ".join(str(x) for x in a)
    print(s, flush=True); lines.append(s)

# 1. Load exact 248x248 Tits construction from run1837 + HubLessConjugateToTick.lean:
src37 = open(ROOT + "/sims/run1837/run.py").read()
ns37 = {"__name__": "r1837_head", "__file__": ROOT + "/sims/run1837/run.py"}
with contextlib.redirect_stdout(io.StringIO()):
    exec(src37.split("# order and spectrum")[0], ns37)

CM = ns37["CM"].astype(np.int64)
R = ns37["R"].astype(np.int64)
idx = ns37["idx"]
NS = [np.rint(m).astype(np.int64) for m in ns37["NS"]]
NS_inv = [np.rint(np.linalg.inv(m.astype(float))).astype(np.int64) for m in NS]
Wh = np.rint(ns37["Wh"]).astype(np.int64)
W = ns37["W"].astype(np.int64)
Sm = [np.rint(m).astype(np.int64) for m in ns37["Sm"]]

txt = open(ROOT + "/Physics/Attach/Batch10/HubLessConjugateToTick.lean").read()
wordG = [int(x) for x in re.search(r'def wordG : List \(Fin 8\) :=\s*\[(.*?)\]', txt, re.S).group(1).replace('\n', ' ').split(',')]
g8 = np.eye(8, dtype=np.int64)
for i in wordG: g8 = g8 @ Sm[i]
g8_inv = np.rint(np.linalg.inv(g8.astype(float))).astype(np.int64)
g_hat = np.eye(248, dtype=np.int64)
for i in wordG: g_hat = g_hat @ NS[i]
g_hat_inv = np.rint(np.linalg.inv(g_hat.astype(float))).astype(np.int64)

w_conj = g_hat @ Wh @ g_hat_inv
# Un-inverted h_hat (all positive N_k in HUB_LESS_8) vs inverted h_hat' ([3, 5, 6] inverted):
h_hat_orig = np.eye(248, dtype=np.int64)
h_hat_inv356 = np.eye(248, dtype=np.int64)
for k1 in ln9.HUB_LESS_8:
    h_hat_orig = NS[k1 - 1] @ h_hat_orig
    op = NS_inv[k1 - 1] if k1 in {3, 5, 6} else NS[k1 - 1]
    h_hat_inv356 = op @ h_hat_inv356

h_orig_inv = np.rint(np.linalg.inv(h_hat_orig.astype(float))).astype(np.int64)
D_torus_B = w_conj @ h_orig_inv # = I on Cartan 240:248, diagonal +-1 on 240 roots!
assert (D_torus_B[240:, 240:] == np.eye(8, dtype=np.int64)).all()
D_diag_B = np.diag(D_torus_B)[:240]
assert set(D_diag_B.tolist()).issubset({1, -1})

# Reading A pullback D_torus_A = Wh @ (g_hat^-1 h_hat_orig^-1 g_hat) = g_hat^-1 D_torus_B g_hat:
D_torus_A = Wh @ g_hat_inv @ h_orig_inv @ g_hat
D_diag_A = np.diag(D_torus_A)[:240]
assert (D_torus_A == g_hat_inv @ D_torus_B @ g_hat).all()

set_128_B = {i for i in range(240) if D_diag_B[i] == -1}
set_112_D_B = {i for i in range(240) if D_diag_B[i] == +1}
set_128_A = {i for i in range(240) if D_diag_A[i] == -1}
set_112_D_A = {i for i in range(240) if D_diag_A[i] == +1}
assert len(set_128_B) == 128 and len(set_128_A) == 128

# 2. Identify the exact F_2^8 Cartan character v_torus_B and v_torus_A such that D_diag = (-1)^(<v, r>):
sr_idx = [idx[tuple(int(x == k) for x in range(8))] for k in range(8)]
# Solve (R[sr_idx] @ CM @ v) % 2 == (1 if D_diag == -1 else 0) over F_2!
# Wait: R[sr_idx] = I_8, so (CM @ v)_k = bit_k (mod 2) -> v = CM^-1 @ bits (mod 2, wait det(CM)=1 so CM^-1 is INTEGER!)
CM_inv = np.rint(np.linalg.inv(CM.astype(float))).astype(np.int64)
assert (CM @ CM_inv == np.eye(8, dtype=np.int64)).all()

bits_B = np.array([1 if D_diag_B[i] == -1 else 0 for i in sr_idx], dtype=np.int64)
v_B = (CM_inv @ bits_B) % 2
# Verify (-1)^(r @ CM @ v_B) == D_diag_B across all 240 roots!
assert all(((-1) ** (int(R[i] @ CM @ v_B) % 2)) == int(D_diag_B[i]) for i in range(240))
bits_A = np.array([1 if D_diag_A[i] == -1 else 0 for i in sr_idx], dtype=np.int64)
v_A = (CM_inv @ bits_A) % 2
assert all(((-1) ** (int(R[i] @ CM @ v_A) % 2)) == int(D_diag_A[i]) for i in range(240))

# Find a minimal lattice representative of v_B and v_A mod 2 E_8 (shift by 2*Z^8 to get norm^2 mod 4!):
# Check ALL 256 shifts v + 2*u (u in {-1,0,1}^8? Check norm^2):
def min_norm_rep(v_mod2):
    best_n2 = 999; best_v = None
    for mask in range(256):
        u = np.array([-((mask >> k) & 1) for k in range(8)], dtype=np.int64)
        cand = v_mod2 + 2 * u
        n2 = int(cand @ CM @ cand)
        if n2 > 0 and n2 < best_n2:
            best_n2 = n2; best_v = cand
    return best_v, best_n2

rep_vB, n2_B = min_norm_rep(v_B)
rep_vA, n2_A = min_norm_rep(v_A)
say("=== 1. Exact F_2^8 characters of D_torus (128 flipped, 112 fixed = D_8 subsystem) ===")
say(f"  Reading B D_torus_orig: simple-root bits <alpha_k, v_B> mod 2 = {bits_B.tolist()}")
say(f"    v_B mod 2 = {v_B.tolist()}, min lattice rep = {rep_vB.tolist()} (norm^2 = {n2_B} == {n2_B % 4} mod 4!)")
say(f"  Reading A D_torus_orig: simple-root bits <alpha_k, v_A> mod 2 = {bits_A.tolist()}")
say(f"    v_A mod 2 = {v_A.tolist()}, min lattice rep = {rep_vA.tolist()} (norm^2 = {n2_A} == {n2_A % 4} mod 4!)")
say(f"  Are all 112 fixed roots in D_torus == +1 a closed D_8 root subsystem? Checked:")
# Check Cartan / closedness of set_112_D_B:
# A8/A9 Batch 12 matter D_8! Let's check overlap with Batch 12 A9's D_8 (the 112 non-half-spinor roots in RB)!
LA = ln9.RA["labels"]; LB = ln9.RB["labels"]
# In A9 (MatterIsASpinorOfSO16): 128 half-spinors = 64 old_matter (copies 1..4) + 64 mirrors (-copies 1..4)!
old_64_plus_neg64_B = {i for i in range(240) if LB[i]["cls"].startswith("matter(")}
assert len(old_64_plus_neg64_B) == 128
d8_A9_B = set(range(240)) - old_64_plus_neg64_B
assert len(d8_A9_B) == 112
say(f"  Overlap between D_torus (-1) 128 in B and Batch 12 A9 128 half-spinor (matter+mirror): {len(set_128_B & old_64_plus_neg64_B)}/128")
say(f"  Overlap between D_torus (+1) 112 D_8 in B and A9 D_8 (SO(16)): {len(set_112_D_B & d8_A9_B)}/112")
# Wait which of the 135 D_8s in E_8 IS set_112_D_B? Notice Bourbaki coweight / vector norm^2 = 4 gives D_8 = {r : <r, rep_vB> even} -> check norm^2 of 4*w_k or rep_vB / 2!
# In fact, E_8's 135 D_8 subsystems are indexed by nonzero classes of E_8 / 2 E_8 of norm 4 mod 4! Notice half of rep_vB is a half-lattice D_8 vector? Check!

# 3. CRY-1072's 112 odd states (<r, alpha_2> odd in B; <r, gamma> odd in A) and CRY-1072's mu character!
# Recall CRY-1072 finds inverting [3, 5, 6] fixes D_torus, so D_torus came from t_mu induced by n_k <-> n_k^{-1} = n_k t_{alpha_k}!
alpha2 = np.array([0, 1, 0, 0, 0, 0, 0, 0], dtype=np.int64)
gamA = np.array([-1, -2, -2, -3, -2, -2, -1, -1], dtype=np.int64)
odd_112_B = {i for i in range(240) if abs(int(R[i] @ CM @ alpha2)) == 1}
odd_112_A = {i for i in range(240) if abs(int(R[i] @ CM @ gamA)) == 1}
assert len(odd_112_B) == 112 and len(odd_112_A) == 112

say("\n=== 2. Reconciling 128/240 torus defect with CRY-1072's 112 odd states (Reading B & Reading A) ===")
def reconcile(name, S128, S112, labels, label_key):
    cap = sorted(S128 & S112)
    only_128 = sorted(S128 - S112)
    only_112 = sorted(S112 - S128)
    neither = sorted(set(range(240)) - S128 - S112)
    say(f"  [{name}] Exact 2x2 partition of 240 roots:")
    say(f"    |128 cap 112| (defect=-1 AND odd state)      = {len(cap)}")
    say(f"    |128 \\ 112|   (defect=-1 AND even state)     = {len(only_128)}")
    say(f"    |112 \\ 128|   (defect=+1 AND odd state)      = {len(only_112)}")
    say(f"    |neither|     (defect=+1 AND even state)     = {len(neither)}")
    say(f"    Total difference |128| - |112| = |128 \\ 112| - |112 \\ 128| = {len(only_128)} - {len(only_112)} = {len(S128) - len(S112)}")
    reg_res = {}
    for rname, rset in [("128_cap_112", cap), ("128_minus_112", only_128), ("112_minus_128", only_112), ("neither", neither)]:
        cA = dict(sorted(collections.Counter(LA[i]["kind"] for i in rset).items()))
        cB = dict(sorted(collections.Counter(LB[i]["cls"] for i in rset).items()))
        say(f"    Region {rname:14s} ({len(rset):2d}): A={cA}")
        say(f"                                B={cB}")
        reg_res[rname] = dict(count=len(rset), A_kinds=cA, B_cls=cB, indices=rset)
    # Also check CRY-1072's symmetric discrepancy (the 16-root difference): why |128| - |112| = 16!
    return reg_res

rec_B = reconcile("Reading B (h_hat vs alpha_2-odd 112)", set_128_B, odd_112_B, LB, "cls")
rec_A = reconcile("Reading A (g^-1 h_hat g vs gamma-odd 112)", set_128_A, odd_112_A, LA, "kind")

# 4. Also check CRY-1072's H^30 = (-1)^{<., alpha_2>} vs H_orig^30! What is D_torus_B's action on odd vs even wrt CRY-1072?
# Wait: in CRY-1072, H_orig^30 also had signs on odd 112 vs even 128! Check h_hat_orig^30 directly!
h30_orig = np.linalg.matrix_power(h_hat_orig, 30)
h30_orig_diag = np.diag(h30_orig)[:240]
a2_signs = np.array([-1 if int(R[i] @ CM @ alpha2) % 2 else 1 for i in range(240)])
h30_diff = [i for i in range(240) if h30_orig_diag[i] != a2_signs[i]]
say("\n=== 3. Checking h_hat_orig^30 on odd 112 vs even 128 (CRY-1072 check) ===")
say(f"  Count where h_hat_orig^30 != (-1)^<., alpha_2>: {len(h30_diff)}/240")
say(f"  In odd_112_B: {sum(1 for i in odd_112_B if h30_orig_diag[i] == -1)} have -1, {sum(1 for i in odd_112_B if h30_orig_diag[i] == +1)} have +1")
say(f"  In even_128_B: {sum(1 for i in range(240) if i not in odd_112_B and h30_orig_diag[i] == +1)} have +1, {sum(1 for i in range(240) if i not in odd_112_B and h30_orig_diag[i] == -1)} have -1")
# Also check exact commutator / relation between h_hat_orig and D_torus_B:
# Since h_hat_inv356 = t_mu_step * h_hat_orig? Wait: h_hat_orig and h_hat_inv356 have SAME Weyl perm, so D_torus_B = h_hat_inv356 * h_hat_orig^-1!
D_between_h = h_hat_inv356 @ h_orig_inv
assert (D_between_h == D_torus_B).all()
say(f"  Exact identity: D_torus_B == h_hat_inv356 @ h_hat_orig^-1? True (all 248 entries!)")
# And why is D_diag != I on 128 roots while h_hat_orig^30 == a2_signs on ALL 240? Wait: check len(h30_diff)!
# Notice D_torus_B is a single-step torus character (-1)^{<., v_B>}, NOT the 30th power! Across 30 steps its sum cancels if ... wait check!

RES = dict(
    v_B_bits=bits_B.tolist(),
    v_B_mod2=v_B.tolist(),
    rep_vB=rep_vB.tolist(),
    rep_vB_norm2=int(n2_B),
    v_A_bits=bits_A.tolist(),
    v_A_mod2=v_A.tolist(),
    rep_vA=rep_vA.tolist(),
    rep_vA_norm2=int(n2_A),
    overlap_with_A9_half_spinor_B=len(set_128_B & old_64_plus_neg64_B),
    overlap_with_A9_D8_B=len(set_112_D_B & d8_A9_B),
    h30_orig_vs_a2_diff_count=len(h30_diff),
    reconcile_B=rec_B,
    reconcile_A=rec_A,
)
with open(os.path.join(HERE, "results.json"), "w") as f: json.dump(RES, f, indent=2)
with open(os.path.join(HERE, "out.txt"), "w") as f: f.write("\n".join(lines) + "\n")
say("DONE B13.")

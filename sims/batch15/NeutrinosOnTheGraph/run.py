#!/usr/bin/env python3
"""B8 NeutrinosOnTheGraph: Dirac L_0 x singlets matrices across Higgs link sets,
Majorana s1 + s2 + h = 0 pairings among the 20 singlets, 2nd-order see-saw on the triple,
and overlap with Batch 14 B4's 8 safe singlets."""
import sys, json, collections, itertools, time
sys.dont_write_bytecode = True
ROOT = "<local-path>"
sys.path.insert(0, ROOT + "/sims/batch9")
import numpy as np
from fractions import Fraction as Fr
from pathlib import Path
import lib_batch9 as ln9

D = Path(__file__).resolve().parent
OUT = []; RES = {}
def say(*a):
    s = " ".join(str(x) for x in a); print(s, flush=True); OUT.append(s)
T0 = time.time()

R = np.array(ln9.ROOTS, dtype=np.int64); N = 240
C = ln9.C8.astype(np.int64)
IDX = {tuple(int(v) for v in r): i for i, r in enumerate(R)}
def rid(v): return IDX.get(tuple(int(x) for x in v))

E_fk = np.zeros((8, 8), dtype=np.int64)
for i in range(8):
    for j in range(8):
        if i == j: E_fk[i, j] = 1
        elif i < j: E_fk[i, j] = int(C[i, j]) % 2
def eps(a, b): return -1 if int(np.asarray(a) @ E_fk @ np.asarray(b)) % 2 else 1

LA = ln9.RA['labels']; KIND = [l['kind'] for l in LA]
Y5 = [[int(5 * v) for v in l['yp']] for l in LA]
def involved(v5):
    a = set(abs(x) for x in v5)
    if all(x == 0 for x in v5): return ()
    if 5 in a: return tuple(i for i in range(5) if abs(v5[i]) == 5)
    if 4 in a: return tuple(i for i in range(5) if abs(v5[i]) == 4)
    if 3 in a: return tuple(i for i in range(5) if abs(v5[i]) == 3)
SET = [involved(y) for y in Y5]

L_nu = sorted([i for i in range(N) if KIND[i] == 'L' and LA[i]['Q'] == 0], key=lambda i: SET[i])
S_20 = sorted([i for i in range(N) if KIND[i] == 'nu^c/singlet'], key=lambda i: (SET[i], LA[i]['yp']))
H_Lbar0 = sorted([i for i in range(N) if KIND[i] == 'Lbar' and LA[i]['Q'] == 0], key=lambda i: SET[i])
H_L0 = sorted([i for i in range(N) if KIND[i] == 'L' and LA[i]['Q'] == 0], key=lambda i: SET[i])

say(f"L_nu count={len(L_nu)}, S_20 count={len(S_20)}, H_Lbar0={len(H_Lbar0)}, H_L0={len(H_L0)}")
say("Singlets S_20 (idx, set, yp*5):")
for k, i in enumerate(S_20):
    say(f"  s[{k:2}] r#{i:3}: set={SET[i]} 5*y={Y5[i]}")

# Identify Batch 14 B4's 45 chiral roots and 8 safe singlets
tri_34 = lambda i: any(p in SET[i] for p in (0,1,2)) # placeholder: check W_7^4 non-fixed 45 roots:
# Exact 45 roots of Batch 14 B4: matter kinds (Q, u^c, d^c, L, e^c) meeting places {0, 1, 2}!
# Wait: check exact definition from Batch 14 B4 TheFiftyFive/run.py:
# In TheFiftyFive: 45 = matter roots touching {0,1,2}? Wait: Q on {0,1,2} (3x3x2=18), u^c on {0,1,2} (3x3=9), d^c on {01,02,12,03..}=?, total 45!
# Let's check exact W7^4 non-fixed matter + mirror! In TheFiftyFive, 45 was the 3 generations on {0,1,2} (Wait: 16x3=48 minus 3 = 45 matter!).
# Wait: verify against TheFiftyFive/run.py exact filter:
import importlib.util
spec = importlib.util.spec_from_file_location("b4_14", ROOT + "/sims/batch14/TheFiftyFive/run.py")
# Read directly from Batch 14 B4 out.txt or reconstruct: roots touching {0,1,2} with only entries in {0,1,2}? Wait:
# A single root touches {0,1,2} vs stays PURELY on {0,1,2}: 15 matter per gen?
# Wait! Q on {0,1,2} = 18; u^c on {0,1,2} = 9; d^c on 3 pairs in {0,1,2} = 9; L on 3 pairs in {0,1,2} = 6; e^c on {0,1,2} = 3 => 18+9+9+6+3 = 45!!
# YES!! Purely on {0, 1, 2} (SET[i] subset {0,1,2}, i.e., all entries on 3,4 equal? Or SET subset of {0,1,2})!
pure_012 = [i for i in range(N) if KIND[i] in ('Q', 'u^c', 'd^c', 'L', 'e^c') and set(SET[i]).issubset({0, 1, 2})]
# Let's check safe_c from Batch 14 B4: c in S_20 that has NO triple (a, b, c) with a in pure_012 (Wait: 45 + anything + c = 0):
def touches_45(c_idx):
    rc = R[c_idx]
    for a in pure_012:
        b = rid(-(R[a] + rc))
        if b is not None: return True
    return False
safe_singlets_14 = [i for i in S_20 if not touches_45(i)]
say(f"\nNight 14 B4 check: |pure_012 matter| = {len(pure_012)}, |safe_singlets| = {len(safe_singlets_14)}")
say("  The 8 safe singlets:", [(S_20.index(i), i, SET[i], Y5[i]) for i in safe_singlets_14])
# Wait: verify safe singlets match SET[i] subset {3,4} or meeting 3/4!
#Wait: for s on (3,4) (2 singlets), does a in {012} touch it? NO! What about other 6?

# ==============================================================================
# (a) Dirac matrix M_D (10 x 20) across Higgs link sets
# ==============================================================================
say("\n=== (a) Dirac mass matrix L_nu (10) x S_20 (20) across link sets ===")
# Verify which neutral Higgs couples L_nu and S_20:
h_kinds_DS = collections.Counter()
for a in L_nu:
    for b in S_20:
        h = rid(-(R[a] + R[b]))
        if h is not None: h_kinds_DS[(KIND[h], str(LA[h]['Q']))] += 1
say("  Higgs kinds in L_nu + s + h = 0:", dict(h_kinds_DS))

LINK_SETS = [
    ("fixed_34", {(3, 4)}),
    ("tri_012", {(0, 1), (0, 2), (1, 2)}),
    ("34_plus_01", {(3, 4), (0, 1)}),
    ("34_plus_tri", {(3, 4), (0, 1), (0, 2), (1, 2)}),
    ("pentagon", {(0, 1), (1, 2), (2, 3), (3, 4), (0, 4)}),
    ("all_10", set(itertools.combinations(range(5), 2))),
]

def dirac_mat(link_set):
    M = np.zeros((10, 20), dtype=float)
    for ri, a in enumerate(L_nu):
        for ci, b in enumerate(S_20):
            h = rid(-(R[a] + R[b]))
            if h is not None and KIND[h] == 'Lbar' and LA[h]['Q'] == 0 and SET[h] in link_set:
                M[ri, ci] = eps(R[a], R[b])
    return M

RES["part_a"] = {}
for name, lset in LINK_SETS:
    MD = dirac_mat(lset)
    sv = np.linalg.svd(MD, compute_uv=False)
    rk = int(np.sum(sv > 1e-10))
    nnz = int(np.sum(np.abs(MD) > 0))
    # Restrict to triple L pairs {(0,1), (0,2), (1,2)}:
    tri_rows = [k for k, i in enumerate(L_nu) if SET[i] in ((0,1),(0,2),(1,2))]
    sv_tri = np.linalg.svd(MD[tri_rows, :], compute_uv=False)
    RES["part_a"][name] = dict(nnz=nnz, rank=rk, sv=[round(float(x), 6) for x in sv if x > 1e-10],
                               sv_tri_rows=[round(float(x), 6) for x in sv_tri if x > 1e-10])
    say(f"  [{name:12}]: nnz={nnz:2}, rank={rk:2}, sv={[round(float(x),4) for x in sv if x > 1e-10]}, tri_rows_sv={[round(float(x),4) for x in sv_tri if x > 1e-10]}")

# ==============================================================================
# (b) Majorana-type pairings among the 20 singlets
# ==============================================================================
say("\n=== (b) Majorana pairings among the 20 singlets ===")
conj_pairs = []
for ci, a in enumerate(S_20):
    neg_a = rid(-R[a])
    if neg_a in S_20:
        cj = S_20.index(neg_a)
        if ci < cj: conj_pairs.append((ci, cj, SET[a], Y5[a]))
say(f"  Direct conjugate pairs s1 + s2 = 0: {len(conj_pairs)} pairs")

maj_triples = collections.Counter()
maj_h_set = set()
for ci, a in enumerate(S_20):
    for cj, b in enumerate(S_20):
        if ci >= cj: continue
        h = rid(-(R[a] + R[b]))
        if h is not None:
            maj_triples[(KIND[h], SET[h], h in safe_singlets_14)] += 1
            maj_h_set.add(h)
say(f"  Cubic s1 + s2 + h = 0 (s1 < s2 in S_20): total pairs={sum(maj_triples.values())}, distinct h={len(maj_h_set)}")
say(f"  Every third root h is in S_20? {maj_h_set.issubset(set(S_20))}, counts by (kind, set, h_is_safe):")
for k, v in sorted(maj_triples.items()):
    say(f"    {k}: {v}")
RES["part_b"] = dict(n_direct_conj_pairs=len(conj_pairs), total_cubic_pairs=sum(maj_triples.values()),
                    distinct_h=len(maj_h_set), all_h_in_S20=maj_h_set.issubset(set(S_20)))

# ==============================================================================
# (c) & (d) See-saw at second order & role of the 8 safe singlets
# ==============================================================================
say("\n=== (c) & (d) Second-order see-saw & role of the 8 safe singlets ===")
# Model M_M (20 x 20 symmetric/antisymmetric?):
# Wait: for Majorana mass matrix on S_20:
# Option 1 (Vector-like / conjugate pair mass): M_M_bare couples s <-> -s (symmetric, invertible, eigenvalues +-1 on all 20 singlets!).
# Option 2 (Singlet VEV h in S_20): for s1 + s2 + h = 0, remember <s1, s2> = -1 => eps(s1, s2) = -eps(s2, s1) (antisymmetric in (s1, s2) or symmetric in Majorana psi_i psi_j?).
# Wait: check rank of cubic Majorana matrix M_M(h) for:
#   (i) h in {2 safe singlets on {3,4}}, (ii) h in all 8 safe singlets, (iii) h in all 20 singlets (uniform / generic weights)!
def maj_cubic_mat(h_indices, weights=None, symmetric=True):
    M = np.zeros((20, 20), dtype=float)
    for ci, a in enumerate(S_20):
        for cj, b in enumerate(S_20):
            h = rid(-(R[a] + R[b]))
            if h is not None and h in h_indices:
                w = 1.0 if weights is None else weights[h]
                val = eps(R[a], R[b]) * w
                # Note <a, b> = -1 => eps(a,b) = -eps(b,a). For antisymmetric or symmetric matrix:
                M[ci, cj] = abs(val) if symmetric else val
    return M

M_bare = np.zeros((20, 20), dtype=float)
for ci, a in enumerate(S_20):
    cj = S_20.index(rid(-R[a]))
    M_bare[ci, cj] = 1.0

# Random non-zero weights on the 8 safe singlets & all 20 singlets (for generic rank / spectrum check)
rng = np.random.default_rng(42)
w_20 = {h: float(rng.uniform(0.5, 1.5)) for h in S_20}
s34_pair = [i for i in safe_singlets_14 if SET[i] == (3, 4)]
say("  Safe singlets purely on {3,4}:", [(S_20.index(i), Y5[i]) for i in s34_pair])
say("  Ranks of Majorana M_M(h) on S_20:")
for tag, hset in [("bare (s + -s = 0)", None), ("2 safe {3,4}", s34_pair), ("8 safe singlets", safe_singlets_14), ("all 20 singlets", S_20)]:
    if hset is None:
        Mm = M_bare
        rk = int(np.linalg.matrix_rank(Mm))
        say(f"    {tag:20}: rank={rk}/20, sv={sorted(set(round(x,4) for x in np.linalg.svd(Mm, compute_uv=False)))}")
    else:
        M_asym = maj_cubic_mat(hset, w_20, symmetric=False)
        M_sym = maj_cubic_mat(hset, w_20, symmetric=True)
        say(f"    {tag:20}: asym rank={np.linalg.matrix_rank(M_asym)}/20, unsigned/sym rank={np.linalg.matrix_rank(M_sym)}/20")

# Now compute the second-order see-saw M_nu = - M_D @ M_M^{-1} @ M_D^T on the 10 L_nu states
# (and check which states sit on the triple {0,1,2}!)
# Use both M_M = M_bare (full rank 20, uniform) and M_M = M_bare + M_cubic(safe_8) (so M_M is invertible!),
# AND check if M_M = M_cubic(safe_8) alone is invertible (if rank < 20, use pseudoinverse on heavy subspace + note light unpaired singlets!).
RES["part_cd_seesaw"] = {}
for lname, lset in LINK_SETS:
    MD = dirac_mat(lset)
    # Full 30 x 30 block matrix with lam_D = 0.01 (Dirac) and M_M = 1.0 * M_bare (bare pair Majorana):
    lamD = 0.01
    M_seesaw_bare = MD @ np.linalg.inv(M_bare) @ MD.T
    sv_bare = np.linalg.svd(M_seesaw_bare, compute_uv=False)
    # Check 30x30 exact scaling between lamD=0.01 and 0.03:
    H30_1 = np.block([[np.zeros((10,10)), lamD * MD], [lamD * MD.T, M_bare]])
    H30_3 = np.block([[np.zeros((10,10)), 3*lamD * MD], [3*lamD * MD.T, M_bare]])
    eigs_1 = sorted(abs(x) for x in np.linalg.eigvalsh(H30_1) if abs(x) < 0.2)
    eigs_3 = sorted(abs(x) for x in np.linalg.eigvalsh(H30_3) if abs(x) < 0.2)
    # Project onto triple {(0,1), (0,2), (1,2)}:
    tri_rows = [k for k, i in enumerate(L_nu) if SET[i] in ((0,1),(0,2),(1,2))]
    # Check light modes on the 10 L_nu states:
    ev_nu, vec_nu = np.linalg.eigh(M_seesaw_bare)
    light_info = []
    for k in range(10):
        wt_tri = float(np.sum(np.abs(vec_nu[tri_rows, k])**2))
        light_info.append((round(abs(float(ev_nu[k])), 6), round(wt_tri, 4)))
    light_info.sort()
    # Also check Dirac coupling to ONLY the 8 safe singlets!
    safe_cols = [S_20.index(i) for i in safe_singlets_14]
    rk_safe_only = int(np.linalg.matrix_rank(MD[:, safe_cols]))
    rk_non_safe = int(np.linalg.matrix_rank(MD[:, [c for c in range(20) if c not in safe_cols]]))
    RES["part_cd_seesaw"][lname] = dict(
        sv_seesaw_bare=[round(float(x), 6) for x in sv_bare if x > 1e-10],
        light_nu_modes_and_tri_wt=light_info,
        dirac_rank_to_8_safe=rk_safe_only,
        dirac_rank_to_12_unsafe=rk_non_safe,
    )
    say(f"  See-saw [{lname:12}]: #nonzero_nu={len([x for x in sv_bare if x>1e-10]):2}, eigs(|M_nu|, tri_wt)={[x for x in light_info if x[0]>1e-10]}, D-rank(8 safe)={rk_safe_only}, D-rank(12 unsafe)={rk_non_safe}")

# Detailed check of 8 safe singlets vs 12 unsafe singlets:
say("\n  Where do the 8 safe singlets go?")
for c in [S_20.index(i) for i in safe_singlets_14]:
    links_in_D = [(SET[L_nu[ri]], SET[rid(-(R[L_nu[ri]]+R[S_20[c]]))]) for ri in range(10) if rid(-(R[L_nu[ri]]+R[S_20[c]])) is not None]
    say(f"    safe s[{c:2}] set={SET[S_20[c]]}: Dirac partners (L_set, H_set) = {links_in_D}")

json.dump(RES, open(D / "results.json", "w"), indent=1, default=str)
(D / "out.txt").write_text("\n".join(OUT) + "\n")
say(f"Done in {time.time()-T0:.1f}s")

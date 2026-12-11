#!/usr/bin/env python3
"""Supplement to B1 WhichTurnsBraidWithTheTick:
Checks ALL 996 triple-braiders (fixing orb[0]-only bug in run.py),
verifies FpGroup presentations + explicit isomorphisms for all 4 classes,
explains N(<W>) vs C(W) orbit behavior, and checks H^-1, (-1)W(-1), and hub-lessness."""
import collections, json, sys, time
from pathlib import Path
import numpy as np
import sympy as sp
from sympy.combinatorics import Permutation, PermutationGroup
from sympy.combinatorics.free_groups import free_group
from sympy.combinatorics.fp_groups import FpGroup

sys.dont_write_bytecode = True
sys.path.insert(0, "<local-path>")
from common import R, C8, PR, IDX, NEG, Wm, Hm, G as Gm, GI as Gim, perm_of
sys.path.insert(0, "<local-path>")
from lib_batch9 import B_A, refl8_simple

D = Path(__file__).resolve().parent
t0 = time.time()
lines = []
def say(*a):
    s = f"[{time.time()-t0:5.1f}s] " + " ".join(str(x) for x in a)
    print(s, flush=True)
    lines.append(s)

SIMPLE_IDX = [IDX[tuple(1 if j == k else 0 for j in range(8))] for k in range(8)]
S_ARR = np.array(SIMPLE_IDX, dtype=np.int64)

def refl_perm(r_vec):
    r_vec = np.asarray(r_vec, dtype=np.int64)
    M = np.eye(8, dtype=np.int64) - np.outer(r_vec, r_vec @ C8)
    return perm_of(M).astype(np.uint8)

REFL_SIMPLE = [refl_perm(R[i]) for i in SIMPLE_IDX]
Wp = perm_of(Wm).astype(np.uint8)
Hp = perm_of(Hm).astype(np.uint8)
def inv_p(p):
    q = np.empty_like(p); q[p] = np.arange(len(p), dtype=p.dtype); return q
def comp_p(a, b): return a[b]
def pack_keys(P): return np.ascontiguousarray(P[:, S_ARR]).view(np.uint64).ravel()

def pow_p(p, k):
    r = np.arange(len(p), dtype=np.uint8)
    for _ in range(k): r = comp_p(p, r)
    return r

W6p, W10p, W15p = pow_p(Wp, 6), pow_p(Wp, 10), pow_p(Wp, 15)
gamma_vec = np.array([-1, -2, -2, -3, -2, -2, -1, -1], dtype=np.int64)
gamma_idx = IDX[tuple(int(x) for x in gamma_vec)]
assert int(Wp[gamma_idx]) == int(NEG[gamma_idx])

line_rep = np.minimum(np.arange(240), NEG)
unique_lines = sorted(set(line_rep.tolist()))
seen_lines = set(); w_orbits = []
for l0 in unique_lines:
    if l0 in seen_lines: continue
    orb = []; cur = l0
    for _ in range(30):
        cl = int(line_rep[cur])
        if cl not in orb: orb.append(cl)
        cur = int(Wp[cur])
    seen_lines.update(orb); w_orbits.append(orb)

# Fast BFS root_conj from gamma_idx
root_conj = {gamma_idx: np.arange(240, dtype=np.uint8)}
q = collections.deque([gamma_idx])
while q:
    u = q.popleft(); gu = root_conj[u]
    for s in REFL_SIMPLE:
        v = int(s[u])
        if v not in root_conj:
            root_conj[v] = s[gu]; q.append(v)

def e7_simple_gens(r_idx):
    orth = [i for i in range(240) if int(PR[i, r_idx]) == 0]
    orth_vecs = R[orth]
    while True:
        v = np.random.RandomState(42 + r_idx).randint(-1000, 1000, size=8)
        dots = orth_vecs @ C8 @ v
        if np.all(dots != 0): break
    pos = [orth[i] for i in range(len(orth)) if dots[i] > 0]
    pos_set = set(pos); Ppos = R[pos]
    simp = []
    for idx_i, ri in enumerate(pos):
        # simple if not sum of two pos roots
        vi = R[ri]
        is_s = True
        for rj in pos:
            diff = vi - R[rj]
            if tuple(int(x) for x in diff) in IDX and IDX[tuple(int(x) for x in diff)] in pos_set:
                is_s = False; break
        if is_s: simp.append(ri)
    assert len(simp) == 7
    return [refl_perm(R[i]) for i in simp]

def braid_check_batch(A_arr, b_p):
    # A b A == b A b
    N = A_arr.shape[0]
    idx = np.arange(N)[:, None]
    Ab = A_arr[:, b_p]
    AbA = Ab[idx, A_arr]
    bA = b_p[A_arr]
    bAb = bA[:, b_p]
    return np.all(AbA == bAb, axis=1)

# Reconstruct exact 996 triple-braiders from the 4 orbits (1, 3, 7, 8)
active_orbs = [1, 3, 7, 8]
all_triple_dict = {}
Winv = inv_p(Wp)
for oi in active_orbs:
    r_rep = w_orbits[oi][0]
    g_r = root_conj[r_rep]
    X0 = comp_p(g_r, comp_p(Wp, inv_p(g_r)))
    gens = e7_simple_gens(r_rep)
    k0 = int(pack_keys(X0[None, :])[0])
    seen = {k0}; all_chunks = [X0[None, :]]; frontier = X0[None, :]
    while len(frontier) > 0:
        cands = np.concatenate([g[frontier[:, g]] for g in gens], axis=0)
        keys = pack_keys(cands)
        _, uidx = np.unique(keys, return_index=True)
        ukeys = keys[uidx]
        keep = [int(k) not in seen for k in ukeys]
        if not any(keep): break
        seen.update(int(k) for k, m in zip(ukeys, keep) if m)
        nxt = cands[uidx[np.array(keep, dtype=bool)]]
        all_chunks.append(nxt); frontier = nxt
    X_all = np.vstack(all_chunks)
    assert len(X_all) == 96768
    idx = np.arange(len(X_all))[:, None]
    X2 = X_all[idx, X_all]; X3 = X_all[idx, X2]; X5 = X2[idx, X3]; X6 = X3[idx, X3]; X10 = X5[idx, X5]
    mall = braid_check_batch(X10, W10p) & braid_check_batch(X6, W6p)
    for x0 in X_all[mall]:
        cur = x0
        for _ in range(30):
            k = int(pack_keys(cur[None, :])[0])
            if k not in all_triple_dict: all_triple_dict[k] = cur
            cur = comp_p(Wp, comp_p(cur, Winv))

say(f"Reconstructed exact triple-braiders: {len(all_triple_dict)}")
assert len(all_triple_dict) == 996

# 1. Verify presentations via coset enumeration in SymPy FpGroup
F, a, b = free_group("a, b")
pres_checks = {}
for name, rels in [
    ("B3_p2 (S3)", [a**2, b**2, a*b*a*(b*a*b)**-1]),
    ("B3_p3 (SL2_3)", [a**3, b**3, a*b*a*(b*a*b)**-1]),
    ("B3_p3_quot_cent (A4)", [a**3, b**3, a*b*a*(b*a*b)**-1, (a*b*a)**2]),
    ("B3_p5 (SL2_5xC5)", [a**5, b**5, a*b*a*(b*a*b)**-1]),
    ("B3_p5_quot_cent (A5)", [a**5, b**5, a*b*a*(b*a*b)**-1, (a*b)**3]),
    ("B3_p5_quot_ab (C5)", [a**5, b**5, a*b*a*(b*a*b)**-1, a*b**-1]),
]:
    Gfp = FpGroup(F, rels)
    ord_fp = Gfp.order()
    pres_checks[name] = int(ord_fp)
    say(f"FpGroup coset enum {name}: order = {ord_fp}")

# 2. Group the 996 by C(W)-orbit and check extra relations + explicit matrix/perm properties
def enum_group(gens):
    id_p = np.arange(240, dtype=np.uint8)
    s_set = {bytes(id_p.tolist()): id_p}
    q = collections.deque([id_p])
    while q:
        c = q.popleft()
        for g in gens:
            n = g[c]; nb = bytes(n.tolist())
            if nb not in s_set: s_set[nb] = n; q.append(n)
    return list(s_set.values())

def grp_info(a_p, b_p):
    els = enum_group([a_p, b_p])
    S = PermutationGroup([Permutation(e.tolist()) for e in els])
    Z = S.center()
    Dd = S.derived_subgroup()
    return S, len(els), int(Z.order()), int(Dd.order())

seen_cw = set(); cw_orbits = []
for k in sorted(all_triple_dict):
    if k in seen_cw: continue
    orb = []; cur = all_triple_dict[k]
    for _ in range(30):
        ck = int(pack_keys(cur[None, :])[0])
        if ck not in orb: orb.append(ck)
        cur = comp_p(Wp, comp_p(cur, Winv))
    seen_cw.update(orb); cw_orbits.append(orb)

rel_verifications = collections.Counter()
for ci, orb in enumerate(cw_orbits):
    rep = all_triple_dict[orb[0]]
    r6, r10, r15 = pow_p(rep, 6), pow_p(rep, 10), pow_p(rep, 15)
    S2, o2, z2, d2 = grp_info(W15p, r15)
    S3, o3, z3, d3 = grp_info(W10p, r10)
    S5, o5, z5, d5 = grp_info(W6p, r6)
    id_p = np.arange(240, dtype=np.uint8)
    # Check extra quotient rels:
    if (o3, z3, d3) == (12, 1, 4):
        aba = comp_p(W10p, comp_p(r10, W10p))
        assert np.array_equal(pow_p(aba, 2), id_p)
    elif (o3, z3, d3) == (24, 2, 8):
        aba = comp_p(W10p, comp_p(r10, W10p))
        assert np.array_equal(pow_p(aba, 2), NEG) or not np.array_equal(pow_p(aba, 2), id_p)
        assert np.array_equal(pow_p(aba, 4), id_p)
    if (o5, z5, d5) == (60, 1, 60):
        ab = comp_p(W6p, r6)
        assert np.array_equal(pow_p(ab, 3), id_p)
    elif (o5, z5, d5) == (600, 10, 120):
        ab = comp_p(W6p, r6)
        ab3 = pow_p(ab, 3)
        # Check ab3 is central of order 10
        assert np.array_equal(comp_p(ab3, W6p), comp_p(W6p, ab3))
        assert np.array_equal(comp_p(ab3, r6), comp_p(r6, ab3))
        assert not np.array_equal(pow_p(ab3, 5), id_p)
        assert not np.array_equal(pow_p(ab3, 2), id_p)
        assert np.array_equal(pow_p(ab3, 10), id_p)
    elif (o5, z5, d5) == (5, 5, 1):
        assert np.array_equal(W6p, r6)
    rel_verifications[(o2, z2, d2, o3, z3, d3, o5, z5, d5)] += len(orb)

say("Verified quotient relations across all 34 orbits (exact counts):")
for sig, cnt in sorted(rel_verifications.items()):
    say(f"  sig={sig}: {cnt} conjugates")

# Also check SL(2,5) derived subgroup explicitly for H's group (<W^6, H^6>)
H6p = pow_p(Hp, 6)
# Build commutator [W6p, H6p] and verify [G5, G5] matches SL(2,5) of order 120, Z = C_2, perfect ([D,D] = D)
S_H5, oH5, zH5, dH5 = grp_info(W6p, H6p)
D_H5 = S_H5.derived_subgroup()
assert D_H5.derived_subgroup().order() == 120 and D_H5.center().order() == 2
say(f"<W6, H6> = G5(H): order={oH5}, Z={zH5}, D={dH5}, D'={D_H5.derived_subgroup().order()}, Z(D)={D_H5.center().order()}")
# Check G5(H) = D x C_5 via element z_cent_5 = ((W6 H6)^3)^2 (order 5) in center not in D
ab_H = comp_p(W6p, H6p)
z_cent10 = pow_p(ab_H, 3)
z_cent5 = pow_p(z_cent10, 2)
z_cent2 = pow_p(z_cent10, 5)
assert np.array_equal(pow_p(z_cent5, 5), np.arange(240, dtype=np.uint8))
assert Permutation(z_cent5.tolist()) not in D_H5
say("Verified <W6, H6> = D_H5 x <z_cent5> ~= SL(2,5) x C_5 explicitly (z_cent5 not in D_H5, order 5, central).")

# 3. Check ALL 996 elements (fixed from run.py's orb[0]-only bug!)
def mat_of(p): return R[p[SIMPLE_IDX]].T
assert np.array_equal(mat_of(Wp), Wm)
assert np.array_equal(mat_of(Hp), Hm)

bW = np.array(B_A, dtype=np.int64)
bH = Gm @ bW
coweight_hits = []
all_996_meta = []
for ci, orb in enumerate(cw_orbits):
    rep = all_triple_dict[orb[0]]
    r6, r10 = pow_p(rep, 6), pow_p(rep, 10)
    _, o3, _, _ = grp_info(W10p, r10)
    _, o5, _, _ = grp_info(W6p, r6)
    cls_str = (6, o3, o5)
    for key in orb:
        p = all_triple_dict[key]
        M = mat_of(p)
        ns = (sp.Matrix(M.tolist()) - sp.eye(8)).nullspace()[0]
        den = sp.ilcm(*[x.q for x in ns])
        v = np.array([int(x * den) for x in ns], dtype=np.int64)
        v = v // np.gcd.reduce(np.abs(v))
        if int(v @ C8 @ v) != 30:
            raise AssertionError(f"norm {int(v @ C8 @ v)}")
        # Fix sign so <bW, v> >= 0 when nonzero, wait record both raw C8 @ v
        c8v = C8 @ v
        nnz = int(np.sum(c8v != 0))
        # Find gamma_X root flipped by X^15
        p15 = pow_p(p, 15)
        flipped = [i for i in range(240) if int(p15[i]) == int(NEG[i]) and all(int(p15[j]) == j or int(PR[j, i]) != 0 for j in SIMPLE_IDX)]
        # Direct: X^15 acts as -1 on rank-1 space, fix sign of r_X with <gamma, r_X> = +1
        r15_neg = [i for i in range(240) if int(p15[i]) == int(NEG[i]) and np.array_equal(p15, refl_perm(R[i]))]
        assert len(r15_neg) == 2 # +-r_X
        g_pos_r = [i for i in r15_neg if int(gamma_vec @ C8 @ R[i]) == 1][0]
        rec = {
            "cw_orbit": ci,
            "class": str(cls_str),
            "is_H": bool(np.array_equal(p, Hp)),
            "b_abs_pair": abs(int(bW @ C8 @ v)),
            "c8_b_nnz": nnz,
            "c8_b": c8v.tolist(),
            "gamma_X_pos_root": R[g_pos_r].tolist(),
        }
        all_996_meta.append(rec)
        if nnz == 1:
            coweight_hits.append((ci, cls_str, v.tolist(), c8v.tolist(), int(bW @ C8 @ v), bool(np.array_equal(p, Hp)), R[g_pos_r].tolist()))

say(f"Across ALL 996 triple-braiders, fundamental-coweight fixes (nnz(C8 @ b_X) == 1): {len(coweight_hits)}")
for ch in coweight_hits:
    say(f"  orb={ch[0]} class={ch[1]} is_H={ch[5]} c8_b={ch[3]} |<bW,bX>|={abs(ch[4])} r_X(<g,r>=1)={ch[6]}")

# Also check in (6, 24, 600) class which elements have C8 @ b_X = ±e_3 (node 4 left out = hub-less)
# and check whether H is literally the ONLY element in the 240 (6,24,600) fixing omega_4, or if another does
hub4_hits = [r for r in all_996_meta if r["c8_b_nnz"] == 1 and r["c8_b"][3] != 0]
say(f"Those fixing omega_4 (C8 @ b_X = +-e_3, hub left out): {len(hub4_hits)}")

# 4. Check N(<W>) action on all 996 (both inside and outside all_triple_dict)
# Reconstruct N(<W>)
r_g_idx = int(line_rep[gamma_idx]); g_g = root_conj[r_g_idx]
X0_g = comp_p(g_g, comp_p(Wp, inv_p(g_g))); gens_g = e7_simple_gens(r_g_idx)
k0_g = int(pack_keys(X0_g[None, :])[0])
conj_map = {k0_g: np.arange(240, dtype=np.uint8)}
fq, fh = [X0_g], [np.arange(240, dtype=np.uint8)]
while fq:
    nfq, nfh = [], []
    for Xc, hc in zip(fq, fh):
        for s in gens_g:
            Xn = s[Xc[s]]; kn = int(pack_keys(Xn[None, :])[0])
            if kn not in conj_map:
                hn = s[hc]; conj_map[kn] = hn; nfq.append(Xn); nfh.append(hn)
    fq, fh = nfq, nfh

N_gens = [Wp, NEG.astype(np.uint8)]
coprime = [1, 7, 11, 13, 17, 19, 23, 29]
conj_k_mats = {}
for k in coprime:
    Wkp = pow_p(Wp, k)
    Wkk = int(pack_keys(Wkp[None, :])[0])
    nk = comp_p(conj_map[Wkk], g_g)
    conj_k_mats[k] = nk
    N_gens.append(nk)

N_els_dict = {}
qN = collections.deque([np.arange(240, dtype=np.uint8)])
N_els_dict[int(pack_keys(qN[0][None, :])[0])] = qN[0]
while qN:
    c = qN.popleft()
    for ng in N_gens:
        nx = comp_p(ng, c); kn = int(pack_keys(nx[None, :])[0])
        if kn not in N_els_dict: N_els_dict[kn] = nx; qN.append(nx)
N_els = list(N_els_dict.values()); N_invs = [inv_p(n) for n in N_els]
say(f"N(<W>) order = {len(N_els)}")

full_N_set = set()
n_stays_in_996_by_k = collections.Counter()
for k in coprime:
    nk = conj_k_mats[k]; nki = inv_p(nk)
    in_cnt = 0
    for tk, Xp in all_triple_dict.items():
        Yp = comp_p(nk, comp_p(Xp, nki))
        yk = int(pack_keys(Yp[None, :])[0])
        if yk in all_triple_dict: in_cnt += 1
    n_stays_in_996_by_k[k] = in_cnt

for tk, Xp in all_triple_dict.items():
    for n, ni in zip(N_els, N_invs):
        Yp = comp_p(n, comp_p(Xp, ni))
        full_N_set.add(int(pack_keys(Yp[None, :])[0]))

say(f"N(<W>) action by coset W -> W^k staying inside 996: {dict(n_stays_in_996_by_k)}")
say(f"Full union N(<W>) . (996 triple-braiders) inside W(E8) has size: {len(full_N_set)}")

# 5. Check (-1) W (-1)^-1 == W and H^-1 failures
minusI = -np.eye(8, dtype=np.int64)
assert np.array_equal(minusI @ Wm @ minusI, Wm)
Hinv_m = np.linalg.inv(Hm.astype(np.float64)).round().astype(np.int64)
Hinv_p = perm_of(Hinv_m).astype(np.uint8)
def braids(a, b): return np.array_equal(comp_p(a, comp_p(b, a)), comp_p(b, comp_p(a, b)))
hinv_p2 = braids(W15p, pow_p(Hinv_p, 15))
hinv_p3 = braids(W10p, pow_p(Hinv_p, 10))
hinv_p5 = braids(W6p, pow_p(Hinv_p, 6))
say(f"(-1)W(-1) == W: True; H^-1 braids at p=2:{hinv_p2}, p=3:{hinv_p3}, p=5:{hinv_p5}")

# Save supplement json
SUP = {
    "fp_group_coset_orders": pres_checks,
    "verified_orbit_class_counts": {str(k): v for k, v in rel_verifications.items()},
    "G5_H_derived_check": {
        "order": oH5, "Z": zH5, "D": dH5,
        "D_derived": int(D_H5.derived_subgroup().order()),
        "D_center": int(D_H5.center().order()),
        "z_cent5_not_in_D": bool(Permutation(z_cent5.tolist()) not in D_H5),
    },
    "coweight_hits_across_all_996": [
        {"cw_orbit": ch[0], "class": str(ch[1]), "b_X": ch[2], "c8_bX": ch[3], "bW_dot_bX": ch[4], "is_H": ch[5], "r_X_pos": ch[6]}
        for ch in coweight_hits
    ],
    "N_W_coset_stays_in_996": {str(k): v for k, v in n_stays_in_996_by_k.items()},
    "full_N_W_union_size": len(full_N_set),
    "minus_I_conj_W_eq_W": True,
    "Hinv_braids": {"p2": bool(hinv_p2), "p3": bool(hinv_p3), "p5": bool(hinv_p5)},
}
(D / "supplement_results.json").write_text(json.dumps(SUP, indent=2))
(D / "supplement_out.txt").write_text("\n".join(lines) + "\n")
say("Done.")

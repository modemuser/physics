#!/usr/bin/env python3
"""B1: Exact enumeration of all 11,612,160 conjugates X of W in W(E8)
testing p = 2, 3, 5 braiding with W, C(W) and N(<W>) orbits, and group classes."""
import collections, json, sys, time
from pathlib import Path
import numpy as np
from sympy.combinatorics import Permutation, PermutationGroup
from sympy.combinatorics.free_groups import free_group
from sympy.combinatorics.fp_groups import FpGroup

sys.dont_write_bytecode = True
sys.path.insert(0, "<local-path>")
from common import R, C8, PR, IDX, NEG, Wm, Hm, G as Gm, GI as Gim, perm_of

D = Path(__file__).resolve().parent
t0 = time.time()
lines = []
def say(*a):
    s = f"[{time.time()-t0:6.1f}s] " + " ".join(str(x) for x in a)
    print(s, flush=True)
    lines.append(s)

# Simple root indices in ROOTS
SIMPLE_IDX = []
for k in range(8):
    v = [0]*8; v[k] = 1
    SIMPLE_IDX.append(IDX[tuple(v)])
assert SIMPLE_IDX == list(range(8)) or len(set(SIMPLE_IDX)) == 8
S_ARR = np.array(SIMPLE_IDX, dtype=np.int64)

def refl_perm(r_vec):
    r_vec = np.asarray(r_vec, dtype=np.int64)
    M = np.eye(8, dtype=np.int64) - np.outer(r_vec, r_vec @ C8)
    return perm_of(M).astype(np.uint8)

REFL_SIMPLE = [refl_perm(R[i]) for i in SIMPLE_IDX]

# Find gamma with W gamma = -gamma
Wp = perm_of(Wm).astype(np.uint8)
Hp = perm_of(Hm).astype(np.uint8)
W2 = Wp[Wp]; W3 = Wp[W2]; W5 = W2[W3]; W6 = W3[W3]; W10 = W5[W5]; W15 = W5[W10]
W6p, W10p, W15p = W6.astype(np.uint8), W10.astype(np.uint8), W15.astype(np.uint8)

gamma_vec = np.array([-1, -2, -2, -3, -2, -2, -1, -1], dtype=np.int64)
gamma_idx = IDX[tuple(int(x) for x in gamma_vec)]
assert int(Wp[gamma_idx]) == int(NEG[gamma_idx])
assert np.array_equal(W15p, refl_perm(gamma_vec))

# Root lines: pair {i, NEG[i]} indexed by min(i, NEG[i])
line_rep = np.minimum(np.arange(240), NEG)
unique_lines = sorted(set(line_rep.tolist()))
assert len(unique_lines) == 120

# <W> orbits on the 120 root lines
seen_lines = set()
w_orbits = []
for l0 in unique_lines:
    if l0 in seen_lines: continue
    orb = []
    cur = l0
    for _ in range(30):
        cl = int(line_rep[cur])
        if cl not in orb: orb.append(cl)
        cur = int(Wp[cur])
    seen_lines.update(orb)
    w_orbits.append(orb)
assert sum(len(o) for o in w_orbits) == 120
say(f"120 root lines split into {len(w_orbits)} <W>-orbits of sizes {[len(o) for o in w_orbits]}")

# BFS in W(E8) from gamma_idx to reach every root r in R, storing conjugator perm g_r with g_r(gamma) = r
root_conj = {gamma_idx: np.arange(240, dtype=np.uint8)}
q = collections.deque([gamma_idx])
while q:
    u = q.popleft()
    gu = root_conj[u]
    for s in REFL_SIMPLE:
        v = int(s[u])
        if v not in root_conj:
            root_conj[v] = s[gu]
            q.append(v)
assert len(root_conj) == 240

def pack_keys(P):
    # P has shape (N, 240) uint8; key is values on SIMPLE_IDX (8 bytes -> uint64)
    return np.ascontiguousarray(P[:, S_ARR]).view(np.uint64).ravel()

def e7_simple_gens(r_idx):
    # Find 7 simple reflections generating W(E7(r)) = Stab_{W(E8)}(r)
    # Orthogonal roots: <x, r> = 0
    orth = [i for i in range(240) if int(PR[i, r_idx]) == 0]
    assert len(orth) == 126
    # Choose a generic positive vector in r^perp to pick positive roots
    rng = np.random.default_rng(12345 + r_idx)
    while True:
        w = rng.normal(size=8)
        # project w orthogonal to R[r_idx] @ C8
        nrm = R[r_idx] @ C8 @ R[r_idx]
        w = w - ((R[r_idx] @ C8 @ w) / nrm) * R[r_idx]
        vals = R[orth] @ C8 @ w
        if np.min(np.abs(vals)) > 1e-6:
            break
    pos = [orth[k] for k in range(len(orth)) if vals[k] > 0]
    assert len(pos) == 63
    pos_set = set(pos)
    simples = []
    for a in pos:
        # simple iff not sum of two pos roots
        is_sum = False
        for b in pos:
            if b == a: continue
            diff = tuple(int(x) for x in (R[a] - R[b]))
            if diff in IDX and IDX[diff] in pos_set:
                is_sum = True; break
        if not is_sum:
            simples.append(a)
    assert len(simples) == 7
    return [refl_perm(R[a]) for a in simples]

def inv_p(p):
    r = np.empty(240, dtype=np.uint8)
    r[p] = np.arange(240, dtype=np.uint8)
    return r

def comp_p(a, b):
    return a[b]

def braid_check_batch(X_batch, Wp_k):
    # X_batch: (N, 240) uint8, already at power k (so B = X^k)
    # Check Wp_k * B * Wp_k == B * Wp_k * B on S_ARR
    N = X_batch.shape[0]
    idx = np.arange(N)[:, None]
    # lhs[i, c] = Wp_k[ X_batch[i, Wp_k[S_ARR[c]]] ]
    lhs = Wp_k[X_batch[:, Wp_k[S_ARR]]]
    # rhs[i, c] = X_batch[i, Wp_k[ X_batch[i, S_ARR[c]] ]]
    rhs = X_batch[idx, Wp_k[X_batch[:, S_ARR]]]
    return np.all(lhs == rhs, axis=1)

def pord(p):
    seen = bytearray(240); o = 1
    for i in range(240):
        if seen[i]: continue
        c = 0; j = i
        while not seen[j]:
            seen[j] = 1; j = int(p[j]); c += 1
        o = int(np.lcm(o, c))
    return o

# Enumerate W(E7(r_t)) orbit of X_{t,0} for each <W>-orbit rep
total_conj = 0
cnt_p2 = 0
cnt_p3 = 0
cnt_p5 = 0
cnt_all = 0
rep_hits = [] # (orb_idx, orb_len, X_perm)

for oi, orb in enumerate(w_orbits):
    r_rep = orb[0]
    L_orb = len(orb)
    g_r = root_conj[r_rep]
    X0 = comp_p(g_r, comp_p(Wp, inv_p(g_r)))
    gens = e7_simple_gens(r_rep)
    # Batched BFS
    k0 = int(pack_keys(X0[None, :])[0])
    seen = {k0}
    all_chunks = [X0[None, :]]
    frontier = X0[None, :]
    while frontier.shape[0] > 0:
        cand_list = []
        for s in gens:
            # s * X * s
            cand_list.append(s[frontier[:, s]])
        cands = np.vstack(cand_list)
        keys = pack_keys(cands)
        # deduplicate within batch first
        ukeys, uidx = np.unique(keys, return_index=True)
        ukeys_list = ukeys.tolist()
        keep_mask = [k not in seen for k in ukeys_list]
        if not any(keep_mask):
            break
        new_keys = [k for k, m in zip(ukeys_list, keep_mask) if m]
        seen.update(new_keys)
        new_arr = cands[uidx[np.array(keep_mask, dtype=bool)]]
        all_chunks.append(new_arr)
        frontier = new_arr
    X_all = np.vstack(all_chunks)
    n_orb = X_all.shape[0]
    assert n_orb == 96768, f"Expected 96768, got {n_orb}"
    total_conj += L_orb * n_orb

    # Check p = 2 (constant over the line!)
    p2_val = abs(int(PR[r_rep, gamma_idx])) == 1
    if p2_val:
        cnt_p2 += L_orb * n_orb

    # Compute X^2, X^3, X^5, X^6, X^10 vectorized
    N = n_orb
    idx = np.arange(N)[:, None]
    X2 = X_all[idx, X_all]
    X3 = X_all[idx, X2]
    X5 = X2[idx, X3]
    X6 = X3[idx, X3]
    X10 = X5[idx, X5]

    m3 = braid_check_batch(X10, W10p)
    m5 = braid_check_batch(X6, W6p)
    n3 = int(np.sum(m3))
    n5 = int(np.sum(m5))
    cnt_p3 += L_orb * n3
    cnt_p5 += L_orb * n5
    if p2_val:
        mall = m3 & m5
        nall = int(np.sum(mall))
        cnt_all += L_orb * nall
        for x_perm in X_all[mall]:
            rep_hits.append((oi, L_orb, x_perm.copy()))
    else:
        nall = 0
    say(f"orb {oi:2d} (size {L_orb:2d}, |<g,r>|={abs(int(PR[r_rep, gamma_idx]))}): n_X=96768, p3={n3}, p5={n5}, all={nall}")

assert total_conj == 11612160
say(f"TOTALS (exact across {total_conj}): p2={cnt_p2}, p3={cnt_p3}, p5={cnt_p5}, all_three={cnt_all}")

# Expand all triple-braiding hits under <W> (C(W) = <W> x <-1>, -1 acts trivially by conjugation)
# Note: since <W> stabilizes each orbit O_i, we take the <W>-orbit of each hit X on O_i,
# then deduplicate across all hits from O_i!
all_triple_dict = {} # key -> X_perm
Winv = inv_p(Wp)
for oi, L_orb, x0 in rep_hits:
    cur = x0
    for _ in range(30):
        k = int(pack_keys(cur[None, :])[0])
        if k not in all_triple_dict:
            all_triple_dict[k] = cur
        cur = comp_p(Wp, comp_p(cur, Winv))

say(f"Expanded distinct triple-braiding conjugates: {len(all_triple_dict)} (must equal cnt_all={cnt_all})")
assert len(all_triple_dict) == cnt_all

# Compute <W> = C(W) orbits on the triple-braiders
triple_keys = sorted(all_triple_dict.keys())
seen_cw = set()
cw_orbits = []
for k in triple_keys:
    if k in seen_cw: continue
    orb = []
    cur = all_triple_dict[k]
    for _ in range(30):
        ck = int(pack_keys(cur[None, :])[0])
        if ck not in orb: orb.append(ck)
        cur = comp_p(Wp, comp_p(cur, Winv))
    seen_cw.update(orb)
    cw_orbits.append(orb)
say(f"Number of C(W)-orbits on triple-braiders: {len(cw_orbits)}, sizes: {collections.Counter(len(o) for o in cw_orbits)}")

# Find N_{W(E8)}(<W>): elements sending W -> W^k for k in coprime(30)
# First find which W^k are conjugate to W, and find one conjugator for each!
W_pows = [np.arange(240, dtype=np.uint8)]
for _ in range(30):
    W_pows.append(comp_p(Wp, W_pows[-1]))
coprime = [1, 7, 11, 13, 17, 19, 23, 29]
# Note: W^k has (W^k)^15 = W^15 = s_gamma for all odd k!
# So ANY conjugator mapping W -> W^k (k odd) maps ±gamma -> ±gamma, hence lies in Stab(±gamma) = W(E7(gamma)) x {1, s_gamma}!
# Since s_gamma commutes with W, we only need to search W(E7(gamma)) (wait: W^k has order 30, W(E7(gamma)) has 2.9M elements;
# even faster: we ALREADY have the 96,768 conjugates of W on ±gamma! We check which W^k lie in that list? No, W^k fixes b_W!)
# Actually any n with n W n^-1 = W^k maps b_W -> ±b_W! And b_W is fixed by W, so n(b_W) is fixed by W^k, so n(b_W) = ±b_W!
# Let's find all conjugates of W^k on ±gamma? Wait: W^k is NOT necessarily in the W(E7)-orbit of W unless W^k is conjugate to W.
# Wait: n W n^-1 = W^k iff n^-1 W^k n = W! Since n maps ±gamma -> ±gamma, W^k is conjugate to W iff W^k IS in the 96,768 W(E7(gamma))-orbit of W!
# Let's check directly using BFS on W(E7(gamma)) or checking the orbit!
# Wait: better yet, let's collect the W(E7(gamma)) orbit of W AND record a conjugator, or find one conjugator for each k in coprime!
say("Finding N_{W(E8)}(<W>)...")
# Any n in N(<W>) maps b_W -> ±b_W and ±gamma -> ±gamma.
# Even easier: build a BFS of W(E7(gamma))? No, 2.9M is bigger than 96k, we can just check which W^k appear in the 96,768 conjugates of W on gamma!
# And to get the conjugator for W^k, run BFS on the 96,768 pairs (X, word_or_perm) for the gamma orbit!
r_g_idx = int(line_rep[gamma_idx])
g_g = root_conj[r_g_idx]
X0_g = comp_p(g_g, comp_p(Wp, inv_p(g_g)))
gens_g = e7_simple_gens(r_g_idx)
k0_g = int(pack_keys(X0_g[None, :])[0])
conj_map = {k0_g: np.arange(240, dtype=np.uint8)} # X_key -> h in W(E7) with h X0_g h^-1 = X
frontier_X = [X0_g]
frontier_h = [np.arange(240, dtype=np.uint8)]
while frontier_X:
    nfX, nfh = [], []
    for Xc, hc in zip(frontier_X, frontier_h):
        for s in gens_g:
            Xn = s[Xc[s]]
            kn = int(pack_keys(Xn[None, :])[0])
            if kn not in conj_map:
                hn = s[hc]
                conj_map[kn] = hn
                nfX.append(Xn); nfh.append(hn)
    frontier_X, frontier_h = nfX, nfh
assert len(conj_map) == 96768

# Remember X0_g = g_g W g_g^-1, so h X0_g h^-1 = (h g_g) W (h g_g)^-1
N_gens = [Wp, perm_of(-np.eye(8, dtype=np.int64)).astype(np.uint8)]
conj_k_found = []
for k in coprime:
    Wk_key = int(pack_keys(W_pows[k][None, :])[0])
    if Wk_key in conj_map:
        conj_k_found.append(k)
        n_k = comp_p(conj_map[Wk_key], g_g)
        assert np.array_equal(comp_p(n_k, comp_p(Wp, inv_p(n_k))), W_pows[k])
        N_gens.append(n_k)
say(f"Powers W^k conjugate to W: {conj_k_found} -> |N_{{W(E8)}}(<W>)| = {60 * len(conj_k_found)}")

# Enumerate N(<W>) elements on 240 roots
N_els_dict = {}
qN = collections.deque([np.arange(240, dtype=np.uint8)])
N_els_dict[int(pack_keys(qN[0][None, :])[0])] = qN[0]
while qN:
    cur = qN.popleft()
    for ng in N_gens:
        nxt = comp_p(ng, cur)
        kn = int(pack_keys(nxt[None, :])[0])
        if kn not in N_els_dict:
            N_els_dict[kn] = nxt
            qN.append(nxt)
N_els = list(N_els_dict.values())
N_el_invs = [inv_p(n) for n in N_els]
say(f"Verified |N(<W>)| by BFS = {len(N_els)}")

# N(<W>)-orbits on C(W)-orbits
seen_n = set()
n_orbits = []
for k in triple_keys:
    if k in seen_n: continue
    orb = set()
    x = all_triple_dict[k]
    for n, ni in zip(N_els, N_el_invs):
        y = comp_p(n, comp_p(x, ni))
        ky = int(pack_keys(y[None, :])[0])
        if ky in all_triple_dict:
            orb.add(ky)
    seen_n.update(orb)
    n_orbits.append(sorted(orb))
say(f"Number of N(<W>)-orbits on triple-braiders: {len(n_orbits)}, sizes: {collections.Counter(len(o) for o in n_orbits)}")

# Group identification on one rep per C(W)-orbit (since C(W)-conjugation preserves all group orders & structures!)
def enum_group(gens):
    id_p = np.arange(240, dtype=np.uint8)
    s_set = {bytes(id_p.tolist()): id_p}
    q = collections.deque([id_p])
    while q:
        c = q.popleft()
        for g in gens:
            n = g[c]
            nb = bytes(n.tolist())
            if nb not in s_set:
                s_set[nb] = n
                q.append(n)
    return list(s_set.values())

def analyze_group(a, b):
    els = enum_group([a, b])
    S = PermutationGroup([Permutation(e.tolist()) for e in els])
    Z = S.center()
    Dd = S.derived_subgroup()
    return (len(els), Z.order(), Dd.order())

class_counts = collections.Counter()
cw_orb_info = []
H_key = int(pack_keys(Hp[None, :])[0])
Hinv_key = int(pack_keys(inv_p(Hp)[None, :])[0])
W_key = int(pack_keys(Wp[None, :])[0])

for ci, orb in enumerate(cw_orbits):
    rep = all_triple_dict[orb[0]]
    r2 = comp_p(rep, rep)
    r3 = comp_p(rep, r2)
    r5 = comp_p(r2, r3)
    r6 = comp_p(r3, r3)
    r10 = comp_p(r5, r5)
    r15 = comp_p(r5, r10)
    g2 = analyze_group(W15p, r15)
    g3 = analyze_group(W10p, r10)
    g5 = analyze_group(W6p, r6)
    sig = (g2[0], g3[0], g5[0])
    class_counts[sig] += len(orb)
    has_H = H_key in orb
    cw_orb_info.append({
        "cw_orbit_idx": ci,
        "size": len(orb),
        "sig": list(sig),
        "g2": list(g2),
        "g3": list(g3),
        "g5": list(g5),
        "contains_H": has_H,
    })

say("Group-order triple distribution across ALL triple-braiders:", dict(class_counts))
for info in cw_orb_info:
    if info["contains_H"] or info["size"] != 30:
        say("  notable C(W)-orbit:", info)
say(f"H in triple-braiders: {H_key in all_triple_dict}, H^-1 in triple-braiders: {Hinv_key in all_triple_dict}, W in triple-braiders: {W_key in all_triple_dict}")

# Check invariants on the (6, 24, 600) class vs H (b_W . b_X, whether X leaves out one simple node, etc.)
# Recover 8x8 matrices for all triple-braiders
R_SIMPLE_MAT = np.array([R[i] for i in SIMPLE_IDX], dtype=np.int64).T # columns are simple roots = I_8!
# Since SIMPLE_IDX = [0..7] or perm, let's map perm -> matrix in simple root coords
# R[SIMPLE_IDX] = I_8? Check!
assert np.array_equal(R[SIMPLE_IDX], np.eye(8, dtype=np.int64)), "SIMPLE_IDX not standard basis!"
def mat_of(p):
    return R[p[SIMPLE_IDX]].T # column k is image of alpha_k!

# Check simple reflections left out (hub-less property) and b_X
bW = np.array([-3, -6, -8, -15, -10, -6, -3, -1], dtype=np.int64) # wait check sign of B_A!
from lib_batch9 import B_A, B_1815
# Check W @ B_A == B_A
assert np.array_equal(Wm @ B_A, B_A)
bW = np.array(B_A, dtype=np.int64)
bH = Gm @ bW
say(f"bW = {bW.tolist()}, bH = {bH.tolist()}, <bW, bH> = {int(bW @ C8 @ bH)}")

# For each C(W)-orbit in (6, 24, 600) check <bW, bX>, whether X fixes a fundamental coweight omega_k, and whether X is a Coxeter-like product of 7 simple reflections
# Wait: C(W)-conjugation preserves <bW, bX> up to sign (-1 flips bX? Wait: W fixes bW, -1 flips bX -> bX -> -bX, so |<bW, bX>| is C(W)-invariant!)
h_class_b_pairings = collections.Counter()
h_like_hubless = []
for ci, orb in enumerate(cw_orbits):
    rep = all_triple_dict[orb[0]]
    r2 = comp_p(rep, rep); r3 = comp_p(rep, r2); r5 = comp_p(r2, r3); r6 = comp_p(r3, r3); r10 = comp_p(r5, r5)
    g3 = analyze_group(W10p, r10); g5 = analyze_group(W6p, r6)
    if (g3[0], g5[0]) == (24, 600):
        # Find b_X: unique vector fixed by X of norm^2 30
        M_X = mat_of(rep)
        # Find conjugator g_X in W(E8) from W to X? Better: M_X - I_8 nullspace!
        spM = np.linalg.svd(M_X - np.eye(8))[2][-1] # unit vector? Use exact integer!
        import sympy as sp
        ns = (sp.Matrix(M_X.tolist()) - sp.eye(8)).nullspace()[0]
        # scale to primitive integer
        den = sp.ilcm(*[x.q for x in ns])
        v = np.array([int(x * den) for x in ns], dtype=np.int64)
        g_gcd = np.gcd.reduce(np.abs(v))
        v = v // g_gcd
        nrm = int(v @ C8 @ v)
        assert nrm == 30, f"norm {nrm}"
        pair_b = abs(int(bW @ C8 @ v))
        h_class_b_pairings[pair_b] += len(orb)
        # Check if v is a multiple of a fundamental coweight in the simple basis (i.e. C8 @ v has 7 zeros and 1 nonzero, or 1 positive?)
        # Wait: omega_4 has C8 @ omega_4 = [0,0,0,6,0,0,0,0]? Let's check C8 @ bH!
        c8v = C8 @ v
        nnz = int(np.sum(c8v != 0))
        if nnz == 1:
            h_like_hubless.append((ci, len(orb), v.tolist(), c8v.tolist(), pair_b))

say(f"In (6, 24, 600) class, |<b_W, b_X>| distribution: {dict(h_class_b_pairings)}")
say(f"In (6, 24, 600) class, those with C8 @ b_X having 1 nonzero entry (coweight): {h_like_hubless}")
say(f"C8 @ bH = {(C8 @ bH).tolist()}")

# Save results
RES = {
    "total_conjugates": total_conj,
    "w_orbit_sizes_on_120_lines": [len(o) for o in w_orbits],
    "exact_counts": {"p2": cnt_p2, "p3": cnt_p3, "p5": cnt_p5, "all_three": cnt_all},
    "cw_orbit_count": len(cw_orbits),
    "cw_orbit_sizes": dict(collections.Counter(len(o) for o in cw_orbits)),
    "normaliser_powers_conj_to_W": conj_k_found,
    "normaliser_order": len(N_els),
    "normaliser_orbit_count": len(n_orbits),
    "normaliser_orbit_sizes": dict(collections.Counter(len(o) for o in n_orbits)),
    "group_class_counts": {str(k): v for k, v in class_counts.items()},
    "cw_orbits": cw_orb_info,
    "H_in_list": H_key in all_triple_dict,
    "Hinv_in_list": Hinv_key in all_triple_dict,
    "W_in_list": W_key in all_triple_dict,
    "b_pairing_in_6_24_600": {str(k): v for k, v in h_class_b_pairings.items()},
    "coweight_bX_in_6_24_600": h_like_hubless,
}
(D / "results.json").write_text(json.dumps(RES, indent=2))
(D / "out.txt").write_text("\n".join(lines) + "\n")
say("Done.")

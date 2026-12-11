"""D1 WhatForcesTheOrder: seat-free and fixed-tick characterisations across all 256 orientations."""
import json
import sys
from collections import Counter, defaultdict
from fractions import Fraction as F
import numpy as np

sys.path.insert(0, "<local-path>")
import lib_batch8 as ln8
import lib_hinge as lh

out_lines = []


def say(*args):
    s = " ".join(str(a) for a in args)
    print(s)
    out_lines.append(s)


# Simple reflections s_1..s_9 in 12x12 integer matrices
Sm = {k: np.array(ln8.mat_of_word12([k]).tolist(), dtype=np.int64) for k in range(1, 13)}
I12 = np.eye(12, dtype=np.int64)
C12_np = np.array(ln8.C12, dtype=np.int64)


def tick_np(order):
    M = I12.copy()
    for k in order:
        M = Sm[k] @ M
    return M


BITS = [tuple(int(b) for b in format(i, "08b")) for i in range(256)]
TICKS = {bt: tick_np(ln8.order_of_bits(bt)) for bt in BITS}
ORDERS = {bt: ln8.order_of_bits(bt) for bt in BITS}

# Positive roots of E8 (simple-root coords >= 0)
POS_ROOTS_8 = [np.array(r, dtype=np.int64) for r in lh.ROOTS if all(x >= 0 for x in r)]
assert len(POS_ROOTS_8) == 120
n1_np = np.array([int(x) for x in ln8.LINKS[0]], dtype=np.int64)
n2_np = np.array([int(x) for x in ln8.LINKS[1]], dtype=np.int64)
seats_np = [np.array([int(2 * x) for x in s], dtype=np.int64) for s in ln8.SEATS]  # 2 * E_a

# Compute conjugators U_bt such that U_bt @ Mc @ U_bt^{-1} = TICK[bt] (from run 1816)
Mc = TICKS[(1,) * 8]


def flip_bt(bt, node):
    bl = list(bt)
    for i, (a, b) in enumerate(ln8.AFF_EDGES):
        if node in (a, b):
            bl[i] = 1 - bl[i]
    return tuple(bl)


def sources_of(bt):
    pos = {k: i for i, k in enumerate(ORDERS[bt])}
    res = []
    for k in range(1, 10):
        inc = [(a, b) for (a, b) in ln8.AFF_EDGES if k in (a, b)]
        if all(pos[k] < pos[b if a == k else a] for a, b in inc):
            res.append(k)
    return res


def sinks_of(bt):
    pos = {k: i for i, k in enumerate(ORDERS[bt])}
    res = []
    for k in range(1, 10):
        inc = [(a, b) for (a, b) in ln8.AFF_EDGES if k in (a, b)]
        if all(pos[k] > pos[b if a == k else a] for a, b in inc):
            res.append(k)
    return res


conj = {(1,) * 8: (I12.copy(), [])}
fr = [(1,) * 8]
while fr:
    nf = []
    for bt in fr:
        for k in sources_of(bt):
            nb = flip_bt(bt, k)
            if nb not in conj:
                U, wd = conj[bt]
                conj[nb] = (Sm[k] @ U, [k] + wd)
                nf.append(nb)
    fr = nf
assert len(conj) == 256
for bt in BITS:
    U, _ = conj[bt]
    Uinv = np.rint(np.linalg.inv(U)).astype(np.int64)
    assert np.array_equal(U @ Mc @ Uinv, TICKS[bt])

# Also compute purely W(E8) (<s_1..s_8>) conjugators U8_bt via source/sink flips on nodes 1..8 only!
conj8 = {(1,) * 8: (I12.copy(), [])}
fr8 = [(1,) * 8]
while fr8:
    nf = []
    for bt in fr8:
        for k in range(1, 9):
            # k is a source OR sink among its E8+affine incident edges? Wait: on affine node 9, ONLY s_8 moves (8,9),
            # and on edge H=(8,9), s_8 flips BOTH G=(7,8) and H=(8,9) when 8 is source or sink!
            pos_k = {nd: i for i, nd in enumerate(ORDERS[bt])}
            inc = [(a, b) for (a, b) in ln8.AFF_EDGES if k in (a, b)]
            is_src = all(pos_k[k] < pos_k[b if a == k else a] for a, b in inc)
            is_snk = all(pos_k[k] > pos_k[b if a == k else a] for a, b in inc)
            if is_src or is_snk:
                nb = flip_bt(bt, k)
                if nb not in conj8:
                    U, wd = conj8[bt]
                    conj8[nb] = (Sm[k] @ U, [k] + wd)
                    nf.append(nb)
    fr8 = nf
assert len(conj8) == 256
for bt in BITS:
    U8, _ = conj8[bt]
    U8inv = np.rint(np.linalg.inv(U8)).astype(np.int64)
    assert np.array_equal(U8 @ Mc @ U8inv, TICKS[bt])

# Named orientations
named_orders = {
    "outward (ours)": [4, 2, 3, 5, 1, 6, 7, 8, 9],
    "inward (c^-1)": [9, 8, 7, 6, 1, 5, 3, 2, 4],
    "storey (1..9)": [1, 2, 3, 4, 5, 6, 7, 8, 9],
    "storey_rev (9..1)": [9, 8, 7, 6, 5, 4, 3, 2, 1],
    "bipartite_even": [1, 4, 6, 8, 2, 3, 5, 7, 9],
    "bipartite_odd": [2, 3, 5, 7, 9, 1, 4, 6, 8],
}
say("1. Named orientations (bits A..H = (4,3),(3,1),(4,2),(4,5),(5,6),(6,7),(7,8),(8,9)):")
for nm, od in named_orders.items():
    bt = ln8.orient_of_order(od)
    say(f"   {nm:20s}: bits={''.join(map(str, bt))}, in_32={bt[5:]==(1,1,1)}, in_8={bt[4:]==(1,1,1,1) and bt[2]==bt[3]}")

# Compute seat-free and seat invariants for all 256
records = {}
for bt in BITS:
    M = TICKS[bt]
    M30 = np.linalg.matrix_power(M, 30)
    # b' = M30(n_2) - n_2 - 15 n_1
    b_prime = (M30 @ n2_np) - n2_np - 15 * n1_np
    b8 = b_prime[:8]
    assert all(b_prime[8:] == 0)
    # W' on E8 (8x8 matrix): M(e_j) = W(e_j) + g_j n_1
    W8 = np.zeros((8, 8), dtype=np.int64)
    beta1 = np.zeros(8, dtype=np.int64)
    # Since c = t_{beta_1} W and c(e_j) = W(e_j) - <W(e_j), beta_1> delta_1 = W(e_j) + <W(e_j), beta_1> n_1:
    # Actually c(x) = W(x) + m n_1 -> c(theta) vs c(n_2): c(E8) subset E8 + Z n_1!
    for j in range(8):
        ej = np.zeros(12, dtype=np.int64)
        ej[j] = 1
        img = M @ ej
        w_ej = img + img[8] * n1_np
        W8[:, j] = w_ej[:8]
    # Consistent t_beta convention: t_beta(y) = y - <y, beta> delta_1 = y + <y, beta> n_1.
    # Since c(e_j) = W(e_j) - g_vec[j] * n_1 = W(e_j) + g_vec[j] * delta_1 = t_{beta_1}(W e_j),
    # we have <W y, beta_1> = -g_vec^T y, and sum_{k=0}^{29} W^k(beta_1) == b8!
    g_vec = np.array([int((M @ np.eye(12, dtype=np.int64)[:, j])[8]) for j in range(8)], dtype=np.int64)
    C8_np = np.array(ln8.C12[:8], dtype=np.int64)[:, :8]
    beta1_sol = np.rint(np.linalg.inv(C8_np) @ np.linalg.inv(W8.T) @ (-g_vec)).astype(np.int64)
    for j in range(8):
        assert (W8[:, j] @ C8_np @ beta1_sol) == -g_vec[j]
    # Verify sum_{k=0}^{29} W^k beta_1 == b8
    b_check = np.zeros(8, dtype=np.int64)
    Wk = np.eye(8, dtype=np.int64)
    for _ in range(30):
        b_check += Wk @ beta1_sol
        Wk = W8 @ Wk
    assert np.array_equal(b_check, b8)

    # Coxeter length l(W) = #{r in POS_ROOTS_8 : W8 r is negative}
    ell_W = 0
    for r in POS_ROOTS_8:
        wr = W8 @ r
        if all(x <= 0 for x in wr):
            ell_W += 1
        else:
            assert all(x >= 0 for x in wr)

    ht_b = int(np.sum(b8))
    l1_b = int(np.sum(np.abs(b8)))
    ht_beta1 = int(np.sum(beta1_sol))
    srcs = sources_of(bt)
    snks = sinks_of(bt)
    # Exact Fraction readings on E_a (b_prime @ C12_np @ (2 E_a) / 2)
    readings = tuple(F(int(b_prime @ C12_np @ s), 2) for s in seats_np)
    in_32 = (bt[5:] == (1, 1, 1))
    in_8 = (bt[4:] == (1, 1, 1, 1) and bt[2] == bt[3])
    in_ours = (bt == (1,) * 8)

    records[bt] = {
        "bits": "".join(map(str, bt)),
        "b8": b8.tolist(),
        "ht_b": ht_b,
        "abs_ht_b": abs(ht_b),
        "l1_b": l1_b,
        "b8_all_pos": all(x > 0 for x in b8),
        "b8_all_neg": all(x < 0 for x in b8),
        "b8_monotone_sign": all(x > 0 for x in b8) or all(x < 0 for x in b8),
        "ell_W": ell_W,
        "beta1": beta1_sol.tolist(),
        "ht_beta1": ht_beta1,
        "sources": srcs,
        "sinks": snks,
        "num_sources": len(srcs),
        "num_sinks": len(snks),
        "in_32": in_32,
        "in_8": in_8,
        "in_ours": in_ours,
        "readings": readings,
        "readings_str": [str(q) for q in readings],
    }

# (a) Analyze seat-free invariants on the 256, 32, 8, and ours
say("\n2. (a) Seat-free invariants across 256 orientations:")
say("   ell(W) histogram (all 256):", dict(sorted(Counter(r["ell_W"] for r in records.values()).items())))
say("   ell(W) on 32 (FGH=111):    ", dict(sorted(Counter(r["ell_W"] for r in records.values() if r["in_32"]).items())))
say("   ell(W) on 8:               ", dict(sorted(Counter(r["ell_W"] for r in records.values() if r["in_8"]).items())))
say("   ell(W) on ours (11111111): ", records[(1,)*8]["ell_W"], "; on inverse (00000000):", records[(0,)*8]["ell_W"])

say("   |ht(b)| histogram (256):   ", dict(sorted(Counter(r["abs_ht_b"] for r in records.values()).items())))
say("   |ht(b)| on 32:             ", dict(sorted(Counter(r["abs_ht_b"] for r in records.values() if r["in_32"]).items())))
say("   |ht(b)| on 8:              ", dict(sorted(Counter(r["abs_ht_b"] for r in records.values() if r["in_8"]).items())))
say("   ||b||_1 histogram (256):   ", dict(sorted(Counter(r["l1_b"] for r in records.values()).items())))
say("   ||b||_1 on 8:              ", dict(sorted(Counter(r["l1_b"] for r in records.values() if r["in_8"]).items())))
say("   ht(b) for ours:", records[(1,)*8]["ht_b"], "storey:", records[ln8.orient_of_order(named_orders["storey (1..9)"])]["ht_b"])
say("   ht(beta_1) on 256:         ", dict(sorted(Counter(r["ht_beta1"] for r in records.values()).items())))
say("   ht(beta_1) on 8:           ", dict(sorted(Counter(r["ht_beta1"] for r in records.values() if r["in_8"]).items())))

# Check unique-source / unique-sink / source-set characterization
by_src = Counter(tuple(r["sources"]) for r in records.values())
by_snk = Counter(tuple(r["sinks"]) for r in records.values())
say("   Unique source = {4} count: ", sum(1 for r in records.values() if r["sources"] == [4]))
say("   Unique sink = {4} count:   ", sum(1 for r in records.values() if r["sinks"] == [4]))
say("   Number of sources histogram (256):", dict(sorted(Counter(r["num_sources"] for r in records.values()).items())))
say("   Number of sources on 8:    ", dict(sorted(Counter(r["num_sources"] for r in records.values() if r["in_8"]).items())))

# Check: which edge-bit / seat-free conditions characterise the 32 and the 8?
# The 32: FGH = 111 (tail 6->7->8->9 directed outward toward affine node 9).
# The 8: EFGH = 1111 and C == D (tail 5->6->7->8->9 outward AND hub edge (4,2) matches (4,5) at hub 4!).
# Wait: does ANY seat-free numerical invariant (ell_W, ht_b, l1_b, num_sources, num_sinks, etc.) isolate the 8 or the 32?
# Let's check!
r_8_list = [r for r in records.values() if r["in_8"]]
say("   Details of the 8 orientations (C=D, EFGH=1111):")
for r in r_8_list:
    say(f"     bits={r['bits']} ell_W={r['ell_W']:2d} ht_b={r['ht_b']:3d} l1_b={r['l1_b']:2d} "
        f"ht_beta1={r['ht_beta1']:3d} srcs={r['sources']} snks={r['sinks']} readings={r['readings_str']}")

say("   Readings across all 256: unique tuple count =", len(set(r["readings"] for r in records.values())))
say("   Orientations giving (1,0,-1,-2,-2,-2,-2):", [r["bits"] for r in records.values() if r["readings"] == (F(1),F(0),F(-1),F(-2),F(-2),F(-2),F(-2))])
prog_bts = [r["bits"] for r in records.values() if tuple(r["readings"][i] - r["readings"][0] for i in range(7)) == (F(0), F(-1), F(-2), F(-3), F(-3), F(-3), F(-3))]
say(f"   Orientations giving progression (s, s-1, s-2, s-3, s-3, s-3, s-3): {len(prog_bts)}/256; all in 32? {all(records[tuple(int(c) for c in b)]['in_32'] for b in prog_bts)}")
r32_vals = sorted(set(r["readings"] for r in records.values() if r["in_32"]))
say("   Readings on 32 (FGH=111):", [[str(q) for q in tup] for tup in r32_vals])
say("   Distinct s values on 32:", [str(tup[0]) for tup in r32_vals])
say("   H bit vs ell_W == 63:", Counter((r["bits"][7], r["ell_W"] == 63) for r in records.values()))
say("   Unique (ell_W, |ht_b|, l1_b) on 8 vs 256:")
sig_8 = {(r["ell_W"], r["abs_ht_b"], r["l1_b"]) for r in r_8_list}
matches_8_sig = [r["bits"] for r in records.values() if (r["ell_W"], r["abs_ht_b"], r["l1_b"]) in sig_8]
say(f"     (ell_W, |ht_b|, l1_b) signatures in the 8 match {len(matches_8_sig)}/256 orientations (outside 8: {len(matches_8_sig)-8})")
min_l1 = min(r["l1_b"] for r in records.values())
min_l1_bts = [r["bits"] for r in records.values() if r["l1_b"] == min_l1]
say(f"   Minimum ||b||_1 across all 256: {min_l1} (achieved by {len(min_l1_bts)} orientations: {min_l1_bts})")

# ------------------------------------------------------------------
# (b) Fix tick c = TICKS[(1,)*8], vary (E8_o, seats_o) = U_o^{-1}(E8, seats)
# ------------------------------------------------------------------
say("\n3. (b) Fixing tick c (11111111) and varying (E8, seats) = U_o^{-1}(E8, seats):")
# Wait: for each orientation bt, U_bt @ Mc @ U_bt^{-1} = TICK[bt].
# Therefore, Mc acts on (U_bt^{-1} E8, U_bt^{-1} seats) EXACTLY as TICK[bt] acts on (E8, seats)!
# Notice U_bt is in W(E9) = <s_1..s_9>, so U_bt^{-1}(E8) is ALWAYS inside E8 + Z n_1!
# Wait: let's check how many distinct E8_o (sets of 240 roots) and how many distinct (E8_o, seats_o) exist!
E8_basis_mat = np.eye(12, 8, dtype=np.int64)  # columns are e_1..e_8
roots8_int = [np.array(list(r) + [0, 0, 0, 0], dtype=np.int64) for r in lh.ROOTS]

distinct_E8_sets = set()
distinct_pairs = set()
in_E8_count = 0
in_35_cuts_count = 0

# Precompute the 35 cuts' (2*E_S, sorted) or 4 link sets for matching
all_cuts = ln8.cuts_all()
cut_sets_E = {}
for S, wd in all_cuts.items():
    MS = np.array(ln8.mat_of_word12(wd).tolist(), dtype=np.int64)
    # E8_S is MS(E8), seats_S are MS(SEATS)
    e8_s = frozenset(tuple((MS @ r).tolist()) for r in roots8_int)
    cut_sets_E[S] = (e8_s, tuple(tuple((MS @ s).tolist()) for s in seats_np))

for bt in BITS:
    U, _ = conj[bt]
    Uinv = np.rint(np.linalg.inv(U)).astype(np.int64)
    e8_o = frozenset(tuple((Uinv @ r).tolist()) for r in roots8_int)
    seats_o = tuple(tuple((Uinv @ s).tolist()) for s in seats_np)
    distinct_E8_sets.add(e8_o)
    distinct_pairs.add((e8_o, seats_o))
    if e8_o == frozenset(tuple(r.tolist()) for r in roots8_int):
        in_E8_count += 1
    # Check if (e8_o, seats_o) matches any of the 35 cuts
    if any(e8_o == es for es, _ in cut_sets_E.values()):
        in_35_cuts_count += 1

say(f"   Distinct E8_o root sets among 256: {len(distinct_E8_sets)}")
say(f"   Distinct (E8_o, seats_o) among 256:{len(distinct_pairs)}")
say(f"   E8_o equals our E8:              {in_E8_count}/256")
say(f"   E8_o is one of the 35 cuts' E8s: {in_35_cuts_count}/256")

# Check: since U_bt in W(E9) acts as t_{v_bt} w_bt (translation on E8 + Z delta_1 times w_bt in W(E8)),
# two (E8_o, seats_o) with U_bt^{-1} E8 == E8 have v_bt == 0! Which orientations have U_bt^{-1}(E8) == E8?
same_E8_bts = []
for bt in BITS:
    U, _ = conj[bt]
    Uinv = np.rint(np.linalg.inv(U)).astype(np.int64)
    e8_o = frozenset(tuple((Uinv @ r).tolist()) for r in roots8_int)
    if e8_o == frozenset(tuple(r.tolist()) for r in roots8_int):
        same_E8_bts.append((bt, records[bt]["bits"], records[bt]["in_32"], records[bt]["in_8"]))
say(f"   Orientations where U_bt^(-1) preserves E8 (16 expected from CRY-255? Wait: E8_o = E8 iff s_9 not needed in U_bt, i.e. node 9 stays last?):")
say("   Count =", len(same_E8_bts), "-> H=1 (node 9 applied last? Check H bit!):", set(x[0][7] for x in same_E8_bts))
# Wait: if U_bt only uses <s_1..s_8>, it fixes E8 and links, and commutes with s_9? No, it fixes n_1..n_4!
# Which orientations can be reached from 11111111 using source-to-sink flips WITHOUT flipping node 9?
# Wait: in 11111111, node 9 is a sink, NOT a source. If you flip any subset of {1..8}, you can reach all orientations on E8 (edges A..G = 128!) WITHOUT ever moving s_9?
# Wait: NO! To flip edge H=(8,9) from 1 to 0, you MUST flip node 8 (when 8 is a source or sink) or node 9!
# If you NEVER use s_9, you can STILL flip node 8? No! If you apply s_8 to c, s_8 flips BOTH edge G=(7,8) AND edge H=(8,9)!
# Let's check what all 128 vs 16 look like!
say("   Wait: let's check which orientations share the EXACT same E8_o (histogram of E8_o multiplicities):")
e8_o_counts = Counter()
for bt in BITS:
    U, _ = conj[bt]
    Uinv = np.rint(np.linalg.inv(U)).astype(np.int64)
    e8_o = frozenset(tuple((Uinv @ r).tolist()) for r in roots8_int)
    e8_o_counts[e8_o] += 1
say("   Multiplicities of distinct E8_o sets:", Counter(e8_o_counts.values()))
# Check how many distinct E8_o are translates t_v(E8) vs E8 itself:
# In fact, EVERY U in W(E9) maps E8 into E8 + Z n_1 as t_v w(E8) = t_v(E8)! So EVERY E8_o is a translation t_v(E8) along n_1!
# Wait: verify that! For each of the distinct_E8_sets, is e8_o = {r + <r, v> n_1 : r in E8} for a vector v in E8*?
all_are_translates = True
for e8_o in distinct_E8_sets:
    # Project every vector in e8_o along n_1 back into span(e_1..e_8): r + r[8]*n_1
    proj = {tuple((np.array(r) + r[8] * n1_np).tolist()) for r in e8_o}
    if proj != set(tuple(r.tolist()) for r in roots8_int):
        all_are_translates = False
        break
say(f"   Every E8_o among the {len(distinct_E8_sets)} distinct sets projects onto E8 (is a translation t_v(E8) along n_1): {all_are_translates}")
say("   Note: the 17 orientations with E8_o != E8 are those whose BFS conjugation word from 11111111 hits node 9:")
diff_E8_bts = [records[bt]["bits"] for bt in BITS if frozenset(tuple((np.rint(np.linalg.inv(conj[bt][0])).astype(np.int64) @ r).tolist()) for r in roots8_int) != frozenset(tuple(r.tolist()) for r in roots8_int)]
say("   Count E8_o != E8:", len(diff_E8_bts), "bits:", diff_E8_bts)

# Note: for fixed c, the stabilizer of c in W(E9) is <c> = Z (which moves E8 through t_{beta_k}(E8), infinite!),
# so for ANY fixed tick c, there are INFINITELY many translates (E8_k, seats_k) = c^{-k}(E8, seats) in which c acts identically,
# while among the 256 conjugators U_bt^{-1} there are len(distinct_E8_sets) distinct translates of E8!
# Also check intrinsic W(E8)-only conjugators conj8 (<s_1..s_8>) vs full (e8_o, seats_o) across the 35 cuts!
distinct_E8_8 = set()
distinct_pairs_8 = set()
other_34_cut_pair_hits = 0
other_34_cut_e8_hits = 0
std_roots_fset = frozenset(tuple(r.tolist()) for r in roots8_int)
for bt in BITS:
    U8, _ = conj8[bt]
    U8inv = np.rint(np.linalg.inv(U8)).astype(np.int64)
    e8_8 = frozenset(tuple((U8inv @ r).tolist()) for r in roots8_int)
    seats_8 = tuple(tuple((U8inv @ s).tolist()) for s in seats_np)
    distinct_E8_8.add(e8_8)
    distinct_pairs_8.add((e8_8, seats_8))
    for S, (es, ss) in cut_sets_E.items():
        if S != (3, 4, 5, 6):
            if e8_8 == es:
                other_34_cut_e8_hits += 1
            if (e8_8, seats_8) == (es, ss):
                other_34_cut_pair_hits += 1
# Check how many distinct seats_8 appear on the 8 orientations (in_8) under W(E8)-only conjugators conj8
eight_seats_8 = set()
eight_conj8_words = {}
for bt in BITS:
    if records[bt]["in_8"]:
        U8, wd8 = conj8[bt]
        U8inv = np.rint(np.linalg.inv(U8)).astype(np.int64)
        eight_seats_8.add(tuple(tuple((U8inv @ s).tolist()) for s in seats_np))
        eight_conj8_words[records[bt]["bits"]] = wd8

say(f"\n   Intrinsic W(E8)-only (<s_1..s_8>) conjugators across 256 orientations:")
say(f"     Distinct E8_o root sets: {len(distinct_E8_8)} (E8_o == E8 for {sum(1 for e in distinct_E8_8 if e == std_roots_fset)} -> 256/256!)")
say(f"     Distinct (E8_o, seats_o) pairs: {len(distinct_pairs_8)}")
say(f"     Hits on ANY of the other 34 cuts (0-based S != (3,4,5,6), 1-based {{4,5,6,7}}): E8 hits={other_34_cut_e8_hits}, pair hits={other_34_cut_pair_hits}")
say(f"     Distinct seats_o among the 8 orientations under W(E8) conj8: {len(eight_seats_8)} (conjugating words: {eight_conj8_words})")

res = {
    "ell_W_hist_256": dict(sorted(Counter(r["ell_W"] for r in records.values()).items())),
    "ell_W_hist_32": dict(sorted(Counter(r["ell_W"] for r in records.values() if r["in_32"]).items())),
    "ell_W_hist_8": dict(sorted(Counter(r["ell_W"] for r in records.values() if r["in_8"]).items())),
    "l1_b_hist_256": dict(sorted(Counter(r["l1_b"] for r in records.values()).items())),
    "l1_b_hist_8": dict(sorted(Counter(r["l1_b"] for r in records.values() if r["in_8"]).items())),
    "ht_b_hist_256": dict(sorted(Counter(r["ht_b"] for r in records.values()).items())),
    "ht_b_hist_8": dict(sorted(Counter(r["ht_b"] for r in records.values() if r["in_8"]).items())),
    "min_l1_b": min_l1,
    "min_l1_bits": min_l1_bts,
    "unique_source_hub_count": sum(1 for r in records.values() if r["sources"] == [4]),
    "unique_sink_hub_count": sum(1 for r in records.values() if r["sinks"] == [4]),
    "storey_bits": "".join(map(str, ln8.orient_of_order(named_orders["storey (1..9)"]))),
    "distinct_E8_o": len(distinct_E8_sets),
    "distinct_pairs_o": len(distinct_pairs),
    "in_E8_count": in_E8_count,
    "in_35_cuts_count": in_35_cuts_count,
    "all_E8_o_are_translates": all_are_translates,
    "distinct_E8_8": len(distinct_E8_8),
    "distinct_pairs_8": len(distinct_pairs_8),
    "other_34_cut_e8_hits": other_34_cut_e8_hits,
    "other_34_cut_pair_hits": other_34_cut_pair_hits,
    "eight_distinct_seats_8": len(eight_seats_8),
    "unique_readings_count": len(set(r["readings"] for r in records.values())),
    "s_values_on_32": [str(tup[0]) for tup in r32_vals],
    "ht_beta1_hist_256": dict(sorted(Counter(r["ht_beta1"] for r in records.values()).items())),
    "eight_details": [{k: v for k, v in r.items() if k != "readings"} for r in records.values() if r["in_8"]],
}
with open("<local-path>", "w") as f:
    json.dump(res, f, indent=2)
with open("<local-path>", "w") as f:
    f.write("\n".join(out_lines) + "\n")

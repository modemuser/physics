#!/usr/bin/env python3
"""B4 SevensTurnAndTheTick: <W, W_7>, clock-by-clock table, order-60 elements vs lifted tick,
81-root W_7 rings & closing-root bits, W action on 81 roots, 12-ring anatomy, and H_7 / Reading B."""
import sys, json, collections, time, math
sys.dont_write_bytecode = True
ROOT = "<local-path>"
sys.path.insert(0, ROOT + "/sims/batch9")
import numpy as np
from sympy.combinatorics import Permutation, PermutationGroup
from pathlib import Path
import lib_batch9 as ln9

D = Path(__file__).resolve().parent
OUT = []; RES = {}
def say(*a):
    s = " ".join(str(x) for x in a); print(s, flush=True); OUT.append(s)
T0 = time.time()

R = np.array(ln9.ROOTS, dtype=np.int64); N = 240
C = ln9.C8.astype(np.int64); I8 = np.eye(8, dtype=np.int64)
IDX = {tuple(int(v) for v in r): i for i, r in enumerate(R)}
def rid(v): return IDX.get(tuple(int(x) for x in v))
def ip(u, v): return int(np.asarray(u) @ C @ np.asarray(v))
def refl(r): r = np.asarray(r, dtype=np.int64); return I8 - np.outer(r, C @ r)
S = {k: refl(I8[k - 1]) for k in range(1, 9)}
def mpow(M, k):
    o = I8.copy()
    for _ in range(k): o = M @ o
    return o
def morder(M, cap=500):
    o = I8.copy()
    for k in range(1, cap + 1):
        o = o @ M
        if (o == I8).all(): return k
    return None
def perm(M): return [IDX[tuple(int(v) for v in (M @ r))] for r in R]

TH7 = np.array([2, 2, 3, 4, 3, 2, 1, 0], dtype=np.int64)
STH7 = refl(TH7)
W = ln9.W_MAT.astype(np.int64)
W7 = I8.copy()
for k in [4, 2, 3, 5, 1, 6, 7, 0]:
    W7 = (STH7 if k == 0 else S[k]) @ W7

H = np.array([
 [0,0,-1,1,0,0,0,0],[0,-1,0,1,0,0,0,0],[1,0,-1,1,0,0,0,0],[0,0,0,1,0,0,0,0],
 [0,0,0,1,-1,1,0,0],[0,0,0,1,-1,0,1,0],[0,0,0,1,-1,0,0,1],[0,0,0,1,-1,0,0,0]
], dtype=np.int64)

# g8 from run1872 / TheHubIsTheCharge: g8 * W = H * g8
g8 = np.array([
 [0,-1,-1,2,0,-1,0,0],[-1,-1,-1,3,-1,0,-1,0],[-1,-2,-1,4,-1,-1,0,-1],
 [-2,-3,-2,6,-1,-1,-1,-1],[-2,-2,-1,4,0,-1,-1,-1],[-1,-2,-1,3,0,0,-1,-1],
 [-1,-1,-1,2,0,0,0,-1],[-1,-1,0,1,0,0,0,0]
], dtype=np.int64)
assert (g8 @ W == H @ g8).all()
H7 = np.linalg.inv(g8).astype(np.int64)
H7 = np.rint(np.linalg.inv(g8)).astype(np.int64) @ W7 @ g8 #Wait: check g8 W7 g8^-1 vs HubLessTurn H7!
# Wait! HubLessTurn H7 is the E7 hub-less turn from ListsAreTheGroups / Batch 14! Let's build BOTH!
H7_fixed = np.array([
 [0,0,-1,1,0,0,0],[0,-1,0,1,0,0,0],[1,0,-1,1,0,0,0],[0,0,0,1,0,0,0],
 [0,0,0,1,-1,1,0],[0,0,0,1,-1,0,1],[0,0,0,1,-1,0,0]
], dtype=np.int64)
# Embed H7_fixed into 8x8? Check Batch 13/14's exact H_7 in E8:
H7_8 = g8 @ W7 @ np.rint(np.linalg.inv(g8)).astype(np.int64)
say("W order:", morder(W), "W7 order:", morder(W7), "H order:", morder(H), "g8 W7 g8^-1 order:", morder(H7_8))

# === (a) <W, W_7> and 3x3 clock table ===
say("\n=== (a) <W, W_7>, products, commutator, and 3x3 clock table ===")
pW = Permutation(perm(W))
pW7 = Permutation(perm(W7))
G_WW7 = PermutationGroup([pW, pW7])
ord_WW7 = int(G_WW7.order())
W_inv = np.rint(np.linalg.inv(W)).astype(np.int64)
W7_inv = np.rint(np.linalg.inv(W7)).astype(np.int64)
comm_WW7 = W @ W7 @ W_inv @ W7_inv
say(f"  |<W, W_7>| = {ord_WW7} (cap 5,000,000; note |W(E8)| = 696,729,600, index = {696729600 // ord_WW7 if 696729600 % ord_WW7 == 0 else 696729600 / ord_WW7})")
say(f"  order(W W_7) = {morder(W @ W7)}, order(W_7 W) = {morder(W7 @ W)}, order([W, W_7]) = {morder(comm_WW7)}")

W_clks = [("W^15(2)", 15, mpow(W, 15)), ("W^10(3)", 10, mpow(W, 10)), ("W^6(5)", 6, mpow(W, 6))]
W7_clks = [("W7^6(2)", 6, mpow(W7, 6)), ("W7^4(3)", 4, mpow(W7, 4)), ("W7^3(4)", 3, mpow(W7, 3))]

table_3x3 = {}
for n1, p1_exp, M1 in W_clks:
    for n2, p2_exp, M2 in W7_clks:
        commutes = bool((M1 @ M2 == M2 @ M1).all())
        g_ord = int(PermutationGroup([Permutation(perm(M1)), Permutation(perm(M2))]).order())
        prod_ord = morder(M1 @ M2)
        aba_eq_bab = bool((M1 @ M2 @ M1 == M2 @ M1 @ M2).all())
        M2inv = np.rint(np.linalg.inv(M2)).astype(np.int64)
        aba_inv = bool((M1 @ M2inv @ M1 == M2inv @ M1 @ M2inv).all())
        table_3x3[f"{n1} x {n2}"] = dict(commute=commutes, grp_order=g_ord, prod_order=prod_ord,
                                          braid=aba_eq_bab, braid_inv=aba_inv)
        say(f"  {n1:7} x {n2:7}: commute={str(commutes):5}, |G|={g_ord:7}, ord(ab)={str(prod_ord):4}, aba=bab:{aba_eq_bab}, ab^-1a=b^-1ab^-1:{aba_inv}")

RES["part_a"] = dict(
    ord_WW7=ord_WW7, ord_W_W7=morder(W @ W7), ord_W7_W=morder(W7 @ W), ord_comm=morder(comm_WW7),
    table_3x3=table_3x3,
)

# === (b) Order-60 elements vs lifted tick ===
say("\n=== (b) Order-60 elements in <W, W_7> vs lifted tick's Weyl image ===")
# Lifted tick at E12 (run 1859 / CRY-1114): check order of word12(OUT_ORDER_8) and its restriction to E8!
C8_lift = ln9.word12(ln9.OUT_ORDER_8)
# Check order of C8_lift on 12D root lattice & on 8D subspace:
# Exact check via B12_inv @ C8_lift @ B12? No: C8_lift IS in simple-root coordinates of E12! Wait check ln9.BASIS_MAT12!
ord_lift12 = 1
M_tmp = np.eye(12, dtype=np.int64)
for k in range(1, 200):
    M_tmp = M_tmp @ np.rint(C8_lift).astype(np.int64)
    if (M_tmp == np.eye(12, dtype=np.int64)).all():
        ord_lift12 = k; break
# What is C8_lift[:8, :8]? (Action on E8 subspace inside E12):
# Note C8_lift leaves first 8 simple-root vectors in E8 up to... wait in simple coordinates, let's check top-left 8x8!
top8 = np.rint(C8_lift[:8, :8]).astype(np.int64)
say(f"  Lifted tick C8o in E12: 12x12 order={ord_lift12}, top-8x8 == W? {(top8 == W).all()}, top-8x8 order={morder(top8)}")
# Also check W^i W_7^j for all i in 0..29, j in 0..11 of order 60!
ord60_pairs = []
W_pows = [mpow(W, i) for i in range(30)]
W7_pows = [mpow(W7, j) for j in range(12)]
import sympy as sp
for i in range(30):
    for j in range(12):
        M = W_pows[i] @ W7_pows[j]
        if morder(M, cap=120) == 60:
            pM = Permutation(perm(M))
            ct = collections.Counter(len(c) for c in pM.cyclic_form)
            # Fill 1-cycles
            n1 = 240 - sum(k * v for k, v in ct.items())
            if n1: ct[1] = n1
            ord60_pairs.append((i, j, dict(sorted(ct.items()))))
say(f"  Found {len(ord60_pairs)} pairs (i, j) with ord(W^i W_7^j) = 60. Sample 6:")
for x in ord60_pairs[:6]:
    say("   ", x)
# Distinct cycle types among order-60 elements in W^i W7^j:
distinct_ct = set(tuple(sorted(x[2].items())) for x in ord60_pairs)
say(f"  Distinct cycle types of order-60 W^i W7^j: {len(distinct_ct)}")
for ct in sorted(distinct_ct):
    say("   ", dict(ct))
# Also check cycle type of W on 240 roots for comparison:
pW_ct = collections.Counter(len(c) for c in pW.cyclic_form)
say(f"  W cycle type on 240: {dict(sorted(pW_ct.items()))}")
RES["part_b"] = dict(ord_lift12=ord_lift12, lift_top8_eq_W=bool((top8 == W).all()),
                    n_ord60_pairs=len(ord60_pairs), sample_ord60=ord60_pairs[:8],
                    distinct_ord60_cycle_types=[dict(x) for x in sorted(distinct_ct)])

# === (c) & (d) The 81 roots: W_7 rings, closing-root bits, W action, 12-ring anatomy ===
say("\n=== (c) & (d) The 81 roots under W_7 and W ===")
a7d = json.load(open(ROOT + "/sims/batch15/DataDump/a7_data.json"))
set81 = a7d["roots81_idx"]
set81_set = set(set81)
# Closing root of W7: TH7 = [2,2,3,4,3,2,1,0] (or v7 = W7^-1 TH7)
v7 = W7_inv @ TH7
say(f"  W7 closing root th7={TH7.tolist()}, v7=W7^-1 th7={v7.tolist()}, in R? {rid(v7) is not None}")

# W7 orbits on set81
pW7_arr = perm(W7)
pW_arr = perm(W)
seen81 = set()
w7_rings = []
LA = ln9.RA['labels']
for x in set81:
    if x in seen81: continue
    orb = [x]
    while pW7_arr[orb[-1]] != x:
        orb.append(pW7_arr[orb[-1]])
    seen81.update(orb)
    bits_th7 = [ip(R[y], TH7) for y in orb]
    bits_v7 = [ip(R[y], v7) for y in orb]
    nonzero_share = len([b for b in bits_th7 if b != 0])
    kinds = collections.Counter(LA[y]['kind'] for y in orb)
    w7_rings.append(dict(len=len(orb), kinds=dict(kinds), bits_th7=bits_th7, bits_v7=bits_v7,
                         nz=nonzero_share, share=f"{nonzero_share}/{len(orb)}", orb=orb))

w7_rings.sort(key=lambda r: (-r['len'], str(r['kinds'])))
say(f"  W7 splits the 81 roots into {len(w7_rings)} rings: sizes={dict(sorted(collections.Counter(r['len'] for r in w7_rings).items()))}")
for ri, rg in enumerate(w7_rings):
    say(f"    ring {ri:2}: L={rg['len']:2} share={rg['share']:5} kinds={rg['kinds']} bits_th7={rg['bits_th7']}")

# What does W do to set81?
cur = set(set81)
overlap_by_k = []
return_k = None
for k in range(1, 31):
    cur = {pW_arr[x] for x in cur}
    ov = len(cur & set81_set)
    overlap_by_k.append((k, ov))
    if cur == set81_set and return_k is None:
        return_k = k
say(f"  W^k(set81) overlap with set81 (k=1..10): {overlap_by_k[:10]} ... full return period under W = {return_k}")

# Anatomy of a 12-ring under W7: W7^4 (3 positions) vs W7^3 (4 positions)
say("\n  Anatomy of 12-rings in set81 (step t -> W_7(t), W_7^4 = +4 mod 12, W_7^3 = +3 mod 12):")
rings12_info = []
for ri, rg in enumerate(w7_rings):
    if rg['len'] != 12: continue
    orb = rg['orb']
    tab = [(t, LA[orb[t]]['kind'], str(LA[orb[t]]['T3']), LA[orb[t]]['col'], str(LA[orb[t]]['Q']), ip(R[orb[t]], TH7)) for t in range(12)]
    w74_cosets = [[tab[(t + 4*j) % 12][1:5] for j in range(3)] for t in range(4)]
    w73_cosets = [[tab[(t + 3*j) % 12][1:5] for j in range(4)] for t in range(3)]
    say(f"    12-ring {ri}:")
    for row in tab:
        say(f"      t={row[0]:2}: kind={row[1]:12} T3={row[2]:5} col={row[3]:3} Q={row[4]:5} bit={row[5]:+d}")
    say(f"      W7^4 coset 0 (gen index?): {w74_cosets[0]}")
    say(f"      W7^3 coset 0 (4-clock)   : {w73_cosets[0]}")
    rings12_info.append(dict(tab=tab, w74_coset0=w74_cosets[0], w73_coset0=w73_cosets[0]))

RES["part_cd"] = dict(
    w7_rings=[{k: v for k, v in rg.items() if k != 'orb'} for rg in w7_rings],
    W_overlap_by_k=overlap_by_k, W_return_period=return_k,
    rings12_info=rings12_info,
)

# === (e) H_7 and Reading B ===
say("\n=== (e) H_7 (= g8 W_7 g8^-1) and Reading B ===")
RB = ln9.load_reading_b()
LB = RB['labels']
# Conjugated 81-set under g8:
g8_perm = perm(g8)
set81_B = [g8_perm[x] for x in set81]
# Note also test HubLessTurn H7 in E8 coordinates directly vs g8 W7 g8^-1!
# Wait: H7_fixed on 7 nodes embedded directly: is g8 W7 g8^-1 == HubLessTurn's H7 on top 7 nodes? Let's check!
pH7 = perm(H7_8)
pH5 = perm(mpow(H, 5))
# Check Reading B label counts on g8(set81) vs W7_81:
kinds_B_81 = collections.Counter(f"{LB[x]['cls']}({LB[x]['copy']})" for x in set81_B)
say(f"  Reading B labels on g8(set81): {dict(kinds_B_81)}")
# Also check H7-12 rings in Reading B: check copies along W_7^4 (3-cosets) and W_7^3 (4-cosets)!
h7_12rings = []
for ri, rg in enumerate(w7_rings):
    if rg['len'] != 12: continue
    orb_B = [g8_perm[x] for x in rg['orb']]
    tab_B = [(t, LB[orb_B[t]]['cls'], str(LB[orb_B[t]]['copy']), str(LB[orb_B[t]]['T3']), str(LB[orb_B[t]]['col_w']), str(LB[orb_B[t]]['Q'])) for t in range(12)]
    say(f"    H7 12-ring {ri} (Reading B):")
    for row in tab_B[:6]:
        say(f"      t={row[0]:2}: cls={row[1]:10} copy={row[2]:4} T3={row[3]:5} col_w={row[4]:8} Q={row[5]:5}")
    h7_12rings.append(tab_B)
RES["part_e"] = dict(kinds_B_81=dict(kinds_B_81), h7_12rings=h7_12rings)

json.dump(RES, open(D / "results.json", "w"), indent=1, default=str)
(D / "out.txt").write_text("\n".join(OUT) + "\n")
say(f"Done in {time.time()-T0:.1f}s")

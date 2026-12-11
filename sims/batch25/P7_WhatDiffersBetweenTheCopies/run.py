"""P7: WhatDiffersBetweenTheCopies - exhaustive census of every machine-side integer count
across the 4 copies of each kind (Reading B, plus Reading A place comparison), and across 256 orders.
Machine side (E8 only; no masses, no E12).
Indexing: Bourbaki 1..8 (Lean 0..7); theta = (2,3,4,6,5,4,3,2); E9 node 0 joins node 8 (Lean 7).
"""
import sys, os, json
sys.dont_write_bytecode = True
import numpy as np
from fractions import Fraction
from collections import Counter, defaultdict

HERE = os.path.dirname(os.path.abspath(__file__))
sys.path[:0] = ["<local-path>", "<local-path>", "<local-path>"]
import lib_batch9 as L

ROOTS = np.array(L.ROOTS, dtype=np.int64)
IDX = L.ROOT_INDEX
C = L.C8
I8 = L.I8
ip = L.ip8
W = L.W_MAT
THETA = L.THETA8
S = [None] + [L.refl8_simple(k) for k in range(1, 9)]
S_TH = L.S_THETA8
C4 = S_TH @ S[8] @ S[7]

dayVec = -L.B_A # [3,6,8,15,10,6,3,1]
Wp = [np.linalg.matrix_power(W, t) for t in range(1, 31)]

# Precompute W-ring for every root
ring_len = [0]*240
ring_id = [-1]*240
rings = []
for i in range(240):
    if ring_id[i] != -1: continue
    cur = i
    orb = []
    while ring_id[cur] == -1:
        ring_id[cur] = len(rings)
        orb.append(cur)
        cur = IDX[tuple(W @ ROOTS[cur])]
    for j in orb: ring_len[j] = len(orb)
    rings.append(orb)

# Precompute closed triangles a + b + c = 0 through each root i
# Notice i + b + c = 0 <=> b + c = -i <=> b, c in ROOTS and -i - b in ROOTS!
tri_total = [0]*240
tri_all_matter = [0]*240
tri_same_copy = [0]*240
tri_diff_copy = [0]*240

LB = L.RB["labels"]
# Reindex LB to L.ROOTS order (already in L.ROOTS order!)
assert len(LB) == 240
is_matter = [LB[i]["name"] is not None for i in range(240)]
copy_of = [LB[i]["copy"] for i in range(240)]

for i in range(240):
    target = -ROOTS[i]
    cnt = 0; cnt_m = 0; cnt_sc = 0; cnt_dc = 0
    for j in range(240):
        k_vec = tuple((target - ROOTS[j]).tolist())
        if k_vec in IDX:
            k = IDX[k_vec]
            if j < k: # unordered pair {j, k} completing triangle with i
                cnt += 1
                if is_matter[j] and is_matter[k]:
                    cnt_m += 1
                    if is_matter[i] and copy_of[i] == copy_of[j] == copy_of[k]:
                        cnt_sc += 1
                    else:
                        cnt_dc += 1
    tri_total[i] = cnt
    tri_all_matter[i] = cnt_m
    tri_same_copy[i] = cnt_sc
    tri_diff_copy[i] = cnt_dc

# Precompute W(E_k) orbit sizes for k = 1..7 for each root?
# Wait: W(E1)=2, W(E2)=4, W(E3)=12, W(E4)=120 are small; W(E5)=1920, W(E6)=51840, W(E7)=2903040.
# For k=1..4 we can compute exact orbit size of every root directly!
# For k=5,6,7: two roots are in the same W(E_k) orbit iff they have the same (n_{k+1}..n_8) tail AND Wait:
# For E5: roots with same (n_6, n_7, n_8) split into orbits under W(D5)? Wait: we can compute W(E5) (1920) or BFS on ROOTS!
# BFS on the 240-element graph of generators {s_1..s_k} takes 0.01 seconds for ANY k=1..8!!
# WAIT A SECOND! Orbit of a single root r under W(E_k) is a subset of ROOTS (<= 240 elements)!
# Doing BFS on ROOTS under {s_1..s_k} gives the EXACT W(E_k)-orbit size for EVERY root and EVERY k=1..7 in 0.02 seconds!
weyl_orb_sizes = {}
for k in range(1, 8):
    gens_k = [S[m] for m in range(1, k+1)]
    seen = [-1]*240
    sizes = [0]*240
    for i in range(240):
        if seen[i] != -1: continue
        q = [i]; seen[i] = i; comp = [i]
        while q:
            u = q.pop(0)
            for g in gens_k:
                v = IDX[tuple(g @ ROOTS[u])]
                if seen[v] == -1:
                    seen[v] = i; q.append(v); comp.append(v)
        for u in comp: sizes[u] = len(comp)
    weyl_orb_sizes[k] = sizes

# Remainders R_1..R_7
from fractions import Fraction
def inv_rat(M):
    n = M.shape[0]
    A = [[Fraction(int(M[i,j])) for j in range(n)] + [Fraction(1 if i==j else 0) for j in range(n)] for i in range(n)]
    for col in range(n):
        piv = next(r for r in range(col, n) if A[r][col] != 0)
        A[col], A[piv] = A[piv], A[col]
        div = A[col][col]
        A[col] = [x / div for x in A[col]]
        for r in range(n):
            if r != col and A[r][col] != 0:
                fac = A[r][col]
                A[r] = [A[r][j] - fac * A[col][j] for j in range(2*n)]
    return [row[n:] for row in A]

c_std = [ip(I8[k], dayVec) for k in range(8)]
mu_by_n = {}
for n in range(1, 8):
    Cinv = inv_rat(C[:n, :n])
    mu_by_n[n] = [sum(Cinv[i][j] * c_std[j] for j in range(n)) for i in range(n)]

# Carrier ring lengths from copy 1 to copy cp (and adjacent carrier):
# c_11 = 0, c_12 = a7, c_13 = a7+a8, c_14 = a7+a8-theta
car_from_1 = {
    1: np.zeros(8, dtype=np.int64),
    2: I8[6],
    3: I8[6] + I8[7],
    4: I8[6] + I8[7] - THETA
}
car_ring_len = {1: 1}
for cp in (2, 3, 4):
    car_ring_len[cp] = ring_len[IDX[tuple(car_from_1[cp].tolist())]]
print("Carrier c_{1,cp} ring lengths:", car_ring_len)

# Group the 64 positive matter roots by (kind_name, colour_or_idx) -> 16 kinds (or 8 species x colour)
# Species: e, nu, e^c, nu^c (1 each); u, d, u^c, d^c (3 colours each) -> 16 species-colour lines x 4 copies = 64!
species_rows = defaultdict(dict)
for i in range(240):
    if LB[i]["name"] is not None and LB[i]["copy"] > 0:
        sp = (LB[i]["name"], LB[i]["col_w"]) # unique within each copy!
        cp = LB[i]["copy"]
        r = ROOTS[i]
        bits = [ip(Wt @ r, THETA) for Wt in Wp]
        n_bit = sum(1 for g in bits if g != 0)
        sum_g2 = sum(g*g for g in bits)
        abs1 = sum(1 for g in bits if abs(g) == 1)
        abs2 = sum(1 for g in bits if abs(g) == 2)
        F = ip(r, dayVec)
        ps = [ip(r, I8[k]) for k in range(8)]
        Rs = {n: float(F - sum(mu_by_n[n][k] * ps[k] for k in range(n))) for n in range(1, 8)}
        ht = int(r.sum())
        # Stack level after 1 day (W_E9^30: wait check sign in S9/P6 -> Delta n = -F or +F; use |F| / F)
        # C4 4-day sum = 4F + 6 (wait: in forward dayVec, sum_{k=0}^3 F(C4^k r) = 4*F_min + 6!)
        f_c4 = [ip(np.linalg.matrix_power(C4, k) @ r, dayVec) for k in range(4)]
        f_latch = [ip(g @ r, dayVec) for g in (I8, S[1], S[1]@S[2], S[2])]
        species_rows[sp][cp] = {
            "root": r.tolist(),
            "ring_len": ring_len[i],
            "ring_id": ring_id[i],
            "carrier_ring_len": car_ring_len[cp],
            "n_bit": n_bit,
            "sum_g2": sum_g2,
            "abs1": abs1,
            "abs2": abs2,
            "F": F,
            "R1": Rs[1], "R2": Rs[2], "R3": Rs[3], "R4": Rs[4], "R5": Rs[5], "R6": Rs[6], "R7": Rs[7],
            "height": ht,
            "n4": int(r[3]), "n6": int(r[5]), "n7": int(r[6]), "n8": int(r[7]),
            "orb_E1": weyl_orb_sizes[1][i], "orb_E2": weyl_orb_sizes[2][i],
            "orb_E3": weyl_orb_sizes[3][i], "orb_E4": weyl_orb_sizes[4][i],
            "orb_E5": weyl_orb_sizes[5][i], "orb_E6": weyl_orb_sizes[6][i],
            "orb_E7": weyl_orb_sizes[7][i],
            "tri_total": tri_total[i], "tri_matter": tri_all_matter[i],
            "tri_same_copy": tri_same_copy[i], "tri_diff_copy": tri_diff_copy[i],
            "c4_sum": sum(f_c4), "latch_sum": sum(f_latch)
        }

assert len(species_rows) == 16
# Check which metrics vary across copies (1..4) and which vary across (1,2,3)
varying_metrics = defaultdict(list)
metrics = ["ring_len", "carrier_ring_len", "n_bit", "sum_g2", "abs2", "F", "R1", "R2", "R3", "R4", "R5", "R6", "R7",
           "height", "n4", "n6", "n7", "n8", "orb_E1", "orb_E2", "orb_E3", "orb_E4", "orb_E5", "orb_E6", "orb_E7",
           "tri_total", "tri_matter", "tri_same_copy", "tri_diff_copy", "c4_sum", "latch_sum"]

print("\nSummary of metrics across copies (1, 2, 3, 4) for representative species (e, nu, u_c0, d_c0):")
for sp in [("e", (0,0)), ("nu", (0,0)), ("e^c", (0,0)), ("nu^c", (0,0)), ("u", (-1,1)), ("d", (-1,1))]:
    print(f"\nSpecies {sp}:")
    for m in metrics:
        vals = [species_rows[sp][cp][m] for cp in (1,2,3,4)]
        if len(set(vals)) > 1:
            print(f"  {m:16s}: {vals}")

# Classify every metric across ALL 16 species
print("\nClassification across all 16 species:")
for m in metrics:
    all_same = True
    all_123_same = True
    all_123_monotone = True
    all_1234_ladder = True
    sample_vals = []
    for sp in sorted(species_rows.keys()):
        vals = [species_rows[sp][cp][m] for cp in (1,2,3,4)]
        if len(set(vals)) > 1: all_same = False
        if len(set(vals[:3])) > 1: all_123_same = False
        d3 = [vals[1]-vals[0], vals[2]-vals[1]]
        if not ((d3[0] > 0 and d3[1] > 0) or (d3[0] < 0 and d3[1] < 0)):
            all_123_monotone = False
        d4 = [vals[1]-vals[0], vals[2]-vals[1], vals[3]-vals[2]]
        if not (len(set(d4)) == 1 and d4[0] != 0):
            all_1234_ladder = False
        if sp[0] in ("e", "e^c", "nu"):
            sample_vals.append((sp[0], vals))
    status = "CONSTANT" if all_same else ("LADDER_4" if all_1234_ladder else ("MONOTONE_3" if all_123_monotone else ("3_ALIKE_4_APART" if all_123_same else "MIXED")))
    print(f"  {m:16s}: {status:16s} | e/ec/nu={sample_vals}")

# Save full table for O6
out_data = {
    "species": {f"{sp[0]}|{sp[1][0]},{sp[1][1]}": species_rows[sp] for sp in sorted(species_rows.keys())},
    "carrier_ring_len": car_ring_len
}
with open(os.path.join(HERE, "results.json"), "w") as f:
    json.dump(out_data, f, indent=2)
print("P7 DONE")

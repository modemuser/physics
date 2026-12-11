"""R3: Ring of five (Reading A) against square of four (Reading B) - can both hold at once?
Machine side (E8 only; checks compatibility of both embeddings).
Indexing: Bourbaki 1..8 (Lean 0..7); theta = (2,3,4,6,5,4,3,2); E9 node 0 joins node 8 (Lean 7).
"""
import sys, os, json
sys.dont_write_bytecode = True
sys.path[:0] = ["<local-path>", "<local-path>", "<local-path>"]
import lib_batch9 as L
import numpy as np
from collections import Counter

HERE = os.path.dirname(os.path.abspath(__file__))
RA = L.load_reading_a()
RB = L.load_reading_b()
S = [None] + [L.refl8_simple(k) for k in range(1, 9)]
C4 = L.S_THETA8 @ S[8] @ S[7]

# Check 1: Does C4 (Reading B's square of four) preserve Reading A's 5 places or still-5 / Y' / T3'?
# Check on all 240 roots:
c4_keeps_ra_Y = sum(1 for r in RA["labels"] if RA["labels"][L.ROOT_INDEX[tuple(C4 @ np.array(r["root"]))]] ["Y"] == r["Y"])
c4_keeps_ra_T3 = sum(1 for r in RA["labels"] if RA["labels"][L.ROOT_INDEX[tuple(C4 @ np.array(r["root"]))]] ["T3"] == r["T3"])
c4_keeps_ra_place = sum(1 for r in RA["labels"] if RA["labels"][L.ROOT_INDEX[tuple(C4 @ np.array(r["root"]))]] ["tl"] == r["tl"])
print(f"C4 preserves RA Y': {c4_keeps_ra_Y}/240, T3': {c4_keeps_ra_T3}/240, ring place: {c4_keeps_ra_place}/240")

# Check 2: Does Reading A's clock of 5 (W_mat = c5_turn * c5_still? No: W_mat acts by order 5 on turning-5 and order 6 on still-5!)
# commute with C4 or preserve Reading B copies / labels?
W = L.W_MAT
w_keeps_rb_copy = sum(1 for r in RB["labels"] if RB["labels"][L.ROOT_INDEX[tuple(W @ np.array(r["root"]))]] ["copy"] == r["copy"])
w_keeps_rb_Y = sum(1 for r in RB["labels"] if RB["labels"][L.ROOT_INDEX[tuple(W @ np.array(r["root"]))]] ["Y"] == r["Y"])
print(f"W preserves RB copy: {w_keeps_rb_copy}/240, RB Y: {w_keeps_rb_Y}/240")

# Check 3: Across ALL 240 roots, map (RA place/kind) x (RB copy) -> is there ANY alignment?
rb_copy_vs_ra_place = Counter()
for i in range(240):
    if RB["labels"][i]["copy"] in (1, 2, 3, 4):
        rb_copy_vs_ra_place[(RB["labels"][i]["copy"], RA["labels"][i]["kind"], RA["labels"][i]["tl"])] += 1
print("Distinct (RB copy 1..4, RA kind, RA place) combinations:", len(rb_copy_vs_ra_place))
# Check if any RB copy sits at a single RA place or subset of 4 places:
places_by_copy = {c: sorted({k[2] for k in rb_copy_vs_ra_place if k[0] == c}, key=lambda x: (x is None, x)) for c in (1,2,3,4)}
for c, pls in places_by_copy.items():
    print(f"  RB copy {c} lands across {len(pls)} distinct RA (still,turn) slots")

# Check 4: Why they mathematically conflict (CRY-978, CRY-979, CRY-1054, P5):
# - Reading A identifies the 3-4-2-1... ring of 5 (45+12=57? No: 5 places of A4 turning-5, W^6 cycle of 5) with 5 chiral places (5 = 3+2 -> E7 clock of 3 fixes 2 places, cycles 3), where F_A = 6 Y'_A is CONSTANT across the 5 places!
# - Reading B identifies W(A3) on {7,8,0} (4 copies) with generations, fixing {1..5} (E5), where F_B steps (F, F+1, F+2, F+3) across copies!
# Because {7,8,0} intersects Reading A's gauge-bearing Y'/T3' directions (p_6, p_7, p_8 carry Y' in RA) and W's turning-5 intersects Reading B's {1..8} gauge roots, NO element of W(E8) can simultaneously play both roles!
res = {
    "c4_keeps_ra_Y": c4_keeps_ra_Y,
    "c4_keeps_ra_T3": c4_keeps_ra_T3,
    "c4_keeps_ra_place": c4_keeps_ra_place,
    "w_keeps_rb_copy": w_keeps_rb_copy,
    "w_keeps_rb_Y": w_keeps_rb_Y,
    "n_distinct_rb_copy_ra_slot": len(rb_copy_vs_ra_place)
}
with open(os.path.join(HERE, "results.json"), "w") as f:
    json.dump(res, f, indent=2)
print("R3 DONE")

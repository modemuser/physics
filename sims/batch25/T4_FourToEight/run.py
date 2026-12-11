"""T4: FourToEight - what p_4..p_8 distinguish among the 240 roots (both Reading B and Reading A).
Machine side (E8 only; Reading B/A labels read only for identification audit).
Indexing: Bourbaki 1..8 (Lean 0..7); theta = (2,3,4,6,5,4,3,2); E9 node 0 joins node 8 (Lean 7).
"""
import sys, os, json
sys.dont_write_bytecode = True
sys.path[:0] = ["<local-path>", "<local-path>", "<local-path>"]
import lib_batch9 as L
import numpy as np
from collections import Counter, defaultdict

HERE = os.path.dirname(os.path.abspath(__file__))
C = L.C8
I8 = L.I8
ip = L.ip8
ROOTS = np.array(L.ROOTS, dtype=np.int64)
RB = L.load_reading_b()
RA = L.load_reading_a()

# Product-by-product resolution p_1..p_n on the 240 roots and specifically on the 64 RB matter roots:
storey_res = {}
for n in range(1, 9):
    all_ps = {tuple(ip(r, I8[k]) for k in range(n)) for r in ROOTS}
    # Check what each new p_n distinguishes in Reading B:
    # Tuple of (p_1..p_n) -> set of RB classes / labels
    by_rb = defaultdict(set)
    for rec in RB["labels"]:
        r = rec["root"]
        ps = tuple(ip(r, I8[k]) for k in range(n))
        by_rb[ps].add((rec["cls"], rec["name"], str(rec["T3"]), str(rec["Y"]), rec["copy"]))
    # Also check how many distinct tuples on RB matter (copy 1..4) and on RA species:
    matter_ps = defaultdict(set)
    for rec in RB["labels"]:
        if rec["copy"] in (1, 2, 3, 4):
            ps = tuple(ip(rec["root"], I8[k]) for k in range(n))
            matter_ps[ps].add((rec["name"], rec["col_w"], rec["copy"]))
    print(f"n={n}: distinct(all 240)={len(all_ps)}, distinct(64 matter)={len(matter_ps)}")
    storey_res[n] = {"distinct_240": len(all_ps), "distinct_64_matter": len(matter_ps)}

# Specifically test p_4..p_8 invariants on Reading B and Reading A:
# Notice p_1..p_3 distinguishes SU(3) color weights (col_w)! What do p_4 and p_5 add?
p13_to_lbl = defaultdict(set)
p14_to_lbl = defaultdict(set)
p15_to_lbl = defaultdict(set)
for rec in RB["labels"]:
    if rec["copy"] in (1, 2, 3, 4):
        r = rec["root"]
        p13 = tuple(ip(r, I8[k]) for k in range(3))
        p14 = tuple(ip(r, I8[k]) for k in range(4))
        p15 = tuple(ip(r, I8[k]) for k in range(5))
        lbl = (rec["name"], rec["col_w"], str(rec["T3"]), str(rec["Y"]))
        p13_to_lbl[p13].add(lbl)
        p14_to_lbl[p14].add(lbl)
        p15_to_lbl[p15].add(lbl)
print("64 RB matter distinct (name, col, T3, Y) tuples collapsed into p1..p3:", len(p13_to_lbl))
print("  p1..p4:", len(p14_to_lbl), "p1..p5:", len(p15_to_lbl))
for k, v in sorted(p13_to_lbl.items()):
    if len(v) > 1:
        print("  p1..p3 collision:", k, "->", sorted(v))
for k, v in sorted(p14_to_lbl.items()):
    if len(v) > 1:
        print("  p1..p4 collision:", k, "->", sorted(v))

# And p_6, p_7, p_8: separate the 4 copies (16 kinds x 4 copies = 64 matter roots):
p678_by_copy = defaultdict(set)
for rec in RB["labels"]:
    if rec["copy"] in (1, 2, 3, 4):
        r = rec["root"]
        p678_by_copy[rec["copy"]].add(tuple(ip(r, I8[k]) for k in range(5, 8)))
for c in (1, 2, 3, 4):
    print(f"RB matter copy {c} (p6, p7, p8) values:", sorted(p678_by_copy[c]))

# Also check Reading A: what p_1..p_8 distinguish in Reading A!
ra_p15 = defaultdict(set)
for rec in RA["labels"]:
    ps = tuple(ip(rec["root"], I8[k]) for k in range(5))
    ra_p15[ps].add((rec["kind"], str(rec["Y"]), str(rec["T3"])))
ra_mixed = sum(1 for v in ra_p15.values() if len(v) > 1)
print("RA (kind, Y', T3') mixed inside fixed p1..p5 orbits:", ra_mixed, "/", len(ra_p15))

with open(os.path.join(HERE, "results.json"), "w") as f:
    json.dump({"storey_res": {str(k): v for k, v in storey_res.items()}, "ra_mixed_p15": ra_mixed}, f, indent=2)
print("T4 DONE")

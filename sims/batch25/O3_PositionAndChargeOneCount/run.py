"""O3: Position and charge one count: (p1, p2, p3) as three space positions for quarks and gluons.
Observer side (a reading).
Indexing: Bourbaki 1..8 (Lean 0..7); theta = (2,3,4,6,5,4,3,2); E9 node 0 joins node 8 (Lean 7).
"""
import sys, os, json
sys.dont_write_bytecode = True
sys.path[:0] = ["<local-path>", "<local-path>", "<local-path>"]
import lib_batch9 as L
import numpy as np
from collections import defaultdict

HERE = os.path.dirname(os.path.abspath(__file__))
RB = L.load_reading_b()
roots = np.array(L.ROOTS, dtype=np.int64)
I8 = np.eye(8, dtype=np.int64)

# E3 simple roots = alpha_1, alpha_2, alpha_3; products (p1, p2, p3) = (<r, a1>, <r, a2>, <r, a3>).
# Note E3 Cartan submatrix is C3 = [[2,0,-1],[0,2,0],[-1,0,2]] = A2(1,3) x A1(2)!
C_E3 = np.array([[2, 0, -1], [0, 2, 0], [-1, 0, 2]], dtype=float)
C_E3_inv = np.linalg.inv(C_E3)  # Exact metric on dual space (p1, p2, p3): [[2/3, 0, 1/3], [0, 1/2, 0], [1/3, 0, 2/3]]
print("Metric on (p1, p2, p3) = C_E3^{-1}:\n", C_E3_inv)

def norm2_E3(p):
    p = np.asarray(p, dtype=float)
    return float(p @ C_E3_inv @ p)

def dist2_E3(p, q):
    d = np.asarray(p, dtype=float) - np.asarray(q, dtype=float)
    return float(d @ C_E3_inv @ d)

# Group by Reading B species/kind:
# 1. Quarks: check (p1, p2, p3) for u, d, u^c, d^c (each color triplet + weak iso):
by_kind = defaultdict(set)
for i, r in enumerate(roots):
    p3 = (L.ip8(r, I8[0]), L.ip8(r, I8[1]), L.ip8(r, I8[2]))
    by_kind[RB["labels"][i]["name"] or RB["labels"][i]["cls"]].add(p3)

for k in sorted(by_kind):
    pts = sorted(by_kind[k])
    print(f"Kind {k:14s}: {len(pts)} distinct (p1, p2, p3): {pts}")

# Quarks in SU(3)_c x SU(2)_L:
# Colour triplet (e.g. u^c or d^c for fixed copy): 3 points of (p1, p3) with p2=0 -> equilateral triangle!
# Check gluons (SU(3) gauge roots: zero weak/charge, 6 nonzero + 2 Cartan):
# Notice in RB, kind=='gauge_su3' or 'gluon': let's inspect exact kind names printed above!
gluon_pts = sorted({(L.ip8(roots[i], I8[0]), L.ip8(roots[i], I8[1]), L.ip8(roots[i], I8[2]))
                    for i in range(240) if RB["labels"][i]["cls"] == "gluon"})
print("Gluon/SU3 (p1,p2,p3) points:", gluon_pts)

# Compute triangle pairwise squared distances for any 3-point quark colour multiplet (same p2, e.g. u^c or d^c or Q_up):
tri_example = [(1, 0, 0), (-1, 0, 1), (0, 0, -1)]
d_tri = sorted({round(dist2_E3(a, b), 6) for i, a in enumerate(tri_example) for b in tri_example[i+1:]})
r_tri = sorted({round(norm2_E3(a), 6) for a in tri_example})
print("Quark colour triangle: squared radii =", r_tri, "pairwise squared edge lengths =", d_tri)

# Compute hexagon geometry for the 6 nonzero gluon roots (roots of A2 on nodes {1,3}):
# +-alpha_1 = +-(2,0,-1), +-alpha_3 = +-(-1,0,2), +-(alpha_1+alpha_3) = +-(1,0,1)
hex_pts = [(2,0,-1), (1,0,1), (-1,0,2), (-2,0,1), (-1,0,-1), (1,0,-2)]
r_hex = sorted({round(norm2_E3(a), 6) for a in hex_pts})
adj_hex = [round(dist2_E3(hex_pts[k], hex_pts[(k+1)%6]), 6) for k in range(6)]
all_d_hex = sorted({round(dist2_E3(a, b), 6) for i, a in enumerate(hex_pts) for b in hex_pts[i+1:]})
print("Gluon hexagon: squared radii =", r_hex, "adjacent squared edges =", set(adj_hex), "all pairwise d^2 =", all_d_hex)

res = {
    "distinct_p123_by_kind": {k: [list(x) for x in sorted(v)] for k, v in by_kind.items()},
    "quark_tri_r2": r_tri,
    "quark_tri_edge_d2": d_tri,
    "gluon_hex_r2": r_hex,
    "gluon_hex_adjacent_d2": sorted(set(adj_hex)),
    "gluon_hex_all_d2": all_d_hex,
}
with open(os.path.join(HERE, "results.json"), "w") as f:
    json.dump(res, f, indent=2)
print("O3 DONE")

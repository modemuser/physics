"""T2: TwoPlusOne - E2 (two products and remainder; reconciling Batch24 L2/L3 (A, x, y) with (p_1, p_2, R_2)).
Machine side (E8 only).
Indexing: Bourbaki 1..8 (Lean 0..7); theta = (2,3,4,6,5,4,3,2); E9 node 0 joins node 8 (Lean 7).
"""
import sys, os, json
sys.dont_write_bytecode = True
import numpy as np
from fractions import Fraction
from collections import Counter

HERE = os.path.dirname(os.path.abspath(__file__))
edges = [(1,3),(3,4),(4,5),(5,6),(6,7),(7,8),(2,4)]
C = 2 * np.eye(8, dtype=np.int64)
for a, b in edges: C[a-1, b-1] = C[b-1, a-1] = -1
I8 = np.eye(8, dtype=np.int64)
def ip(u, v): return int(np.asarray(u, dtype=np.int64) @ C @ np.asarray(v, dtype=np.int64))
def refl(r): return I8 - np.outer(r, C @ r)
S = [None] + [refl(I8[k]) for k in range(8)]
roots = {tuple(I8[k]) for k in range(8)}
fr = list(roots)
while fr:
    new = []
    for r in fr:
        arr = np.array(r, dtype=np.int64)
        for k in range(1, 9):
            q = tuple(S[k] @ arr)
            if q not in roots: roots.add(q); new.append(q)
    fr = new
ROOTS = np.array(sorted(roots), dtype=np.int64)
dayVec = np.array([3,6,8,15,10,6,3,1], dtype=np.int64)

# Latch vectors (v0 = dayVec, v1 = s1 v0, v2 = s1 s2 v0, v3 = s2 v0)
v0 = dayVec; v1 = S[1] @ v0; v2 = S[1] @ (S[2] @ v0); v3 = S[2] @ v0
# Batch24 L2/L3 definitions on a root:
#   f0 = F = R_2 - p_1 - (3/2) p_2
#   f1 = F(s1 v) = F + 2 p_1 = R_2 + p_1 - (3/2) p_2
#   f2 = F(s1 s2 v) = F + 2 p_1 + 3 p_2 = R_2 + p_1 + (3/2) p_2
#   f3 = F(s2 v) = F + 3 p_2 = R_2 - p_1 + (3/2) p_2
# Batch24 invariants:
#   tA = f0 + f2 = 2 R_2  (so R_2 = tA / 2 = mean of the 4 frames = latch_sum / 4!)
#   tX = f1 - f0 = 2 p_1  (Wait: or Batch24 defined A, x, y as: A = 2F + 2 p1 + 3 p2 = 2 R_2, x = -2 p1, y = -3 p2!)
# Let's verify exact identities with TheLatchTurnsInFour!
# In TheLatchTurnsInFour: p = pair v (node 0) = p_1, q = pair v (node 1) = p_2, F = daySum v.
# tA := 2*F - (p*(-2) + q*(-3)) = 2*F + 2*p_1 + 3*p_2 = 2 * R_2!
# tX := p*(-2) + q*(-3) = -2*p_1 - 3*p_2
# tY := q*(-3) - p*(-2) = 2*p_1 - 3*p_2
# (Note in G1/L3: f0..f3 are (tA - (-tX))/2 etc., or (x, y) = (-2 p_1, -3 p_2) and A = 2 R_2!)
G2 = [[ip(a, b) for b in (v0, v1, v2, v3)] for a in (v0, v1, v2, v3)]
frames_e2 = set((ip(r, v0), ip(r, v1), ip(r, v2), ip(r, v3)) for r in ROOTS)
p12_vals = set((ip(r, I8[0]), ip(r, I8[1])) for r in ROOTS)
r2_vals = set(Fraction(ip(r, dayVec)) + ip(r, I8[0]) + Fraction(3,2)*ip(r, I8[1]) for r in ROOTS)
e2_orbs = Counter()
seen = set()
for r in ROOTS:
    t = tuple(r)
    if t in seen: continue
    orb = {t, tuple(S[1] @ r), tuple(S[2] @ r), tuple(S[1] @ (S[2] @ r))}
    seen |= orb
    e2_orbs[len(orb)] += 1
for r in ROOTS:
    p1, p2 = ip(r, I8[0]), ip(r, I8[1])
    F = ip(r, dayVec)
    R2 = Fraction(F) + p1 + Fraction(3,2)*p2
    assert 2 * R2 == 2 * F + 2 * p1 + 3 * p2
    assert ip(r, v0) + ip(r, v1) + ip(r, v2) + ip(r, v3) == 4 * R2
print("E2 <s1,s2> orbits on 240 roots:", dict(sorted(e2_orbs.items())))
print("E2 Gram:", G2, "rank:", np.linalg.matrix_rank(np.array(G2, dtype=float)))
print("Distinct (p1,p2):", len(p12_vals), "Distinct R2:", len(r2_vals), "Distinct frames:", len(frames_e2))
res = {
    "gram": G2, "rank": int(np.linalg.matrix_rank(np.array(G2, dtype=float))),
    "orbits": dict(sorted(e2_orbs.items())),
    "p12_distinct": len(p12_vals), "r2_distinct": len(r2_vals), "frames_e2": len(frames_e2)
}
with open(os.path.join(HERE, "results.json"), "w") as f:
    json.dump({k: ( {str(kk): vv for kk, vv in v.items()} if isinstance(v, dict) else v ) for k, v in res.items()}, f, indent=2)
print("T2 DONE")

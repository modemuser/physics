"""R2: The long arm's ring (Batch16 TheArmsRing H_12 vs C4).
Machine side (E8 and E12).
Indexing: Bourbaki 1..8 (Lean 0..7); theta = (2,3,4,6,5,4,3,2); E12 nodes 9..12 extend node 8.
"""
import sys, os, json
sys.dont_write_bytecode = True
import numpy as np

HERE = os.path.dirname(os.path.abspath(__file__))
edges12 = [(1,3),(3,4),(4,5),(5,6),(6,7),(7,8),(2,4),(8,9),(9,10),(10,11),(11,12)]
C12 = 2 * np.eye(12, dtype=np.int64)
for a, b in edges12: C12[a-1, b-1] = C12[b-1, a-1] = -1
I12 = np.eye(12, dtype=np.int64)
def refl12(r): return I12 - np.outer(r, C12 @ r)
S12 = [None] + [refl12(I12[k]) for k in range(12)]
def mord12(M, cap=50):
    X = M.copy()
    for n in range(1, cap + 1):
        if (X == I12).all(): return n
        X = M @ X
    return None

# H_12 from TheArmsRing.lean line 238: H_12 = c({2}) * c({1,3}) * c({5..12})
# Note wordMat in TheArmsRing applies s_1, (s_0 s_2), then [4,5,6,7,8,9,10,11] (0-indexed: 5..12):
arm = I12.copy()
for k in [5,6,7,8,9,10,11,12]: arm = S12[k] @ arm
H12 = S12[2] @ S12[1] @ S12[3] @ arm
# Match TheArmsRing.H12 literally:
H12_lit = np.array([
    [0,0,-1,1,0,0,0,0,0,0,0,0],
    [0,-1,0,1,0,0,0,0,0,0,0,0],
    [1,0,-1,1,0,0,0,0,0,0,0,0],
    [0,0,0,1,0,0,0,0,0,0,0,0],
    [0,0,0,1,-1,1,0,0,0,0,0,0],
    [0,0,0,1,-1,0,1,0,0,0,0,0],
    [0,0,0,1,-1,0,0,1,0,0,0,0],
    [0,0,0,1,-1,0,0,0,1,0,0,0],
    [0,0,0,1,-1,0,0,0,0,1,0,0],
    [0,0,0,1,-1,0,0,0,0,0,1,0],
    [0,0,0,1,-1,0,0,0,0,0,0,1],
    [0,0,0,1,-1,0,0,0,0,0,0,0]
], dtype=np.int64)
assert (H12 == H12_lit).all()
print("H12 order:", mord12(H12))
assert mord12(H12) == 18

# Compare H12 vs E12 lift of C4 = s_theta12 s_8 s_7:
th12 = np.array([2,3,4,6,5,4,3,2,0,0,0,0], dtype=np.int64)
C4_12 = refl12(th12) @ S12[8] @ S12[7]
c4_ord = mord12(C4_12)
comm = bool((H12 @ C4_12 == C4_12 @ H12).all())
print("Order of C4 lifted to E12:", c4_ord)
print("Do H12 and C4_12 commute?", comm)
e8_kept = [k+1 for k in range(8) if (H12 @ I12[k])[8:].tolist() == [0,0,0,0]]
c4_e8_kept = [k+1 for k in range(8) if (C4_12 @ I12[k])[8:].tolist() == [0,0,0,0]]
print("Simple roots alpha_1..8 mapped inside E8 by H12:", e8_kept)
print("Simple roots alpha_1..8 mapped inside E8 by C4_12:", c4_e8_kept)
res = {
    "H12_order": 18,
    "H12_pow9_eq_I": bool((np.linalg.matrix_power(H12, 9) == I12).all()),
    "C4_12_order": c4_ord,
    "commute": comm,
    "H12_simple_roots_kept_in_E8": e8_kept,
    "C4_12_simple_roots_kept_in_E8": c4_e8_kept,
}
with open(os.path.join(HERE, "results.json"), "w") as f:
    json.dump(res, f, indent=2)
print("R2 DONE")

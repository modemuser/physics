"""O2: Both squares together (16 numbers per root from <s1,s2> x <C4>).
Observer side (a reading).
Indexing: Bourbaki 1..8 (Lean 0..7); theta = (2,3,4,6,5,4,3,2); E9 node 0 joins node 8 (Lean 7).
"""
import sys, os, json
sys.dont_write_bytecode = True
sys.path[:0] = ["<local-path>", "<local-path>", "<local-path>"]
import lib_batch9 as L
import numpy as np
from collections import Counter

HERE = os.path.dirname(os.path.abspath(__file__))
RB = L.load_reading_b()
roots = np.array(L.ROOTS, dtype=np.int64)
S = [None] + [L.refl8_simple(k) for k in range(1, 9)]
I8 = np.eye(8, dtype=np.int64)
C4 = L.S_THETA8 @ S[8] @ S[7]
dayVec = np.array([3,6,8,15,10,6,3,1], dtype=np.int64)
def daySum(v): return L.ip8(v, dayVec)

latch = [I8, S[1], S[2], S[1] @ S[2]]
c4s = [np.linalg.matrix_power(C4, k) for k in range(4)]

def e2(F):
    a, b, c, d = F
    return a*b + a*c + a*d + b*c + b*d + c*d

def cls(F):
    v = e2(F)
    if F == (0,0,0,0): return "zero"
    if F[0]==F[1]==F[2]==F[3]: return "at_rest"
    if v == 0: return "light_like"
    return "time_like" if v > 0 else "space_like"

# For every root r, form 4x4 matrix M[l, c] = daySum((latch[l] @ c4s[c]) @ r)
# Row l = C4 quartet at latch setting l; Col c = latch frame at copy c.
# Also test combined 16-entry quadratic forms: mean over C4 (L2 marginal), mean over latch (C4 marginal),
# and all 4 rows / 4 cols / block sums!
row_classes = Counter()
col_classes = Counter()
mean_latch_classes = Counter()
mean_c4_classes = Counter()
light_like_cols = []
light_like_rows = []
diff_4x4 = Counter()

for i, r in enumerate(roots):
    M = [[daySum((latch[l] @ c4s[c]) @ r) for c in range(4)] for l in range(4)]
    for l in range(4):
        F_row = tuple(M[l])
        c_row = cls(F_row)
        row_classes[c_row] += 1
        if c_row == "light_like":
            light_like_rows.append((i, RB["labels"][i]["name"] or RB["labels"][i]["cls"], RB["labels"][i]["copy"], l, F_row))
    for c in range(4):
        F_col = tuple(M[l][c] for l in range(4))
        c_col = cls(F_col)
        col_classes[c_col] += 1
        if c_col == "light_like":
            light_like_cols.append((i, RB["labels"][i]["name"] or RB["labels"][i]["cls"], RB["labels"][i]["copy"], c, F_col))
    # Sum over C4 (4 numbers indexed by latch):
    F_ml = tuple(sum(M[l][c] for c in range(4)) for l in range(4))
    mean_latch_classes[cls(F_ml)] += 1
    # Sum over latch (4 numbers indexed by C4):
    F_mc = tuple(sum(M[l][c] for l in range(4)) for c in range(4))
    mean_c4_classes[cls(F_mc)] += 1
    # Check 4-tuple sums over diagonals / alternating signs:
    diff_4x4[(cls(tuple(M[0])), cls(tuple(M[l][0] for l in range(4))))] += 1

print("Latch rows (960 = 240x4 C4-quartets at fixed latch):", dict(row_classes))
print("C4 cols (960 = 240x4 latch-quartets at fixed C4^c):", dict(col_classes))
print("Sum over C4 -> 4 latch numbers:", dict(mean_latch_classes))
print("Sum over latch -> 4 C4 numbers:", dict(mean_c4_classes))
print("Light-like in C4 rows (any latch):", len(light_like_rows))
print("Light-like in latch cols (any C4):", len(light_like_cols))
for x in light_like_rows[:8]:
    print("  row light-like:", x)
# Check: can a root simultaneously be light-like in rows?
distinct_roots_row_ll = len({x[0] for x in light_like_rows})
print("Distinct roots having at least 1 light-like C4 row:", distinct_roots_row_ll)

res = {
    "row_classes_960": dict(row_classes),
    "col_classes_960": dict(col_classes),
    "sum_c4_latch4_classes": dict(mean_latch_classes),
    "sum_latch_c4_classes": dict(mean_c4_classes),
    "n_light_like_rows": len(light_like_rows),
    "n_light_like_cols": len(light_like_cols),
    "distinct_roots_with_light_like_c4_row": distinct_roots_row_ll,
}
with open(os.path.join(HERE, "results.json"), "w") as f:
    json.dump(res, f, indent=2)
print("O2 DONE")

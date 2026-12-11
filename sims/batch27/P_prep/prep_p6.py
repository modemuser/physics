"""Check exact breakdown of the 122,850 perpendicular line 4-tuples in D8+1/2 and verify W(E8) pairs/triples."""
import sys
from itertools import combinations
from collections import Counter
import numpy as np
sys.path.insert(0, ".")
from physics import e8, labels

C8 = np.array(e8.CARTAN, dtype=int)
R = np.array(e8.ROOTS, dtype=int)
S2 = np.array([
    [ 1,-1,-1,-1,-1,-1,-1, 1],
    [ 2, 2, 0, 0, 0, 0, 0, 0],
    [-2, 2, 0, 0, 0, 0, 0, 0],
    [ 0,-2, 2, 0, 0, 0, 0, 0],
    [ 0, 0,-2, 2, 0, 0, 0, 0],
    [ 0, 0, 0,-2, 2, 0, 0, 0],
    [ 0, 0, 0, 0,-2, 2, 0, 0],
    [ 0, 0, 0, 0, 0,-2, 2, 0],
], dtype=int)

# Map 120 lines to D8+1/2 coords (2x integers: norm^2 = 8)
L120 = []
seen = set()
for r in R:
    t = tuple(r.tolist())
    if t not in seen and tuple((-r).tolist()) not in seen:
        y = (S2.T @ r).tolist()
        # normalize sign: first nonzero entry > 0
        for val in y:
            if val != 0:
                if val < 0: y = [-v for v in y]
                break
        L120.append(tuple(y))
        seen.add(t)

Y = np.array(L120, dtype=int)
is_int = [all(v % 2 == 0 for v in y) for y in Y]
print("Int lines:", sum(is_int), "Spin lines:", len(Y) - sum(is_int))

# Count common orth counts: for each pair, triple!
orth = (Y @ Y.T == 0)
np.fill_diagonal(orth, False)
print("Degree per line:", set(orth.sum(axis=1).tolist()))
pair_common = Counter()
for i in range(120):
    for j in range(i + 1, 120):
        if orth[i, j]:
            pair_common[int((orth[i] & orth[j]).sum())] += 1
print("Common orth neighbors per orth pair:", dict(pair_common))

# Also classify 122,850 quads by (#int, #spin)!
by_type = Counter()
for i in range(120):
    nbrs = [j for j in range(i + 1, 120) if orth[i, j]]
    for idx_j, j in enumerate(nbrs):
        for k in nbrs[idx_j + 1:]:
            if orth[j, k]:
                for l in range(k + 1, 120):
                    if orth[i, l] and orth[j, l] and orth[k, l]:
                        ni = int(is_int[i]) + int(is_int[j]) + int(is_int[k]) + int(is_int[l])
                        by_type[ni] += 1
print("Orth quads by #int lines (out of 4):", dict(by_type), "sum:", sum(by_type.values()))

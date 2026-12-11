"""Run 1954, item 7 (b), a check done after run7.py: the perpendicular fours of lines against the frames of eight (own numbering)."""
import sys
sys.dont_write_bytecode = True
import os
from collections import Counter
HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, os.path.dirname(os.path.dirname(HERE)))
import numpy as np
from physics import e8
lines = [r for r in e8.ROOTS if r > e8.neg(r)]
LG = np.array([[e8.inner(a, b) for b in lines] for a in lines])
nb = [set(np.nonzero(LG[i] == 0)[0]) for i in range(120)]
def cliques(cands, size):
    if size == 0:
        return 1
    n = 0
    for c in sorted(cands):
        n += cliques({d for d in cands & nb[c] if d > c}, size - 1)
    return n
out = Counter(); tot = 0
for i in range(120):
    for j in [j for j in nb[i] if j > i]:
        cij = nb[i] & nb[j]
        for k in [k for k in cij if k > j]:
            for l in [l for l in cij & nb[k] if l > k]:
                common = cij & nb[k] & nb[l]
                out[(len(common), cliques(common, 4))] += 1; tot += 1
lines_out = [f"perpendicular fours of lines: {tot}",
             "(lines perpendicular to all four, number of ways to complete the four to a frame of eight): number of fours: " + str(dict(out)),
             f"frames counted through their fours: {sum(v * k[1] for k, v in out.items())} = 2025 x 70 = {2025 * 70}"]
open(os.path.join(HERE, "out7b.txt"), "w").write("\n".join(lines_out) + "\n")
print("\n".join(lines_out))

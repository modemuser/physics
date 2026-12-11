"""Batch 26 M4 & M5: Verify 30-tick counts, classes, and sum of squared bits."""
import sys, os
sys.dont_write_bytecode = True
sys.path.insert(0, os.getcwd())

from collections import Counter, defaultdict
from fractions import Fraction
import numpy as np
from physics import e8, tick, labels

W = tick.tick_matrix()
by_class = Counter()
by_abs_f = defaultdict(set)
zero_f = Counter()
sq_diffs = Counter()
tot_Q = 0
tot_sq = 0

for r in e8.ROOTS:
    g = tick.bits(r)
    E, Q = tick.counts(r)
    f = tick.day_sum(r)
    assert sum(g) == f
    assert E + Q == 30
    by_class[(E, Q)] += 1
    if f != 0:
        by_abs_f[abs(f)].add((E, Q))
    else:
        zero_f[(E, Q)] += 1
    sq = sum(x * x for x in g)
    sq_diffs[sq - Q] += 1
    tot_Q += Q
    tot_sq += sq

print("Classes:", sorted(by_class.items()))
print("|f| -> class:", {k: list(v) for k, v in sorted(by_abs_f.items())})
print("f = 0 split:", sorted(zero_f.items()))
print("sum(g^2) - Q counts:", sorted(sq_diffs.items()))
print("mean omega =", Fraction(tot_Q, 240 * 30))
print("mean g^2 =", Fraction(tot_sq, 240 * 30))

# Also verify WPows table for M4 Lean
P = np.eye(8, dtype=np.int64)
with open("sims/batch26/M4/wpows_lean.txt", "w") as out:
    out.write("def WPows : Fin 30 → Mat8\n")
    for t in range(30):
        rows = [", ".join(str(int(x)) for x in row) for row in P]
        out.write(f"  | {t} => !![" + "; ".join(rows) + "]\n")
        P = W @ P
print("Wrote sims/batch26/M4/wpows_lean.txt")

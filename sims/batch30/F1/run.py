import sys
sys.dont_write_bytecode = True
import os
ROOT = os.path.dirname(os.path.dirname(os.path.dirname(os.path.dirname(os.path.abspath(__file__)))))
sys.path.insert(0, ROOT)

from collections import Counter
import physics.frame as F

R = list(F.ROOTS)
fr = [tuple(F.frame(r)) for r in R]
uniq = sorted(Counter(fr).items())
print("distinct frames:", len(uniq))
m2 = lambda f: sum(f)**2 - sum(x*x for x in f)
tl_w = next((R[i], R[j], fr[i], fr[j]) for i in range(240) for j in range(240)
            if sum(fr[i][k] != fr[j][k] for k in range(4)) == 1 and m2(fr[i]) > 0 and m2(fr[j]) > 0 and m2(fr[j]) < m2(fr[i]))
sl_w = next((R[i], R[j], fr[i], fr[j]) for i in range(240) for j in range(240)
            if sum(fr[i][k] != fr[j][k] for k in range(4)) == 1 and sum(fr[i]) == 6 and sum(fr[j]) == 2)
print("tl witness:", tl_w)
print("sl witness:", sl_w)
print("uniq_list =", uniq)

"""run2137: exact E8 tables for the X2 rule (own copy; nothing of run 2133 written or imported at run time).

Roots in simple-root coordinates (src/python/physics/e8.py, Bourbaki), products <a,b> = a^T C b, exact integers.
X2 (run 2133): when chronons in states a, b meet (only if <a,b> = +-1), a -> s_b(a) = a - <a,b> b and
b -> s_a(b) = b - <a,b> a, both from the old values.
"""
import sys
import numpy as np
sys.path.insert(0, '<local-path>')
from physics.e8 import ROOTS, CARTAN, INDEX

R = np.array(ROOTS, dtype=np.int64)
NR = len(ROOTS)
P = R @ CARTAN @ R.T                                   # products, exact integers
NEG = np.array([INDEX[tuple(int(x) for x in -R[i])] for i in range(NR)])
REFL = np.full((NR, NR), -1, dtype=np.int64)            # REFL[i, j] = index of s_{r_j}(r_i)
for i in range(NR):
    for j in range(NR):
        t = tuple(int(x) for x in R[i] - P[i, j] * R[j])
        REFL[i, j] = INDEX[t]                           # a reflection keeps the root system
MEET = (np.abs(P) == 1)                                 # who may meet whom

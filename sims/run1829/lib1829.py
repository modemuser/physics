"""Shared setup for run 1829 (imported by run.py). Exact integers/Fractions."""
import sys, os, io, contextlib, itertools, json, time
from fractions import Fraction as Fr
from collections import Counter, defaultdict
import numpy as np
import sympy as sp
ROOT = "<local-path>"
for p in (ROOT, ROOT + "/sims/batch7"):
    if p not in sys.path: sys.path.insert(0, p)
# run 1816 head (E12 form, Sm, Mc, analyze, seats) in its own namespace; stdout swallowed
src16 = open(ROOT + "/sims/run1816/run.py").read().split('say("\\n2. analysing the 256 ticks')[0]
NS = {}
with contextlib.redirect_stdout(io.StringIO()):
    exec(src16, NS)
import lib_hinge as lh
from tower import e8, charges
Sm = NS["Sm"]; Cn = NS["Cn"]; R8I = NS["R8I"]; Mc = NS["Mc"]; analyze = NS["analyze"]
C8 = np.array(e8.CARTAN, dtype=np.int64)
R = np.array([r[:8] for r in R8I], dtype=np.int64)            # 240 roots, E8 coordinates (simple-root basis)
assert set(map(tuple, R.tolist())) == set(map(tuple, lh.ROOTS)), "coordinate mismatch with the tower's roots"
NR = 240
RI = {tuple(r): i for i, r in enumerate(R.tolist())}
def ip8(u, v): return int(np.asarray(u) @ C8 @ np.asarray(v))
def fip(u, v):   # exact pairing for Fractions
    return sum(Fr(u[i]) * int(C8[i][j]) * Fr(v[j]) for i in range(8) for j in range(8) if C8[i][j])
Sk8 = {k: np.rint(Sm[k][:8, :8]).astype(np.int64) for k in range(1, 9)}
I8 = np.eye(8, dtype=np.int64)
def mp(ws):
    """ws applied first -> last (1-based nodes): returns S_last ... S_first"""
    M = I8.copy()
    for k in ws: M = Sk8[k] @ M
    return M
def refl_r(r):
    r = np.asarray(r, dtype=np.int64)
    return I8 - np.outer(r, C8 @ r)      # M v = v - <v, r> r  (columns: M[:, j] = e_j - <e_j,r> r)
# check: refl of a simple root equals Sk8
for k in range(1, 9):
    assert (refl_r(I8[k - 1]) == Sk8[k]).all()
Cinv = sp.Matrix(C8.tolist()).inv()
OM = {j: tuple(Fr(int(sp.numer(Cinv[j - 1, i])), int(sp.denom(Cinv[j - 1, i]))) for i in range(8)) for j in range(1, 9)}   # fundamental coweights in root coordinates
omega4 = np.array([int(v) for v in OM[4]], dtype=np.int64)
omega5 = np.array([int(v) for v in OM[5]], dtype=np.int64)
gamma0 = omega4 - omega5
THETA = np.array((2, 3, 4, 6, 5, 4, 3, 2), dtype=np.int64)
def order_of_mat(M, cap=200):
    P = I8.copy()
    for k in range(1, cap):
        P = M @ P
        if (P == I8).all(): return k
def charpoly_int(M):
    return tuple(int(v) for v in np.rint(np.poly(M.astype(float))).astype(np.int64))
x = sp.symbols("x")
def pol_str(cp): return str(sp.factor_list(sum(c * x ** (len(cp) - 1 - i) for i, c in enumerate(cp))))
TICKPOLY = tuple(int(v) for v in sp.Poly(sp.expand((x - 1) * (x + 1) * (x**2 + x + 1) * (x**4 + x**3 + x**2 + x + 1)), x).all_coeffs())
def polyM(coefs, M):
    P = np.zeros((8, 8), dtype=np.int64)
    for c in coefs: P = P @ M + c * I8
    return P
PHI = {2: [1, 1], 3: [1, 1, 1], 5: [1, 1, 1, 1, 1]}
def kernel_roots(M, p):
    P = polyM(PHI[p], M)
    return frozenset(i for i in range(NR) if not (P @ R[i]).any())
def say(*a): print(*a, flush=True)
def clean(o):
    if isinstance(o, dict): return {str(k): clean(v) for k, v in o.items()}
    if isinstance(o, (list, tuple, set, frozenset)): return [clean(v) for v in (sorted(o, key=str) if isinstance(o, (set, frozenset)) else o)]
    if isinstance(o, Fr): return str(o)
    if isinstance(o, (np.integer,)): return int(o)
    if isinstance(o, np.ndarray): return o.tolist()
    return o

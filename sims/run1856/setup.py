import sys, json, collections, itertools
sys.dont_write_bytecode = True
sys.path.insert(0, '<local-path>')
sys.path.insert(0, '<local-path>')
from lib_batch9 import *
import numpy as np
import lib1659 as LB
from lib03 import X16
B_ = BASIS_MAT12; Bt = B_.T.astype(float); Bti = np.linalg.inv(Bt)
def split(M): return np.rint(Bti @ M @ Bt).astype(np.int64)
C8o = word12(OUT_ORDER_8)
th12 = np.zeros(12, dtype=np.int64); th12[:8] = THETA8
def beta(j): return -LINKS_INT[j] - th12
Tm = [split(refl12_root(beta(j)) @ C8o) for j in range(4)]
gv = Tm[0][8, :8].copy()
GAIN = np.array([int(gv @ np.array(r)) for r in ROOTS])
RI = ROOT_INDEX
Widx = [RI[tuple(int(x) for x in (W_MAT @ np.array(r)))] for r in ROOTS]
Fv = np.array([int(np.array(r) @ C8 @ B_A) for r in ROOTS])
def orbit(i):
    o = [i]
    while Widx[o[-1]] != i: o.append(Widx[o[-1]])
    return o
seen = set(); rings = []
for i in range(240):
    if i in seen: continue
    o = orbit(i); seen |= set(o); rings.append(o)
ringof = {i: ri for ri, o in enumerate(rings) for i in o}
def ring_gains(o, start=0): L = len(o); return [int(GAIN[o[(start + t) % L]]) for t in range(30)]
def AB(g): return sum(g[1::2]), sum(g[0::2])
sv = np.array([[1, 1, 1], [1, -1, -1], [-1, 1, -1], [-1, -1, 1]]) / 2.0
def thetas(q, kappa=0.0): return kappa + sv @ np.asarray(q, float)
Cn = 0.5 * np.ones((4, 4)) - np.eye(4)
S8n = np.ones((8, 8)) / 4 - np.eye(8)
Rev = LB.Rev
def phases(D): return np.sort(np.angle(np.linalg.eigvals(D)))
def day_op(gains, stepfun):
    n = stepfun(0, 0).shape[0]
    D = np.eye(n, dtype=complex)
    for t in range(30): D = stepfun(gains[t], t) @ D
    return D
def U_hand(g, q, G):
    k = g * np.asarray(q, float)
    return Rev @ LB.blk(LB.A_(k, G), LB.B_(k, G)) @ LB.S8
kindA = lambda i: RA['labels'][i]['kind']

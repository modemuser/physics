import sys, re, collections, itertools, json
sys.dont_write_bytecode = True
sys.path.insert(0, '<local-path>')
sys.path.insert(0, '<local-path>')
from lib_batch9 import *
import numpy as np
from fractions import Fraction as F
R = np.array(ROOTS, dtype=np.int64)
IDX = ROOT_INDEX
NEG = np.array(NEG_IDX)
PR = R @ C8 @ R.T
def perm_of(M): return np.array([IDX[tuple(int(x) for x in (M @ r))] for r in R])
txt = open('<local-path>').read()
m = re.search(r'def wordG : List \(Fin 8\) :=\s*\[(.*?)\]', txt, re.S)
WORDG = [int(x) for x in m.group(1).replace('\n', ' ').split(',')]
assert len(WORDG) == 40
def wordMat(wd):
    M = I8.copy()
    for k in wd: M = M @ refl8_simple(k + 1)
    return M
G = wordMat(WORDG); GI = wordMat(WORDG[::-1])
assert (G @ GI == I8).all()
Wm = W_MAT.astype(np.int64); Hm = H0_MAT.astype(np.int64)
assert (G @ Wm @ GI == Hm).all()
GP = perm_of(G); GIP = perm_of(GI)
LA = RA['labels']; LB = RB['labels']

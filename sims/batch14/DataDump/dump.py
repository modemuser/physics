#!/usr/bin/env python3
"""DataDump for Batch 14 Part A Lean files. Read-only imports from batch9/batch7/run1804; writes only inside sims/batch14/DataDump/."""
import sys, json, collections
sys.dont_write_bytecode = True
ROOT = "<local-path>"
sys.path.insert(0, ROOT + "/sims/batch9")
sys.path.insert(0, ROOT + "/sims/batch7")
import numpy as np
import lib_batch9 as ln9
import lib_hinge as lh
from pathlib import Path
from collections import deque

D = Path(__file__).resolve().parent
R = np.array(ln9.ROOTS, dtype=np.int64)
C8 = ln9.C8.astype(np.int64)
I8 = np.eye(8, dtype=np.int64)
IDX = {tuple(int(v) for v in r): i for i, r in enumerate(R)}

def ip8(u, v): return int(np.asarray(u) @ C8 @ np.asarray(v))
def refl8(r): r = np.asarray(r, dtype=np.int64); return I8 - np.outer(r, C8 @ r)
S8_ = {k: refl8(I8[k - 1]) for k in range(1, 9)}

TH = {8: np.array([2, 3, 4, 6, 5, 4, 3, 2]), 7: np.array([2, 2, 3, 4, 3, 2, 1, 0]), 6: np.array([1, 2, 2, 3, 2, 1, 0, 0])}
STH = {n: refl8(TH[n]) for n in TH}
OUTW = {n: [4, 2, 3, 5, 1] + list(range(6, n + 1)) + [0] for n in (6, 7, 8)}
HUBL = {n: [2, 3, 5, 1] + list(range(6, n + 1)) for n in (6, 7, 8)}

def word8(ws, sth):
    M = I8.copy()
    for k in ws: M = (sth if k == 0 else S8_[k]) @ M
    return M

W8 = word8(OUTW[8], STH[8])
H8 = word8(HUBL[8], STH[8])
W7_8 = word8(OUTW[7], STH[7])
H7_8 = word8(HUBL[7], STH[7])
W6_8 = word8(OUTW[6], STH[6])
H6_8 = word8(HUBL[6], STH[6])

assert (W8 == ln9.W_MAT).all() and (H8 == ln9.H0_MAT).all()

W7_4_8 = np.linalg.matrix_power(W7_8, 4)
W6_3_8 = np.linalg.matrix_power(W6_8, 3)

# Check which root W6_3_8 is a reflection in:
w63_roots = [i for i in range(240) if (W6_3_8 == refl8(R[i])).all()]
print("W6^3 reflection root indices:", w63_roots, [R[i].tolist() for i in w63_roots])

# Check E7 and E6 intrinsic 7x7 and 6x6 matrices
C7 = C8[:7, :7]; I7 = np.eye(7, dtype=np.int64)
C6 = C8[:6, :6]; I6 = np.eye(6, dtype=np.int64)
W7 = W7_8[:7, :7]; H7 = H7_8[:7, :7]
W6 = W6_8[:6, :6]; H6 = H6_8[:6, :6]
print("W7_8 bottom row:", W7_8[7, :].tolist(), "right col:", W7_8[:, 7].tolist())
# Wait! Does W7_8 leave coordinate 7 untouched or act on all 8? Let's check!
print("W7_8 @ e8:", (W7_8 @ I8[7]).tolist())
print("W6_8 @ e7, e8:", (W6_8 @ I8[6]).tolist(), (W6_8 @ I8[7]).tolist())

# Intrinsic E7 and E6 matrices (on 7x7 and 6x6 simple roots)
def make_intrinsic(n):
    Cn = C8[:n, :n]; In = np.eye(n, dtype=np.int64)
    def refln(r): r = np.asarray(r, dtype=np.int64); return In - np.outer(r, Cn @ r)
    Sn = {k: refln(In[k - 1]) for k in range(1, n + 1)}
    Sn[0] = refln(TH[n][:n])
    Wn = In.copy()
    for k in OUTW[n]: Wn = Sn[k] @ Wn
    Hn = In.copy()
    for k in HUBL[n]: Hn = Sn[k] @ Hn
    return Cn, Sn, Wn, Hn

C7i, S7i, W7i, H7i = make_intrinsic(7)
C6i, S6i, W6i, H6i = make_intrinsic(6)
assert (W7i == W7).all() and (H7i == H7).all()
assert (W6i == W6).all() and (H6i == H6).all()
print("Intrinsic W7, H7 match top-left 7x7 of W7_8, H7_8! Same for E6!")

# A4: generate <a7, b7> (96 elements) and <a6, b6> (24 elements) and search for conjugator g7 in W(E7)
a7 = np.linalg.matrix_power(W7i, 3); b7 = np.linalg.matrix_power(H7i, 3)
def enum_mat_group(gens, dim):
    Id = np.eye(dim, dtype=np.int64)
    seen = {Id.tobytes(): 0}
    mats = [Id]
    q = deque([0])
    while q:
        idx = q.popleft()
        M = mats[idx]
        for g in gens:
            P = g @ M
            k = P.tobytes()
            if k not in seen:
                seen[k] = len(mats)
                mats.append(P)
                q.append(seen[k])
    return mats, seen

mats96, seen96 = enum_mat_group([a7, b7], 7)
print("E7 <W7^3, H7^3> order:", len(mats96))
actA96 = [seen96[(a7 @ M).tobytes()] for M in mats96]
actB96 = [seen96[(b7 @ M).tobytes()] for M in mats96]
centre96 = [i for i, M in enumerate(mats96) if (M @ a7 == a7 @ M).all() and (M @ b7 == b7 @ M).all()]
print("E7 96 centre indices:", centre96)

a6 = np.linalg.matrix_power(W6i, 2); b6 = np.linalg.matrix_power(H6i, 2)
mats24, seen24 = enum_mat_group([a6, b6], 6)
print("E6 <W6^2, H6^2> order:", len(mats24))
actA24 = [seen24[(a6 @ M).tobytes()] for M in mats24]
actB24 = [seen24[(b6 @ M).tobytes()] for M in mats24]

# Search for conjugator g7 in W(E7) with g7 W7 g7^-1 = H7 by cyclic shifts / reflection BFS
# First check cyclic shifts of the word of W7i
facs7 = [(0, S7i[0])] + [(k, S7i[k]) for k in reversed(OUTW[7][:-1])]
# Wait: W7i = prod(S7i[k] for k in reversed(OUTW[7])) left to right! Let's verify:
Wchk7 = I7.copy()
for k in OUTW[7]: Wchk7 = S7i[k] @ Wchk7
assert (Wchk7 == W7i).all()

# Check if W7i and H7i are conjugate in W(E7) using cyclic shifts + random words or sympy PermutationGroup on 126 roots
roots7 = {tuple(I7[k]) for k in range(7)}; fr = list(roots7)
while fr:
    nf = []
    for r in fr:
        for k in range(1, 8):
            t = tuple(S7i[k] @ np.array(r))
            if t not in roots7: roots7.add(t); nf.append(t)
    fr = nf
R7 = np.array(sorted(roots7), dtype=np.int64)
idx7 = {tuple(r): i for i, r in enumerate(R7.tolist())}
def perm7(M): return [idx7[tuple(int(x) for x in (M @ r))] for r in R7]
from sympy.combinatorics import Permutation, PermutationGroup
G7 = PermutationGroup([Permutation(perm7(S7i[k])) for k in range(1, 8)])
pW7 = Permutation(perm7(W7i)); pH7 = Permutation(perm7(H7i))
# Try conjugacy test in sympy! Or find conjugator by random walk / BFS in W(E7)
# Actually in Coxeter groups, let's check H7i's eigenspaces or try random Weyl elements / sympy conjugacy?
# Sympy PermutationGroup doesn't always have fast conjugacy for |G|=2903040, let's check if W7 and H7 fix the same or conjugate things, or search short words!
# Wait: W7i is a product of 8 reflections, H7i is a product of 6 reflections! Both are in W(E7) and have det = (-1)^8 = 1 and (-1)^6 = 1.
# Wait: H7i fixes a 1-dim space? Let's check fixed vectors of W7i and H7i!
import sympy as sp
print("Fixed space of W7:", sp.Matrix((W7i - I7).tolist()).nullspace())
print("Fixed space of H7:", sp.Matrix((H7i - I7).tolist()).nullspace())
# Note W7 has order 12, fixed space dim 1! Let's check if the fixed vector of H7 is a fundamental coweight omega_4 of E7!
C7inv = sp.Matrix(C7i.tolist()).inv()
print("Fixed vec of W7 in root coords:", sp.Matrix((W7i - I7).tolist()).nullspace())
print("Fixed vec of H7 in root coords:", sp.Matrix((H7i - I7).tolist()).nullspace())
# Let's check norm^2 of primitive fixed vec of W7 and H7!
def norm7(v): return int(np.array(v) @ C7i @ np.array(v))
vW7 = [1, 1, 2, 3, 2, 1, 0] # wait let's compute exact from nullspace
nsW7 = sp.Matrix((W7i - I7).tolist()).nullspace()[0]
nsH7 = sp.Matrix((H7i - I7).tolist()).nullspace()[0]
denW = sp.ilcm(*[sp.fraction(x)[1] for x in nsW7]); vW7 = [int(x * denW) for x in nsW7]; gW = sp.igcd(*vW7); vW7 = [x // gW for x in vW7]
denH = sp.ilcm(*[sp.fraction(x)[1] for x in nsH7]); vH7 = [int(x * denH) for x in nsH7]; gH = sp.igcd(*vH7); vH7 = [x // gH for x in vH7]
print("vW7:", vW7, "norm^2:", norm7(vW7))
print("vH7:", vH7, "norm^2:", norm7(vH7))

# Search for g7 mapping vW7 -> +-vH7 first (Greedy or BFS reducing norm/heights), then match W7->H7 in stabilizer!
# Even simpler: check C7i * vW7 and C7i * vH7 (weights)!
print("C7 * vW7:", (C7i @ np.array(vW7)).tolist())
print("C7 * vH7:", (C7i @ np.array(vH7)).tolist())
# Look! If vW7 and vH7 have the same norm^2, maybe they are in the same W(E7) orbit!
# Let's reduce vW7 and vH7 to the dominant chamber (C7 @ v >= 0)!
def to_dominant7(v):
    v = np.array(v, dtype=np.int64)
    word = []
    while True:
        w = C7i @ v
        neg = [k for k in range(7) if w[k] < 0]
        if not neg: break
        k = neg[0]
        v = S7i[k + 1] @ v
        word.append(k + 1)
    return v, word

domW7, wdomW7 = to_dominant7(vW7)
domH7, wdomH7 = to_dominant7(vH7)
print("domW7:", domW7.tolist(), "C7*domW7:", (C7i @ domW7).tolist(), "len:", len(wdomW7))
print("domH7:", domH7.tolist(), "C7*domH7:", (C7i @ domH7).tolist(), "len:", len(wdomH7))
if (domW7 != domH7).any():
    domH7_neg, wdomH7_neg = to_dominant7(-np.array(vH7))
    print("dom(-H7):", domH7_neg.tolist(), "C7*dom(-H7):", (C7i @ domH7_neg).tolist(), "len:", len(wdomH7_neg))

# A5: Delta2, Delta3
import re
txt10 = open(ROOT + "/Physics/Attach/Batch10/HubLessConjugateToTick.lean").read()
wordG = [int(x) for x in re.search(r'def wordG : List \(Fin 8\) :=\s*\[(.*?)\]', txt10, re.S).group(1).replace('\n', ' ').split(',')]
gMat = I8.copy()
for k in wordG: gMat = gMat @ S8_[k + 1]
assert (gMat @ W8 @ np.rint(np.linalg.inv(gMat)).astype(np.int64) == H8).all()

W15 = np.linalg.matrix_power(W8, 15); H15 = np.linalg.matrix_power(H8, 15)
W10 = np.linalg.matrix_power(W8, 10); H10 = np.linalg.matrix_power(H8, 10)
W6p = np.linalg.matrix_power(W8, 6);  H6p = np.linalg.matrix_power(H8, 6)
D2 = W15 @ H15 @ W15
d2_roots = [i for i in range(240) if (D2 == refl8(R[i])).all()]
print("A5 Delta2 root:", d2_roots, [R[i].tolist() for i in d2_roots])
D3 = W10 @ H10 @ W10
D3sq = D3 @ D3
ns_p1 = sp.Matrix((D3sq - I8).tolist()).nullspace()
ns_m1 = sp.Matrix((D3sq + I8).tolist()).nullspace()
def int_basis(ns):
    out = []
    for v in ns:
        den = sp.ilcm(*[sp.fraction(x)[1] for x in v])
        vi = [int(x * den) for x in v]
        g = sp.igcd(*vi)
        out.append([x // g for x in vi])
    return out
eb_p1 = int_basis(ns_p1); eb_m1 = int_basis(ns_m1)
eb = np.array(eb_p1 + eb_m1, dtype=np.int64).T
print("A5 Delta3^2 eigenbasis det:", int(round(np.linalg.det(eb.astype(float)))), "p1 len:", len(eb_p1), "m1 len:", len(eb_m1))

# A6: u0 and s (four orthogonal reflections)
# Reconstruct u0 via cyclic shifts as in run1863
facs8 = [("t", STH[8])] + [(k, S8_[k]) for k in reversed(ln9.OUT_ORDER_8)]
names8 = [n for n, _ in facs8]; fm8 = dict(facs8)
start8 = tuple(names8); seenb = {start8: I8}; dq = deque([start8]); u0 = None
target8 = list(reversed(names8))
while dq and u0 is None:
    st = dq.popleft(); u_ = seenb[st]
    nxt = [(st[1:] + (st[0],), fm8[st[0]] @ u_), ((st[-1],) + st[:-1], fm8[st[-1]] @ u_)]
    for i in range(8):
        if (fm8[st[i]] @ fm8[st[i + 1]] == fm8[st[i + 1]] @ fm8[st[i]]).all():
            l = list(st); l[i], l[i + 1] = l[i + 1], l[i]; nxt.append((tuple(l), u_))
    for ns, nu in nxt:
        if ns not in seenb:
            seenb[ns] = nu; dq.append(ns)
            if list(ns) == target8: u0 = nu; break
assert (u0 @ W8 @ u0 == np.linalg.matrix_power(W8, 29)).all()
assert (u0 @ u0 == I8).all()
print("A6 u0 found, involution:", (u0 @ u0 == I8).all())
# Also express u0 as a Weyl word if short, or just matrix!
# Check s = gMat @ u0 @ W8^3 (or -gMat @ u0 @ W8^3)
Y0 = gMat @ u0
for sgn in (1, -1):
    s_ = Y0 @ (sgn * np.linalg.matrix_power(W8, 3))
    if (s_ @ s_ == I8).all() and (s_ @ W8 @ s_ == np.rint(np.linalg.inv(H8)).astype(np.int64)).all():
        rev = [i for i in range(240) if (s_ @ R[i] == -R[i]).all()]
        orth = []
        for i in rev:
            if all(ip8(R[i], R[k]) == 0 for k in orth): orth.append(i)
        prod = I8.copy()
        for i in orth: prod = prod @ refl8(R[i])
        print(f"A6 s (sgn={sgn}): 4 orth roots:", [R[i].tolist() for i in orth], "prod==s:", (prod == s_).all())

# Save dump JSON for later use
dump = {
    "W63_root": R[w63_roots[0]].tolist(),
    "W7_4_8": W7_4_8.tolist(),
    "W6_3_8": W6_3_8.tolist(),
    "W7i": W7i.tolist(), "H7i": H7i.tolist(),
    "W6i": W6i.tolist(), "H6i": H6i.tolist(),
    "mats96": [m.tolist() for m in mats96], "actA96": actA96, "actB96": actB96, "centre96": centre96,
    "mats24": [m.tolist() for m in mats24], "actA24": actA24, "actB24": actB24,
    "D2_root": R[d2_roots[0]].tolist(),
    "D3sq_eb_p1": eb_p1, "D3sq_eb_m1": eb_m1,
    "u0": u0.tolist(),
}
json.dump(dump, open(D / "dump_partA.json", "w"))
print("Saved dump_partA.json")

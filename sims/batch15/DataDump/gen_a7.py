#!/usr/bin/env python3
"""Export exact data for A7 SevensTurnKeepsThree.lean and inspect the 81-root chiral set."""
import sys, json, collections
sys.dont_write_bytecode = True
ROOT = "<local-path>"
sys.path.insert(0, ROOT + "/sims/batch9")
import numpy as np
from fractions import Fraction as Fr
import lib_batch9 as ln9

R = np.array(ln9.ROOTS, dtype=np.int64)
C = ln9.C8.astype(np.int64)
I8 = np.eye(8, dtype=np.int64)
IDX = {tuple(int(v) for v in r): i for i, r in enumerate(R)}
NEG = [IDX[tuple(-int(v) for v in r)] for r in R]

def refl(r):
    r = np.asarray(r, dtype=np.int64)
    return I8 - np.outer(r, C @ r)

TH7 = np.array([2, 2, 3, 4, 3, 2, 1, 0], dtype=np.int64)
STH7 = refl(TH7)
S = {k: refl(I8[k - 1]) for k in range(1, 9)}
OUTW7 = [4, 2, 3, 5, 1, 6, 7, 0]

W7 = I8.copy()
for k in OUTW7:
    W7 = (STH7 if k == 0 else S[k]) @ W7

W = ln9.W_MAT.astype(np.int64)
def mpow(M, k):
    o = I8.copy()
    for _ in range(k): o = M @ o
    return o
W5 = mpow(W, 5)
def perm(M): return [IDX[tuple(int(v) for v in (M @ r))] for r in R]

# Orbits of <W7, W5> (without SM closure, Wait: in WhatBreaksTheClockOfFive, W7_and_W5 raw had 11 blocks = same!)
pW7 = perm(W7)
pW5 = perm(W5)
par = list(range(240))
def find(x):
    while par[x] != x: par[x] = par[par[x]]; x = par[x]
    return x
for pp in (pW7, pW5):
    for i in range(240):
        a, b = find(i), find(pp[i])
        if a != b: par[a] = b
bl = collections.defaultdict(list)
for i in range(240): bl[find(i)].append(i)
orbs = list(bl.values())
print("Orbits of <W7, W5>:", len(orbs), sorted([len(o) for o in orbs]))
LA = ln9.RA['labels']
for oi, o in enumerate(orbs):
    neg_o = sorted(NEG[x] for x in o)
    is_self = (neg_o == sorted(o))
    ks = collections.Counter(LA[x]['kind'] for x in o)
    print(f"  orb {oi:2}: size={len(o):2}, self={is_self}, kinds={dict(ks)}")

# Find the exact 81-root chiral set with Q:18, u^c:9, d^c:9, L:6, e^c:3
o48s = [o for o in orbs if len(o) == 48]
o30s = [o for o in orbs if len(o) == 30]
o3s = [o for o in orbs if len(o) == 3]
found = []
for a in o48s:
    for b in o30s:
        for c in o3s:
            s = a + b + c
            ks = collections.Counter(LA[x]['kind'] for x in s)
            nQ = ks.get('Q', 0) - ks.get('Qbar', 0)
            nuc = ks.get('u^c', 0) - ks.get('ubar(u)', 0)
            ndc = ks.get('d^c', 0) - ks.get('dbar', 0)
            nL = ks.get('L', 0) - ks.get('Lbar', 0)
            nec = ks.get('e^c', 0) - ks.get('ebar', 0)
            if (nQ, nuc, ndc, nL, nec) == (18, 9, 9, 6, 3):
                found.append((s, ks))
print("Found 81-root sets with net (18,9,9,6,3):", len(found))
for idx_f, (s, ks) in enumerate(found):
    print(f"  match {idx_f}: {dict(ks)}")
    # Check W7 invariance alone and <W7, W5> invariance!
    s_set = set(s)
    print("   W7 invariant:", all(pW7[x] in s_set for x in s))
    # Find non-10 image under W7
    non10 = [x for x in s if LA[x]['kind'] in ('Q', 'u^c', 'e^c') and LA[pW7[x]]['kind'] not in ('Q', 'u^c', 'e^c', 'X', 'Xbar')]
    # Even simpler: check roots in 'Q' (ten) sent outside all tens ('Q', 'u^c', 'e^c', 'Qbar', 'u^cbar', 'e^cbar')!
    ten_kinds = {'Q', 'u^c', 'e^c', 'Qbar', 'u^cbar', 'e^cbar'}
    out10 = [(x, LA[x]['kind'], LA[pW7[x]]['kind']) for x in range(240) if LA[x]['kind'] in ten_kinds and LA[pW7[x]]['kind'] not in ten_kinds]
    print("   ten roots sent outside 10-kinds by W7:", len(out10), "sample:", out10[:3])

data = {
    "W7": W7.tolist(),
    "roots81": [R[x].tolist() for x in found[0][0]],
    "roots81_idx": found[0][0],
    "roots81_kinds": dict(found[0][1]),
}
json.dump(data, open(ROOT + "/sims/batch15/DataDump/a7_data.json", "w"), indent=1)

"""Verify exact E12/E10 coordinates, P2 hop signs, P4, P5, P5b, P6, P7 details."""
import sys, json
from pathlib import Path
from collections import Counter
import numpy as np
sys.path.insert(0, ".")
from physics import e8, tick, labels

C8 = np.array(e8.CARTAN, dtype=int)
TH = np.array(e8.THETA, dtype=int)
R = np.array(e8.ROOTS, dtype=int)

def cartan_En(n):
    C = np.zeros((n, n), dtype=int)
    C[:8, :8] = C8
    for i in range(8, n):
        C[i, i] = 2
        prev = 7 if i == 8 else i - 1
        C[i, prev] = -1
        C[prev, i] = -1
    return C

# P1 & P2: n_1..n_4 in Batch 26 SpaceTimeNullLinks.lean:
# Remember n_k = delta + alpha_10 + ... + alpha_{9+k}? Wait check!
# delta = (TH, 1, 0, 0, 0) in E12!
# If n_1 = delta (i.e. e_8 + theta), n_2 = delta + e_9, n_3 = delta + e_9 + e_10, n_4 = delta + e_9 + e_10 + e_11?
# Let's check inner products of n_1..n_4 in C12!
C12 = cartan_En(12)
delta = np.array(list(e8.THETA) + [1, 0, 0, 0], dtype=int)
n1 = delta.copy()
n2 = delta.copy(); n2[9] = 1
n3 = n2.copy(); n3[10] = 1
n4 = n3.copy(); n4[11] = 1
Nmat = np.array([n1, n2, n3, n4])
print("P1 N_links @ C12 @ N_links.T (using n_k = delta + e9..e_{8+k}):\n", Nmat @ C12 @ Nmat.T)
# Wait! What if n_1 = delta + alpha_10? Check SpaceTimeNullLinks / NullLinks!
# Let's print C12[i,j] pairs with n1..n4 where <n_i, n_i> = 0!

# Check P5: four mutually perpendicular E8 roots a_1..a_4!
# Since (a_i, n_i) must be roots (<v_i, v_i> = 2, so OK since <a_i,a_i>=2 and <n_i,n_i>=0!)
# and <(a_i, n_i), (a_j, n_j)> = <a_i, a_j> + <n_i, n_j> = 0 + <n_i, n_j> = -1!!
# WAIT: above Nmat gave <n_i, n_j> = -1 ONLY for adjacent, or all?! Let us see output!

# Check P5b in run1954:
# Check E10 four roots pairwise -1! We need a, b, c in R with <(a,0),(b,0)>=-1, <(a,0),(c,n_1)>=-1, <(a,0),(c,3n_2)>=-1 etc.!
# Wait: <(a, 0), (c, n_1)> = <a, c> = -1; <(b, 0), (c, n_1)> = <b, c> = -1;
# Wait what is <(c, n_1), (c, 3 n_2)> in E10?!
# <c, c> + 3 <n_1, n_2> = 2 + 3 * (-1) = -1!! AND <(c, 3 n_2), (c, 3 n_2)> = 2 + 9 * 0 = 2!!
# OMG!! So ANY 3 roots a, b, c in E8 with <a, b> = <a, c> = <b, c> = -1 (i.e. a + b + c = 0!) ALREADY gives
# (a, 0), (b, 0), (c, n_1), (c, 3 n_2) in E10 if <n_1, n_1> = <n_2, n_2> = 0 and <n_1, n_2> = -1!!
print("Check any triangle a+b+c=0 in E8:")
a0 = R[0]
for b0 in R:
    if int(a0 @ C8 @ b0) == -1:
        c0 = -(a0 + b0)
        if int(c0 @ C8 @ c0) == 2:
            print("  E8 closed triple a, b, c:", a0.tolist(), b0.tolist(), c0.tolist())
            break

# P6: kinds in perpendicular fours of E8 roots
R120 = []
seen = set()
for r in R:
    t = tuple(r.tolist())
    if t not in seen and tuple((-r).tolist()) not in seen:
        R120.append(r); seen.add(t)
R120 = np.array(R120, dtype=int)
orth120 = (R120 @ C8 @ R120.T == 0)
np.fill_diagonal(orth120, False)
kind120 = [labels.tick_frame_label(r).kind for r in R120]
gen120 = [labels.tick_frame_label(r).generation for r in R120]
# Wait: ignore sign? Better: keep signed 240 for tickKind pairs!
adj0 = (R @ C8 @ R.T == 0)
np.fill_diagonal(adj0, False)
kind240 = [labels.tick_frame_label(r).kind for r in R]
gen240 = [labels.tick_frame_label(r).generation for r in R]

same_kind_quads = Counter()
for kname in set(kind240):
    idxs = [i for i, k in enumerate(kind240) if k == kname]
    cnt = 0
    for ii in range(len(idxs)):
        i = idxs[ii]
        for jj in range(ii+1, len(idxs)):
            j = idxs[jj]
            if not adj0[i, j]: continue
            for kk in range(jj+1, len(idxs)):
                k = idxs[kk]
                if not (adj0[i, k] and adj0[j, k]): continue
                for ll in range(kk+1, len(idxs)):
                    l = idxs[ll]
                    if adj0[i, l] and adj0[j, l] and adj0[k, l]:
                        cnt += 1
    if cnt > 0:
        same_kind_quads[kname] = cnt
print("P6 monochromatic orthogonal quads by kind:", dict(same_kind_quads))

# Check 4-element sets where all 4 have the same kind or check what 'the four generations of a kind are ever perpendicular'!
# For a fixed fermion state (say e^c on 4 gen places, or u^c on same colour and 4 gen places, etc.):
# Check overlap of bits <W^t a, b> vs R @ C @ R.T on the 4 generations of a kind!
print("e^c / eBar roots:", [(i, labels.tick_frame_label(R[i]).generation) for i in range(240) if kind240[i] in ('e^c', 'eBar')])

# P7: 4 roots pairwise -1 in E12: check 24 orderings s_{v_p0} s_{v_p1} s_{v_p2} s_{v_p3} on the 4-dim span!
# Remember on the 4-dim span of v_0..v_3 with Gram matrix G = 3 I - J, reflection s_i(v_j) = v_j - <v_j, v_i> v_i!
G4 = 3 * np.eye(4, dtype=int) - np.ones((4, 4), dtype=int)
S4 = []
for i in range(4):
    M = np.eye(4, dtype=int)
    M[:, i] = -np.eye(4, dtype=int)[i] # wait: s_i(v_j) = v_j - G[i,j] v_i -> col j becomes e_j - G[i,j] e_i!
    M = np.eye(4, dtype=int)
    M[i, :] -= G4[i, :]
    S4.append(M)
import itertools
cps = {}
for perm in itertools.permutations(range(4)):
    P = np.eye(4, dtype=int)
    for idx in perm:
        P = S4[idx] @ P
    cp = tuple(np.round(np.poly(P)).astype(int).tolist())
    cps.setdefault(cp, []).append(perm)
print("P7 distinct charpolys among 24 orderings:", {k: len(v) for k, v in cps.items()})
P0 = S4[3] @ S4[2] @ S4[1] @ S4[0]
eigvals = np.linalg.eigvals(P0.astype(float))
print("P7 eigenvalues of s_3 s_2 s_1 s_0:", sorted([abs(z) for z in eigvals], reverse=True))
lam_max = max(z.real for z in eigvals if abs(z.imag) < 1e-8)
print("P7 max real eig:", lam_max, "lam + 1/lam:", lam_max + 1/lam_max, "(7 + 3 sqrt(13))/2:", (7 + 3*13**0.5)/2)

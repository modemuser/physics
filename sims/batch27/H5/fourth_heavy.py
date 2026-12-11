"""H5 (TheFourthIsHeavy): 4th generation Z pairing, C_3 & C_4 action, and H4 evaluation on gen 4.

Uses src/python/physics/ and sims/run1937/results.json; cached PDG values in sims/run1926/pdg/ as GUIDE only.
Predictions were written BEFORE this script in sims/batch27/H5/lab_notes.md.
"""
import os, sys, json
from fractions import Fraction as Fr
from collections import Counter, defaultdict

ROOT = os.path.dirname(os.path.dirname(os.path.dirname(os.path.dirname(os.path.abspath(__file__)))))
sys.path.insert(0, ROOT)
import numpy as np
from physics import e8, tick, labels
from physics.e8 import ROOTS, CARTAN, S, act

gN = np.array(json.load(open(os.path.join(ROOT, 'sims/run1937/results.json')))['gN_matrix'], dtype=np.int64)
Ci = np.array(e8.exact_inverse(CARTAN.tolist()), dtype=object)
gNi = np.array([[int(x) for x in row] for row in Ci.dot(gN.T.astype(object)).dot(CARTAN.astype(object))], dtype=np.int64)

TL = {r: labels.tick_frame_label(r) for r in ROOTS}
OL = {r: labels.old_label(r) for r in ROOTS}
P = tick.turn_of_three()
C4 = tick.turn_of_four()
TH = tick._THETA_ROW

def pair(a, v):
    return sum(Fr(int(a[i])) * int(CARTAN[i][j]) * Fr(v[j]) for i in range(8) for j in range(8))

def gram(u, v):
    return sum(Fr(u[i]) * int(CARTAN[i][j]) * Fr(v[j]) for i in range(8) for j in range(8))

# Z direction: z = t_3 - (3/8)(t_3 + Y) = (5/8) t_3 - (3/8) Y = (5/8) t_3 - (3/8)*(-b/6)?
# Wait check exact sign from physics.labels: Y = pair(r, yv) = -pair(r, b)/6 or +pair(r, b)/6?
c = labels.CS5
t3 = tuple(Fr(c[3][i] - c[4][i], 10) for i in range(8))
yv = tuple(sum(Fr(labels.X5[k] * c[k][i], 30) for k in range(5)) for i in range(8))
b = tick.day_vector()
assert all(pair(a, t3) == TL[a].T3 and pair(a, yv) == TL[a].Y for a in ROOTS)
b_sign = +1 if all(yv[i] == Fr(int(b[i]), 6) for i in range(8)) else -1
print(f"yv == ({b_sign}) * b/6, b = {tuple(int(x) for x in b)}")
s2 = Fr(3, 8)
qv = tuple(t3[i] + yv[i] for i in range(8))
zv = tuple(t3[i] - s2 * qv[i] for i in range(8))
print(f"|z|^2 = {gram(zv, zv)}, <z, q> = {gram(zv, qv)}, |t3|^2/|q|^2 = {gram(t3, t3) / gram(qv, qv)}")

# Check all 4 generations' neutrinos and electrons
print("\n=== ALL 4 GENERATIONS NEUTRINOS & ELECTRONS WITH Z ===")
for g in (1, 2, 3, 4):
    nus = [r for r in ROOTS if OL[act(gN, r)].kind == 'nu' and OL[act(gN, r)].generation == g]
    es  = [r for r in ROOTS if OL[act(gN, r)].kind == 'e'  and OL[act(gN, r)].generation == g]
    assert len(nus) == 1 and len(es) == 1
    nu, el = nus[0], es[0]
    print(f"  gen {g}: place(nu)={TL[nu].generation}, <nu, z> = {pair(nu, zv)}, <e, z> = {pair(el, zv)}, Q(nu)={TL[nu].charge}, Q(e)={TL[el].charge}")

# Neutral doublet members in tick's frame
ndoub = [r for r in ROOTS if TL[r].colour == '1' and abs(TL[r].T3) == Fr(1, 2) and TL[r].charge == 0]
print(f"  Neutral weak doublets in tick's frame: count={len(ndoub)}, |z-pairings|={dict(Counter(str(pair(r, zv)) for r in ndoub))}")

# What sets generation 4 apart: turn of three (P) and turn of four (C4)
fixP = [r for r in ROOTS if act(P, r) == r]
print(f"\n=== TURN OF THREE (P) INVARIANT ROOTS ({len(fixP)} of 240) ===")
by_gen = Counter((OL[r].kind, OL[r].generation) for r in ROOTS if act(P, r) == r)
print("  Fixed roots by (old kind, old gen):", dict(sorted(by_gen.items())))
gen4_all = [r for r in ROOTS if OL[r].generation in (4, -4)]
print(f"  ALL 32 gen +/-4 roots fixed by P root-by-root: {all(act(P, r) == r for r in gen4_all)} (count={len(gen4_all)})")

# In tick's frame, P_tick = gN^{-1} P gN on e^c places {0,1,2,3,4} -> {1,2,3,4,X}
PLACE = {0: 1, 1: 2, 2: 3, 3: 4, 4: 'X'}
P_tick = gNi @ P @ gN
perm_P = {}
for r in ROOTS:
    if TL[r].kind == 'e^c':
        perm_P[PLACE[TL[r].generation[1]]] = PLACE[TL[act(P_tick, r)].generation[1]]
print("  P_tick permutation on places:", perm_P)

# C4 level steps by generation (old labels)
C4_tick = gNi @ C4 @ gN
perm_C4 = {}
for r in ROOTS:
    if TL[r].kind == 'e^c':
        perm_C4[PLACE[TL[r].generation[1]]] = PLACE[TL[act(C4_tick, r)].generation[1]]
print("  C4_tick permutation on places:", perm_C4)

lev_steps = defaultdict(Counter)
for r in ROOTS:
    g_src = OL[r].generation
    if g_src is None or g_src <= 0:
        continue
    y = np.array(r, dtype=np.int64)
    y2 = S[8] @ (S[7] @ y)
    step = int(TH @ y2)
    g_dst = OL[act(C4, r)].generation
    lev_steps[(g_src, g_dst)][step] += 1
print("  C4 level steps by (src_gen -> dst_gen):", {k: dict(v) for k, v in sorted(lev_steps.items())})

# Compare best H4 candidate (ii-b) on neutrinos (and e) for generation 4 vs 1,2,3
from sims.batch27.H4.many_days import joins_by_kind, day_ripple_integral
print("\n=== H4 CANDIDATE (ii-b) RIPPLE MATRIX FOR NU & E (CHECKING 4th GEN) ===")
for kind in ('e', 'nu'):
    tab = joins_by_kind[kind]
    Cflt = np.zeros((4, 4))
    for i in range(1, 5):
        for j in range(1, 5):
            if i == j: continue
            Cflt[i-1, j-1] = float(next(iter({day_ripple_integral(t[2]) for t in tab[(i, j)]})))
    print(f"  {kind} C matrix:\n{Cflt}")
    # Check PDG bound: M_Z / 2 ~ 45.594 GeV vs nubar < 0.45 eV => factor > 1.013e11
    sv1 = np.sort(np.linalg.svd(np.exp(Cflt) - np.eye(4)*np.exp(0), compute_uv=False))
    print(f"  {kind} exp(C_ij) at kappa*n = 1/2 (a=1): singular values = {[round(x, 4) for x in sv1]}, max/min = {sv1[-1]/sv1[0]:.4f}")

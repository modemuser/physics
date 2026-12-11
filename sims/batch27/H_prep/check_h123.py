"""Verify exact H1, H2, H3 root structure and P6 single-colour d^c check."""
import sys
from collections import Counter
from fractions import Fraction
import numpy as np
sys.path.insert(0, ".")
from physics import e8, tick, labels

C8 = np.array(e8.CARTAN, dtype=int)
R = np.array(e8.ROOTS, dtype=int)
W8 = np.array(tick.tick_matrix(), dtype=int)
Wt = [np.linalg.matrix_power(W8, t) for t in range(30)]
WR = np.array([R @ wt.T for wt in Wt], dtype=int)
lbls = [labels.tick_frame_label(r) for r in R]
root_map = {tuple(r.tolist()): i for i, r in enumerate(R)}

print("=== Label kinds ===")
print(Counter(l.kind for l in lbls))

print("\n=== H1: colourless |Y|=1/2 ===")
higgs_all = [(i, R[i], lbls[i]) for i in range(240)
             if lbls[i].colour == '1' and abs(lbls[i].Y) == Fraction(1, 2)]
print("count:", len(higgs_all))
print("by (kind, charge):", Counter((l.kind, l.charge) for _, _, l in higgs_all))
print("by generation:", Counter(l.generation for _, _, l in higgs_all))

neutral_h = [(i, r, l) for i, r, l in higgs_all if l.charge == 0]
print("neutral Q=0 count:", len(neutral_h))
print("neutral generations:", Counter(l.generation for _, _, l in neutral_h))

# Check which places neutral Higgs connects! Look at lbls[i].T3, places?
for i, r, l in neutral_h:
    M_diag = [int(r @ C8 @ r2) for r2 in [R[i]]]
    # check ring (orbit under W8^3? or W8^1?) and bits
    bits = [int(WR[t, i] @ C8 @ R[i]) for t in range(30)] # wait! bit is <W^t theta, r>? Let's use src/python/physics/tick!
    pass

from physics import tick as tickmod
TH = np.array(e8.THETA, dtype=int)
P1, P2, P3, P5 = [np.array(P, dtype=int) for P in tickmod.three_clocks()]
y5 = R @ P5.T  # wait check sign of y5!
# Let's check orbit under W8 and orbit under W8^3 (or P1, P2, P3):
def orbit_len(idx):
    seen = set()
    cur = R[idx].copy()
    for step in range(1, 40):
        t = tuple(cur.tolist())
        if t in seen:
            return step - 1
        seen.add(t)
        cur = W8 @ cur
    return -1

# Print all 20 neutral_h details
print("20 neutral Higgs details:")
# Find place weights using tick.py
for idx, r, l in neutral_h:
    # check y5: in labels.py how does labels compute place pair?
    nonzero_bits = sum(1 for t in range(30) if int((WR[t, idx] @ C8 @ TH)) != 0)
    print(f"  idx={idx:3d} kind={l.kind:4s} Y={str(l.Y):4s} gen={l.generation} orb={orbit_len(idx)}")

print("\n=== H2: All triples a + b + h = 0 for a in fermion, h in neutral_h ===")
for kind_L in ['L', 'Lbar', 'Q', 'Qbar']:
    for kind_R in ['e^c', 'ebar', 'd^c', 'dbar', 'u^c', 'ubar', 'nu^c', 'nubar', 'nu^cSinglet', 'eC', 'dC', 'uC']:
        triples = []
        for i, a in enumerate(R):
            if lbls[i].kind != kind_L: continue
            for hi, h, hl in neutral_h:
                b = -(a + h)
                bt = tuple(b.tolist())
                if bt in root_map:
                    j = root_map[bt]
                    if lbls[j].kind == kind_R:
                        triples.append((lbls[i].generation, lbls[j].generation, hl.generation, lbls[i].charge, lbls[j].charge))
        if triples:
            print(f"  {kind_L} + {kind_R} + H0 = 0: {len(triples)} triples, gens sample:", [(x[0], x[1], x[2]) for x in triples[:6]])
            # check distinct generation pairs (gL, gR)!
            gen_pairs = Counter((x[0], x[1]) for x in triples)
            print("    gen_pairs:", dict(gen_pairs))

print("\n=== H3: Check ALL (L, R) same-gen pairs under +R, -R, charge ===")
for kL, kR, name in [('L', 'e^c', 'e'), ('Q', 'd^c', 'd'), ('Q', 'u^c', 'u'), ('L', 'nu^c', 'nu')]:
    by_pair_M = Counter()
    for i, a in enumerate(R):
        if lbls[i].kind != kL: continue
        for j, b in enumerate(R):
            if lbls[j].kind != kR: continue
            if lbls[i].generation == lbls[j].generation:
                m_seq = tuple(sorted(Counter(int(WR[t, i] @ C8 @ b) for t in range(30)).items()))
                m_neg = tuple(sorted(Counter(int(WR[t, i] @ C8 @ (-b)) for t in range(30)).items()))
                by_pair_M[(lbls[i].generation, lbls[i].charge, lbls[j].charge, m_seq, m_neg)] += 1
    print(f"  {name} ({kL}, {kR}) same-gen:")
    for k, cnt in sorted(by_pair_M.items()):
        print("   ", k, "x", cnt)

print("\n=== P6 check: single-colour d^c vs all quarks/leptons ===")
for k in ['L', 'Q', 'u^c', 'd^c', 'e^c', 'nu^c']:
    for col in sorted(set(l.colour for l in lbls if l.kind == k)):
        for q in sorted(set(l.charge for l in lbls if l.kind == k)):
            pts = [R[i] for i in range(240) if lbls[i].kind == k and lbls[i].colour == col and lbls[i].charge == q]
            if not pts: continue
            # check orthogonal lines!
            lines = []
            seen_l = set()
            for p in pts:
                tp = tuple(p.tolist())
                tn = tuple((-p).tolist())
                if tp not in seen_l and tn not in seen_l:
                    lines.append(p)
                    seen_l.add(tp)
            # check max mutually orth size!
            Y = np.array(lines, dtype=int)
            orth = (Y @ C8 @ Y.T == 0)
            has4 = False
            for a in range(len(lines)):
                for b in range(a+1, len(lines)):
                    if not orth[a,b]: continue
                    for c in range(b+1, len(lines)):
                        if not (orth[a,c] and orth[b,c]): continue
                        for d in range(c+1, len(lines)):
                            if orth[a,d] and orth[b,d] and orth[c,d]:
                                has4 = True
            print(f"  kind={k:4s} col={col:3s} q={str(q):4s} n_pts={len(pts)} n_lines={len(lines)} has_orth4={has4}")

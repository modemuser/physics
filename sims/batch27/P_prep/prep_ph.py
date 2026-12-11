"""Inspect run1954 details (P5b, P7) and Part H (H1-H3) exact roots & tables."""
import sys, json
from pathlib import Path
from collections import Counter
import numpy as np
sys.path.insert(0, ".")
from physics import e8, tick, labels

C8 = np.array(e8.CARTAN, dtype=int)
TH = np.array(e8.THETA, dtype=int)
R = np.array(e8.ROOTS, dtype=int)
W8 = np.array(tick.tick_matrix(), dtype=int)
Wt = [np.linalg.matrix_power(W8, t) for t in range(30)]
WR = np.array([R @ wt.T for wt in Wt], dtype=int)

# 1. Inspect sims/run1954/results.json for P5b and P7 and P8
d1954 = json.loads(Path("sims/run1954/results.json").read_text())
for k in ['item1_nine', 'item1_E12_triples', 'item1_E12_pairs', 'item2_table', 'item3_triple', 'item4', 'item5']:
    v = d1954.get(k)
    print(f"run1954[{k}]:", str(v)[:350])

# 2. Check sims/run1914 if present for P6!
for p in sorted(Path("sims").glob("run1914*")):
    print("found:", p)

# 3. H1: colourless weak doublets |Y|=1/2
lbls = [labels.tick_frame_label(r) for r in R]
from fractions import Fraction
higgs_all = [(i, R[i], lbls[i]) for i in range(240)
             if lbls[i].colour == '1' and abs(lbls[i].Y) == Fraction(1, 2)]
print(f"\nH1 colourless |Y|=1/2 count: {len(higgs_all)}")
print("  kinds:", Counter(l.kind for _, _, l in higgs_all))
print("  charges:", Counter(l.charge for _, _, l in higgs_all))
print("  generations:", Counter(l.generation for _, _, l in higgs_all))
neutral_h = [(i, r, l) for i, r, l in higgs_all if l.charge == 0]
print(f"  neutral (Q=0) count: {len(neutral_h)}")
# Check which generations/places! In src/python/physics/labels.py generation is either '1'..'4' or pair (p1, p2) for bosons/X/etc.!
twelve = [(i, r, l) for i, r, l in neutral_h
          if isinstance(l.generation, tuple) and l.generation[0] == '2'
          and isinstance(l.generation[1], tuple) and l.generation[1][0] in (0,1,2,3) and l.generation[1][1] in (0,1,2,3)]
print("  H1 neutral gen in 4 gen places? Wait sample generations:", [l.generation for _, _, l in neutral_h[:10]])

# H2: a + b + h = 0 for neutral Higgs h between Left and Right partners!
# Remember L, Q have T3=+/-1/2 (doublets) and e^c, d^c, u^c, nu^c have T3=0 (singlets)!
#Wait: for Q = +2/3 (u_L + u^c -> charge sum 0 -> u_L is Q with T3=+1/2, charge=+2/3; u_Rbar is u^c with charge=-2/3, so L + Rbar + H0 = 0!)
root_map = {tuple(r.tolist()): i for i, r in enumerate(R)}
for kind_L, kind_R, name in [('L', 'e^c', 'e'), ('Q', 'd^c', 'd'), ('Q', 'u^c', 'u'), ('L', 'nu^c', 'nu')]:
    # filter exact charge matching so Q_L + R_bar + H0 = 0!
    links = []
    for i, a in enumerate(R):
        if lbls[i].kind != kind_L:
            continue
        for j, b in enumerate(R):
            if lbls[j].kind != kind_R:
                continue
            h_vec = tuple((-(a + b)).tolist())
            if h_vec in root_map:
                hi = root_map[h_vec]
                if lbls[hi].colour == '1' and lbls[hi].charge == 0 and abs(lbls[hi].Y) == Fraction(1, 2):
                    links.append((lbls[i].generation, lbls[j].generation, lbls[hi].generation, i, j, hi))
    print(f"H2 kind {name} ({kind_L} + {kind_R} + H0 = 0): {len(links)} triples; sample:", [(x[0], x[1], x[2]) for x in links[:6]])

# H3: meeting sequence <W^t a, b> = M_t(L, R)!
# Wait: for each place g in gens, find L and R in same generation? Wait e, d, u have R or Rbar: check sign!
for kind_L, kind_R, target_q_sum, name in [('L', 'e^c', 0, 'e'), ('Q', 'd^c', 0, 'd'), ('Q', 'u^c', 0, 'u')]:
    # pair same generation (1,1), (2,2), (3,3), (4,4) with opposite electric charge (so a+b is Q=0 or M_t(a, -b))!
    # Wait: test both M_t(a, b) and M_t(a, -b) for same generation!
    for idx_i in range(240):
        li = lbls[idx_i]
        if li.kind != kind_L: continue
        for idx_j in range(240):
            lj = lbls[idx_j]
            if lj.kind != kind_R: continue
            if li.generation[1] == lj.generation[1] and li.charge + lj.charge == 0:
                seq = [int(WR[t, idx_i] @ C8 @ R[idx_j]) for t in range(30)]
                seq_neg = [-x for x in seq]
                if li.generation[1] in (0, 1, 2, 4):
                    pass
    seqs = set()
    for idx_i in range(240):
        li = lbls[idx_i]
        if li.kind != kind_L: continue
        for idx_j in range(240):
            lj = lbls[idx_j]
            if lj.kind != kind_R: continue
            if li.generation == lj.generation and li.charge + lj.charge == 0:
                seq = tuple(sorted(Counter(int(WR[t, idx_i] @ C8 @ R[idx_j]) for t in range(30)).items()))
                seqs.add(seq)
    print(f"H3 {name} same-gen (qL+qR=0) M_t(L, Rc) Counter:", seqs)

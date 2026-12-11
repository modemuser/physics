"""B2: The E8 part of a body (full E12 squared length of V = sum_{i=0}^3 (alpha_i + f_i n_i))."""
import sys
import os
sys.dont_write_bytecode = True
HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, os.path.dirname(HERE))

import itertools
from collections import Counter, defaultdict
from common import ROOTS, TL, OL, BVEC, places
from physics import e8, tick, spacetime, frame
import numpy as np
from physics.e8 import S, I8, act, inner

print("=== B2: The E8 part of a body ===")
LINKS = spacetime.null_links(12)
gens = [S[7], S[8], S[0]]
seen_mats = {tuple(I8.flatten()): I8}
frontier = [I8]
while frontier:
    new = []
    for M in frontier:
        for G in gens:
            P = G @ M
            k = tuple(P.flatten())
            if k not in seen_mats:
                seen_mats[k] = P
                new.append(P)
    frontier = new
turns4 = [M for M in seen_mats.values() if not (M == I8).all() and not (M @ M == I8).all() and (np.linalg.matrix_power(M, 4) == I8).all()]
assert len(turns4) == 6
C4_std = tick.turn_of_four()

# Verify single frame alpha + f n_i in E12 has squared length 2
for r in ROOTS[:10]:
    f = inner(r, BVEC)
    v12 = [r[k] if k < 8 else 0 for k in range(12)]
    v12 = [v12[k] + f * LINKS[0][k] for k in range(12)]
    assert spacetime.form(12, v12, v12) == 2

by_turn = defaultdict(Counter)
all_records = []
for r in ROOTS:
    # Use standard C4 = turn_of_four() first, and compare across all 6 turns!
    vals_per_turn = set()
    for idx, M in enumerate(turns4):
        cur = r
        alphas = []
        fs = []
        for _ in range(4):
            alphas.append(cur)
            fs.append(inner(cur, BVEC))
            cur = act(M, cur)
        sum_a = tuple(sum(a[k] for a in alphas) for k in range(8))
        e8_sq = inner(sum_a, sum_a)
        v_links = frame.on_links(fs)
        link_sq = int(spacetime.form(12, v_links, v_links))
        V12 = tuple((sum_a[k] if k < 8 else 0) + v_links[k] for k in range(12))
        tot_sq = int(spacetime.form(12, V12, V12))
        assert tot_sq == e8_sq + link_sq
        vals_per_turn.add((e8_sq, link_sq, tot_sq, sum(fs)))
        if (M == C4_std).all():
            std_rec = (e8_sq, link_sq, tot_sq, sum(fs))
    # Check whether all 6 turns give the same (e8_sq, link_sq, tot_sq)
    by_turn[len(vals_per_turn)][TL[r].kind] += 1
    all_records.append((r, std_rec, vals_per_turn))

print("Do all 6 turns of four give the SAME (e8_sq, link_sq, tot_sq)?")
print("  Number of distinct (e8_sq, link_sq, tot_sq) across 6 turns per root:", dict(by_turn))

print("\n-- Spectrum of (E8_part, link_part, total_E12 = E8 + link) for standard C4 across all 240 roots --")
sig_counts = Counter(rec[1] for rec in all_records)
for (e8sq, lsq, totsq, T), cnt in sorted(sig_counts.items()):
    t_str = "TIME-LIKE" if totsq < 0 else "NULL" if totsq == 0 else "SPACE-LIKE"
    print(f"  E8={e8sq:2d}  links={lsq:4d}  E12_tot={totsq:4d} ({t_str:10s})  T={T:4d} : {cnt:3d} roots")

print("\n-- Summary of signs of E12_tot vs link_sq --")
print("  Total time-like in link_sq (<0):", sum(1 for _, rec, _ in all_records if rec[1] < 0))
print("  Total time-like in E12_tot (<0):", sum(1 for _, rec, _ in all_records if rec[2] < 0))
print("  Total null in E12_tot (==0):     ", sum(1 for _, rec, _ in all_records if rec[2] == 0))
print("  Total space-like in E12_tot (>0):", sum(1 for _, rec, _ in all_records if rec[2] > 0))

print("\n-- By raw OL kind (checking whether E8_sq separates copies/kinds) --")
by_ol = defaultdict(set)
for r, rec, _ in all_records:
    lab = OL[r]
    by_ol[(lab.kind, lab.generation)].add(rec[:3])
for k in ["e", "e^c", "nu", "nu^c", "u", "u^c", "d", "d^c"]:
    print(f"  OL {k:4s}:", {g: sorted(by_ol[(k, g)]) for g in (1, 2, 3, 4)})

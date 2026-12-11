"""B1: Every body of four days (all 240 roots, all 6 turns of four, all 256 orders' induced turns)."""
import sys
import os
sys.dont_write_bytecode = True
HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, os.path.dirname(HERE))

import itertools
from fractions import Fraction as Fr
from collections import Counter, defaultdict
import numpy as np
from common import (
    ROOTS, TL, OLD, OL, BVEC, GN_MAT, inv_mat_int, places, load_pdg_guide
)
from physics import e8, tick, frame
from physics.e8 import S, I8, act, inner

print("=== B1: Every body of four days ===")

# 1. Enumerate all 6 elements of order 4 in W(A_3) = <s7, s8, s0> (S_4)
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
assert len(seen_mats) == 24

turns4 = []
for M in seen_mats.values():
    if not (M == I8).all() and not (M @ M == I8).all() and (np.linalg.matrix_power(M, 4) == I8).all():
        turns4.append(M)
assert len(turns4) == 6
print(f"Found {len(turns4)} turns of four (order 4 elements) in W(A3) = <s7, s8, s0>.")
C4_std = tick.turn_of_four()

words3 = [p for p in itertools.permutations((7, 8, 0))]
w3_mats = set(tuple(e8.word(p).flatten()) for p in words3)
print(f"Distinct matrices among the 6 permutations of (7, 8, 0): {len(w3_mats)} (s7 and s0 commute; 2 other 4-cycles are longer words).")

# 2. Compute for every root and every one of the 6 turns of four
split_counts = Counter()
std_m2_by_root = {}
all_turns_m2 = defaultdict(list)

for r in ROOTS:
    per_turn = set()
    for tidx, M in enumerate(turns4):
        cur = r
        frs = []
        for _ in range(4):
            frs.append(inner(cur, BVEC))
            cur = act(M, cur)
        T = sum(frs)
        spread = Fr(sum((Fr(f) - Fr(T, 4)) ** 2 for f in frs))
        m2 = T * T - sum(f * f for f in frs)
        assert m2 == frame.interval(frs) * (-1)
        rec = (tuple(sorted(frs)), T, spread, m2)
        per_turn.add(rec)
        all_turns_m2[r].append(rec)
        if (M == C4_std).all():
            std_m2_by_root[r] = rec
    split_counts[len(per_turn)] += 1

print("Number of distinct (sorted fr, T, spread, m^2) across the 6 turns of four per root:", dict(split_counts))
# Check whether the 128 OL matter roots all have len == 1
matter_splits = Counter(len(set(all_turns_m2[r])) for r in ROOTS if OL[r].generation is not None)
nonmatter_splits = Counter(len(set(all_turns_m2[r])) for r in ROOTS if OL[r].generation is None)
print(f"  128 OL matter roots split across 6 turns: {dict(matter_splits)}")
print(f"  112 OL non-matter roots split across 6 turns: {dict(nonmatter_splits)}")

# Group the 6 turns into 3 inverse pairs {c, c^-1}
pair_spectra = Counter()
for tidx, M in enumerate(turns4):
    spec = Counter(all_turns_m2[r][tidx][3] for r in ROOTS)
    pair_spectra[tuple(sorted(spec.items()))] += 1
print(f"\nGlobal 240-root m^2 spectra across the 6 turns ({len(pair_spectra)} distinct):")
for sp_t, cnt in pair_spectra.items():
    print(f"  ({cnt} turns): {dict(sp_t)}")

print("\n-- Standard C4 spectrum of m^2 over all 240 roots --")
m2_counts = Counter(v[3] for v in std_m2_by_root.values())
for m2v, cnt in sorted(m2_counts.items()):
    Ts = sorted(set(v[1] for r, v in std_m2_by_root.items() if v[3] == m2v))
    sprs = sorted(set(v[2] for r, v in std_m2_by_root.items() if v[3] == m2v))
    print(f"  m^2 = {m2v:4d} (T = {Ts}, spread = {sprs}): {cnt} roots")

print("\n-- Breakdown by raw old_label (OL) under standard C4 --")
by_ol = defaultdict(lambda: defaultdict(Counter))
for r in ROOTS:
    lab = OL[r]
    v = std_m2_by_root[r]
    by_ol[lab.kind][lab.generation][v[3]] += 1
for ok in ["e", "e^c", "nu", "nu^c", "u", "u^c", "d", "d^c",
           "W_boson", "gluon", "Higgs_10_6", "leptoquark_3_2", "other_triplet_or_10_6", "room_carrier"]:
    if ok in by_ol:
        print(f"  OL {ok:22s}: { {g: dict(c) for g, c in sorted(by_ol[ok].items(), key=lambda z: str(z[0]))} }")

print("\n-- Breakdown by tick's-frame label (TL) under standard C4 --")
by_tl = defaultdict(lambda: defaultdict(Counter))
for r in ROOTS:
    v = std_m2_by_root[r]
    by_tl[TL[r].kind][places(r)][v[3]] += 1
for tk in sorted(by_tl.keys()):
    all_m2s = sorted(set(m2 for c in by_tl[tk].values() for m2 in c))
    print(f"  TL {tk:14s}: distinct m^2 = {all_m2s}")
    for p, c in sorted(by_tl[tk].items())[:5]:
        print(f"    place={str(p):10s}: {dict(sorted(c.items()))}")

print("\n-- Under conjugated turn gN^{-1} C4 gN (and check gN^T C b == b) --")
gN_inv = inv_mat_int(GN_MAT)
C4_tick = gN_inv @ C4_std @ GN_MAT
by_tl_conj = defaultdict(lambda: defaultdict(Counter))
for r in ROOTS:
    cur = r
    frs = []
    for _ in range(4):
        frs.append(inner(cur, BVEC))
        cur = act(C4_tick, cur)
    T = sum(frs)
    m2 = T * T - sum(f * f for f in frs)
    by_tl_conj[TL[r].kind][places(r)][m2] += 1
for tk in ["e^c", "L", "Q", "u^c", "d^c", "X", "W", "gluon", "nu^c/singlet"]:
    all_m2s = sorted(set(m2 for c in by_tl_conj[tk].values() for m2 in c))
    print(f"  gN^-1 C4 gN on TL {tk:14s}: m^2 = {all_m2s}")

# 3. All 256 orders' induced turns of four (CRY-1615)
print("\n-- All 256 orders' induced turn of four (CRY-1615) --")
orders = tick.all_orders()
m2_spectra_256 = Counter()
for ord_seq in orders:
    b_ord = tick.day_vector(ord_seq)
    sub_ord = [k for k in ord_seq if k in (7, 8, 0)]
    C4_ord = e8.word(sub_ord)
    assert e8.matrix_order(C4_ord) == 4
    spec = []
    for r in ROOTS:
        cur = r
        frs = []
        for _ in range(4):
            frs.append(inner(cur, b_ord))
            cur = act(C4_ord, cur)
        T = sum(frs)
        m2 = T * T - sum(f * f for f in frs)
        spec.append(m2)
    m2_spectra_256[tuple(sorted(Counter(spec).items()))] += 1

print(f"Number of distinct global 240-root m^2 spectra across all 256 orders: {len(m2_spectra_256)}")
for sp_t, cnt in m2_spectra_256.items():
    print(f"  ({cnt} orders): {dict(sp_t)}")

pdg = load_pdg_guide()
print("\n-- Guide comparison (sims/run1926/pdg/, guide, not a result) --")
print("  In OL: e (m^2=238) > e^c (142) > nu (22), u & d split across {238, 142, 70, 22, -2} by colour (all 4 copies equal!).")
print("  In TL (standard C4): e^c splits {70, 238, 432}, Q splits {-2, 22, 70, 142, 238}, etc. Neither orders as measured.")

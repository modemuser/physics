"""A8: Sums of roots that are not roots (exact integers and Fractions)."""
import sys
import os
sys.dont_write_bytecode = True
HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, os.path.dirname(HERE))

import itertools
from fractions import Fraction as Fr
from collections import defaultdict
from common import ROOTS, TL, DAY, CHI_LIST, add, inner_q, ripple_parts
from physics import tick

print("=== A8: Sums of roots that are not roots ===")
BITS = {r: tick.bits(r) for r in ROOTS}
ROOT_SET = set(ROOTS)

def analyze_sum(vec_list, label=""):
    s = [sum(v[i] for v in vec_list) for i in range(8)]
    sq = inner_q(s, s)
    f = tick.day_sum(tuple(s))
    g = [sum(BITS[v][t] for v in vec_list) for t in range(DAY)]
    E = sum(1 for x in g if x == 0)
    Q = DAY - E
    assert sum(g) == f
    vd, r2, r3, r5, rtot = ripple_parts(s)
    mean_sq = Fr(sum(x * x for x in g), DAY)
    assert mean_sq == vd * vd + rtot
    return (sq, f, (E, Q), rtot, (r2, r3, r5), tuple(g))

print("\n-- Part 1: All subsets of chi_1..chi_5 (e^c) --")
for k in range(1, 6):
    combs = list(itertools.combinations(range(5), k))
    sigs = set()
    for c in combs:
        res = analyze_sum([CHI_LIST[i] for i in c])
        sigs.add(res[:5])
    print(f"  k={k} ({len(combs):2d} subsets): distinct (|S|^2, f, (E,Q), r, (r2,r3,r5)) = {len(sigs)}")
    for s in sorted(sigs):
        print(f"    |S|^2={s[0]} f={s[1]:3d} (E,Q)={s[2]} r={s[3]} parts={s[4]}")

print("\n-- Part 2: chi_1 with each kind of root it meets (<chi_1, alpha> = -1) --")
chi1 = CHI_LIST[0]
meet_m1 = defaultdict(list)
for r in ROOTS:
    if inner_q(chi1, r) == -1:
        meet_m1[TL[r].kind].append(r)

print("  Kinds with <chi_1, alpha> = -1:")
for kind in sorted(meet_m1.keys()):
    rs = meet_m1[kind]
    sigs = set()
    for r in rs:
        s_vec = tuple(chi1[i] + r[i] for i in range(8))
        is_root = s_vec in ROOT_SET
        res = analyze_sum([chi1, r])
        sigs.add((is_root, res[:4], TL[s_vec].kind if is_root else "not_root"))
    print(f"    kind={kind:14s} ({len(rs):2d} roots): {sorted(sigs, key=lambda z: str(z))}")

print("\n-- Also check chi_1 with <chi_1, alpha> = +1 (not roots: |S|^2 = 6) and = 0 (|S|^2 = 4) --")
for ip_val in (1, 0):
    by_k = defaultdict(list)
    for r in ROOTS:
        if inner_q(chi1, r) == ip_val:
            by_k[TL[r].kind].append(r)
    print(f"  <chi_1, alpha> = {ip_val:+d}:")
    for kind in sorted(by_k.keys()):
        rs = by_k[kind]
        sigs = set()
        for r in rs:
            res = analyze_sum([chi1, r])
            sigs.add(res[:4])
        print(f"    kind={kind:14s} ({len(rs):2d} roots): {sorted(sigs)}")

print("\n-- Part 3: Size 1, 2, 3 sets (chi_1 + alpha_1 + alpha_2) with <chi_1, alpha_i> = -1 --")
# Enumerate pairs of roots meeting chi_1 (-1), sorted by <alpha_1, alpha_2> and sum squared length
m1_roots = [r for r in ROOTS if inner_q(chi1, r) == -1]
print(f"  Total roots with <chi_1, alpha> = -1: {len(m1_roots)} (Note: 56 in E8!)")
by_sq3 = defaultdict(set)
for a, b in itertools.combinations(m1_roots, 2):
    res = analyze_sum([chi1, a, b])
    by_sq3[res[0]].add((res[1], res[2], res[3]))
print("  Triples chi_1 + alpha_1 + alpha_2 by squared length |S|^2:")
for sq in sorted(by_sq3.keys()):
    vals = sorted(by_sq3[sq])
    print(f"    |S|^2={int(sq):2d} ({len(vals):2d} distinct (f,(E,Q),r)): sample {vals[:5]}")

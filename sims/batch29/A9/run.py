"""A9: The 256 orders as a source of spread (all 240 roots across all 256 orders)."""
import sys
import os
sys.dont_write_bytecode = True
HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, os.path.dirname(HERE))

from fractions import Fraction as Fr
from collections import Counter, defaultdict
import numpy as np
from common import ROOTS, INDEX, DAY, inner_q
from physics import tick
from physics.e8 import CARTAN, THETA, inner

print("=== A9: The 256 orders as a source of spread ===")
orders = tick.all_orders()
assert len(orders) == 256

# For each order: compute W_ord, b_ord (un-normalized sum_{t=0}^{29} W_ord^{-t} theta),
# the five chi_ord (roots with <r, b_ord> == -6), and P2_ord / bits_ord.
ROOT_ARR = np.array(ROOTS, dtype=np.int64)
THETA_ROW = np.array(THETA, dtype=np.int64) @ CARTAN

# Store per-order invariants for all 240 roots
# To be fast: W_ord acts on ROOT_ARR (240x8) or compute bits directly on 240 roots
order_b = []
order_fives = []
# Distribution per root: Counter of (kind_ord, f_ord, r_ord)
root_dist = [Counter() for _ in range(len(ROOTS))]
root_kf_dist = [Counter() for _ in range(len(ROOTS))]

def classify_in_order(f_val, prods_with_five, E_cnt):
    """Label-free / order-relative kind from products with the five chi_ord and (E, Q)."""
    # Prods with five: tuple of 5 ints
    if prods_with_five == (0, 0, 0, 0, 0):
        return "W" if E_cnt == 0 else "gluon"
    if sorted(prods_with_five) == [-1, 0, 0, 0, 1]:
        return "mover"
    if sorted(prods_with_five) == [1, 1, 1, 1, 2]:
        return "e^c"
    if sorted(prods_with_five) == [-2, -1, -1, -1, -1]:
        return "ebar"
    n_neg = sum(1 for p in prods_with_five if p == -1)
    n_pos = sum(1 for p in prods_with_five if p == 1)
    if n_neg > 0 and n_pos == 0:
        return {3: "L", 4: "u^c", 5: "Xbar", 1: "Qbar", 2: "dbar"}[n_neg]
    if n_pos > 0 and n_neg == 0:
        return {1: "Q", 2: "d^c", 3: "Lbar", 4: "ubar", 5: "X"}[n_pos]
    return f"other({prods_with_five})"

for oi, ord_seq in enumerate(orders):
    W = tick.tick_matrix(ord_seq)
    b = tick.day_vector(ord_seq)
    order_b.append(b)
    b_arr = np.array(b, dtype=np.int64)
    # f_ord for all 240 roots:
    fs = ROOT_ARR @ CARTAN @ b_arr
    # The five chi_ord: roots with f_ord == -6
    five_idx = [i for i in range(240) if fs[i] == -6]
    assert len(five_idx) == 5
    five_vecs = ROOT_ARR[five_idx]  # 5 x 8
    order_fives.append(frozenset(ROOTS[i] for i in five_idx))
    # Products of all 240 roots with the five: 240 x 5
    prods = ROOT_ARR @ CARTAN @ five_vecs.T
    # Bits g_t for all 240 roots: 240 x 30
    cur = ROOT_ARR.copy()
    bits_mat = np.zeros((240, DAY), dtype=np.int64)
    for t in range(DAY):
        bits_mat[:, t] = cur @ THETA_ROW
        cur = cur @ W.T
    E_arr = np.sum(bits_mat == 0, axis=1)
    mean_sq_arr = np.sum(bits_mat * bits_mat, axis=1)  # 30 * (v^2 + r)

    for i in range(240):
        f_i = int(fs[i])
        E_i = int(E_arr[i])
        r_i = Fr(int(mean_sq_arr[i]), DAY) - Fr(f_i * f_i, DAY * DAY)
        k_i = classify_in_order(f_i, tuple(int(x) for x in prods[i]), E_i)
        root_dist[i][(k_i, f_i, r_i)] += 1
        root_kf_dist[i][(k_i, f_i)] += 1

print(f"Distinct b_ord: {len(set(order_b))} (of 256); distinct 5-sets (unordered): {len(set(order_fives))}")

# Group 240 roots by their full (kind, f, r) distribution across the 256 orders
orbits_full = defaultdict(list)
for i, r in enumerate(ROOTS):
    sig = tuple(sorted(root_dist[i].items()))
    orbits_full[sig].append(r)

print(f"\nNumber of distinct (kind_ord, f_ord, r_ord) distribution orbits over the 256 orders: {len(orbits_full)}")
for idx, (sig, rlist) in enumerate(sorted(orbits_full.items(), key=lambda x: (len(x[1]), str(x[0])))):
    # Show theta inner product of roots in this orbit
    th_ips = Counter(inner(r, THETA) for r in rlist)
    print(f"\nOrbit {idx+1}: size={len(rlist)}, <r, theta>={dict(th_ips)}")
    # Print distribution of (kind, f)
    kf_sum = Counter()
    for (k, f, rv), cnt in sig:
        kf_sum[(k, f)] += cnt
    print(f"  Total distinct (kind, f) visited = {len(kf_sum)}: {dict(sorted(kf_sum.items()))}")
    # Print sample roots in standard TL
    from common import TL
    tl_kinds = Counter(TL[r].kind for r in rlist)
    print(f"  Standard-order TL kinds in this orbit: {dict(tl_kinds)}")

# Also check distribution ignoring sign of f (i.e. |f| and unsigned kind)
orbits_abs = defaultdict(list)
for i, r in enumerate(ROOTS):
    c_abs = Counter()
    for (k, f, rv), cnt in root_dist[i].items():
        uk = k.replace("bar", "").replace("ubar", "u^c")
        if uk == "Xbar":
            uk = "X"
        elif uk == "ebar":
            uk = "e^c"
        elif uk == "Qbar":
            uk = "Q"
        elif uk == "dbar":
            uk = "d^c"
        elif uk == "Lbar":
            uk = "L"
        c_abs[(uk, abs(f), rv)] += cnt
    orbits_abs[tuple(sorted(c_abs.items()))].append(r)

print(f"\nNumber of orbits ignoring sign (|f|, unsigned kind): {len(orbits_abs)}")
for idx, (sig, rlist) in enumerate(sorted(orbits_abs.items(), key=lambda x: len(x[1]))):
    th_ips = Counter(inner(r, THETA) for r in rlist)
    print(f"  Unsigned orbit {idx+1}: size={len(rlist)}, <r, theta>={dict(th_ips)}, visited={dict((k, cnt) for (k, af, rv), cnt in sig)}")

import sys
import numpy as np
sys.path.insert(0, ".")
from physics import e8, tick

print("--- Part T (T1-T3) Verification ---")
R9 = tick.ring_of_nine()
W_ring = tick.tick_from_ring()
W_std = tick.tick_matrix()
S2 = e8.S[2]

assert e8.matrix_order(R9) == 9, f"R9 order {e8.matrix_order(R9)} != 9"
assert e8.matrix_order(W_ring) == 30, f"W_ring order {e8.matrix_order(W_ring)} != 30"
assert np.array_equal(R9 @ S2, W_ring), "W_ring != R9 @ S2"

lengths = tick.ring_lengths_of_nine()
assert lengths == {9: 26, 3: 2}, f"ring lengths {lengths}"
print(f"T1 R9 order={e8.matrix_order(R9)}, tick_from_ring order={e8.matrix_order(W_ring)}, rings={lengths}")

orders = tick.all_orders()
assert len(orders) == 256
no_s2 = set()
for o in orders:
    M = e8.word([x for x in o if x != 2])
    no_s2.add(e8.matrix_order(M))
assert no_s2 == {9}, f"Orders without s2: {no_s2}"
print(f"T1 all 256 orders without s_2 have order: {no_s2}")

print("\nT2 9-node cut table from STANDARD_ORDER:")
for d in range(9):
    rem = [x for x in tick.STANDARD_ORDER if x != d]
    R = e8.word(rem)
    W_sd = e8.S[d] @ R
    W_rs = R @ e8.S[d]
    lens = {}
    for orb in e8.orbits(R):
        lens[len(orb)] = lens.get(len(orb), 0) + 1
    assert e8.matrix_order(W_sd) == 30 and e8.matrix_order(W_rs) == 30
    print(f"  cut node {d}: ord(R)={e8.matrix_order(R):2d}, ord(S_d R)={e8.matrix_order(W_sd)}, orbits={dict(sorted(lens.items()))}")

rings_all = e8.orbits(R9)
shares_by_len = {}
for orb in rings_all:
    moved = sum(1 for r in orb if e8.act(S2, r) != r)
    shares_by_len.setdefault(len(orb), {})
    shares_by_len[len(orb)][moved] = shares_by_len[len(orb)].get(moved, 0) + 1
assert shares_by_len == {9: {2: 6, 4: 10, 6: 8, 7: 2}, 3: {0: 2}}, f"Unexpected shares: {shares_by_len}"
print(f"\nT3 s_2-moved shares per ring length: {shares_by_len}")
print("Part T Python checks: ALL PASSED.")

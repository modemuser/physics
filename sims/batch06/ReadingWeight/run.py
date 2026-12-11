"""B3 ReadingWeight: coupling fractions for k=3,2,1,0, swap parity, Fano overlap, and 2-step bridges."""
import json
import itertools
import numpy as np
from fractions import Fraction

ours = (0, 1, 2, 3)
all_kinds = list(itertools.combinations(range(8), 4))

# --- (a) Coupling fractions under recorded mechanisms ---
# 1. Place-based scalar (clock alpha/omega on tick or scalar mass phase nu*N):
# Every crossing kind shares the vertex/place; fraction = 1 for all k.
# 2. Link-based (ruler (2 omega)^2 places on each link):
# Fraction of our 4 links shared with B is k / 4.
# 3. 1-J_8 kinematic factor gamma = |<w_A, w_B>| / 12 = (16 - k) / 12.
coupling_table = []
for k in [3, 2, 1, 0]:
    coupling_table.append({
        "k_shared_links": k,
        "place_based_clock_or_scalar_mass": "1",
        "link_based_ruler_or_hop": str(Fraction(k, 4)),
        "kinematic_gamma_CRY918": str(Fraction(16 - k, 12)),
    })

# --- (b) Swap parity and exact relation to all 240 Fano-plane 7-families (CRY-899) ---
# Canonical pairing sigma = id: pairs (0,4), (1,5), (2,6), (3,7).
# Even half: k in {4, 2, 0} (0, 2, or 4 swaps); Odd half: k in {3, 1} (1 or 3 swaps).
# Spatial tetrahedral vectors s_0..s_3 in R^3 (CRY-829), normalized so sum_i s_i s_i^T = I_3 and |s_i|^2 = 3/4:
s_vecs = np.array([[1, 1, 1], [1, -1, -1], [-1, 1, -1], [-1, -1, 1]], dtype=float) / 2.0

pairing_16 = []
neg_s_checks = {}
for bits in itertools.product([0, 1], repeat=4):
    # bit_i = 0 -> link i (ours), bit_i = 1 -> link i+4 (outside)
    B_pair = [i if bits[i] == 0 else i + 4 for i in range(4)]
    B = tuple(sorted(B_pair))
    n_swaps = sum(bits)
    k_shared = 4 - n_swaps
    pair_order = [x % 4 for x in B]  # pair indices ordered by ascending link label in {0..7}
    inv = sum(1 for a in range(4) for b in range(a + 1, 4) if pair_order[a] > pair_order[b])
    det_sorted = 1 if inv % 2 == 0 else -1

    # Actual 3D spatial projection of B's vectors into V_A (where outside links project to 0 in E_16):
    # P_pair maps s_i -> proj_{V_A}(s_i^{(B)}) in R^{3x3}; sum_i s_i s_i^T = I_3.
    P_pair = sum((np.outer(s_vecs[i], s_vecs[i]) if b_i < 4 else np.zeros((3, 3))) for i, b_i in enumerate(B_pair))
    det_P_pair = float(np.linalg.det(P_pair))
    sv_P_pair = [round(float(v), 6) for v in np.linalg.svd(P_pair, compute_uv=False)]

    # Same operator when B's links are sorted ascending in {0..7} rather than matched by pair index:
    P_sort = sum((np.outer(s_vecs[B[i]], s_vecs[i]) if B[i] < 4 else np.zeros((3, 3))) for i in range(4))
    det_P_sort = float(np.linalg.det(P_sort))

    # Compare with replacing s_i -> -s_i on swapped indices (is NOT an O(3) map for n_swaps=1,2,3):
    s_flip = np.array([(-s_vecs[i] if bits[i] else s_vecs[i]) for i in range(4)])
    neg_sum_norm = float(np.linalg.norm(np.sum(s_flip, axis=0)))
    P_neg = sum(np.outer(s_flip[i], s_vecs[i]) for i in range(4))
    det_P_neg = float(np.linalg.det(P_neg))

    pairing_16.append({
        "B": list(B),
        "B_pair_order": B_pair,
        "n_swaps": n_swaps,
        "k_shared": k_shared,
        "parity": "even" if n_swaps % 2 == 0 else "odd",
        "swap_sign_minus_1_to_swaps": (-1)**n_swaps,
        "sorted_pair_order": pair_order,
        "sorted_pair_order_det": det_sorted,
        "det_P_pair_3D": round(det_P_pair, 6),
        "sv_P_pair_3D": sv_P_pair,
        "det_P_sort_3D": round(det_P_sort, 6),
        "negated_s_sum_norm": round(neg_sum_norm, 6),
        "negated_s_linear_map_det": round(det_P_neg, 6),
    })

even_8 = {tuple(x["B"]) for x in pairing_16 if x["parity"] == "even"}
odd_8 = {tuple(x["B"]) for x in pairing_16 if x["parity"] == "odd"}
assert len(even_8) == 8 and len(odd_8) == 8

# Summary counts verifying part (b.1) geometry honestly:
odd_det_sorted_neg = sum(1 for x in pairing_16 if x["parity"] == "odd" and x["sorted_pair_order_det"] == -1)
even_det_sorted_neg = sum(1 for x in pairing_16 if x["parity"] == "even" and x["sorted_pair_order_det"] == -1)
k3_det_pair_vals = sorted({x["det_P_pair_3D"] for x in pairing_16 if x["k_shared"] == 3})
assert odd_det_sorted_neg == 4 and even_det_sorted_neg == 2
assert k3_det_pair_vals == [0.25]

# Generate all 30 Fano planes on {1..7}, then all 240 7-substage families over 8 choices of identity link e_0
F0_lines = [(1,2,3), (1,4,5), (1,7,6), (2,4,6), (2,5,7), (3,4,7), (3,6,5)]
fano_30_on_1_7 = set()
for perm in itertools.permutations(range(1, 8)):
    # perm maps 1..7 -> 1..7
    lines = tuple(sorted(tuple(sorted(perm[x - 1] for x in line)) for line in F0_lines))
    fano_30_on_1_7.add(lines)
assert len(fano_30_on_1_7) == 30

# Now build all 240 7-substage families on {0..7}
families_240 = []
for e0 in range(8):
    others = [i for i in range(8) if i != e0]  # 7 links mapped to 1..7
    for flines in fano_30_on_1_7:
        fam = set()
        for line in flines:
            sub = tuple(sorted([e0] + [others[idx - 1] for idx in line]))
            fam.add(sub)
        families_240.append((e0, fam))
assert len(families_240) == 240

# Compute intersection size distribution of even_8 (and odd_8) with all 240 Fano families
even_overlaps = [len(even_8 & fam) for _, fam in families_240]
odd_overlaps = [len(odd_8 & fam) for _, fam in families_240]
max_even_ov = max(even_overlaps)
max_odd_ov = max(odd_overlaps)
# Count how many of the 240 families achieve max_even_ov, and inspect one example!
best_even_examples = [(e0, sorted(even_8 & fam)) for e0, fam in families_240 if len(even_8 & fam) == max_even_ov]

# Also check: why can't even_8 be a Fano family? Check pairwise intersection sizes within even_8:
pair_inters = {}
even_list = sorted(even_8)
for i in range(8):
    for j in range(i + 1, 8):
        k = len(set(even_list[i]) & set(even_list[j]))
        pair_inters[k] = pair_inters.get(k, 0) + 1

# --- (c) Two-step bridges to parallel copies of our own kind ---
# A parallel copy displaced by nonzero outside shift m = (m5, m6, m7, m8) with s active nonzero coordinates (1..4)
# can be bridged by kind B iff B contains all s active outside coordinates.
bridge_counts = {}
for s in [1, 2, 3, 4]:
    req = set(range(4, 4 + s))
    bridging = [B for B in all_kinds if B != ours and req.issubset(set(B))]
    by_k = {k: sum(1 for B in bridging if len(set(B) & set(ours)) == k) for k in [3, 2, 1, 0]}
    bridge_counts[f"s={s}_active_outside_links"] = {"total_bridging_kinds": len(bridging), "by_k_shared_with_ours": by_k}

out = {
    "part_a_couplings": coupling_table,
    "part_b_swap_parity": {
        "n_even": len(even_8),
        "n_odd": len(odd_8),
        "odd_with_det_sorted_minus_1": odd_det_sorted_neg,
        "even_with_det_sorted_minus_1": even_det_sorted_neg,
        "k3_det_P_pair_3D_values": k3_det_pair_vals,
        "pairing_16": pairing_16,
        "even_pairwise_intersections": pair_inters,
        "max_overlap_even_with_240_Fano_families": max_even_ov,
        "count_Fano_families_hitting_max": len(best_even_examples),
        "max_overlap_odd_with_240_Fano_families": max_odd_ov,
        "example_max_even_Fano_overlap": {"identity_link": best_even_examples[0][0], "shared_4_kinds": best_even_examples[0][1]},
    },
    "part_c_two_step_bridges": bridge_counts,
}

with open("sims/batch6/ReadingWeight/results.json", "w") as f:
    json.dump(out, f, indent=2)

print("ReadingWeight OK")
print("Couplings:", coupling_table)
print(f"Parity check: odd w/ det_sorted=-1: {odd_det_sorted_neg}/8, even w/ det_sorted=-1: {even_det_sorted_neg}/8, k=3 det_P_pair_3D: {k3_det_pair_vals}")
print("Even_8 pairwise intersections:", pair_inters)
print(f"Max overlap even_8 with 240 Fano families: {max_even_ov} (achieved by {len(best_even_examples)} families), odd_8: {max_odd_ov}")
print("Example:", best_even_examples[0])
print("Bridges:", bridge_counts)

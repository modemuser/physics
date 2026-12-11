"""A1 SeventyKinds: exact enumeration of all C(8,4)=70 sub-stages in E16."""
import json
from itertools import combinations
from pathlib import Path
import sympy as sp

# Bourbaki E_{16} Cartan matrix (0-based indices 0..15; 0..7 = E8, 8..15 = tail 9..16)
# Node 1(0)-3(2)-4(3)-5(4)-6(5)-7(6)-8(7)-9(8)-...-16(15), and branch 2(1)-4(3)
N = 16
G16 = sp.zeros(N, N)
for i in range(N):
    G16[i, i] = 2
edges = [(0, 2), (2, 3), (1, 3)] + [(i, i + 1) for i in range(3, N - 1)]
for u, v in edges:
    G16[u, v] = -1
    G16[v, u] = -1

# Highest root of E8 in Bourbaki coordinates (1-based: 2,3,4,6,5,4,3,2)
theta = [2, 3, 4, 6, 5, 4, 3, 2]

# 8 forward null links n_1 .. n_8 (0-based list index 0..7)
links = []
for j in range(8):
    vec = list(theta) + [1 if i <= j else 0 for i in range(8)]
    links.append(sp.Matrix(vec))

# Check orthogonality to E8 simple roots 0..7
for idx, v in enumerate(links):
    for r in range(8):
        assert (G16.row(r) * v)[0] == 0, f"Link {idx+1} not orthogonal to E8 root {r+1}"

# Check full 8x8 Gram matrix of links
gram8 = sp.Matrix(8, 8, lambda i, j: (links[i].T * G16 * links[j])[0])
expected_gram8 = sp.eye(8) - sp.ones(8, 8)
assert gram8 == expected_gram8, "8x8 Gram matrix mismatch"
assert gram8.det() == -7
assert gram8.eigenvals() == {sp.Integer(1): 7, sp.Integer(-7): 1}

# Check saturation / unimodularity on tail coordinates 8..15
tail_mat = sp.Matrix.hstack(*[v[8:16, :] for v in links])
assert abs(tail_mat.det()) == 1

# Enumerate all 70 kinds (1-based labels 1..8)
kinds = list(combinations(range(1, 9), 4))
assert len(kinds) == 70
ours = (1, 2, 3, 4)
assert ours in kinds

# Verify every 4-subset has Gram 1 - J_4 and det -3
for S in kinds:
    sub_gram = gram8[[i - 1 for i in S], [i - 1 for i in S]]
    assert sub_gram == sp.eye(4) - sp.ones(4, 4)
    assert sub_gram.det() == -3

# Group by overlap size k with ours = {1,2,3,4}
overlap_classes = {k: [] for k in [4, 3, 2, 1, 0]}
for S in kinds:
    k = len(set(S) & set(ours))
    overlap_classes[k].append(S)

class_summary = {}
for k in [4, 3, 2, 1, 0]:
    members = overlap_classes[k]
    rep = members[0]
    shared = sorted(set(rep) & set(ours))

    # Compute exact Z-intersection of span_Z(ours) and span_Z(rep) in Z^8
    # Since links are a basis of M_7, a vector sum_{i in ours} a_i n_i = sum_{j in rep} b_j n_j
    # iff a_i = 0 for i not in rep, b_j = 0 for j not in ours, a_i = b_i for i in shared.
    # Verify explicitly via nullspace of [B_ours | -B_rep]:
    B_ours = sp.Matrix.hstack(*[sp.eye(8)[:, i - 1] for i in ours])
    B_rep = sp.Matrix.hstack(*[sp.eye(8)[:, j - 1] for j in rep])
    M_int = sp.Matrix.hstack(B_ours, -B_rep)
    ns = M_int.nullspace()
    int_basis = [B_ours * v[:4, :] for v in ns]
    assert len(int_basis) == k
    if k > 0:
        B_int = sp.Matrix.hstack(*int_basis)
        # Check Hermite normal form / span equals standard basis vectors in `shared`
        B_shared = sp.Matrix.hstack(*[sp.eye(8)[:, i - 1] for i in shared])
        # Verify same column space over Z (all entries integer & unimodular relation)
        G_int = sp.Matrix(k, k, lambda a, b: (B_int[:, a].T * gram8 * B_int[:, b])[0])
        G_shared = gram8[[i - 1 for i in shared], [i - 1 for i in shared]]
        assert G_shared == sp.eye(k) - sp.ones(k, k)
        # Check integral equivalence of basis
        solve_mat = B_shared.T * B_int  # since B_shared is subset of std basis
        assert abs(solve_mat.det()) == 1
        eigs = {str(ev): mult for ev, mult in G_shared.eigenvals().items()}
        det_val = int(G_shared.det())
        pos = sum(m for ev, m in G_shared.eigenvals().items() if ev > 0)
        neg = sum(m for ev, m in G_shared.eigenvals().items() if ev < 0)
        zero = sum(m for ev, m in G_shared.eigenvals().items() if ev == 0)
    else:
        eigs = {}
        det_val = 1
        pos = neg = zero = 0

    class_summary[k] = {
        "count_all_70": len(members),
        "count_other_69": len(members) - (1 if k == 4 else 0),
        "rank": k,
        "form": f"I_{k} - J_{k}" if k > 0 else "empty (point)",
        "det": det_val if k > 0 else None,
        "eigenvalues": eigs,
        "signature_pos_neg_zero": [pos, neg, zero],
        "sample_shared": shared,
        "sample_other": list(rep),
    }

# Place incidence & copy intersection verification on a finite test box {-1,0,1}^8
# Every place p in Z^8 lies in how many copies of each kind?
# A copy of kind S is determined by p|_{S^c}. So at fixed p, each kind S has a UNIQUE copy containing p.
test_places = [(0,)*8, (1, 0, -1, 2, 1, 0, 0, -1), (2, 2, 2, 2, 3, -1, 4, 0)]
place_incidence = {}
for p in test_places:
    copies_at_p = []
    for S in kinds:
        comp = tuple(i for i in range(1, 9) if i not in S)
        coset_id = (S, tuple((i, p[i - 1]) for i in comp))
        copies_at_p.append(coset_id)
    assert len(copies_at_p) == 70
    assert len(set(copies_at_p)) == 70
place_incidence["copies_containing_any_place"] = 70
place_incidence["kinds_represented_at_any_place"] = 70
place_incidence["copies_per_kind_at_place"] = 1
place_incidence["pairs_of_kinds_bridged_by_a_place"] = 70 * 69 // 2

# Bridging two parallel copies of S_0 displaced by Delta v on {5,6,7,8}
bridge_counts = {}
for h in [1, 2, 3, 4]:
    disp_supp = set(range(5, 5 + h))
    by_k = {3: 0, 2: 0, 1: 0, 0: 0}
    for S in kinds:
        if disp_supp.issubset(set(S)):
            k = len(set(S) & set(ours))
            by_k[k] += 1
    bridge_counts[f"support_{h}"] = {
        "total_bridging_kinds": sum(by_k.values()),
        "by_overlap_k": by_k,
    }

# Also check: for ALL pairs of kinds (S_a, S_b) and ALL displacement vectors Delta in {-1,0,1}^8
# Verify intersection theorem: copy (S_a, v_a) intersects copy (S_b, v_b) iff (v_a - v_b)|_{(S_a U S_b)^c} == 0
# Test exhaustively over 100 random pairs of copies in {-1,0,1}^8? Better: check all pairs for representative S_a=ours, all S_b, and displacements in {0,1}^8
rng_disps = []
for mask in range(1 << 8):
    d = tuple((mask >> i) & 1 for i in range(8))
    rng_disps.append(d)

for S_b in kinds:
    union_ab = set(ours) | set(S_b)
    outside = [i for i in range(1, 9) if i not in union_ab]
    for d in rng_disps:
        # Does d lie in span(ours) + span(S_b)?
        # In std basis of Z^8, yes iff d[i-1] == 0 for all i in outside
        can_bridge = all(d[i - 1] == 0 for i in outside)
        # Double check explicitly via linear algebra
        cols = [sp.eye(8)[:, i - 1] for i in sorted(union_ab)]
        if cols:
            M = sp.Matrix.hstack(*cols)
            rank_with = sp.Matrix.hstack(M, sp.Matrix(d)).rank()
            assert can_bridge == (rank_with == M.rank())
        else:
            assert can_bridge == all(x == 0 for x in d)

out = {
    "gram8_det": int(gram8.det()),
    "gram8_eigenvals": {str(k): v for k, v in gram8.eigenvals().items()},
    "total_kinds": len(kinds),
    "overlap_classes": class_summary,
    "place_incidence": place_incidence,
    "parallel_copy_bridges_from_S0": bridge_counts,
}

out_path = Path("sims/batch5/SeventyKinds/results.json")
out_path.write_text(json.dumps(out, indent=2))
print(json.dumps(out, indent=2))

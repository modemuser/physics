"""B7 WhichPairing: equivalence, overlap, covering number, and symmetry/Fano selection among the 24 pairings."""
import json
import itertools
from collections import Counter

ours = (0, 1, 2, 3)
all_kinds = list(itertools.combinations(range(8), 4))
other_kinds = set(B for B in all_kinds if B != ours)

# 1. All 24 pairings sigma in S_4
perms = list(itertools.permutations(range(4)))
pairing_sets = {}
for p in perms:
    # kinds in pairing p (excluding ours):
    S_p = set()
    for bits in itertools.product([0, 1], repeat=4):
        if sum(bits) == 0:
            continue
        B = tuple(sorted(p[i] if bits[i] == 0 else i + 4 for i in range(4)))
        S_p.add(B)
    assert len(S_p) == 15
    pairing_sets[p] = S_p

# (a) Overlap distribution of pairing p with identity pairing (0,1,2,3):
id_p = (0, 1, 2, 3)
overlap_vs_id = Counter()
overlap_by_fixed_pts = {}
for p in perms:
    ov = len(pairing_sets[id_p] & pairing_sets[p])
    fixed = sum(1 for i in range(4) if p[i] == i)
    overlap_vs_id[ov] += 1
    overlap_by_fixed_pts.setdefault(fixed, set()).add(ov)

# Check if union of all 24 pairings covers all 69 other kinds:
union_all_24 = set().union(*pairing_sets.values())
assert len(union_all_24) == 69

# (b) Exact minimum covering number of the 69 other kinds by pairings (bitmask search):
# Note each pairing covers 6 of 36 k=2 kinds -> lower bound >= 6; we just saw 6 fails.
# Test exact minimum k >= 7 by restricting to the 36 k=2 kinds first (every cover of 69 must cover all 36 k=2),
# then checking full 69!
kind_idx = {B: i for i, B in enumerate(sorted(other_kinds))}
masks_69 = {p: sum(1 << kind_idx[B] for B in pairing_sets[p]) for p in perms}
full_69 = (1 << 69) - 1
k2_kinds = sorted(B for B in other_kinds if len(set(B) & set(ours)) == 2)
k2_idx = {B: i for i, B in enumerate(k2_kinds)}
masks_36 = {p: sum(1 << k2_idx[B] for B in pairing_sets[p] if B in k2_idx) for p in perms}
full_36 = (1 << 36) - 1

# Exact DFS over size-k subsets (symmetrized: fix first element = id_p since S_4 acts transitively!)
m69_list = [masks_69[p] for p in perms]
m36_list = [masks_36[p] for p in perms]
assert perms[0] == id_p

def find_cover(k_target):
    # Fix index 0 = id_p by transitivity
    def dfs(start, depth, cur69):
        if cur69 == full_69:
            return []
        if depth == k_target:
            return None
        # Remaining picks: k_target - depth; each can add at most 14 new (since {4,5,6,7} already covered)
        rem_bits = (full_69 ^ cur69).bit_count()
        if rem_bits > (k_target - depth) * 14:
            return None
        for idx in range(start, 24):
            nxt = cur69 | m69_list[idx]
            if nxt == cur69:
                continue
            res = dfs(idx + 1, depth + 1, nxt)
            if res is not None:
                return [idx] + res
        return None
    sol = dfs(1, 1, m69_list[0])
    if sol is not None:
        return [0] + sol
    return None

# Exhaustive check of all C(23, 5) = 33,649 size-6 subsets containing id_p (using k=2 pruning, exact for 69):
six_covers = []
max_6_cover = 0
for comb in itertools.combinations(range(1, 24), 5):
    u69 = m69_list[0]
    for idx in comb:
        u69 |= m69_list[idx]
    cnt = u69.bit_count()
    if cnt > max_6_cover:
        max_6_cover = cnt
    if u69 == full_69:
        six_covers.append([0] + list(comb))
assert len(six_covers) == 0 and max_6_cover == 67

min_cover_k = None
example_cover = None
for k_try in [6, 7, 8, 9, 10, 11, 12]:
    sol = find_cover(k_try)
    if sol is not None:
        min_cover_k = k_try
        example_cover = [list(perms[i]) for i in sol]
        # Verify the returned cover actually has size k_try and covers all 69/69 kinds:
        u_check = set().union(*(pairing_sets[tuple(p)] for p in example_cover))
        assert len(example_cover) == k_try and len(u_check) == 69
        break

# Also check if 4 disjoint pairings (e.g. Latin square) cover all 16 k=3 and 16 k=1 kinds, and how many k=2 they miss:
latin4 = [(0,1,2,3), (1,0,3,2), (2,3,0,1), (3,2,1,0)]
u_latin4 = set().union(*(pairing_sets[p] for p in latin4))

# (c) Relation to Fano planes / octonion tables (CRY-899):
# Generate all 30 Fano planes on {1..7} (with identity 0 = e_0).
F0_lines = [(1,2,3), (1,4,5), (1,7,6), (2,4,6), (2,5,7), (3,4,7), (3,6,5)]
fano_30 = set()
for perm in itertools.permutations(range(1, 8)):
    lines = tuple(sorted(tuple(sorted(perm[x - 1] for x in line)) for line in F0_lines))
    fano_30.add(lines)
assert len(fano_30) == 30

# How many Fano planes on {1..7} contain ours = (0, 1, 2, 3) (i.e. line (1, 2, 3))?
fano_with_123 = [fl for fl in fano_30 if (1, 2, 3) in fl]
# For each Fano plane containing (1,2,3), the 6 other lines fall into 3 lines through 1, 2, 3 respectively,
#Wait: for each outside point j in {4,5,6,7}, the 3 lines through j each hit one of {1,2,3}!
#Wait: the 3rd point on line (1, j, ?) is in {4,5,6,7} -> no, a line with 1 and j has 3rd point k in {4,5,6,7}!
#Wait: in F0, lines containing 4 are (1,4,5), (2,4,6), (3,4,7)!
# Notice: for j=4, the 3 lines through 4 pair 1<->5, 2<->6, 3<->7, leaving 0<->4! That IS a pairing sigma in S_4!!
# Let's check for EACH of the 6 Fano planes containing (1,2,3) and EACH j in {4,5,6,7}:
# What pairing does {0<->j, 1<->other(1,j), 2<->other(2,j), 3<->other(3,j)} give, and how many distinct pairings arise?
fano_induced_pairings = {}
all_induced_set = set()
for idx, fl in enumerate(sorted(fano_with_123)):
    p_list = []
    for j in [4, 5, 6, 7]:
        # find partner of 1, 2, 3 on lines containing j
        sig = [None]*4
        # sigma(i) is the element of {0,1,2,3} paired with outside index i+4 (0..3)!
        # Wait: j is at outside index j-4, paired with 0 => sig[j - 4] = 0!
        sig[j - 4] = 0
        for a in [1, 2, 3]:
            for line in fl:
                if a in line and j in line:
                    partner = [x for x in line if x != a and x != j][0]
                    assert partner in [4, 5, 6, 7]
                    sig[partner - 4] = a
        sig_t = tuple(sig)
        assert len(set(sig_t)) == 4
        p_list.append((j, sig_t))
        all_induced_set.add(sig_t)
    fano_induced_pairings[f"Fano_{idx}"] = p_list

# Also check B3's criterion: for which pairings sigma does the even-8 half share 4 lines with a Fano plane containing (1,2,3)?
even_4_fano_matches = {}
for p in perms:
    # 4 even kinds of pairing p containing 0:
    even_with_0 = {tuple(sorted(p[i] if bits[i] == 0 else i + 4 for i in range(4)))
                   for bits in itertools.product([0, 1], repeat=4)
                   if sum(bits) % 2 == 0 and 0 in {p[i] if bits[i] == 0 else i + 4 for i in range(4)}}
    hits = []
    for idx, fl in enumerate(sorted(fano_with_123)):
        fam = {tuple([0] + list(line)) for line in fl}
        if even_with_0.issubset(fam):
            hits.append(idx)
    even_4_fano_matches[str(p)] = hits

out = {
    "n_pairings": len(perms),
    "overlap_of_15_other_kinds_with_id_counts": dict(overlap_vs_id),
    "overlap_by_fixed_points_of_sigma": {str(k): sorted(v) for k, v in overlap_by_fixed_pts.items()},
    "all_24_cover_all_69": len(union_all_24) == 69,
    "min_covering_number_of_all_69_kinds": min_cover_k,
    "count_of_6_pairing_covers": len(six_covers),
    "max_6_pairing_cover_size": max_6_cover,
    "example_min_cover": example_cover,
    "latin_4_cover_size": len(u_latin4),
    "fano_planes_containing_ours": len(fano_with_123),
    "distinct_pairings_induced_by_6_Fano_planes": len(all_induced_set),
    "fano_induced_pairings_sample": {k: [(j, list(s)) for j, s in v] for k, v in list(fano_induced_pairings.items())[:2]},
    "pairings_with_even4_subset_of_Fano": {k: v for k, v in even_4_fano_matches.items() if v},
    "count_pairings_matching_a_Fano_even4": sum(1 for v in even_4_fano_matches.values() if v),
}

with open("sims/batch6/WhichPairing/results.json", "w") as f:
    json.dump(out, f, indent=2)

print("WhichPairing OK")
print("Overlap with id:", dict(overlap_vs_id), "by fixed pts:", out["overlap_by_fixed_points_of_sigma"])
print(f"Min covering number of 69 kinds: {min_cover_k} (count of 6-covers: {len(six_covers)}), Latin 4 covers {len(u_latin4)}/69")
print(f"Fano planes with ours: {len(fano_with_123)}, induced pairings: {len(all_induced_set)}/24, even4 Fano matches: {out['count_pairings_matching_a_Fano_even4']}/24")

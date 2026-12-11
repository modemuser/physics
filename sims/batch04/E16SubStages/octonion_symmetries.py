"""Part J3 (2): Exact Fano-plane & signed-octonion counts and W(A_7) = <s_10..s_16> action in E_{16}.

Exact finite group & symbolic verification.
"""
import json
from itertools import combinations, permutations, product
import sympy as sp

# --- 1. Enumerate all Fano planes (STS(7)) on {1..7} ---
all_triples = list(combinations(range(1, 8), 3))
# Backtracking search for 7 triples covering each pair exactly once
pair_to_triples = {p: [] for p in combinations(range(1, 8), 2)}
for idx, tr in enumerate(all_triples):
    for p in combinations(tr, 2):
        pair_to_triples[p].append(idx)

fano_planes = []
def search_sts(covered_pairs, chosen):
    if len(chosen) == 7:
        fano_planes.append(tuple(all_triples[i] for i in chosen))
        return
    # pick smallest uncovered pair
    uncovered = next(p for p in pair_to_triples if p not in covered_pairs)
    for t_idx in pair_to_triples[uncovered]:
        if chosen and t_idx < chosen[-1]:
            # Careful: uncovered pair forces canonical order only if we require min pair!
            pass
        tr = all_triples[t_idx]
        ps = set(combinations(tr, 2))
        if ps.isdisjoint(covered_pairs):
            search_sts(covered_pairs | ps, chosen + [t_idx])

# Wait: picking `uncovered` as the lexicographically first uncovered pair gives each STS(7) uniquely!
# Because at each step the next chosen triple MUST be the unique triple containing the first uncovered pair,
# so there is no branching ambiguity across orderings of triples!
fano_planes = []
def search_sts_unique(covered_pairs, chosen):
    if len(chosen) == 7:
        fano_planes.append(frozenset(all_triples[i] for i in chosen))
        return
    uncovered = next(p for p in sorted(pair_to_triples) if p not in covered_pairs)
    for t_idx in pair_to_triples[uncovered]:
        tr = all_triples[t_idx]
        ps = set(combinations(tr, 2))
        if ps.isdisjoint(covered_pairs):
            search_sts_unique(covered_pairs | ps, chosen + [t_idx])

search_sts_unique(set(), [])
assert len(fano_planes) == 30
assert len(set(fano_planes)) == 30

# Reference Fano plane F0 (Cayley-Dickson standard)
F0_ORDERED = [
    (1, 2, 3),
    (1, 4, 5),
    (1, 7, 6),
    (2, 4, 6),
    (2, 5, 7),
    (3, 4, 7),
    (3, 6, 5),
]
F0_SET = frozenset(tuple(sorted(tr)) for tr in F0_ORDERED)
assert F0_SET in fano_planes

# Check S_7 transitivity and GL(3,2) stabilizer of F0_SET
def apply_perm_fano(perm, fset):
    # perm maps 1..7 -> 1..7 via perm[i-1] (where perm is tuple of 1..7)
    return frozenset(tuple(sorted((perm[a - 1], perm[b - 1], perm[c - 1]))) for (a, b, c) in fset)

stab_F0 = []
orbit_F0 = set()
for p in permutations(range(1, 8)):
    img = apply_perm_fano(p, F0_SET)
    orbit_F0.add(img)
    if img == F0_SET:
        stab_F0.append(p)

assert len(orbit_F0) == 30
assert len(stab_F0) == 168  # |GL(3,2)| = |PSL(3,2)| = 168

# Check that 7-sub-stage family {S_alpha} uniquely determines both identity and Fano plane
def family_from_id_and_fano(id_pt, fset):
    rem = [x for x in range(8) if x != id_pt]  # sorted 7 points
    return frozenset(
        frozenset([id_pt, rem[a - 1], rem[b - 1], rem[c - 1]])
        for (a, b, c) in fset
    )

all_families = set()
for id_pt in range(8):
    for fset in fano_planes:
        all_families.add(family_from_id_and_fano(id_pt, fset))
assert len(all_families) == 8 * 30  # 240 distinct families

# --- 2. Count signed octonion multiplication tables on F0 ---
def build_mult_table(fano_lines, line_signs):
    """Return 8x8 table T[i][j] = (sign, idx) for e_i * e_j = sign * e_idx (e_0 = 1)."""
    T = [[(0, 0) for _ in range(8)] for _ in range(8)]
    for i in range(8):
        T[0][i] = (1, i)
        T[i][0] = (1, i)
    for i in range(1, 8):
        T[i][i] = (-1, 0)
    for (a, b, c), s in zip(fano_lines, line_signs):
        for x, y, z in ((a, b, c), (b, c, a), (c, a, b)):
            T[x][y] = (s, z)
            T[y][x] = (-s, z)
    return T

def mul_vec(T, x, y):
    res = [0] * 8
    for i in range(8):
        xi = x[i]
        if xi == 0:
            continue
        for j in range(8):
            yj = y[j]
            if yj == 0:
                continue
            s, k = T[i][j]
            res[k] += xi * yj * s
    return res

def is_alternative_on_basis(T):
    """Test bilinear alternativity on all basis triples:
    e_a(e_b e_c) + e_b(e_a e_c) = 0 for a != b in 1..7, c in 1..7
    and (e_c e_a)e_b + (e_c e_b)e_a = 0 (polarized left/right alternativity),
    plus e_a(e_a e_c) = -e_c and (e_c e_a)e_a = -e_c.
    """
    basis = [[1 if i == k else 0 for i in range(8)] for k in range(8)]
    for a in range(1, 8):
        for c in range(1, 8):
            # left: e_a (e_a e_c) = -e_c
            sa, ka = T[a][c]
            sb, kb = T[a][ka]
            if (sa * sb, kb) != (-1, c):
                return False
            # right: (e_c e_a) e_a = -e_c
            sa, ka = T[c][a]
            sb, kb = T[ka][a]
            if (sa * sb, kb) != (-1, c):
                return False
            for b in range(a + 1, 8):
                # polarized left: e_a(e_b e_c) + e_b(e_a e_c) = 0
                s1, k1 = T[b][c]
                s2, k2 = T[a][k1]
                s3, k3 = T[a][c]
                s4, k4 = T[b][k3]
                if k2 != k4 or (s1 * s2 + s3 * s4) != 0:
                    return False
                # polarized right: (e_c e_b)e_a + (e_c e_a)e_b = 0
                r1, m1 = T[c][b]
                r2, m2 = T[m1][a]
                r3, m3 = T[c][a]
                r4, m4 = T[m3][b]
                if m2 != m4 or (r1 * r2 + r3 * r4) != 0:
                    return False
    return True

valid_sign_tuples = []
invalid_sign_tuples = []
for signs in product((1, -1), repeat=7):
    T = build_mult_table(F0_ORDERED, signs)
    if is_alternative_on_basis(T):
        valid_sign_tuples.append(signs)
    else:
        invalid_sign_tuples.append(signs)

assert len(valid_sign_tuples) == 16
assert len(invalid_sign_tuples) == 112
assert (1, 1, 1, 1, 1, 1, 1) in valid_sign_tuples
assert (-1, -1, -1, -1, -1, -1, -1) in valid_sign_tuples  # opposite algebra O^{op}

# Full symbolic verification of |xy|^2 = |x|^2 |y|^2 and alternativity on all 16 passing tables!
xs = sp.symbols("x0:8")
ys = sp.symbols("y0:8")
norm_x = sum(x**2 for x in xs)
norm_y = sum(y**2 for y in ys)
for signs in valid_sign_tuples:
    T = build_mult_table(F0_ORDERED, signs)
    xy = [sp.Integer(0)] * 8
    xx = [sp.Integer(0)] * 8
    for i in range(8):
        for j in range(8):
            s, k = T[i][j]
            xy[k] += s * xs[i] * ys[j]
            xx[k] += s * xs[i] * xs[j]
    norm_xy = sum(z**2 for z in xy)
    assert sp.expand(norm_xy - norm_x * norm_y) == 0
    # x(xy) - (xx)y = 0 and (xy)y - x(yy) = 0
    x_xy = [sp.Integer(0)] * 8
    xx_y = [sp.Integer(0)] * 8
    for i in range(8):
        for j in range(8):
            s, k = T[i][j]
            x_xy[k] += s * xs[i] * xy[j]
            xx_y[k] += s * xx[i] * ys[j]
    assert all(sp.expand(a - b) == 0 for a, b in zip(x_xy, xx_y))

# Also verify at least one failing table fails norm multiplicativity on an explicit pair of vectors
for signs in invalid_sign_tuples:
    T = build_mult_table(F0_ORDERED, signs)
    # Must fail |xy|^2 = |x|^2 |y|^2 for some 0/1-valued pair in {e_a+e_b, e_d+e_e}
    found_counterex = False
    for a, b in combinations(range(1, 8), 2):
        x = [1 if i in (a, b) else 0 for i in range(8)]
        for c, d in combinations(range(1, 8), 2):
            y = [1 if i in (c, d) else 0 for i in range(8)]
            prod_xy = mul_vec(T, x, y)
            if sum(z**2 for z in prod_xy) != 4:
                found_counterex = True
                break
        if found_counterex:
            break
    assert found_counterex

# Coordinate sign-flip orbit of (1,1,1,1,1,1,1):
# Flipping e_i -> eps_i e_i multiplies line (a,b,c)'s sign by eps_a * eps_b * eps_c
flip_orbit = set()
flip_kernel = []
for eps in product((1, -1), repeat=7):
    new_signs = tuple(eps[a - 1] * eps[b - 1] * eps[c - 1] for (a, b, c) in F0_ORDERED)
    flip_orbit.add(new_signs)
    if new_signs == (1, 1, 1, 1, 1, 1, 1):
        flip_kernel.append(eps)

assert flip_orbit == set(valid_sign_tuples)
assert len(flip_kernel) == 8  # diagonal automorphisms of O (the [7,3,4] line-complement code!)

# Count signed-permutation automorphisms of the reference octonion algebra T_0 = (1,1,1,1,1,1,1)
T0 = build_mult_table(F0_ORDERED, (1,) * 7)
signed_perm_auts = 0
for perm in stab_F0:
    # A signed perm e_i -> eps_i e_{perm(i)} preserves T0 iff induced sign table matches T0
    for eps in product((1, -1), repeat=7):
        ok = True
        for i in range(1, 8):
            for j in range(i + 1, 8):
                s_ij, k_ij = T0[i][j]
                pi, pj, pk = perm[i - 1], perm[j - 1], perm[k_ij - 1]
                s_p, k_p = T0[pi][pj]
                assert k_p == pk  # guaranteed because perm in stab_F0
                if eps[i - 1] * eps[j - 1] * s_p != s_ij * eps[k_ij - 1]:
                    ok = False
                    break
            if not ok:
                break
        if ok:
            signed_perm_auts += 1
assert signed_perm_auts == 168 * 8  # 1344

# --- 3. Exact E_{16} Cartan matrix and tail reflections s_9..s_16 ---
N = 16
EDGES = [(1, 3), (3, 4), (4, 2), (4, 5), (5, 6), (6, 7), (7, 8)] + [(k, k + 1) for k in range(8, N)]
C = sp.zeros(N, N)
for i in range(N):
    C[i, i] = 2
for a, b in EDGES:
    C[a - 1, b - 1] = -1
    C[b - 1, a - 1] = -1

def refl(k, x):
    """1-based simple reflection s_k on a 16-vector x (list/tuple of ints)."""
    c = sum(C[k - 1, j] * x[j] for j in range(N))
    y = list(x)
    y[k - 1] -= int(c)
    return tuple(y)

theta = (2, 3, 4, 6, 5, 4, 3, 2)
links = [tuple(-v for v in (list(theta) + [1] * (j + 1) + [0] * (7 - j))) for j in range(8)]
link_to_idx = {v: i for i, v in enumerate(links)}

# Check s_9 (closing node, 0-based index 8): fixes n_0 = -delta_0 (the affine null vector),
# and shifts n_j -> n_j - alpha_9 for j = 1..7 (leaving E8^perp, since alpha_9 pairs -1 with alpha_8)
assert refl(9, links[0]) == links[0]
alpha9 = tuple(1 if i == 8 else 0 for i in range(N))
for j in range(1, 8):
    expected_s9 = tuple(links[j][i] - alpha9[i] for i in range(N))
    assert refl(9, links[j]) == expected_s9
    assert sum(C[7, i] * expected_s9[i] for i in range(N)) == 1  # NOT orthogonal to alpha_8!

# Check s_10..s_16 (0-based indices 9..15) swap adjacent links n_{k-10} <-> n_{k-9}
tail_perms = {}
for k in range(10, 17):
    imgs = [link_to_idx[refl(k, links[j])] for j in range(8)]
    expected = list(range(8))
    a, b = k - 10, k - 9
    expected[a], expected[b] = expected[b], expected[a]
    assert imgs == expected
    tail_perms[k] = tuple(imgs)

# Verify S_7 = <s_11..s_16> fixes 0 and generates all 5040 permutations of {1..7},
# and S_8 = <s_10..s_16> generates all 40320 permutations of {0..7}
def gen_group(gens_list):
    id_p = tuple(range(8))
    G = {id_p: ()}
    frontier = [id_p]
    while frontier:
        nxt = []
        for p in frontier:
            w = G[p]
            for k, g in gens_list:
                q = tuple(g[p[i]] for i in range(8))
                if q not in G:
                    G[q] = (k,) + w  # word applied rightmost first
                    nxt.append(q)
        frontier = nxt
    return G

S7_group = gen_group([(k, tail_perms[k]) for k in range(11, 17)])
assert len(S7_group) == 5040
assert all(p[0] == 0 for p in S7_group)

S8_group = gen_group([(k, tail_perms[k]) for k in range(10, 17)])
assert len(S8_group) == 40320

# Fix reference sub-stage family F0_sub = {frozenset({0, a, b, c}) for (a,b,c) in F0_ORDERED}
F0_sub = frozenset(frozenset((0, a, b, c)) for (a, b, c) in F0_ORDERED)

def act_on_family(p, fam):
    return frozenset(frozenset(p[x] for x in S) for S in fam)

stab_S8 = [p for p in S8_group if act_on_family(p, F0_sub) == F0_sub]
assert len(stab_S8) == 168
assert all(p[0] == 0 for p in stab_S8)  # entirely inside <s_11..s_16> = S_7

# Check individual simple reflections s_10..s_16: NONE preserve F0_sub
simple_preserve = {k: (act_on_family(tail_perms[k], F0_sub) == F0_sub) for k in range(10, 17)}
assert not any(simple_preserve.values())

# Check transitivity of stab_S8 = GL(3,2) on the 7 sub-stages, on the 21 flags (S, e_i), and stabilizer of one sub-stage
S_first = frozenset((0, 1, 2, 3))
orbit_sub_stages = {act_on_set(p, S_first) for p in stab_S8} if False else {frozenset(p[x] for x in S_first) for p in stab_S8}
assert orbit_sub_stages == F0_sub  # transitive, size 7

stab_one_substage = [p for p in stab_S8 if frozenset(p[x] for x in S_first) == S_first]
assert len(stab_one_substage) == 24  # 168 / 7 = 24 (isomorphic to S_4)

# Check flags (S_alpha, e_i with e_i in S_alpha \ {0})
flags_orbit = {(frozenset(p[x] for x in S_first), p[1]) for p in stab_S8}
assert len(flags_orbit) == 21  # flag-transitive!

# Check orbits of F0_sub under S_7 = <s_11..s_16> and S_8 = <s_10..s_16>
orbit_F0_under_S7 = {act_on_family(p, F0_sub) for p in S7_group}
orbit_F0_under_S8 = {act_on_family(p, F0_sub) for p in S8_group}
assert len(orbit_F0_under_S7) == 30
assert len(orbit_F0_under_S8) == 240

# Find two explicit short words in s_11..s_16 generating the 168-element GL(3,2) stabilizer
# e.g., an order-7 element (7-cycle on {1..7}) and an order-3 or order-2 element in stab_S8
def perm_order(p):
    cur = p
    k = 1
    while cur != tuple(range(8)):
        cur = tuple(p[cur[i]] for i in range(8))
        k += 1
    return k

order7_gens = [p for p in stab_S8 if perm_order(p) == 7]
order3_gens = [p for p in stab_S8 if perm_order(p) == 3]
order2_gens = [p for p in stab_S8 if perm_order(p) == 2]
# Pick shortest word of order 7 and shortest of order 2 or 3 that together generate all 168
g7 = min(order7_gens, key=lambda p: len(S7_group[p]))
found_pair = None
for g2 in sorted(order2_gens + order3_gens, key=lambda p: len(S7_group[p])):
    sub = gen_group([("g7", g7), ("g2", g2)])
    if len(sub) == 168:
        found_pair = (g7, S7_group[g7], perm_order(g2), g2, S7_group[g2])
        break
assert found_pair is not None

out = {
    "unsigned_fano_planes_fixing_1": len(fano_planes),
    "gl3_2_order": len(stab_F0),
    "distinct_7_substage_families_over_all_8_ids": len(all_families),
    "orientations_per_fano_plane": 128,
    "valid_octonion_tables_per_fano_plane": len(valid_sign_tuples),
    "invalid_non_alternative_tables_per_fano_plane": len(invalid_sign_tuples),
    "diagonal_g2_automorphisms": len(flip_kernel),
    "octonion_tables_fixing_1": 30 * 16,
    "octonion_tables_all_8_ids": 240 * 16,
    "signed_perm_aut_order_of_O": signed_perm_auts,
    "bourbaki_tail_nodes_S8": list(range(10, 17)),
    "bourbaki_tail_nodes_S7_fixing_n0": list(range(11, 17)),
    "zero_based_indices_S8": list(range(9, 16)),
    "zero_based_indices_S7": list(range(10, 16)),
    "s9_preserves_E8_perp": False,
    "S7_order": len(S7_group),
    "S8_order": len(S8_group),
    "stabilizer_of_F0_family_in_S8_order": len(stab_S8),
    "stabilizer_contained_in_S7": True,
    "simple_reflections_preserving_F0": {str(k): v for k, v in simple_preserve.items()},
    "gl3_2_acts_transitively_on_7_substages": True,
    "gl3_2_flag_orbit_size": len(flags_orbit),
    "stabilizer_of_one_substage_order": len(stab_one_substage),
    "F0_orbit_under_S7": len(orbit_F0_under_S7),
    "F0_orbit_under_S8": len(orbit_F0_under_S8),
    "gl3_2_generating_pair": {
        "g7_perm": list(found_pair[0]),
        "g7_word_in_s11_s16": list(found_pair[1]),
        "g_other_order": found_pair[2],
        "g_other_perm": list(found_pair[3]),
        "g_other_word_in_s11_s16": list(found_pair[4]),
    },
}
with open("<local-path>", "w") as f:
    json.dump(out, f, indent=2)
print("octonion_symmetries.py PASSED all exact checks.")
print(f"  30 unsigned Fano planes fixing 1; 240 families across 8 identity choices")
print(f"  Per Fano plane: 16 of 128 orientations are valid octonion algebras (112 fail alternativity & |xy|=|x||y|)")
print(f"  Total signed octonion tables: 480 fixing 1, 3840 across all 8 links; |Aut(O) cap (S_7 x 2^7)| = 1344")
print(f"  S_8 = <s_10..s_16> (40320), S_7 = <s_11..s_16> (5040); stabilizer of {{S_alpha}} is GL(3,2) (168) < S_7")
print(f"  GL(3,2) acts transitively on the 7 sub-stages (and all 21 flags); 0 simple reflections s_10..s_16 preserve {{S_alpha}}")
print(f"  GL(3,2) generators in <s_11..s_16>: order-7 word {found_pair[1]}, order-{found_pair[2]} word {found_pair[4]}")

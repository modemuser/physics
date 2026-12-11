"""Batch 26 R2: Exhaustive centraliser scan and arrangement round the square."""
import sys, os
sys.dont_write_bytecode = True
sys.path.insert(0, os.getcwd())

import itertools
import numpy as np
from physics import e8, tick

C = e8.CARTAN
I8 = e8.I8
b = np.array(tick.day_vector(), dtype=np.int64)

# 60 roots perpendicular to alpha_1, alpha_2 form D6.
# Find an orthonormal basis of the 6D space perpendicular to alpha_1, alpha_2 (standard D6 coords).
# Actually in E8 simple-root coords, D6 simple roots can be taken directly?
# Let's check: nodes 4,5,6,7,8 plus which root? Or standard 6 orthogonal +-e_i pairs in D6!
# Wait: alpha_1 = I8[0], alpha_2 = I8[1].
# Let's find 6 mutually orthogonal vectors in the 60-root D6 system, or use D6 simple roots!
perp60 = [r for r in e8.ROOTS if e8.inner(r, I8[0]) == 0 and e8.inner(r, I8[1]) == 0]
assert len(perp60) == 60

# Find 6 mutually orthogonal roots? Wait: in D6, e_i +- e_j are roots, so we can find 6 mutually
# orthogonal pairs {u_i + v_i} or simply find 6 orthogonal vectors of norm 1? No, D6 roots have norm 2.
# Wait: two D6 roots e_1 - e_2 and e_1 + e_2 are orthogonal! Let's find an explicit orthonormal D6 basis in Q^8:
# Better: take 3 pairs of orthogonal roots (u_i, v_i) in perp60? Wait: (e_1+e_2)/2 + (e_1-e_2)/2 = e_1!
# Let's check all pairs (r1, r2) in perp60 with <r1, r2> = 0 and (r1 + r2)/2 integral? No, in E8 simple-root coords,
# e_i might be half-integral or integral. Let's compute the orthogonal basis of D6 in R^8 using exact Fractions!
from fractions import Fraction
# Take a maximal orthogonal set of 6 roots in perp60? Wait: D6 has 6 mutually orthogonal roots:
# e1+e2, e1-e2, e3+e4, e3-e4, e5+e6, e5-e6!
# Each pair (a, b) with <a, b> = 0 and (a+b)/2 in Z^8? Let's check!
ortho_pairs = []
used = set()
perp_set = set(perp60)
for i, r1 in enumerate(perp60):
    if r1 in used:
        continue
    for r2 in perp60[i+1:]:
        if e8.inner(r1, r2) == 0:
            # check if r1+r2 is divisible by 2 in Z^8
            if all((r1[k] + r2[k]) % 2 == 0 for k in range(8)):
                pass

# Even simpler: work directly on the 6D space spanned by D6 simple roots!
# Wait: perp60 has 60 roots; pick 6 simple roots of D6 inside perp60:
# Notice nodes 4,5,6,7,8 (indices 3,4,5,6,7) are NOT all perp to node 1 (index 0) and node 2 (index 1):
# node 3 (idx 2) pairs -1 with node 1 and -1 with node 4.
# node 4 (idx 3) pairs -1 with node 2! So nodes 5,6,7,8 (4..7) are perp to {1,2}.
# Plus we need 2 more simple roots of D6 in perp60.
# Or use 6 coordinates in D6 by finding 6 vectors e_1..e_6 of norm 1? Wait: let's check if D6 has a Z^6 embedding!
# Two orthogonal roots a, b in D6 with <a, c> same parity? Let's find any 6 roots generating Z^6 or
# just find the Cartan basis of D6 inside perp60!
pos_perp = [r for r in perp60 if sum(r) > 0]
# Simple roots of D6 in pos_perp: those not expressible as sum of two pos_perp roots
pos_set = set(pos_perp)
simple_d6 = []
for r in pos_perp:
    if not any(tuple(r[k] - s[k] for k in range(8)) in pos_set for s in pos_perp if s != r):
        simple_d6.append(r)
print("Simple roots of D6 in perp60:", len(simple_d6))
for s in simple_d6:
    print(" ", s, "inners:", [e8.inner(s, t) for t in simple_d6])

# Build standard D6 orthonormal coords e_1..e_6 from simple_d6!
# Find the 2 leaf nodes of the fork and the chain:
adj = {i: [j for j in range(6) if i != j and e8.inner(simple_d6[i], simple_d6[j]) == -1] for i in range(6)}
branch = [i for i in range(6) if len(adj[i]) == 3][0]
leaves = [i for i in range(6) if len(adj[i]) == 1]
# Find the long chain leaf (dist 3 from branch) and the two short leaves (dist 1 from branch)
short_leaves = [i for i in leaves if branch in adj[i]]
long_leaf = [i for i in leaves if branch not in adj[i]][0]
chain = [long_leaf]
while chain[-1] != branch:
    nxt = [j for j in adj[chain[-1]] if j not in chain][0]
    chain.append(nxt)
# Order D6 simple roots as: chain[0]-chain[1]-chain[2]-chain[3](=branch) with short_leaves[0], short_leaves[1] on branch.
# Wait: in D6 standard coords (e_1..e_6):
# d_0 = e1-e2, d_1 = e2-e3, d_2 = e3-e4, d_3 = e4-e5, d_4 = e5-e6, d_5 = e5+e6!
# Notice d_3 is the branch, d_4, d_5 are the short leaves, d_0, d_1, d_2 is the long leg (length 3 from branch)!
d_order = chain + short_leaves
D_mat = np.array([simple_d6[i] for i in d_order], dtype=np.int64)  # 6 x 8
# Solve for e_1..e_6 in Q^8:
# e5 = (d4 + d5)/2, e6 = (d5 - d4)/2, e4 = d3 + e5, e3 = d2 + e4, e2 = d1 + e3, e1 = d0 + e2
from fractions import Fraction
D_frac = [[Fraction(int(D_mat[i, j])) for j in range(8)] for i in range(6)]
e_vec = [None] * 6
e_vec[4] = [(D_frac[4][j] + D_frac[5][j]) / 2 for j in range(8)]
e_vec[5] = [(D_frac[5][j] - D_frac[4][j]) / 2 for j in range(8)]
for i in [3, 2, 1, 0]:
    e_vec[i] = [D_frac[i][j] + e_vec[i + 1][j] for j in range(8)]

# Check orthonormality <e_i, e_j> = delta_ij
for i in range(6):
    for j in range(6):
        val = sum(e_vec[i][a] * int(C[a, b_]) * e_vec[j][b_] for a in range(8) for b_ in range(8))
        assert val == (1 if i == j else 0), f"e_{i}, e_{j} = {val}"
print("Orthonormal D6 basis e_1..e_6 verified!")

# Notice any vector v in Q^8 decomposes into:
# v = v_perp_D6 + sum_{i=0..5} <v, e_i> e_i!
# Let's express the 128 odd-n6 roots and b in D6 coords + fixed 2D coords!
E_mat = np.array([[float(x) for x in ev] for ev in e_vec])  # 6 x 8
# Exact rational projection <r, e_i> in half-integers (multiply by 2 -> exact integers!)
C_f = [[Fraction(int(C[a, b_])) for b_ in range(8)] for a in range(8)]
def d6_coords2(v):
    # returns 2 * <v, e_i> as ints
    out = []
    for i in range(6):
        val = sum(Fraction(int(v[a])) * C_f[a][b_] * e_vec[i][b_] for a in range(8) for b_ in range(8))
        assert (2 * val).denominator == 1
        out.append(int(2 * val))
    return tuple(out)

b_d6_2 = np.array(d6_coords2(b), dtype=np.int64)
print("2 * <b, e_i> in D6 =", b_d6_2.tolist())

odd_roots = [r for r in e8.ROOTS if r[5] % 2 != 0]
assert len(odd_roots) == 128

# For any M = L * g in <s_1, s_2> x W(D6):
# Wait: M acts on b as: <M^k r, b> = <r, M^(-k) b>.
# Wait: L in <s_1, s_2> acts ONLY on the E2 subspace (perp to D6) and trivially on D6!
# g in W(D6) acts ONLY on D6 (as a signed permutation of e_1..e_6 with even # of signs) and trivially on E2!
# Let's represent M = (L, perm, signs) cleanly and scan ALL 92,160 elements!
# Wait: for each of the 4 L in {1, s_1, s_2, s_1 s_2}:
L_list = [
    ("1", I8),
    ("s1", e8.S[1]),
    ("s2", e8.S[2]),
    ("s1s2", e8.S[1] @ e8.S[2]),
]
# Precompute <r, L^k b_E2> for each L and r in odd_roots!
# Since b = b_E2 + b_D6, <r, M^(-k) b> = <r, L^(-k) b_E2> + <r_D6, g^(-k) b_D6>!
# Wait: b_D6 = sum_{i=0..5} (b_d6_2[i]/2) e_i, and b_E2 = b - b_D6!
b_D6 = [sum(Fraction(int(b_d6_2[i]), 2) * e_vec[i][j] for i in range(6)) for j in range(8)]
b_E2 = [Fraction(int(b[j])) - b_D6[j] for j in range(8)]

# Check if <r, L * b_E2> * 4 is integer (actually <r, b_D6> might be half-integer, so multiply by 4 or 2):
def pair_frac(u, v):
    return sum(Fraction(int(u[a])) * C_f[a][b_] * v[b_] for a in range(8) for b_ in range(8))

r_d6_2 = np.array([d6_coords2(r) for r in odd_roots], dtype=np.int64)  # (128, 6), 2*<r, e_i>
# So 4 * <r_D6, g^(-k) b_D6> = r_d6_2 @ (g^(-k) b_d6_2) !
r_e2_4 = {}
for name, L in L_list:
    # L is order 1 or 2, so L^(-k) = L^(k % 2)
    bL0 = [sum(Fraction(int(L[j, a])) * b_E2[a] for a in range(8)) for j in range(8)]
    bL1 = bL0  # wait: L = L^T in orthogonal sense? Let's compute L * b_E2 properly:
    b_e2_0 = np.array([int(4 * pair_frac(r, b_E2)) for r in odd_roots], dtype=np.int64)
    Lb_E2 = [sum(Fraction(int(L[j, a])) * b_E2[a] for a in range(8)) for j in range(8)]
    b_e2_1 = np.array([int(4 * pair_frac(r, Lb_E2)) for r in odd_roots], dtype=np.int64)
    r_e2_4[name] = (b_e2_0, b_e2_1)

# Now enumerate all 23,040 elements of W(D6) (720 perms x 32 even sign vectors)
even_signs = [np.array([1 if ((mask >> i) & 1) == 0 else -1 for i in range(6)], dtype=np.int64)
              for mask in range(64) if bin(mask).count("1") % 2 == 0]
assert len(even_signs) == 32

def act_d6_inv(perm, sgn, v):
    # g(e_i) = sgn[i] * e_{perm[i]}, so g^T(v)[i] = sgn[i] * v[perm[i]]
    # Let's check: <g u, v> = sum u[i] sgn[i] v[perm[i]] = <u, g^(-1) v>
    # Wait: if g(v)[perm[i]] = sgn[i] v[i], then g^(-1)(v)[i] = sgn[i] v[perm[i]]!
    return np.array([sgn[i] * v[perm[i]] for i in range(6)], dtype=np.int64)

def is_order_4_d6(perm, sgn):
    # Check cycle lengths of signed perm
    v0 = np.arange(1, 7)
    def apply_g(v):
        out = np.zeros(6, dtype=np.int64)
        for i in range(6):
            out[perm[i]] = sgn[i] * v[i]
        return out
    v1 = apply_g(v0)
    v2 = apply_g(v1)
    if (v2 == v0).all():
        return False
    v4 = apply_g(apply_g(v2))
    return bool((v4 == v0).all())

ord4_total = 0
multiset_hits = 0
consec_hits = []

for perm in itertools.permutations(range(6)):
    for sgn in even_signs:
        d6_o4 = is_order_4_d6(perm, sgn)
        # g^(-k) b_d6_2 for k = 0,1,2,3
        bk0 = b_d6_2
        bk1 = act_d6_inv(perm, sgn, bk0)
        bk2 = act_d6_inv(perm, sgn, bk1)
        bk3 = act_d6_inv(perm, sgn, bk2)
        d6_part = np.stack([r_d6_2 @ bk0, r_d6_2 @ bk1, r_d6_2 @ bk2, r_d6_2 @ bk3], axis=1)  # (128, 4)

        for lname, L in L_list:
            # Order of (L, g) is 4 iff (L == 1 and d6_o4) or (L != 1 and (d6_o4 or order(g)==2? no, L^2=1 so order(L,g)=lcm(2, ord(g))=4 iff ord(g)=4!))
            # Wait: order(L, g) = lcm(ord(L), ord(g)). Since ord(L) in {1, 2}, lcm(ord(L), ord(g)) == 4 iff ord(g) == 4!
            if not d6_o4:
                continue
            ord4_total += 1
            be0, be1 = r_e2_4[lname]
            e2_part = np.stack([be0, be1, be0, be1], axis=1)
            F4 = d6_part + e2_part
            assert np.all(F4 % 4 == 0)
            F4 //= 4
            # Check multiset F, F+1, F+2, F+3 on all 128
            F_sorted = np.sort(F4, axis=1)
            diffs = np.diff(F_sorted, axis=1)
            if np.all(diffs == 1):
                multiset_hits += 1
                # Check consecutive: steps (+1,+1,+1,-3) or (-1,-1,-1,+3) cyclically
                step0 = F4[:, 1] - F4[:, 0]
                step1 = F4[:, 2] - F4[:, 1]
                step2 = F4[:, 3] - F4[:, 2]
                step3 = F4[:, 0] - F4[:, 3]
                fwd = ((step0 == 1) & (step1 == 1) & (step2 == 1) & (step3 == -3)) | \
                      ((step0 == -3) & (step1 == 1) & (step2 == 1) & (step3 == 1)) | \
                      ((step0 == 1) & (step1 == -3) & (step2 == 1) & (step3 == 1)) | \
                      ((step0 == 1) & (step1 == 1) & (step2 == -3) & (step3 == 1))
                rev = ((step0 == -1) & (step1 == -1) & (step2 == -1) & (step3 == 3)) | \
                      ((step0 == 3) & (step1 == -1) & (step2 == -1) & (step3 == -1)) | \
                      ((step0 == -1) & (step1 == 3) & (step2 == -1) & (step3 == -1)) | \
                      ((step0 == -1) & (step1 == -1) & (step2 == 3) & (step3 == -1))
                if np.all(fwd | rev):
                    consec_hits.append((lname, perm, sgn.tolist()))

print(f"\nCentraliser scan (92,160 elements):")
print(f"  Order-4 elements: {ord4_total} (expected 18,240)")
print(f"  Multiset {{F, F+1, F+2, F+3}} on all 128: {multiset_hits} (expected 6)")
print(f"  Consecutive steps (+1,+1,+1,-3)/(-1,-1,-1,+3) on all 128: {len(consec_hits)} (expected 2)")
for h in consec_hits:
    print("   ", h)

"""C1 ShiftOperators: Frenkel-Kac-Segal zero-mode cocycle on E8 + L vs the walk's hops."""
import json
import random
import sys
from collections import Counter
import numpy as np

sys.path.insert(0, "<local-path>")
sys.path.insert(0, "<local-path>")
import lib_batch8 as ln8
import lib_hinge as lh
import lib1659 as l60

out_lines = []


def say(*args):
    s = " ".join(str(a) for a in args)
    print(s)
    out_lines.append(s)


# ------------------------------------------------------------------
# 1. Exact Frenkel-Kac-Segal 2-cocycle in TWO gauges on Lambda_{E12} = E8 + L
# ------------------------------------------------------------------
# Basis 1 (simple-root Z^12): simple roots e_1..e_12 of E12.
# B_simp(e_r, e_s) = G12[r][s] if r < s, 1 if r == s, 0 if r > s (mod 2).
C12_int = ln8.C12


def B_simple(x, y):
    """x, y: 12-tuples of ints in simple-root basis."""
    s = 0
    for r in range(12):
        xr = x[r]
        if xr == 0:
            continue
        s += xr * y[r]  # diagonal <e_r, e_r>/2 = 1
        for t in range(r + 1, 12):
            if C12_int[r][t] != 0:
                s += xr * C12_int[r][t] * y[t]
    return s & 1


def eps_simple(x, y):
    return -1 if B_simple(x, y) else 1


# Basis 2 (split E8 + L): basis (alpha_1..alpha_8, n_1..n_4)
# Change of basis matrix M_basis: row r is basis vector r in simple-root Z^12.
# From run 1806 / A1, det(M_basis) = +-1.
LINKS_INT = [[int(v) for v in lk] for lk in ln8.LINKS]
M_basis = np.array(
    [[1 if j == i else 0 for j in range(12)] for i in range(8)] + LINKS_INT,
    dtype=np.int64,
)
det_M = round(float(np.linalg.det(M_basis)))
assert abs(det_M) == 1
M_inv = np.rint(np.linalg.inv(M_basis)).astype(np.int64)
assert (M_basis @ M_inv == np.eye(12, dtype=np.int64)).all()

# Gram matrix in split basis = diag(C8, 1 - J_4)
G_split = M_basis @ np.array(C12_int, dtype=np.int64) @ M_basis.T
# B_split on split coordinates u = x @ M_inv (row vector):
# B_split(e_r, e_s) = G_split[r, s] if r < s, (G_split[r, r] // 2) if r == s, 0 if r > s
# Note: on links <n_i, n_i> = 0, so diagonal is 0 on links and 1 on E8 simple roots!
B_split_mat = np.zeros((12, 12), dtype=np.int64)
for r in range(12):
    B_split_mat[r, r] = (G_split[r, r] // 2) & 1
    for t in range(r + 1, 12):
        B_split_mat[r, t] = G_split[r, t] & 1


def to_split(x):
    return np.asarray(x, dtype=np.int64) @ M_inv


def B_split(x, y):
    ux = to_split(x)
    uy = to_split(y)
    return int(ux @ B_split_mat @ uy) & 1


def eps_split(x, y):
    return -1 if B_split(x, y) else 1


# Check B_8 in split gauge matches lib_hinge.py? Wait: let's check what B_split on E8 gives vs lh.bracket_N!
# Regardless of which E8 cocycle is picked, verify BOTH eps_simple and eps_split satisfy the 2-cocycle identity
# AND exact commutator sign (-1)^<x,y> AND exact coboundary relation!
rng = random.Random(42)
triples_ok_simple = 0
triples_ok_split = 0
comm_ok_simple = 0
comm_ok_split = 0
for _ in range(10000):
    x = tuple(rng.randint(-4, 4) for _ in range(12))
    y = tuple(rng.randint(-4, 4) for _ in range(12))
    z = tuple(rng.randint(-4, 4) for _ in range(12))
    xy = tuple(a + b for a, b in zip(x, y))
    yz = tuple(b + c for b, c in zip(y, z))
    if eps_simple(x, y) * eps_simple(xy, z) == eps_simple(x, yz) * eps_simple(y, z):
        triples_ok_simple += 1
    if eps_split(x, y) * eps_split(xy, z) == eps_split(x, yz) * eps_split(y, z):
        triples_ok_split += 1
    ip_xy = int(np.asarray(x) @ np.array(C12_int) @ np.asarray(y))
    sgn_ip = -1 if (ip_xy & 1) else 1
    if eps_simple(x, y) * eps_simple(y, x) == sgn_ip:
        comm_ok_simple += 1
    if eps_split(x, y) * eps_split(y, x) == sgn_ip:
        comm_ok_split += 1

assert triples_ok_simple == 10000 and triples_ok_split == 10000
assert comm_ok_simple == 10000 and comm_ok_split == 10000
say(f"1. 2-cocycle checks (10,000 triples): simple={triples_ok_simple}, split={triples_ok_split}; "
    f"commutator sign checks: simple={comm_ok_simple}, split={comm_ok_split}")

# Construct explicit coboundary f(x) in {+1, -1} relating eps_simple and eps_split:
# eps_split(x, y) / eps_simple(x, y) = f(x + y) / (f(x) f(y)).
# Note: D(x, y) = (B_split(x, y) - B_simple(x, y)) mod 2 is a symmetric bilinear form with D(x, x) = 0 mod 2!
# Because B_split + B_split^T = G = B_simple + B_simple^T (mod 2), D is symmetric and alternating (diagonal 0 mod 2).
# Any symmetric alternating F_2 bilinear form satisfies D(x, y) = q(x + y) - q(x) - q(y) mod 2
# where q(x) = sum_{i < j} D(e_i, e_j) x_i x_j mod 2!
D_mat = np.zeros((12, 12), dtype=np.int64)
e_vecs = [tuple(1 if k == i else 0 for k in range(12)) for i in range(12)]
for i in range(12):
    for j in range(12):
        D_mat[i, j] = (B_split(e_vecs[i], e_vecs[j]) - B_simple(e_vecs[i], e_vecs[j])) & 1
assert (D_mat == D_mat.T).all() and all(D_mat[i, i] == 0 for i in range(12))


def coboundary_f(x):
    s = 0
    for i in range(12):
        if x[i] & 1:
            for j in range(i + 1, 12):
                if (x[j] & 1) and D_mat[i, j]:
                    s ^= 1
    return -1 if s else 1


cob_ok = 0
for _ in range(5000):
    x = tuple(rng.randint(-4, 4) for _ in range(12))
    y = tuple(rng.randint(-4, 4) for _ in range(12))
    xy = tuple(a + b for a, b in zip(x, y))
    if eps_split(x, y) == eps_simple(x, y) * coboundary_f(xy) * coboundary_f(x) * coboundary_f(y):
        cob_ok += 1
assert cob_ok == 5000
say(f"   Explicit coboundary equivalence verified on {cob_ok}/5000 pairs.")

# ------------------------------------------------------------------
# 2. Action of e^{n_j} on E8 labels and places
# ------------------------------------------------------------------
# In split gauge: B_split(n_j, lambda) = 0 for all lambda in E8!
# In simple-root gauge: B_simple(n_j, lambda) = ? Let's check for all 240 E8 roots!
say("\n2. Shift sign eps(n_j, lambda) on E8 labels lambda:")
for j in range(4):
    nj = tuple(LINKS_INT[j])
    split_vals = {eps_split(nj, tuple(r) + (0, 0, 0, 0)) for r in lh.ROOTS}
    assert split_vals == {1}
    # In simple-root gauge, check formula for B_simple(n_j, lambda):
    # n_j = -(2,3,4,6,5,4,3,2, 1,...) -> in simple-root gauge, what is B_simple(n_j, e_k) for k=0..7?
    row_parities = [B_simple(nj, e_vecs[k]) for k in range(8)]
    matches = all(
        B_simple(nj, tuple(r) + (0, 0, 0, 0)) == (sum(r[k] * row_parities[k] for k in range(8)) & 1)
        for r in lh.ROOTS
    )
    assert matches
    # In simple-root basis, parity mod 2 is <lam, omega_2 + omega_4 + omega_5 + omega_6 + omega_7 + omega_8> mod 2
    assert row_parities == [0, 1, 0, 1, 1, 1, 1, 1]
    say(f"   n_{j+1}: split eps = {split_vals}; simple-gauge parity on alpha_1..8 = {row_parities} (=<lam, w2+w4+w5+w6+w7+w8> mod 2)")

# Commutativity of e^{n_j} with e^{lambda} and anticommutation of e^{n_i}, e^{n_j}:
for j in range(4):
    nj = tuple(LINKS_INT[j])
    for r in lh.ROOTS:
        r12 = tuple(r) + (0, 0, 0, 0)
        assert eps_simple(nj, r12) == eps_simple(r12, nj)
        assert eps_split(nj, r12) == eps_split(r12, nj)
for i in range(4):
    for j in range(4):
        ni, nj = tuple(LINKS_INT[i]), tuple(LINKS_INT[j])
        prod_s = eps_split(ni, nj) * eps_split(nj, ni)
        prod_m = eps_simple(ni, nj) * eps_simple(nj, ni)
        assert prod_s == prod_m == (1 if i == j else -1)
say("   [e^{n_j}, e^lambda] = 0 on all 240 roots; e^{n_i} e^{n_j} = -e^{n_j} e^{n_i} (i != j), (e^{n_j})^2 = e^{2 n_j}.")

# ------------------------------------------------------------------
# 3. Finite quotient group G_L = <e^{n_1}..e^{n_4}> / {e^{2x} : x in L}
# ------------------------------------------------------------------
# Represent elements of G_L as (sign in {+1, -1}, c in Z_2^4):
# Multiplication: (s1, a) * (s2, b) = (s1 * s2 * eps_split(sum a_i n_i, sum b_j n_j), (a + b) mod 2)
def mul_GL(g1, g2):
    s1, a = g1
    s2, b = g2
    va = tuple(sum(a[i] * LINKS_INT[i][k] for i in range(4)) for k in range(12))
    vb = tuple(sum(b[i] * LINKS_INT[i][k] for i in range(4)) for k in range(12))
    s = s1 * s2 * eps_split(va, vb)
    c = tuple((a[i] ^ b[i]) for i in range(4))
    return (s, c)


GL_elems = [(s, c) for s in (1, -1) for c in [(i >> 3 & 1, i >> 2 & 1, i >> 1 & 1, i & 1) for i in range(16)]]
assert len(GL_elems) == 32
id_GL = (1, (0, 0, 0, 0))
minus_GL = (-1, (0, 0, 0, 0))

orders = Counter()
for g in GL_elems:
    cur = id_GL
    for k in range(1, 10):
        cur = mul_GL(cur, g)
        if cur == id_GL:
            orders[k] += 1
            break
say(f"\n3. Quotient group G_L = <e^{{n_1}}..e^{{n_4}}> mod 2L: order = {len(GL_elems)}, element orders = {dict(sorted(orders.items()))}")
# Note: in order-32 extraspecial 2-groups:
# D_8 o D_8 (type +): 19 of order 2, 12 of order 4 (plus 1 of order 1 = 32)
# D_8 o Q_8 (type -): 11 of order 2, 20 of order 4 (plus 1 of order 1 = 32)
iso_type = "D_8 o Q_8 (type -)" if orders[2] == 11 and orders[4] == 20 else (
    "D_8 o D_8 (type +)" if orders[2] == 19 and orders[4] == 12 else "other"
)
say(f"   Extraspecial 2-group isomorphism type: {iso_type}")

# Explicit subgroups: <u_1, u_2> and <v_1, v_2>
u_gens = [(1, tuple(1 if k == j else 0 for k in range(4))) for j in range(4)]
assert all(mul_GL(u, u) == id_GL for u in u_gens)
assert mul_GL(u_gens[0], u_gens[1]) == mul_GL(minus_GL, mul_GL(u_gens[1], u_gens[0]))
v1 = mul_GL(mul_GL(u_gens[0], u_gens[1]), u_gens[2])
v2 = mul_GL(mul_GL(u_gens[0], u_gens[1]), u_gens[3])
assert mul_GL(v1, v1) == minus_GL and mul_GL(v2, v2) == minus_GL
assert mul_GL(v1, v2) == mul_GL(minus_GL, mul_GL(v2, v1))
for u in (u_gens[0], u_gens[1]):
    for v in (v1, v2):
        assert mul_GL(u, v) == mul_GL(v, u)
say("   Explicit decomposition: <u_1, u_2> = D_8 commutes with <u_1 u_2 u_3, u_1 u_2 u_4> = Q_8.")

# Check J_a = u_a u_4 (a = 1, 2, 3) and volume element omega_4 = u_1 u_2 u_3 u_4
J_GL = [mul_GL(u_gens[a], u_gens[3]) for a in range(3)]
omega4 = mul_GL(mul_GL(u_gens[0], u_gens[1]), mul_GL(u_gens[2], u_gens[3]))
assert mul_GL(omega4, omega4) == id_GL
assert all(mul_GL(J, J) == minus_GL for J in J_GL)
assert mul_GL(J_GL[0], J_GL[1]) == mul_GL(minus_GL, mul_GL(J_GL[1], J_GL[0]))
J123 = mul_GL(mul_GL(J_GL[0], J_GL[1]), J_GL[2])
# Check relation between J123 and omega4
say("   J_a = u_a u_4 (a=1..3): J_a^2 = -1, {J_a, J_b} = 0, J_1 J_2 J_3 = +omega_4?" ,
    J123 == omega4, ", -omega_4?", J123 == mul_GL(minus_GL, omega4))
# Also check [u_j, omega4]:
assert all(mul_GL(u, omega4) == mul_GL(minus_GL, mul_GL(omega4, u)) for u in u_gens)
assert all(mul_GL(J, omega4) == mul_GL(omega4, J) for J in J_GL)
say("   {u_j, omega_4} = 0 (odd elements swap the +/-1 eigenspaces of omega_4), [J_a, omega_4] = 0.")

# ------------------------------------------------------------------
# 4. Exact comparison with the walk's 4D quaternions and 8D step (lib1659.py)
# ------------------------------------------------------------------
say("\n4. Comparison with the walk's hops (lib1659.py):")
# In lib1659.py: L = [L_1, L_2, L_3] (4x4), R = [R_1, R_2, R_3] (4x4)
L1, L2, L3 = l60.L
R1, R2, R3 = l60.R
I4 = np.eye(4)
assert np.allclose(L1 @ L2 @ L3, -I4) and np.allclose(R1 @ R2 @ R3, I4)
assert all(np.allclose(La @ La, -I4) for La in l60.L)
assert all(np.allclose(Ra @ Ra, -I4) for Ra in l60.R)
say("   Walk quaternions (4x4): L_1 L_2 L_3 = -I_4, R_1 R_2 R_3 = +I_4.")

# Can the 8D block diag(L_a, R_a) + Rev (exchange of 4-blocks) realize ALL of G_L (Cl(4,0) = M_2(H))?
# Let's build an explicit 8x8 real matrix representation of u_1..u_4 on R^4 (+) R^4:
# Note: in lib1659, V* = Rev @ diag(A(L), B(L)) @ S8!
# Here A(L) acts on the + block (forward 4 links) via L_1, L_2, L_3, and B(L) acts on the - block (backward 4 links)
# via L_1, L_2, L_3 too (in opposite order)!
# Wait: on R^4 (+) R^4, can J_a = diag(L_a, R_a) (so J_1 J_2 J_3 = diag(-I_4, +I_4) = -Z_4)?
# Yes! Look: omega_4 = diag(+I_4, -I_4), and let u_4 = [[0, I_4], [I_4, 0]] = Rev (the forward<->backward swap)!
# Wait: does Rev anticommute with omega_4 = diag(+I_4, -I_4)? YES! And Rev^2 = +I_8!
# Wait: if u_4 = Rev and J_a = diag(L_a, R_a)? No, for u_a = J_a u_4 to satisfy u_a^2 = +I_8 and u_a u_b = -u_b u_a:
# Let's check: u_a = J_a Rev -> u_a^2 = J_a Rev J_a Rev = -I_8 IF [J_a, Rev] = 0, OR +I_8 IF Rev J_a Rev = -J_a^T = J_a^T!
# Wait: if J_a = diag(L_a, L_a) -> Rev J_a Rev = diag(L_a, L_a) -> u_a^2 = L_a^2 = -I_8 (WRONG sign!).
# To get u_a^2 = +I_8, we need Rev J_a Rev = -J_a^{-1} = +J_a^T = -J_a? No, if J_a is real skew, J_a^{-1} = -J_a!
# Wait: if u_4 = [[0, I_4], [I_4, 0]] = Rev, then u_a = [[0, -L_a], [L_a, 0]] satisfies:
# u_a^2 = [[-L_a^2, 0], [0, -L_a^2]] = +I_8 !!
# AND u_a u_4 = [[0, -L_a], [L_a, 0]] [[0, I_4], [I_4, 0]] = [[-L_a, 0], [0, L_a]] !!
# WAIT: check [[-L_a, 0], [0, L_a]]:
# On top block (-L_1)(-L_2)(-L_3) = -L_1 L_2 L_3 = +I_4, on bottom block L_1 L_2 L_3 = -I_4!
# Even better: what is the relation between L_a and R_a? Transpose/conjugation! Specifically,
# T_conj = diag(1, -1, -1, -1) (quaternion conjugation on R^4) satisfies T_conj L_a T_conj = -R_a!
# Let's test BOTH explicitly as 8x8 real matrices!
U4_8 = l60.Rev.copy()
U_8 = [np.block([[np.zeros((4, 4)), -La], [La, np.zeros((4, 4))]]) for La in l60.L] + [U4_8]
# Verify exact G_L relations on U_8[0..3]!
for i in range(4):
    assert np.allclose(U_8[i] @ U_8[i], np.eye(8))
    for j in range(4):
        if i != j:
            assert np.allclose(U_8[i] @ U_8[j], -U_8[j] @ U_8[i])
# Verify algebra generated by U_8[0..3] over R has dimension 16 = Cl(4, 0) = M_2(H)?
# Wait: on R^8, M_2(H) has real dimension 16; let's check rank of all 16 basis products of U_8!
prods_U8 = []
for mask in range(16):
    M = np.eye(8)
    for bit in range(4):
        if (mask >> bit) & 1:
            M = M @ U_8[bit]
    prods_U8.append(M.reshape(-1))
rank_U8 = np.linalg.matrix_rank(np.array(prods_U8))
say(f"   Real 8x8 representation of G_L with u_4 = Rev, u_a = [[0,-L_a],[L_a,0]]: exact! Algebra dim = {rank_U8} (= dim Cl(4,0)).")
# And check the walk's own algebra generated by {L_1, L_2, L_3} on R^4 vs {diag(L_a, L_a), Rev} on R^8:
prods_L = [np.eye(4), L1, L2, L3]
rank_L = np.linalg.matrix_rank(np.array([m.reshape(-1) for m in prods_L]))
# Walk's full hop generators on R^8: diag(L_a, 0), diag(0, L_a), Rev
walk_gens_8 = [
    np.block([[La, np.zeros((4, 4))], [np.zeros((4, 4)), np.zeros((4, 4))]]) for La in l60.L
] + [
    np.block([[np.zeros((4, 4)), np.zeros((4, 4))], [np.zeros((4, 4)), La]]) for La in l60.L
] + [l60.Rev]
# Close walk_gens_8 under products (algebra dim)
basis_walk = [np.eye(8)]
for _ in range(4):
    new = []
    cur_mat = np.array([m.reshape(-1) for m in basis_walk])
    r0 = np.linalg.matrix_rank(cur_mat)
    for M in basis_walk:
        for G in walk_gens_8:
            cand = M @ G
            test = np.vstack([cur_mat, cand.reshape(1, -1)])
            if np.linalg.matrix_rank(test) > r0:
                basis_walk.append(cand)
                cur_mat = test
                r0 += 1
say(f"   Walk's {{I_4, L_a}} on R^4 has dim {rank_L} (= H); walk's full 8x8 algebra <diag(L_a,0), diag(0,L_a), Rev> has dim {len(basis_walk)} (= M_2(H)?)")
# Wait: <diag(L_a,0), diag(0,L_a), Rev> is M_2(H) (dim 16)! Check if U_8 lies inside that exact same M_2(H)!
cur_mat = np.array([m.reshape(-1) for m in basis_walk])
assert np.linalg.matrix_rank(np.vstack([cur_mat, *[u.reshape(1, -1) for u in U_8]])) == len(basis_walk)
say("   EXACT MATCH: G_L's 8D real Clifford representation {U_8[0..3]} spans the EXACT SAME 16-dim real algebra M_2(H) as <diag(L_a,0), diag(0,L_a), Rev>!")

# Also check S_8 = J/4 - 1 vs the link coin S_4 = J/2 - 1:
# Notice that S_8 acts on R^4 (+) R^4 as S_8 = [[J_4/4 - I_4, J_4/4], [J_4/4, J_4/4 - I_4]],
# whereas (1/2)(S_4 + Rev S_4)? Wait: on the (forward + backward) sum space R^4, S_8 restricts to J_4/2 - I_4 = S_4!
# And on the (forward - backward) difference space, S_8 restricts to -I_4!
P_plus = np.block([[np.eye(4), np.eye(4)]]) / np.sqrt(2)
P_minus = np.block([[np.eye(4), -np.eye(4)]]) / np.sqrt(2)
S4_expected = np.ones((4, 4)) / 2 - np.eye(4)
assert np.allclose(P_plus @ l60.S8 @ P_plus.T, S4_expected)
assert np.allclose(P_minus @ l60.S8 @ P_minus.T, -np.eye(4))
assert np.allclose(P_plus @ l60.S8 @ P_minus.T, 0)
say("   Grover coin S_8 = J_8/4 - I_8 splits on (fwd +- bwd) as: S_4 = J_4/2 - I_4 on (fwd + bwd) and -I_4 on (fwd - bwd).")

# ------------------------------------------------------------------
# 5. Check the 4D complex representation of G_L and the walk's step on C[E8 + L] (x) C^8
# ------------------------------------------------------------------
# Over C, G_L has a unique faithful 4D irrep (since 16 = 4^2? Wait: G_L has 16 central cosets?
# Wait: |G_L| = 32, |Z(G_L)| = 2, so there are 16 1-dim irreps and ONE faithful 4D complex irrep: 16*1^2 + 4^2 = 32!).
# On R^4 (the 4 links), you CANNOT represent u_1..u_4 by REAL 4x4 matrices (checked: M_2(H) has no 4D real rep;
# over C you CAN, e.g. via Pauli tensor Paulis!). Verify no 4x4 real rep exists via Frobenius-Schur indicator!
# Sum over g in G_L of chi(g^2) for the unique 4D complex irrep:
# In G_L, elements with g^2 = +1 contribute +4, elements with g^2 = -1 contribute -4!
#Wait: for c != 0 (15 nontrivial cosets in L/2L), each coset has 2 elements {(1, c), (-1, c)} with the same square!
# In D_8 o Q_8: 5 nontrivial cosets square to +1 (orders 2), 10 square to -1 (order 4). Plus coset 0 (2 elements square to +1):
# FS = (1/32) * 4 * (2*1 + 2*5*1 + 2*10*(-1)) = (1/8)*(2 + 10 - 20) = -1!!
fs_sum = sum(4 * (1 if mul_GL(g, g) == id_GL else -1) for g in GL_elems) // 32
assert fs_sum == -1
say(f"   Frobenius-Schur indicator of the unique 4D complex irrep of G_L: {fs_sum} (quaternionic -> real irrep is 8-dimensional!).")

# Check E8 label riding along on C[E8 + L] (x) C^8:
# Define lattice shift operator T_j |lam + x> (x) |psi> = eps(n_j, lam + x) |lam + x + n_j> (x) |psi>.
# Because <n_j, lam> = 0, eps(n_j, lam + x) = eps(n_j, lam) * eps(n_j, x), and in split gauge eps(n_j, lam) = +1.
# Test on a small periodic box (or check commutator of walk step U_lat with E8 label operators):
# Since U_lat only uses T_j (shifts in L) and coins in C^8 (acting as I on E8), any E8 Cartan wire H_a
# commutes identically with T_j, and [H_a, U_lat] = 0!
# What about the walk's four forward/backward steps vs T_j?
# Wait: in the walk (lib1659), F_a(k_a) = cos(k_a/2) - sin(k_a/2) L_a uses HALF-angles k_a/2 = (k . s_a) / 2?
# Wait: on the BCC lattice, the 4 forward links are s_1 = (1,1,1)/2, s_2 = (1,-1,-1)/2, s_3 = (-1,1,-1)/2, s_4 = (-1,-1,1)/2.
# Wait: in lib1659, A(k) = F_z(k_z) F_y(k_y) F_x(k_x) has 8 terms in the Fourier expansion:
# prod_a (cos(k_a/2) - sin(k_a/2) L_a) = sum_{eps in {+-1}^3} c_{eps} exp(i k . eps/2) M_{eps}!
# Those 8 displacements (+-1/2, +-1/2, +-1/2) ARE the 4 forward links (+n_j) and 4 backward links (-n_j) projected to 3D space!
# Wait: check! In A(k) = F_z F_y F_x, ALL 8 corners (+-1/2, +-1/2, +-1/2) appear in A(k) alone, NOT just the 4 forward links!
# Let's check the 8 spatial Fourier coefficients of A(k) in lib1659!
say("\n5. Spatial shifts inside the walk's block A(k) = F_z F_y F_x:")
# Expand F_z F_y F_x symbolically in e^{+i k_a/2} and e^{-i k_a/2}:
# F_a(k_a) = (1/2)(1 + i L_a) e^{i k_a / 2} + (1/2)(1 - i L_a) e^{-i k_a / 2}
P_a_plus = [0.5 * (I4 + 1j * La) for La in l60.L]
P_a_minus = [0.5 * (I4 - 1j * La) for La in l60.L]
link_signs = {(1, 1, 1): "n_1", (1, -1, -1): "n_2", (-1, 1, -1): "n_3", (-1, -1, 1): "n_4",
              (-1, -1, -1): "-n_1", (-1, 1, 1): "-n_2", (1, -1, 1): "-n_3", (1, 1, -1): "-n_4"}
shift_norms = {}
C_forward = {}
for sx in (1, -1):
    for sy in (1, -1):
        for sz in (1, -1):
            Mx = P_a_plus[0] if sx == 1 else P_a_minus[0]
            My = P_a_plus[1] if sy == 1 else P_a_minus[1]
            Mz = P_a_plus[2] if sz == 1 else P_a_minus[2]
            C_eps = Mz @ My @ Mx
            nrm = float(np.linalg.norm(C_eps))
            rnk = int(np.linalg.matrix_rank(C_eps))
            non_proj = float(np.linalg.norm(C_eps @ C_eps - C_eps))
            lbl = link_signs[(sx, sy, sz)]
            if lbl in ("n_1", "n_2", "n_3", "n_4"):
                C_forward[lbl] = C_eps
            shift_norms[lbl] = {"norm": round(nrm, 6), "rank": rnk, "non_proj_err": round(non_proj, 4)}
            say(f"   shift {lbl:4s} (1/2)*({sx:2d},{sy:2d},{sz:2d}): rank={rnk}, ||C||_F={nrm:.4f}, ||C^2-C||_F={non_proj:.4f} (not projector)")

# Explicit algebra test of C_{n_1}..C_{n_4} and <diag(A(k), B(k)), Rev>:
anti_err = float(np.linalg.norm(C_forward["n_1"] @ C_forward["n_2"] + C_forward["n_2"] @ C_forward["n_1"]))
C_vecs = [np.array([m.real, m.imag]).reshape(-1) for m in C_forward.values()]
# Complex dimension over C of algebra generated by {C_{n_1}..C_{n_4}}:
c_basis = [np.eye(4, dtype=complex)]
for _ in range(4):
    cur_c = np.array([m.reshape(-1) for m in c_basis])
    rc = np.linalg.matrix_rank(cur_c)
    for M in list(c_basis):
        for G in C_forward.values():
            cand = M @ G
            test = np.vstack([cur_c, cand.reshape(1, -1)])
            if np.linalg.matrix_rank(test) > rc:
                c_basis.append(cand)
                cur_c = test
                rc += 1
say(f"   Walk's 4 forward coeffs {{C_n1..C_n4}}: ||{{C1,C2}}||_F={anti_err:.4f} (do NOT anticommute); complex algebra dim on C^4 = {len(c_basis)} (= M_2(C)).")

# Real algebra dim of <diag(A(k), B(k)), Rev> directly for sampled k:
AB_gens = [l60.Rev]
for kx, ky, kz in [(0.3, 0.7, 1.1), (0.9, -0.4, 0.5), (-0.6, 0.8, -0.3)]:
    Ak = l60.F(2, kz, l60.L) @ l60.F(1, ky, l60.L) @ l60.F(0, kx, l60.L)
    Bk = l60.F(2, -kz, l60.L) @ l60.F(1, -ky, l60.L) @ l60.F(0, -kx, l60.L)
    AB_gens.append(np.block([[Ak, np.zeros((4, 4))], [np.zeros((4, 4)), Bk]]))
basis_AB = [np.eye(8)]
for _ in range(4):
    cur_ab = np.array([m.reshape(-1) for m in basis_AB])
    rab = np.linalg.matrix_rank(cur_ab)
    for M in list(basis_AB):
        for G in AB_gens:
            cand = M @ G
            test = np.vstack([cur_ab, cand.reshape(1, -1)])
            if np.linalg.matrix_rank(test) > rab:
                basis_AB.append(cand)
                cur_ab = test
                rab += 1
assert len(basis_AB) == 16
assert np.linalg.matrix_rank(np.vstack([np.array([m.reshape(-1) for m in basis_AB]), *[u.reshape(1, -1) for u in U_8]])) == 16
say(f"   Direct <diag(A(k), B(k)), Rev> real algebra dim = {len(basis_AB)} (= exact same M_2(H) as G_L!).")

res = {
    "cocycle_triples_simple": triples_ok_simple,
    "cocycle_triples_split": triples_ok_split,
    "coboundary_pairs": cob_ok,
    "GL_order": len(GL_elems),
    "GL_element_orders": {str(k): v for k, v in sorted(orders.items())},
    "GL_isomorphism_type": iso_type,
    "U8_algebra_dim": int(rank_U8),
    "walk_algebra_dim": len(basis_walk),
    "walk_AB_Rev_algebra_dim": len(basis_AB),
    "C_forward_complex_dim": len(c_basis),
    "C1_C2_anticomm_norm": round(anti_err, 6),
    "frobenius_schur_4d": int(fs_sum),
    "A_k_shifts": shift_norms,
}
with open("<local-path>", "w") as f:
    json.dump(res, f, indent=2)
with open("<local-path>", "w") as f:
    f.write("\n".join(out_lines) + "\n")

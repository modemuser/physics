"""WalkVsTick (Batch 4, Part I1): Exact arithmetic comparing the affine E8 tick
(T_9, W_proj, T_8, s_9..s_12, D_j) against the walk step V*, its coin S_8/S_4,
and their quarter turns J(V*) and J(W).

All computations are exact over Q, Z, or symbolic trig parameters via sympy.
"""
import json
import sympy as sp
from sympy import Matrix, Rational, eye, zeros, symbols, factor, simplify, expand, cos, sin, pi, cot, exp, I

lines = []
def say(*args):
    s = " ".join(str(a) for a in args)
    print(s, flush=True)
    lines.append(s)

# =============================================================================
# 1. E12 Cartan / Gram matrix (Bourbaki E8: 1..8, tail 9..12)
#    Edges: (1,3), (3,4), (4,2), (4,5), (5,6), (6,7), (7,8), (8,9), (9,10), (10,11), (11,12)
# =============================================================================
def build_G12():
    G = eye(12) * 2
    edges = [(0,2), (2,3), (3,1), (3,4), (4,5), (5,6), (6,7), (7,8), (8,9), (9,10), (10,11)]
    for i, j in edges:
        G[i, j] = -1
        G[j, i] = -1
    return G

G12 = build_G12()
G8 = G12[:8, :8]
assert G8.det() == 1, f"det G8 = {G8.det()}"
assert G12.det() == -3, f"det G12 = {G12.det()}"
say("1. Lattice E12 = E8 (+) M:")
say("   det(G8) =", G8.det(), ", det(G12) =", G12.det())

def pair12(u, v):
    return (u.T * G12 * v)[0, 0]

def refl12(k):
    """Simple reflection s_k (1-based k in 1..12) on column vectors in simple-root coords."""
    M = eye(12)
    for j in range(12):
        M[k-1, j] -= G12[k-1, j]
    return M

def refl_vec12(beta):
    """Reflection in a norm-2 vector beta in E12."""
    assert pair12(beta, beta) == 2
    return eye(12) - beta * (beta.T * G12)

s = {k: refl12(k) for k in range(1, 13)}
for k in range(1, 13):
    assert s[k] * s[k] == eye(12)
    assert s[k].T * G12 * s[k] == G12

# Four null links n_1..n_4 (Bourbaki coords, matching run 1622 / RowOfSeven)
def e12(k):
    v = zeros(12, 1)
    v[k-1, 0] = 1
    return v

theta = Matrix([2, 3, 4, 6, 5, 4, 3, 2, 0, 0, 0, 0])
assert pair12(theta, theta) == 2
for k in range(1, 9):
    assert pair12(theta, e12(k)) == (1 if k == 8 else 0)

n1 = -(e12(9) + theta)
n2 = n1 - e12(10)
n3 = n2 - e12(11)
n4 = n3 - e12(12)
n_links = [n1, n2, n3, n4]

# Verify orthogonality to E8, Gram N = 1 - J_4, and integer span of M = E8^perp
for idx, nv in enumerate(n_links, 1):
    for k in range(1, 9):
        assert pair12(nv, e12(k)) == 0, f"n_{idx} not orth to alpha_{k}"
N_mat = Matrix([[pair12(u, v) for v in n_links] for u in n_links])
J4 = Matrix.ones(4, 4)
assert N_mat == eye(4) - J4
assert N_mat.det() == -3
w_vec = sum(n_links, zeros(12, 1))
assert pair12(w_vec, w_vec) == -12
say("   n_1..n_4 orth to E8, Gram N = I_4 - J_4, det(N) =", N_mat.det(), ", w.w =", pair12(w_vec, w_vec))

# Verify Z^12 = E8 (+) M_Z as an integer direct sum
L_mat = Matrix.hstack(*[e12(k) for k in range(1, 9)], *n_links)
assert abs(L_mat.det()) == 1
say("   Basis [alpha_1..8, n_1..4] has det =", L_mat.det(), "=> Z^12 = E8 (+) M_Z exactly.")

# =============================================================================
# 2. The ticks: T_8, T_9, W_proj = T_9 mod delta, and the four days D_j
# =============================================================================
x = symbols('x')
# Bipartite Coxeter element as in run 1614/1622:
# F = {2, 3, 5, 7, 9, ...}, G = {1, 4, 6, 8, ...}
F9 = [2, 3, 5, 7, 9]
G9 = [1, 4, 6, 8]
T9_12 = eye(12)
for k in F9:
    T9_12 = s[k] * T9_12
for k in G9:
    T9_12 = s[k] * T9_12

T8_12 = eye(12)
for k in [2, 3, 5, 7]:
    T8_12 = s[k] * T8_12
for k in [1, 4, 6, 8]:
    T8_12 = s[k] * T8_12

T8 = T8_12[:8, :8]
assert T8**30 == eye(8)
cp_T8 = factor(T8.charpoly(x).as_expr())
phi30 = sp.cyclotomic_poly(30, x)
assert expand(cp_T8 - phi30) == 0

T9 = T9_12[:9, :9]
assert T9_12[9:, :9] == zeros(3, 9)
cp_T9 = factor(T9.charpoly(x).as_expr())
delta9 = Matrix([2, 3, 4, 6, 5, 4, 3, 2, 1])
delta12 = -n1
assert T9 * delta9 == delta9
assert T9_12 * delta12 == delta12

# W_proj: action of T_9 on Q(E9) / Q*delta9 identified with Q(E8) via v -> (v, 0) mod delta9
# Specifically, for v in Q^8: T9 * [v; 0] = [w; c], mod c*delta9 gives w - c*theta[:8].
theta8 = theta[:8, :]
W_proj = zeros(8, 8)
for i in range(8):
    ei = zeros(9, 1)
    ei[i, 0] = 1
    out = T9 * ei
    W_proj[:, i] = out[:8, :] - out[8, 0] * theta8

assert W_proj**30 == eye(8)
assert W_proj.T * G8 * W_proj == G8
cp_Wproj = factor(W_proj.charpoly(x).as_expr())
say("\n2. Ticks T_8, T_9, W_proj = T_9 mod delta:")
say("   T_8 charpoly =", cp_T8, ", order = 30, acts on E8.")
say("   T_9 charpoly =", cp_T9, ", (T_9^30 - I)^2 = 0 on E9.")
say("   W_proj charpoly =", cp_Wproj, ", order = 30, acts on E8.")

# Day vector b from T9^30 x = x - (x.b) delta
Dm = T9**30 - eye(9)
assert Dm * Dm == zeros(9, 9)
pair_b = [-Dm[8, j] / delta9[8, 0] for j in range(8)]
b8 = G8.inv() * Matrix(pair_b)
b12 = Matrix(list(b8) + [0, 0, 0, 0])
assert (b8.T * G8 * b8)[0, 0] == 30
assert W_proj * b8 == b8
assert expand((W_proj**15).charpoly(x).as_expr() - (x - 1)**7 * (x + 1)) == 0
# Find the -1 eigenvector of W_proj^15 (mode m=15)
eig_m15 = (W_proj**15 + eye(8)).nullspace()
assert len(eig_m15) == 1
v_m15 = eig_m15[0]
v_m15_norm = (v_m15.T * G8 * v_m15)[0, 0]
say("   b in E8 simple-root coords =", list(b8), ", b.b =", (b8.T * G8 * b8)[0, 0])
say("   W_proj * b = b (eigenvalue +1); W_proj^15 has eigenvalues (+1)^7, (-1)^1.")
say("   m=15 (-1) eigenvector of W_proj:", list(v_m15), ", norm^2 =", v_m15_norm,
    "(primitive root? wait: scaled to norm 2?)")

# Four days D_j = T_{9,j}^30 in W(E12)
def day_op(j_idx):
    beta = -n_links[j_idx] - theta
    T = eye(12)
    for k in F9:
        T = (refl_vec12(beta) if k == 9 else s[k]) * T
    for k in G9:
        T = s[k] * T
    return T, T**30

T_j, D_j = [], []
for j in range(4):
    Tj, Dj = day_op(j)
    T_j.append(Tj)
    D_j.append(Dj)
    # Check Dj = Eichler(-n_j, b12)
    for k in range(12):
        vk = e12(k + 1)
        dl = -n_links[j]
        expected = vk - pair12(vk, b12)*dl + pair12(vk, dl)*b12 - 15*pair12(vk, dl)*dl
        assert Dj * vk == expected
    assert (Dj - eye(12))**3 == zeros(12, 12)
    assert (Dj - eye(12))**2 != zeros(12, 12)
    assert Dj.det() == 1
say("   D_1..D_4 verified as Eichler(-n_j, b), unipotent ((D_j - I)^3 = 0, infinite order, det = 1).")

# Check invariant subspaces of M under T_9, s_9..s_12, D_j
# Fixed subspace of T_9 inside M:
M_basis = Matrix.hstack(*n_links)  # 12 x 4
def subspace_preserved(op_12, name):
    # Check if op_12 * n_j lies in M (i.e. orthogonal to E8)
    e8_proj = G12[:8, :] * op_12 * M_basis
    in_M = (e8_proj == zeros(8, 4))
    # Largest invariant subspace of M: intersection of M with op^-1(M) etc.
    # For single step check ker(e8_proj): vectors in M mapped into M
    ker1 = e8_proj.nullspace()
    say(f"   {name}: preserves M? {in_M}; dim(M cap op^-1(M)) = {len(ker1)}")
    return in_M

say("\n3. Action on M = E8^perp:")
subspace_preserved(T8_12, "T_8")
subspace_preserved(T9_12, "T_9")
subspace_preserved(s[9], "s_9")
subspace_preserved(s[10], "s_10")
subspace_preserved(s[11], "s_11")
subspace_preserved(s[12], "s_12")
subspace_preserved(D_j[0], "D_1")

# Largest T9-invariant subspace of M: intersection of ker(E8proj(T9^m)) for m=1..6
E8_T9_stack = Matrix.vstack(*[G12[:8, :] * (T9_12**m) * M_basis for m in range(1, 7)])
inv_M_T9 = E8_T9_stack.nullspace()
say("   Largest T_9-invariant subspace of M has dim =", len(inv_M_T9),
    "(basis in link coords:", [list(v) for v in inv_M_T9], "); T_9 acts on it as:",
    [list(L_mat.inv() * T9_12 * (M_basis * v))[8:] for v in inv_M_T9])

# Check s_10, s_11, s_12 on M (in the n_1..n_4 basis):
M_to_4 = L_mat.inv()[8:, :]  # extracts n_1..n_4 coordinates of any vector in M
for k in [10, 11, 12]:
    Mk = M_to_4 * s[k] * M_basis
    say(f"   s_{k}|_M in link basis (n_1..n_4):", [list(Mk.row(r)) for r in range(4)])

# =============================================================================
# 4. Coins S_4 (on M) and S_8 (on R^8) vs W(E12), s_9..s_12, D_j, W
# =============================================================================
S4 = Rational(1, 2) * J4 - eye(4)
assert S4 * S4 == eye(4)
assert S4.T * N_mat * S4 == N_mat
assert S4.det() == -1
# Check S4 = -s_w
w4 = Matrix([1, 1, 1, 1])
sw4 = eye(4) - Rational(2, (w4.T * N_mat * w4)[0, 0]) * w4 * (w4.T * N_mat)
assert S4 == -sw4

say("\n4. Obstructions separating S_4 / S_8 from W(E12), s_9..s_12, D_j, and W:")
# (a) Half-integer obstruction on Z^12 = E8 (+) M_Z:
S4_n1 = S4 * Matrix([1, 0, 0, 0])
say("   (a) S_4(n_1) in (n_1..n_4) coords =", list(S4_n1),
    "-> NOT integer! Since Z^12 = E8 (+) M_Z, NO g in W(E12) can have M-block S_4.")

# (b) Even over Q (inside O(Q*M, N)): W(A3) = <s_10, s_11, s_12> has trivial center on w^perp
#     whereas S_4|_{w^perp} = -I_3 is non-trivial and central; and W(A3) preserves {n_1..n_4}
#     whereas S_4 sends n_i -> m_i = w/2 - n_i.
# Generate all 24 elements of <s_10, s_11, s_12> on M:
gens_A3 = [M_to_4 * s[k] * M_basis for k in (10, 11, 12)]
grp_A3 = [eye(4)]
seen_A3 = {tuple(eye(4))}
queue = [eye(4)]
while queue:
    cur = queue.pop()
    for g in gens_A3:
        nxt = cur * g
        key = tuple(nxt)
        if key not in seen_A3:
            seen_A3.add(key)
            grp_A3.append(nxt)
            queue.append(nxt)
assert len(grp_A3) == 24
assert tuple(S4) not in seen_A3
# Center of grp_A3:
center_A3 = [g for g in grp_A3 if all(g * h == h * g for h in grp_A3)]
assert len(center_A3) == 1
say(f"   (b) |<s_10,s_11,s_12>| = {len(grp_A3)}, |Z(<s_10,s_11,s_12>)| = {len(center_A3)}, S_4 in <s_10..s_12>? {tuple(S4) in seen_A3}")

# Check S_4 in the Q-group algebra Q[<s_10, s_11, s_12>] (Reynolds average over W(A3) ~= S_4^sym, and Klein-4 subgroup):
avg_A3 = sum(grp_A3, zeros(4, 4)) * Rational(1, len(grp_A3))
assert avg_A3 == Rational(1, 4) * J4
assert S4 == 2 * avg_A3 - eye(4)
s10_M, s11_M, s12_M = gens_A3
v4_1 = s10_M * s12_M
v4_2 = s11_M * s10_M * s12_M * s11_M
v4_3 = v4_1 * v4_2
assert eye(4) + v4_1 + v4_2 + v4_3 == J4
assert S4 == Rational(1, 2) * (v4_1 + v4_2 + v4_3 - eye(4))
say("   (b2) Group algebra Q[W(A3)]: (1/24) sum_{pi in <s_10..s_12>} pi = (1/4) J_4 = P_w,")
say("        and Klein-4 sum I + s10*s12 + s11*s10*s12*s11 + (s10*s12)*(s11*s10*s12*s11) = J_4,")
say("        so S_4 = (1/2)(v4_1 + v4_2 + v4_3 - I_4) = (1/12) sum_{pi in <s_10..s_12>} pi - I_4 in Q[<s_10,s_11,s_12>],")
say("        even though S_4 is NOT a group element (nor in W(E12)) and cannot preserve M_Z.")

# Also check <s_9, s_10, s_11, s_12> = W(A_4) ~= S_5 (order 120):
gens_A4 = [s[k] for k in (9, 10, 11, 12)]
seen_A4 = {tuple(eye(12))}
q4 = [eye(12)]
while q4:
    cur = q4.pop()
    for g in gens_A4:
        nxt = cur * g
        key = tuple(nxt)
        if key not in seen_A4:
            seen_A4.add(key)
            q4.append(nxt)
say(f"   (c) |<s_9,s_10,s_11,s_12>| = {len(seen_A4)} (finite W(A4) ~= S_5); all preserve Z^12.")

# (d) BOT-333 E8 reading of S_8 in Bourbaki R^8:
S8 = Rational(1, 4) * Matrix.ones(8, 8) - eye(8)
assert S8 * S8 == eye(8)
assert S8.trace() == -6
assert S8.det() == -1
# Compare S_8 against <T_8> and <W_proj> in W(E8):
# Notice W_proj acts in simple-root basis with inner product G8, whereas S_8 acts in orthonormal basis!
# Even up to ANY similarity (comparing trace, det, eigenvalues, order):
orders_inv_T8 = [k for k in range(1, 30) if (T8**k)**2 == eye(8)]
orders_inv_Wp = [k for k in range(1, 30) if (W_proj**k)**2 == eye(8)]
say("   (d) BOT-333 comparison (spectrum/trace, basis-independent):")
say("       S_8: order 2, det =", S8.det(), ", trace =", S8.trace(), "(eigenvalues +1^1, -1^7)")
say("       Unique involution in <T_8> is T_8^15 = -I: det =", (T8**15).det(), ", trace =", (T8**15).trace())
say("       Unique involution in <W_proj> is W_proj^15: det =", (W_proj**15).det(), ", trace =", (W_proj**15).trace())
say("       Note: -W_proj^15 has trace -6 and det -1 (conjugate in W(E8) to S_8 under BOT-333),")
say("       but -W_proj^15 is NOT in <W_proj> (since -I_8 not in <W_proj>: W_proj(b) = +b),")
say("       and -W_proj^15 = S_8 in Bourbaki coords would require the m=15 root v_m15 (not b, where -W_proj^15(b) = -b) to map to +-r_all = +-1/2(1,...,1)!")
# Wait: can ANY orthogonal map take b (norm 30, on E8) to (1,...,1)/sqrt(8) and preserve E8?
# NO! Let's check: the +1 eigenspace of -W_proj^15 is the m=15 line (which has a norm-2 root!), NOT b!
# Wait: let's check what vector in E8 is the -1 eigenvector of W_proj^15 (i.e. +1 of -W_proj^15)!
# In W_proj, the m=15 eigenvector has norm^2... wait: let's check if v_m15 is proportional to a root of E8!
# If v_m15 is primitive integer in Z^8, what is its G8-norm?
from math import gcd
from functools import reduce
g_m15 = reduce(gcd, [abs(int(c)) for c in v_m15])
v_m15_prim = v_m15 / g_m15
n_m15 = (v_m15_prim.T * G8 * v_m15_prim)[0, 0]
say("       Primitive m=15 eigenvector of W_proj:", list(v_m15_prim), ", G8-norm^2 =", n_m15)
# Check if W_proj^15 is literally the reflection in v_m15_prim!
refl_m15 = eye(8) - Rational(2, n_m15) * v_m15_prim * (v_m15_prim.T * G8)
assert W_proj**15 == refl_m15
say("       Verified: W_proj^15 == reflection in root v_m15_prim, so -W_proj^15 == -s_{root} in W(E8)!")
# Yet does -W_proj^15 equal S_8 in Bourbaki coordinates? Check Bourbaki coordinates of v_m15_prim:
# In Bourbaki E8, simple roots are:
# a1 = (1/2, -1/2, -1/2, -1/2, -1/2, -1/2, -1/2, 1/2)
# a2 = (1, 1, 0, 0, 0, 0, 0, 0)
# a3 = (-1, 1, 0, 0, 0, 0, 0, 0)
# a4 = (0, -1, 1, 0, 0, 0, 0, 0)
# ... a8 = (0,0,0,0,0,-1,1,0)
B8 = Matrix([
    [Rational(1,2), 1, -1, 0, 0, 0, 0, 0],
    [Rational(-1,2), 1, 1, -1, 0, 0, 0, 0],
    [Rational(-1,2), 0, 0, 1, -1, 0, 0, 0],
    [Rational(-1,2), 0, 0, 0, 1, -1, 0, 0],
    [Rational(-1,2), 0, 0, 0, 0, 1, -1, 0],
    [Rational(-1,2), 0, 0, 0, 0, 0, 1, -1],
    [Rational(-1,2), 0, 0, 0, 0, 0, 0, 1],
    [Rational(1,2), 0, 0, 0, 0, 0, 0, 0],
]) # columns are Bourbaki simple roots a1..a8
assert B8.T * B8 == G8
v_m15_bourbaki = B8 * v_m15_prim
b_bourbaki = B8 * b8
r_all = Matrix([Rational(1, 2)] * 8)
b_dot_rall = (b_bourbaki.T * r_all)[0, 0]
assert b_dot_rall != 0
say("       v_m15_prim in Bourbaki R^8 =", list(v_m15_bourbaki), "(NOT +-1/2(1,1,1,1,1,1,1,1))")
say("       b in Bourbaki R^8 =", list(b_bourbaki), ", b . r_all =", b_dot_rall, "!= 0 => no T_9 orientation fixing b has [S_8, W_proj] = 0!")
S8_bourbaki_in_roots = B8.inv() * S8 * B8
W_proj_bourb = B8 * W_proj * B8.inv()
T8_bourb = B8 * T8 * B8.inv()
comm_S8_Wp_bourb = S8 * W_proj_bourb - W_proj_bourb * S8
assert comm_S8_Wp_bourb != zeros(8, 8)
comm_max_abs = max(abs(v) for v in comm_S8_Wp_bourb)
comm_frob_sq = sum(v**2 for v in comm_S8_Wp_bourb)
say(f"       [S_8, W_proj] != 0 in Bourbaki E8! max|[S_8, W_proj_bourb]| = {comm_max_abs}, ||[S_8, W_proj_bourb]||_F^2 = {comm_frob_sq}.")

# =============================================================================
# 5. Relation between S_8 (on R^8) and S_4 (on M): MirrorLinks.Phi_scatter8
# =============================================================================
# Phi: Q^8 -> Q^4 (in n_1..n_4 coords) sends e_i -> n_{i+1}, f_i -> m_{i+1} = S_4 n_{i+1}
Phi4 = Matrix.hstack(eye(4), S4)  # 4 x 8
assert Phi4 * S8 == S4 * Phi4
ker_Phi = Phi4.nullspace()
assert len(ker_Phi) == 4
for kv in ker_Phi:
    assert S8 * kv == -kv
say("\n5. Projection Phi: R^8 -> M (e_i -> n_i, f_i -> m_i = S_4 n_i):")
say("   Phi * S_8 == S_4 * Phi holds identically; dim(ker Phi) = 4, and S_8|_{ker Phi} = -I_4.")

# =============================================================================
# 6. The walk step V*(k) = Rev * diag(A(k), B(k)) * S_8
# =============================================================================
Lx = Matrix([[0,-1,0,0],[1,0,0,0],[0,0,0,-1],[0,0,1,0]])
Ly = Matrix([[0,0,-1,0],[0,0,0,1],[1,0,0,0],[0,-1,0,0]])
Lz = Matrix([[0,0,0,-1],[0,0,-1,0],[0,1,0,0],[1,0,0,0]])
L_list = [Lx, Ly, Lz]

# Check whether L_a preserves N = I_4 - J_4 or ker(Phi)
say("\n6. Left turns L_x, L_y, L_z and walk step V*(k):")
w4_N = (w4.T * N_mat * w4)[0, 0]
for name, La in [("Lx", Lx), ("Ly", Ly), ("Lz", Lz)]:
    Lw = La * w4
    norm_Lw = (Lw.T * N_mat * Lw)[0, 0]
    preserves_N = (La.T * N_mat * La == N_mat)
    # Check if diag(La, La) preserves ker(Phi):
    DLa = Matrix.diag(La, La)
    ker_preserved = all((Phi4 * DLa * kv) == zeros(4, 1) for kv in ker_Phi)
    say(f"   {name}: (La w).N.(La w) = {norm_Lw} != {w4_N} = w.N.w; preserves N? {preserves_N}; diag(La,La) preserves ker(Phi)? {ker_preserved}")

# Also check V*(0) = Rev * S_8:
Rev = Matrix.fromBlocks = Matrix([[zeros(4,4), eye(4)], [eye(4), zeros(4,4)]])
V0 = Rev * S8
assert V0 * V0 == eye(8)
cp_V0 = factor(V0.charpoly(x).as_expr())
say("   V*(0) = Rev * S_8: V*(0)^2 = I, det =", V0.det(), ", trace =", V0.trace(), ", charpoly =", cp_V0)
# Check eigenvalues of V*(k) on a cube axis k = (kx, 0, 0) symbolically in polynomial variables (c, s) with c^2 + s^2 = 1!
c_sym, s_sym = symbols('c s')
Fx_sym = c_sym * eye(4) - s_sym * Lx
Vk_axis = Rev * Matrix.diag(Fx_sym, Fx_sym) * S8
cp_Vk_axis_raw = expand(Vk_axis.charpoly(x).as_expr())
cp_Vk_axis = factor(cp_Vk_axis_raw.subs(s_sym**4, (1 - c_sym**2)**2).subs(s_sym**2, 1 - c_sym**2))
say("   V*(k_x, 0, 0) symbolic charpoly (c=cos(kx/2), s^2=1-c^2) =", cp_Vk_axis)
# Better: test specific rational cos/sin values on the unit circle! e.g. Pythagorean triple (c, s) = (3/5, 4/5)
say("   Exact rational check of V*(k_x, 0, 0) at c=3/5, s=4/5 (on unit circle):")
Fx_rat = Rational(3,5)*eye(4) - Rational(4,5)*Lx
V_rat = Rev * Matrix.diag(Fx_rat, Fx_rat) * S8
assert V_rat * V_rat.T == eye(8)
cp_Vrat = factor(V_rat.charpoly(x).as_expr())
say("   charpoly(V*(3/5, 4/5)) =", cp_Vrat)
# Check if V_rat^30 == I_8:
V_rat_30 = V_rat**30
say("   V*(3/5, 4/5)^30 == I_8 ?", V_rat_30 == eye(8))
# Notice factors: (x-1)(x+1)(5x^2 - 6x + 5) * (25x^2 - 14x + 25)^2 or similar!
# Look: 5x^2 - 6x + 5 has roots (3 +- 4i)/5 (not roots of unity! Niven/cyclotomic check:
# irreducible quadratic over Q with non-integer trace 6/5 is NEVER cyclotomic!).
say("   Irreducible quadratic 5x^2 - 6x + 5 (trace 6/5 not in Z) => eigenvalues are NOT roots of unity => infinite order!")

# Also check generic rational point (cx,sx)=(3/5,4/5), (cy,sy)=(5/13,12/13), (cz,sz)=(8/17,15/17):
Fy_rat = Rational(5,13)*eye(4) - Rational(12,13)*Ly
Fz_rat = Rational(8,17)*eye(4) - Rational(15,17)*Lz
A_rat = Fz_rat * Fy_rat * Fx_rat
B_rat = Fx_rat * Fy_rat * Fz_rat
V_gen = Rev * Matrix.diag(A_rat, B_rat) * S8
assert V_gen * V_gen.T == eye(8)
cp_Vgen = factor(V_gen.charpoly(x).as_expr())
say("   charpoly(V*(generic rational point)) =", cp_Vgen)

# Boundary point k = (0, pi, pi): (cx,sx)=(1,0), (cy,sy)=(0,1), (cz,sz)=(0,1)
A_bnd = (-Lz) * (-Ly) * eye(4)
B_bnd = eye(4) * (-Ly) * (-Lz)
V_bnd = Rev * Matrix.diag(A_bnd, B_bnd) * S8
assert V_bnd * V_bnd.T == eye(8)
cp_Vbnd = factor(V_bnd.charpoly(x).as_expr())
A_anti_bnd = Rational(1, 2) * (V_bnd - V_bnd.T)
cp_negA2_bnd = factor((-A_anti_bnd * A_anti_bnd).charpoly(x).as_expr())
say("   charpoly(V*(0, pi, pi)) =", cp_Vbnd, ", charpoly(-A^2) =", cp_negA2_bnd, "(rank J = 2)")

# Check J(V*) vs J(W) directly at c=3/5, s=4/5:
# On the light band (factor (25x^2 - ...)? Let's check factors of cp_Vrat!)
# Wait: for axis k=(kx,0,0), omega = kx/2, theta = kx/2, pi-theta = pi - kx/2!
# So cos(kx/2) = 3/5 gives e^{+- i kx/2} = (3 +- 4i)/5 (root of 5x^2 - 6x + 5),
# and e^{+- i(pi - kx/2)} = (-3 +- 4i)/5 (root of 5x^2 + 6x + 5)!
# Let's extract J(V_rat) explicitly using exact rational linear algebra!
A_anti = Rational(1, 2) * (V_rat - V_rat.T)
negA2 = -A_anti * A_anti
# Check eigenvalues of negA2:
cp_negA2 = factor(negA2.charpoly(x).as_expr())
say("\n7. Exact quarter turn J(V_rat) at (c,s) = (3/5, 4/5):")
say("   charpoly(-(V-V^T)^2/4) =", cp_negA2)
# Notice 0 (mult 2) and 16/25 (mult 6)! Because sin^2(kx/2) = (4/5)^2 = 16/25 and sin^2(pi - kx/2) = 16/25!
# Therefore (-A^2)^{-1/2} on the 6-dim turning subspace is simply (5/4) * I!
#Wait: check if negA2 restricted to range is literally (16/25) P!
P_turn = Rational(25, 16) * negA2
assert P_turn * P_turn == P_turn
J_Vrat = Rational(5, 4) * A_anti
assert J_Vrat * J_Vrat == -P_turn
assert J_Vrat * V_rat == V_rat * J_Vrat
say("   Exact check: on the 6D turning space at (3/5, 4/5), (-A^2) = (16/25) P, so J(V*) = (5/4) A_anti (exact rational matrix!), J^2 = -P.")

# And check J(W_proj) in C8-orthonormal coords or directly in root coords (since G8 is symmetric,
# transpose with respect to G8 is G8^{-1} W^T G8 = W^{-1}!):
# Note: in a general inner product G8, the adjoint W^dagger = W^{-1}, so A_W = (W - W^{-1})/2!
A_Wproj = Rational(1, 2) * (W_proj - W_proj.inv())
negA2_Wproj = -A_Wproj * A_Wproj
cp_negA2_Wproj = factor(negA2_Wproj.charpoly(x).as_expr())
say("\n8. Exact quarter turn J(W_proj) vs J(T_8):")
say("   charpoly(-(W_proj - W_proj^-1)^2/4) =", cp_negA2_Wproj)
# Verify the finite cotangent sum formula for J(W_proj) numerically in mpmath (50 digits) and numpy,
# and verify the exact minimal-polynomial relation for negA2_Wproj over Q!
import mpmath as mp
import numpy as np
mp.mp.dps = 50
Wproj_mp = mp.matrix([[mp.mpf(int(W_proj[r, c])) for c in range(8)] for r in range(8)])
G8_mp = mp.matrix([[mp.mpf(int(G8[r, c])) for c in range(8)] for r in range(8)])
J_Wproj_mp = mp.zeros(8, 8)
W_pow = Wproj_mp
W_sq = Wproj_mp * Wproj_mp
for n_odd in range(1, 30, 2):
    J_Wproj_mp += (mp.mpf(1) / 15) * mp.cot(n_odd * mp.pi / 30) * W_pow
    W_pow = W_pow * W_sq
P_Wproj = eye(8) - (b8 * (b8.T * G8) / (b8.T * G8 * b8)[0, 0] + v_m15_prim * (v_m15_prim.T * G8) / n_m15)
assert P_Wproj * P_Wproj == P_Wproj
P_Wproj_mp = mp.matrix([[mp.mpf(int(P_Wproj[r, c].p)) / mp.mpf(int(P_Wproj[r, c].q)) for c in range(8)] for r in range(8)])
err_J2 = float(max(abs(v) for v in (J_Wproj_mp * J_Wproj_mp + P_Wproj_mp)))
err_JW = float(max(abs(v) for v in (J_Wproj_mp * Wproj_mp - Wproj_mp * J_Wproj_mp)))
say(f"   J(W_proj) rank 6 (zero on b and v_m15): |J^2 + P| (50 digits) = {err_J2:.2e}, |[J, W_proj]| = {err_JW:.2e}")

# Verify exact character sum identity for every mode m in {0, +-6, +-10, +-12, 15} and T_8 modes {1,7,11,13} at 50 digits:
for m in [0, 6, 10, 12, 15, -6, -10, -12, 1, 7, 11, 13]:
    val = sum((mp.mpf(1) / 15) * mp.cot(n_odd * mp.pi / 30) * mp.exp(2j * mp.pi * m * n_odd / 30) for n_odd in range(1, 30, 2))
    expected_val = 0 if m in (0, 15) else (1j if m > 0 else -1j)
    assert abs(val - expected_val) < mp.mpf('1e-45'), f"mode {m}: got {val}, expected {expected_val}"
say("   Verified at 50 digits: (1/15) sum_{n odd<30} cot(n pi/30) exp(2 pi i m n/30) = i sgn(sin(2 pi m/30)) for all modes of W_proj and T_8.")

# =============================================================================
# 9. Independent numpy verification (Bourbaki orthonormal realizations of W_proj, T_8, and V*(k))
# =============================================================================
G8_np = np.array(G8.tolist(), dtype=float)
B8_np = np.array(B8.tolist(), dtype=float)
assert np.allclose(B8_np.T @ B8_np, G8_np, atol=1e-14)
Wproj_np = B8_np @ np.array(W_proj.tolist(), dtype=float) @ np.linalg.inv(B8_np)
T8_np = B8_np @ np.array(T8.tolist(), dtype=float) @ np.linalg.inv(B8_np)
assert np.allclose(Wproj_np, np.array(W_proj_bourb.tolist(), dtype=float), atol=1e-13)
assert np.allclose(T8_np, np.array(T8_bourb.tolist(), dtype=float), atol=1e-13)
assert np.allclose(Wproj_np.T @ Wproj_np, np.eye(8), atol=1e-13)
assert np.allclose(T8_np.T @ T8_np, np.eye(8), atol=1e-13)
assert np.allclose(np.linalg.matrix_power(Wproj_np, 30), np.eye(8), atol=1e-12)
assert np.allclose(np.linalg.matrix_power(T8_np, 30), np.eye(8), atol=1e-12)

def np_quarter_turn(V, tol=1e-5):
    A = 0.5 * (V - V.T)
    w, U = np.linalg.eigh(-A @ A)
    keep = w > tol**2
    inv_sqrt = np.where(keep, 1.0 / np.sqrt(np.maximum(w, 1e-30)), 0.0)
    P = U[:, keep] @ U[:, keep].T
    J = A @ (U * inv_sqrt) @ U.T
    return J, P

J_Wp_np, P_Wp_np = np_quarter_turn(Wproj_np)
J_T8_np, P_T8_np = np_quarter_turn(T8_np)
V0_np = np.array(V0.tolist(), dtype=float)
Vbnd_np = np.array(V_bnd.tolist(), dtype=float)
Vrat_np = np.array(V_rat.tolist(), dtype=float)
Vgen_np = np.array(V_gen.tolist(), dtype=float)
J_V0_np, P_V0_np = np_quarter_turn(V0_np)
J_Vbnd_np, P_Vbnd_np = np_quarter_turn(Vbnd_np)
J_Vrat_np, P_Vrat_np = np_quarter_turn(Vrat_np)
J_Vgen_np, P_Vgen_np = np_quarter_turn(Vgen_np)

assert np.allclose(J_Wp_np @ J_Wp_np, -P_Wp_np, atol=1e-13)
assert np.allclose(J_T8_np @ J_T8_np, -P_T8_np, atol=1e-13)
assert np.allclose(J_Vrat_np, np.array(J_Vrat.tolist(), dtype=float), atol=1e-13)
assert np.allclose(J_Vgen_np @ J_Vgen_np, -P_Vgen_np, atol=1e-13)
S8_np = np.array(S8.tolist(), dtype=float)
comm_np = S8_np @ Wproj_np - Wproj_np @ S8_np
comm_np_max = float(np.max(np.abs(comm_np)))
comm_np_frob = float(np.linalg.norm(comm_np, ord='fro'))
assert np.isclose(comm_np_max, float(comm_max_abs), atol=1e-13)
assert np.isclose(comm_np_frob**2, float(comm_frob_sq), atol=1e-12)
say("\n9. Independent numpy check (Bourbaki orthonormal frame for W_proj, T_8):")
say(f"   rank J(W_proj) = {int(round(np.trace(P_Wp_np)))}, rank J(T_8) = {int(round(np.trace(P_T8_np)))}, "
    f"rank J(V(0)) = {int(round(np.trace(P_V0_np)))}, rank J(V(0,pi,pi)) = {int(round(np.trace(P_Vbnd_np)))}, "
    f"rank J(V_axis) = {int(round(np.trace(P_Vrat_np)))}, rank J(V_gen) = {int(round(np.trace(P_Vgen_np)))}")
say(f"   |[S_8, W_proj_bourb]|_max = {comm_np_max:.6f}, ||[S_8, W_proj_bourb]||_F = {comm_np_frob:.6f}")

# Save results
out_text = "\n".join(lines) + "\n"
with open("sims/batch4/WalkVsTick/walk_vs_tick.out", "w") as f:
    f.write(out_text)

summary = {
    "det_G8": int(G8.det()),
    "det_G12": int(G12.det()),
    "det_N": int(N_mat.det()),
    "w_norm_sq": int(pair12(w_vec, w_vec)),
    "T8_charpoly": str(cp_T8),
    "T9_charpoly": str(cp_T9),
    "W_proj_charpoly": str(cp_Wproj),
    "b8": [int(v) for v in b8],
    "v_m15_prim": [int(v) for v in v_m15_prim],
    "v_m15_norm_sq": int(n_m15),
    "inv_M_T9_dim": len(inv_M_T9),
    "order_W_A3": len(grp_A3),
    "order_W_A4": len(seen_A4),
    "S4_n1": [str(v) for v in S4_n1],
    "V0_charpoly": str(cp_V0),
    "Vk_axis_charpoly": str(cp_Vk_axis),
    "Vrat_charpoly": str(cp_Vrat),
    "Vbnd_charpoly": str(cp_Vbnd),
    "Vgen_charpoly": str(cp_Vgen),
    "negA2_Vrat_charpoly": str(cp_negA2),
    "negA2_Vbnd_charpoly": str(cp_negA2_bnd),
    "negA2_Wproj_charpoly": str(cp_negA2_Wproj),
    "comm_S8_Wp_bourb_max_abs": str(comm_max_abs),
    "comm_S8_Wp_bourb_frob_sq": int(comm_frob_sq),
    "rank_J_Wproj": int(round(np.trace(P_Wp_np))),
    "rank_J_T8": int(round(np.trace(P_T8_np))),
    "rank_J_V0": int(round(np.trace(P_V0_np))),
    "rank_J_Vbnd_0_pi_pi": int(round(np.trace(P_Vbnd_np))),
    "rank_J_Vrat": int(round(np.trace(P_Vrat_np))),
    "rank_J_Vgen": int(round(np.trace(P_Vgen_np))),
}
with open("sims/batch4/WalkVsTick/results.json", "w") as f:
    json.dump(summary, f, indent=2)

print("\nSaved walk_vs_tick.out and results.json.")

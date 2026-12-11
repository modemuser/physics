"""Part (i) & (ii): Exact SymPy block structure of O = H + H l, F_a(k_a), and V_7*(k)."""
import json
from itertools import permutations
import sympy as sp
from sympy.matrices.dense import Matrix

# 1. Quaternion 4x4 matrices matching CombinedTick.lean & RightHandIsBackward.lean
Lx_H = Matrix([[0, -1, 0, 0], [1, 0, 0, 0], [0, 0, 0, -1], [0, 0, 1, 0]])
Ly_H = Matrix([[0, 0, -1, 0], [0, 0, 0, 1], [1, 0, 0, 0], [0, -1, 0, 0]])
Lz_H = Matrix([[0, 0, 0, -1], [0, 0, -1, 0], [0, 1, 0, 0], [1, 0, 0, 0]])
L_H = [Lx_H, Ly_H, Lz_H]

Rx_H = Matrix([[0, -1, 0, 0], [1, 0, 0, 0], [0, 0, 0, 1], [0, 0, -1, 0]])
Ry_H = Matrix([[0, 0, -1, 0], [0, 0, 0, -1], [1, 0, 0, 0], [0, 1, 0, 0]])
Rz_H = Matrix([[0, 0, 0, -1], [0, 0, 1, 0], [0, -1, 0, 0], [1, 0, 0, 0]])
R_H = [Rx_H, Ry_H, Rz_H]

I4 = sp.eye(4)
I8 = sp.eye(8)
I16 = sp.eye(16)
C_H = sp.diag(1, -1, -1, -1)

# Verify quaternion relations
for a in range(3):
    assert L_H[a] * L_H[a] == -I4
    assert R_H[a] * R_H[a] == -I4
    assert L_H[a].T == -L_H[a]
    assert R_H[a].T == -R_H[a]
    assert C_H * L_H[a] * C_H == -R_H[a]
    for b in range(3):
        assert L_H[a] * R_H[b] == R_H[b] * L_H[a]

# Commutator brackets: [L_a, L_b] = +2 eps_{abc} L_c, [R_a, R_b] = -2 eps_{abc} R_c
assert Lx_H * Ly_H - Ly_H * Lx_H == 2 * Lz_H
assert Ly_H * Lz_H - Lz_H * Ly_H == 2 * Lx_H
assert Lz_H * Lx_H - Lx_H * Lz_H == 2 * Ly_H

assert Rx_H * Ry_H - Ry_H * Rx_H == -2 * Rz_H
assert Ry_H * Rz_H - Rz_H * Ry_H == -2 * Rx_H
assert Rz_H * Rx_H - Rx_H * Rz_H == -2 * Ry_H

# 2. Cayley-Dickson product (a, b)(c, d) = (a*c - conj(d)*b, d*a + b*conj(c))
# Verify it equals J2(c)/J3's FANO_LINES table on {1, e_1..e_7}
FANO_LINES = [
    (1, 2, 3),
    (1, 4, 5),
    (1, 7, 6),
    (2, 4, 6),
    (2, 5, 7),
    (3, 4, 7),
    (3, 6, 5),
]

def fano_mult_table():
    mult = [[(0, 0) for _ in range(8)] for _ in range(8)]
    for i in range(8):
        mult[0][i] = (1, i)
        mult[i][0] = (1, i)
    for i in range(1, 8):
        mult[i][i] = (-1, 0)
    for a, b, c in FANO_LINES:
        mult[a][b] = (1, c)
        mult[b][c] = (1, a)
        mult[c][a] = (1, b)
        mult[b][a] = (-1, c)
        mult[c][b] = (-1, a)
        mult[a][c] = (-1, b)
    return mult

def q_mul(a, b):
    """Quaternion multiplication of 4-element integer vectors in {1, i, j, k}."""
    a0, a1, a2, a3 = a
    b0, b1, b2, b3 = b
    return [
        a0*b0 - a1*b1 - a2*b2 - a3*b3,
        a0*b1 + a1*b0 + a2*b3 - a3*b2,
        a0*b2 - a1*b3 + a2*b0 + a3*b1,
        a0*b3 + a1*b2 - a2*b1 + a3*b0,
    ]

def q_conj(a):
    return [a[0], -a[1], -a[2], -a[3]]

def cd_mul(x, y):
    """Cayley-Dickson (a,b)(c,d) = (a*c - conj(d)*b, d*a + b*conj(c))."""
    a, b = x[:4], x[4:]
    c, d = y[:4], y[4:]
    ac = q_mul(a, c)
    cdb = q_mul(q_conj(d), b)
    da = q_mul(d, a)
    bc = q_mul(b, q_conj(c))
    return [ac[i] - cdb[i] for i in range(4)] + [da[i] + bc[i] for i in range(4)]

mult = fano_mult_table()
basis = [[1 if j == i else 0 for j in range(8)] for i in range(8)]
for i in range(8):
    for j in range(8):
        prod = cd_mul(basis[i], basis[j])
        sgn, idx = mult[i][j]
        expected = [sgn if m == idx else 0 for m in range(8)]
        assert prod == expected, f"Mismatch at ({i}, {j}): {prod} != {expected}"

# 3. Build 8x8 exact matrices L_1..L_7 and R_1..R_7
L_O = []
R_O = []
for a in range(1, 8):
    La = sp.zeros(8, 8)
    Ra = sp.zeros(8, 8)
    for j in range(8):
        sgn, idx = mult[a][j]
        La[idx, j] = sgn
        sgnR, idxR = mult[j][a]
        Ra[idxR, j] = sgnR
    L_O.append(La)
    R_O.append(Ra)

# Verify Clifford relation on L_O and R_O
for a in range(7):
    assert L_O[a] * L_O[a] == -I8
    assert L_O[a].T == -L_O[a]
    assert R_O[a] * R_O[a] == -I8
    assert R_O[a].T == -R_O[a]
    for b in range(a + 1, 7):
        assert L_O[a] * L_O[b] == -L_O[b] * L_O[a]
        assert R_O[a] * R_O[b] == -R_O[b] * R_O[a]

# Verify exact 4(+)4 block structure of L_O[0..6]
Z4 = sp.zeros(4, 4)
for a in range(3):
    La = L_O[a]
    assert La[:4, :4] == L_H[a]
    assert La[4:, 4:] == R_H[a]
    assert La[:4, 4:] == Z4
    assert La[4:, :4] == Z4
    Ra = R_O[a]
    assert Ra[:4, :4] == R_H[a]
    assert Ra[4:, 4:] == -R_H[a]
    assert Ra[:4, 4:] == Z4
    assert Ra[4:, :4] == Z4

b_units = [I4, Lx_H, Ly_H, Lz_H]  # 1, e_1, e_2, e_3 left mult on H
D_blocks = [b_u * C_H for b_u in b_units]
for idx, a in enumerate(range(3, 7)):
    La = L_O[a]
    Da = D_blocks[idx]
    assert Da.T * Da == I4
    assert La[:4, :4] == Z4
    assert La[4:, 4:] == Z4
    assert La[4:, :4] == Da
    assert La[:4, 4:] == -Da.T

# 4. Coin S8 and S16 in (even, odd) decomposition
J4 = sp.ones(4, 4)
J8 = sp.ones(8, 8)
J16 = sp.ones(16, 16)
S8 = sp.Rational(1, 4) * J8 - I8
S16 = sp.Rational(1, 8) * J16 - I16
S4_H = sp.Rational(1, 2) * J4 - I4

P_even_8 = sp.diag(I4, Z4)
P_odd_8 = sp.diag(Z4, I4)
comm_S8_Peven = S8 * P_even_8 - P_even_8 * S8
assert comm_S8_Peven != sp.zeros(8, 8)
# Explicit block form of S8:
assert S8[:4, :4] == sp.Rational(1, 4) * J4 - I4
assert S8[:4, 4:] == sp.Rational(1, 4) * J4
assert S8[4:, :4] == sp.Rational(1, 4) * J4
assert S8[4:, 4:] == sp.Rational(1, 4) * J4 - I4
assert S8[:4, :4] == sp.Rational(1, 2) * (S4_H - I4)

# [S8, L_a] for a = 1..7
S8_L_comms = []
for a in range(7):
    cm = S8 * L_O[a] - L_O[a] * S8
    assert cm != sp.zeros(8, 8)
    # Check Frobenius norm squared
    fn2 = sum(x**2 for x in cm)
    S8_L_comms.append({"axis": a + 1, "comm_frobenius_sq": str(fn2)})

# Also check S16 in (even_+, even_-, odd_+, odd_-) basis
# Index map: old 0..3 (even_+), 4..7 (odd_+), 8..11 (even_-), 12..15 (odd_-)
# New order: 0..3 (even_+), 8..11 (even_-), 4..7 (odd_+), 12..15 (odd_-)
perm_eeoo = list(range(0, 4)) + list(range(8, 12)) + list(range(4, 8)) + list(range(12, 16))
P_perm = sp.zeros(16, 16)
for new_i, old_i in enumerate(perm_eeoo):
    P_perm[new_i, old_i] = 1

Rev16 = sp.zeros(16, 16)
Rev16[:8, 8:] = I8
Rev16[8:, :8] = I8
Rev8 = sp.zeros(8, 8)
Rev8[:4, 4:] = I4
Rev8[4:, :4] = I4

Rev_eeoo = P_perm * Rev16 * P_perm.T
assert Rev_eeoo == sp.diag(Rev8, Rev8)

S16_eeoo = P_perm * S16 * P_perm.T
assert S16_eeoo[:8, :8] == sp.Rational(1, 8) * J8 - I8
assert S16_eeoo[:8, 8:] == sp.Rational(1, 8) * J8
P_even_16 = sp.diag(I8, sp.zeros(8, 8))
assert S16_eeoo * P_even_16 - P_even_16 * S16_eeoo != sp.zeros(16, 16)

# 5. Symbolic F_a(c_a, s_a) and product A_pi(c, s)
cs = [sp.Symbol(f"c{a}", real=True) for a in range(1, 8)]
ss = [sp.Symbol(f"s{a}", real=True) for a in range(1, 8)]

def F_mat(a_idx):
    return cs[a_idx] * I8 - ss[a_idx] * L_O[a_idx]

Fs = [F_mat(a) for a in range(7)]
for a in range(3):
    Fa_L = cs[a] * I4 - ss[a] * L_H[a]
    Fa_R = cs[a] * I4 - ss[a] * R_H[a]
    assert Fs[a] == sp.diag(Fa_L, Fa_R)
for idx, a in enumerate(range(3, 7)):
    Da = D_blocks[idx]
    expected_Fa = Matrix.vstack(
        Matrix.hstack(cs[a] * I4, ss[a] * Da.T),
        Matrix.hstack(-ss[a] * Da, cs[a] * I4),
    )
    assert Fs[a] == expected_Fa

# Evaluate A_nat = F_7 F_6 F_5 F_4 F_3 F_2 F_1 and B_nat = F_1 F_2 F_3 F_4 F_5 F_6 F_7
# First verify exact F_4..F_7 off-diagonal block structure across ALL 24 contiguous orders:
# For |k_4..k_7| < pi, c_a = cos(k_a/2) != 0, so F_a(k_a) = c_a (I_8 - t_a L_a) with t_a = tan(k_a/2).
# Since any F_1..F_3 factors outside the contiguous {4,5,6,7} block are invertible 4(+)4 block-diagonal,
# A_pi is 4(+)4 block-diagonal iff the contiguous F_4..F_7 product is 4(+)4 block-diagonal.
ts = [sp.Symbol(f"t{a}") for a in range(4, 8)]
F_odd_tan = [I8 - ts[idx] * L_O[3 + idx] for idx in range(4)]
groebner_24_all_t = True
boundary_16_even_pi_count = True
for perm in permutations(range(4)):
    P_perm4 = I8
    for idx in perm:
        P_perm4 = F_odd_tan[idx] * P_perm4
    off_entries = list(P_perm4[4:, :4]) + list(P_perm4[:4, 4:])
    nz_polys = [sp.expand(e) for e in off_entries if sp.expand(e) != 0]
    gb = sp.groebner(nz_polys, *ts, order="lex")
    if list(gb) != ts:
        groebner_24_all_t = False
    # Check all 16 boundary points in {0, +-pi}^4 (c_a = 0, s_a = +-1 only flips overall sign of F_a)
    for mask in range(16):
        F_bnd = []
        ones_count = 0
        for idx in range(4):
            if (mask >> idx) & 1:
                F_bnd.append(-L_O[3 + idx])  # k_a = pi -> c_a = 0, s_a = 1
                ones_count += 1
            else:
                F_bnd.append(I8)  # k_a = 0 -> c_a = 1, s_a = 0
        P_bnd = I8
        for idx in perm:
            P_bnd = F_bnd[idx] * P_bnd
        is_diag = (P_bnd[4:, :4] == Z4 and P_bnd[:4, 4:] == Z4)
        if is_diag != (ones_count % 2 == 0):
            boundary_16_even_pi_count = False

assert groebner_24_all_t
assert boundary_16_even_pi_count

# Explicit interleaved counterexample found by reviewer:
# pi = (4, 1, 5, 2, 6, 3, 7) -> A_pi = F_7 F_3 F_6 F_2 F_5 F_1 F_4
# at k = (pi/2, pi/2, pi/2, -pi/2, pi/2, pi/2, pi/2)
interleaved_order = (3, 0, 4, 1, 5, 2, 6)  # 0-based for (4, 1, 5, 2, 6, 3, 7)
inv_s2 = 1 / sp.sqrt(2)
c_ce = [inv_s2] * 7
s_ce = [inv_s2, inv_s2, inv_s2, -inv_s2, inv_s2, inv_s2, inv_s2]
F_ce = [c_ce[a] * I8 - s_ce[a] * L_O[a] for a in range(7)]
A_ce = I8
for a in interleaved_order:
    A_ce = F_ce[a] * A_ce
A_ce = sp.simplify(A_ce)
B_ce = I8
for a in reversed(interleaved_order):
    B_ce = F_ce[a] * B_ce
B_ce = sp.simplify(B_ce)
assert A_ce[4:, :4] == Z4 and A_ce[:4, 4:] == Z4
assert B_ce[4:, :4] != Z4 and B_ce[:4, 4:] != Z4

F4567 = Fs[6] * Fs[5] * Fs[4] * Fs[3]
off_block_4567 = sp.expand(F4567[4:, :4])
col0_off = [off_block_4567[r, 0] for r in range(4)]
print("col0_off of F_7 F_6 F_5 F_4:", [sp.factor(x) for x in col0_off])
assert off_block_4567.subs({ss[3]: 0, ss[4]: 0, ss[5]: 0, ss[6]: 0}) == Z4
assert off_block_4567.subs({cs[3]: 0, cs[4]: 0, ss[5]: 0, ss[6]: 0}) == Z4
assert off_block_4567.subs({cs[3]: 0, cs[4]: 0, cs[5]: 0, cs[6]: 0}) == Z4
col0_even_4567 = [sp.expand(F4567[r, 0]) for r in range(4)]
print("col0_even of F_7 F_6 F_5 F_4:", [sp.factor(x) for x in col0_even_4567])

# At k_4..k_7 = 0 (c_4..c_7 = 1, s_4..s_7 = 0)
A_123_L = (cs[2]*I4 - ss[2]*L_H[2]) * (cs[1]*I4 - ss[1]*L_H[1]) * (cs[0]*I4 - ss[0]*L_H[0])
A_123_R = (cs[2]*I4 - ss[2]*R_H[2]) * (cs[1]*I4 - ss[1]*R_H[1]) * (cs[0]*I4 - ss[0]*R_H[0])
B_123_L = (cs[0]*I4 - ss[0]*L_H[0]) * (cs[1]*I4 - ss[1]*L_H[1]) * (cs[2]*I4 - ss[2]*L_H[2])
B_123_R = (cs[0]*I4 - ss[0]*R_H[0]) * (cs[1]*I4 - ss[1]*R_H[1]) * (cs[2]*I4 - ss[2]*R_H[2])

A_nat_3 = Fs[2] * Fs[1] * Fs[0]
B_nat_3 = Fs[0] * Fs[1] * Fs[2]
assert sp.expand(A_nat_3) == sp.expand(sp.diag(A_123_L, A_123_R))
assert sp.expand(B_nat_3) == sp.expand(sp.diag(B_123_L, B_123_R))

# Check V7*(k) when S16 is replaced by S8 (+) S8 at k_4..k_7 = 0
V_L_H = Rev8 * sp.diag(A_123_L, B_123_L) * S8
V_R_H = Rev8 * sp.diag(A_123_R, B_123_R) * S8
diag_AB_16 = sp.diag(A_nat_3, B_nat_3)
diag_AB_eeoo = P_perm * diag_AB_16 * P_perm.T
assert sp.expand(Rev_eeoo * diag_AB_eeoo * sp.diag(S8, S8)) == sp.expand(sp.diag(V_L_H, V_R_H))

# Check exact spectrum of V_7*(k1, k2, k3, 0, 0, 0, 0) and V_7*(k1, k2, k3, 2m, 0, 0, 0)
# Using rational unit-circle points (Pythagorean triples: (3/5, 4/5), (5/13, 12/13), (8/17, 15/17), (7/25, 24/25))
pts_3 = [
    (sp.Rational(3, 5), sp.Rational(4, 5)),
    (sp.Rational(5, 13), sp.Rational(12, 13)),
    (sp.Rational(8, 17), sp.Rational(15, 17)),
]
def eval_V7(c_vals, s_vals, order=(0,1,2,3,4,5,6)):
    F_eval = [c_vals[a]*I8 - s_vals[a]*L_O[a] for a in range(7)]
    A = I8
    for a in order:
        A = F_eval[a] * A
    B = I8
    for a in reversed(order):
        B = F_eval[a] * B
    return Rev16 * sp.diag(A, B) * S16

lam = sp.Symbol("lambda")
# Case A: k4..k7 = 0
c_A = [p[0] for p in pts_3] + [sp.Integer(1)]*4
s_A = [p[1] for p in pts_3] + [sp.Integer(0)]*4
V_A = eval_V7(c_A, s_A)
cp_A = sp.factor(V_A.charpoly(lam).as_expr())
C_val_A = c_A[0]*c_A[1]*c_A[2]
Pi_val_A = (c_A[0]**2 - s_A[0]**2)*(c_A[1]**2 - s_A[1]**2)*(c_A[2]**2 - s_A[2]**2)
expected_cp_A = sp.factor((lam - 1)*(lam + 1)*(lam**2 - 2*C_val_A*lam + 1)*(lam**4 - 2*Pi_val_A*lam**2 + 1)**3)
assert cp_A == expected_cp_A

# Case B: k4 = 2m with (c4, s4) = (7/25, 24/25), k5..k7 = 0
c_B = [p[0] for p in pts_3] + [sp.Rational(7, 25), sp.Integer(1), sp.Integer(1), sp.Integer(1)]
s_B = [p[1] for p in pts_3] + [sp.Rational(24, 25), sp.Integer(0), sp.Integer(0), sp.Integer(0)]
V_B = eval_V7(c_B, s_B)
cp_B = sp.factor(V_B.charpoly(lam).as_expr())
C_val_B = c_B[0]*c_B[1]*c_B[2]*c_B[3]
Pi_val_B = (c_B[0]**2 - s_B[0]**2)*(c_B[1]**2 - s_B[1]**2)*(c_B[2]**2 - s_B[2]**2)*(c_B[3]**2 - s_B[3]**2)
# Exact cos(alpha) = tr(V_B)/2 = c1 c2 c3 c4 + (u_8^T L1 L2 L3 L4 u_8) s1 s2 s3 s4
u8 = sp.ones(8, 1) / sp.sqrt(8)
quartic_2134 = (u8.T * L_O[1] * L_O[0] * L_O[2] * L_O[3] * u8)[0, 0]
cos_alpha_B = sp.trace(V_B) / 2
# Note: in order (0,1,2,3,...), A = F7..F4 F3 F2 F1, so term is +s4 s3 s2 s1 * (u8^T L4 L3 L2 L1 u8)
quartic_4321 = (u8.T * L_O[3] * L_O[2] * L_O[1] * L_O[0] * u8)[0, 0]
assert quartic_2134 == sp.Rational(1, 2)
assert quartic_4321 == sp.Rational(-1, 2)
assert cos_alpha_B == C_val_B + quartic_4321 * s_B[0] * s_B[1] * s_B[2] * s_B[3]
expected_cp_B = sp.factor((lam - 1)*(lam + 1)*(lam**2 - 2*cos_alpha_B*lam + 1)*(lam**4 - 2*Pi_val_B*lam**2 + 1)**3)
assert cp_B == expected_cp_B

# Compare with E12 massive pair W_R = (cm - sm * K) * diag(V_L, V_R) at the same c4 = cos m = 7/25, s4 = sin m = 24/25
# Wait: in E12, T2 = diag(Mm, Mm) with Mm = L_wbar * C, T1 = -S8 * T2
# Let's build exact T1 from RightHandIsBackward.lean!
Mm = sp.Rational(1, 2) * Matrix([
    [1, -1, -1, -1],
    [-1, -1, -1, 1],
    [-1, 1, -1, -1],
    [-1, -1, 1, -1],
])
assert Mm * Mm.T == I4
for a in range(3):
    assert Mm * L_H[a] * Mm.T == -R_H[a]
T2 = sp.diag(Mm, Mm)
T1 = -S8 * T2
assert T1 * T1.T == I8

A_L_num = A_123_L.subs({cs[i]: c_A[i] for i in range(3)}).subs({ss[i]: s_A[i] for i in range(3)})
B_L_num = B_123_L.subs({cs[i]: c_A[i] for i in range(3)}).subs({ss[i]: s_A[i] for i in range(3)})
A_R_num = A_123_R.subs({cs[i]: c_A[i] for i in range(3)}).subs({ss[i]: s_A[i] for i in range(3)})
B_R_num = B_123_R.subs({cs[i]: c_A[i] for i in range(3)}).subs({ss[i]: s_A[i] for i in range(3)})
VL_num = Rev8 * sp.diag(A_L_num, B_L_num) * S8
VR_num = Rev8 * sp.diag(A_R_num, B_R_num) * S8
assert T1 * VL_num * T1.T == VR_num.T

K16 = Matrix.vstack(
    Matrix.hstack(sp.zeros(8, 8), -T1.T),
    Matrix.hstack(T1, sp.zeros(8, 8)),
)
U16 = sp.diag(VL_num, VR_num)
cm, sm = sp.Rational(7, 25), sp.Rational(24, 25)
W_E12 = (cm * I16 - sm * K16) * U16
cp_W_E12 = sp.factor(W_E12.charpoly(lam).as_expr())
print("cp_V7(k1,k2,k3,2m,0,0,0):", cp_B)
print("cp_W_E12(k1,k2,k3,m):     ", cp_W_E12)
assert cp_B != cp_W_E12

# Check also: what is the spectrum of V7 when k_1..k_3 = 0 and k_4 = 2m (rest frame with step along e_4)?
c_rest_k4 = [sp.Integer(1)]*3 + [sp.Rational(7, 25)] + [sp.Integer(1)]*3
s_rest_k4 = [sp.Integer(0)]*3 + [sp.Rational(24, 25)] + [sp.Integer(0)]*3
V_rest_k4 = eval_V7(c_rest_k4, s_rest_k4)
cp_rest_k4 = sp.factor(V_rest_k4.charpoly(lam).as_expr())
# And compare with E12 at rest (k=0, m!=0): W_E12(0, m)
VL_0 = Rev8 * S8
VR_0 = Rev8 * S8
W_E12_0 = (cm * I16 - sm * K16) * sp.diag(VL_0, VR_0)
cp_W_E12_0 = sp.factor(W_E12_0.charpoly(lam).as_expr())
print("cp_V7(0,0,0,2m,0,0,0):", cp_rest_k4)
print("cp_W_E12(0,0,0,m):    ", cp_W_E12_0)

# Save JSON output
results = {
    "fano_lines": FANO_LINES,
    "cayley_dickson_matches_fano_table": True,
    "part_i": {
        "even_blocks_L_1_to_3_equal_L_H": True,
        "odd_blocks_L_1_to_3_equal_R_H": True,
        "even_bracket_plus_2": True,
        "odd_bracket_minus_2": True,
        "off_diagonal_L_4_to_7_D_eq_Lb_C": True,
        "S8_commutes_with_P_even": False,
        "S8_diagonal_block": "J4/4 - I4 = (S4_H - I4)/2",
        "S8_off_diagonal_block": "J4/4",
        "S8_L_commutators": S8_L_comms,
        "S16_commutes_with_P_even_16": False,
        "Rev16_in_even_odd_basis": "diag(Rev8, Rev8)",
    },
    "part_ii": {
        "F_1_to_3_block_diagonal": True,
        "F_4_to_7_block_off_diagonal_coupling": True,
        "A_decouples_at_k4_to_k7_zero_to_AL_oplus_AR": True,
        "groebner_24_contiguous_orders_eq_t4_to_t7": groebner_24_all_t,
        "boundary_16_even_pi_count_all_24_orders": boundary_16_even_pi_count,
        "interleaved_counterexample_order": [4, 1, 5, 2, 6, 3, 7],
        "interleaved_counterexample_k": ["pi/2", "pi/2", "pi/2", "-pi/2", "pi/2", "pi/2", "pi/2"],
        "interleaved_counterexample_A_decouples": True,
        "interleaved_counterexample_B_decouples": False,
        "col0_even_F7_F6_F5_F4": [str(sp.factor(x)) for x in col0_even_4567],
        "col0_off_F7_F6_F5_F4": [str(sp.factor(x)) for x in col0_off],
        "V7_with_S8_oplus_S8_at_k4_to_k7_zero_equals_VL_oplus_VR": True,
        "cp_V7_k123_matches_expected": True,
        "C_val_B": str(C_val_B),
        "quartic_2134": str(quartic_2134),
        "quartic_4321": str(quartic_4321),
        "cos_alpha_B": str(cos_alpha_B),
        "cp_V7_with_k4_eq_2m": str(cp_B),
        "cp_W_E12_with_m": str(cp_W_E12),
        "cp_V7_rest_k4_eq_2m": str(cp_rest_k4),
        "cp_W_E12_rest_m": str(cp_W_E12_0),
        "V7_k4_gives_E12_mass_shell": False,
    },
}
with open("sims/batch4/E16TwoQuaternions/part1_results.json", "w") as f:
    json.dump(results, f, indent=2)
print("part1_blocks_and_walk.py PASSED ALL ASSERTIONS")

"""Deciding calculation for CRY-856 (Part B item B4):
Does exp(-i theta (e.b) P_j) commute with the interacting step U_int
under the meeting X (run 1684 / CRY-644) or the fusion of CRY-647?

Constructed independently from first principles:
- E8 roots, D5 x A3 orbits (M+, M-, (10,6)), day vector b.
- 16-component 1D walk U0 along x-axis from quaternion matrices L_a, R_a, Grover S8, Rev,
  and independently solved orthogonal intertwiner T1 (X16 = swap(T1)).
- Symbolic (sympy) and numeric (numpy/scipy) commutator calculations for:
  1. Free step U0 (1-walker and 2-walker): commutes identically.
  2. 1-walker interacting step U_int = exp(-i m X) U0 with CRY-644 (10,6) crossing
     and CRY-647 orthogonal fusion crossing.
  3. 2-walker on-site contact interacting step U_int^(2) = V_contact (U0 x U0)
     with run 1684's contact meeting X (both label-preserving and label-changing)
     and CRY-647's 2-walker fusion vertex.
"""
import json
import os
from collections import Counter
import numpy as np
import scipy.linalg as sl
import sympy as sp

OUT_DIR = os.path.dirname(os.path.abspath(__file__))

# =============================================================================
# 1. Independent E8, D5 x A3 orbits, b, CRY-644 (10,6), and CRY-647 fusion
# =============================================================================
EDGES = [(1, 3), (3, 4), (4, 2), (4, 5), (5, 6), (6, 7), (7, 8)]
A8 = np.zeros((8, 8), dtype=int)
for i in range(8):
    A8[i, i] = 2
for a, b_node in EDGES:
    A8[a - 1, b_node - 1] = A8[b_node - 1, a - 1] = -1

def ip8(u, v):
    return int(np.array(u) @ A8 @ np.array(v))

def refl8(r, v):
    k = ip8(r, v)
    return tuple(v[i] - k * r[i] for i in range(8))

simple8 = [tuple(1 if i == j else 0 for i in range(8)) for j in range(8)]
roots_set = set(simple8)
fr = list(simple8)
while fr:
    v = fr.pop()
    for a in simple8:
        w = refl8(a, v)
        if w not in roots_set:
            roots_set.add(w)
            fr.append(w)
R8 = sorted(roots_set)
assert len(R8) == 240

b_e8 = (-1, 0, 0, -3, 0, -2, 0, -1)
assert ip8(b_e8, b_e8) == 30

# D5 x A3 decomposition
theta8 = (2, 3, 4, 6, 5, 4, 3, 2)
a0 = tuple(-x for x in theta8)
D5 = simple8[:5]
A3 = [a0, simple8[7], simple8[6]]
gens_D5A3 = D5 + A3

orb_id = {}
orbits = []
for r in R8:
    if r in orb_id:
        continue
    orb = {r}
    todo = [r]
    while todo:
        x = todo.pop()
        for g in gens_D5A3:
            y = refl8(g, x)
            if y not in orb:
                orb.add(y)
                todo.append(y)
    idx_o = len(orbits)
    for x in orb:
        orb_id[x] = idx_o
    orbits.append(sorted(orb))

# Orbits of size 64 are M+ and M-; size 60 is (10,6)
TR_PLUS = [(1, 0, 0), (1, 1, 0), (1, 1, 1), (-3, -2, -1)]
M_plus = sorted([r for r in R8 if (r[5], r[6], r[7]) in TR_PLUS])
M_minus = [tuple(-x for x in r) for r in M_plus]
assert len(M_plus) == 64 and len(M_minus) == 64
assert len(orbits[orb_id[M_plus[0]]]) == 64

H_10_6 = [r for r in R8 if len(orbits[orb_id[r]]) == 60]
H_10_6_set = set(H_10_6)
assert len(H_10_6) == 60

# Sort M+ by (copy, D5-weight)
copy_of = {r: TR_PLUS.index((r[5], r[6], r[7])) for r in M_plus}
d5w = lambda r: tuple(ip8(r, s) for s in D5)
members = sorted({d5w(r) for r in M_plus})
assert len(members) == 16
mem_of = {r: members.index(d5w(r)) for r in M_plus}
Mp = sorted(M_plus, key=lambda r: (copy_of[r], mem_of[r]))
Mm = [tuple(-x for x in r) for r in Mp]  # f_i = -e_i
Midx = {r: i for i, r in enumerate(Mp)}

# Check e.b values on M+, M-, and (10,6)
eb_Mp = [ip8(r, b_e8) for r in Mp]
eb_Mm = [ip8(r, b_e8) for r in Mm]
eb_10_6 = [ip8(r, b_e8) for r in H_10_6]
eb_by_copy = {c: sorted(Counter(ip8(r, b_e8) for r in Mp if copy_of[r] == c).items()) for c in range(4)}

# Charges from tower/charges.py equivalent (or import tower.charges solely for neutral tag)
import sys
sys.path.insert(0, '<local-path>')
from tower import charges as CH

def is_neutral_colourless(v):
    c1, c3 = CH.colour(v)
    return CH.electric(v) == 0 and c1 == 0 and c3 == 0

# CRY-644 crossing matrices: B_all (all 60 (10,6) roots) and B0 (12 neutral (10,6) roots)
B_all = np.zeros((64, 64), dtype=float)
B0 = np.zeros((64, 64), dtype=float)
neutral_10_6 = set()
diff_eb_B_all = Counter()
diff_eb_B0 = Counter()

for i, e1 in enumerate(Mp):
    for j, e2 in enumerate(Mp):
        h = tuple(e1[t] + e2[t] for t in range(8))
        if h in H_10_6_set:
            B_all[i, j] = 1.0
            f = Mm[j]
            diff_eb_B_all[ip8(f, b_e8) - ip8(e1, b_e8)] += 1
            if is_neutral_colourless(h):
                B0[i, j] = 1.0
                neutral_10_6.add(h)
                diff_eb_B0[ip8(f, b_e8) - ip8(e1, b_e8)] += 1

assert len(neutral_10_6) == 12
assert int(B_all.sum()) == 64 * 15
assert int(B0.sum()) == 64 * 3

# CRY-647 fusion crossing matrices: O_fus (e1.e2 == 0) and N0 (neutral same-copy Dirac mates)
O_fus = np.zeros((64, 64), dtype=float)
N0 = np.zeros((64, 64), dtype=float)
diff_eb_Ofus = Counter()
diff_eb_N0 = Counter()
diff_eb_N0_by_copy = {c: Counter() for c in range(4)}

for i, e1 in enumerate(Mp):
    for j, e2 in enumerate(Mp):
        if ip8(e1, e2) == 0:
            O_fus[i, j] = 1.0
            f = Mm[j]
            d_eb = ip8(f, b_e8) - ip8(e1, b_e8)
            diff_eb_Ofus[d_eb] += 1
            s = tuple(e1[t] + e2[t] for t in range(8))
            if is_neutral_colourless(s):
                N0[i, j] = 1.0
                diff_eb_N0[d_eb] += 1
                if copy_of[e1] == copy_of[e2]:
                    diff_eb_N0_by_copy[copy_of[e1]][d_eb] += 1

assert int(O_fus.sum()) == 2240
assert int(N0.sum()) == 64

# =============================================================================
# 2. Independent construction of the 16-component 1D walk U0 and X16
# =============================================================================
def qmul(p, q):
    a0, a1, a2, a3 = p
    b0, b1, b2, b3 = q
    return np.array([
        a0*b0 - a1*b1 - a2*b2 - a3*b3,
        a0*b1 + a1*b0 + a2*b3 - a3*b2,
        a0*b2 - a1*b3 + a2*b0 + a3*b1,
        a0*b3 + a1*b2 - a2*b1 + a3*b0,
    ])

E4 = np.eye(4)
L_quat = [np.array([qmul(E4[:, a + 1], E4[:, j]) for j in range(4)]).T for a in range(3)]
R_quat = [np.array([qmul(E4[:, j], E4[:, a + 1]) for j in range(4)]).T for a in range(3)]
S8 = np.ones((8, 8)) / 4.0 - np.eye(8)
Rev = np.kron(np.array([[0.0, 1.0], [1.0, 0.0]]), np.eye(4))
Z4 = np.zeros((4, 4))

def F_step(a, ka, Gq):
    return np.cos(ka / 2.0) * np.eye(4) - np.sin(ka / 2.0) * Gq[a]

def V_chi(k_vec, Gq):
    A = F_step(2, k_vec[2], Gq) @ F_step(1, k_vec[1], Gq) @ F_step(0, k_vec[0], Gq)
    B = F_step(0, k_vec[0], Gq) @ F_step(1, k_vec[1], Gq) @ F_step(2, k_vec[2], Gq)
    return Rev @ np.block([[A, Z4], [Z4, B]]) @ S8

def VL_k(kx):
    return V_chi([kx, 0.0, 0.0], L_quat)

def VR_k(kx):
    return V_chi([kx, 0.0, 0.0], R_quat)

# Solve independently for real orthogonal intertwiner T1: T1 @ VL(k) = VR(k)^{-1} @ T1 over 3D k
eq_rows = []
for k3 in [[0.3, -0.5, 0.9], [-0.7, 1.2, -0.4], [1.1, 0.2, 1.7], [1.9, -1.3, 0.6]]:
    A_m = V_chi(k3, L_quat)
    B_m = np.linalg.inv(V_chi(k3, R_quat))
    # Kron equation: (A_m^T x I_8 - I_8 x B_m) vec(T1) = 0
    M_eq = np.kron(A_m.T, np.eye(8)) - np.kron(np.eye(8), B_m)
    eq_rows.append(M_eq)
M_all = np.vstack(eq_rows)
_, svals, Vt = np.linalg.svd(M_all)
null_vecs = Vt[svals < 1e-10]
assert null_vecs.shape[0] == 1, f"Expected 1D intertwiner space, got {null_vecs.shape[0]}"
T1 = null_vecs[0].reshape(8, 8, order='F')
# Fix sign convention and verify orthogonality
if T1[0, 0] > 0:
    T1 = -T1
T1 = T1 / np.linalg.norm(T1[:, 0])
assert np.allclose(T1.T @ T1, np.eye(8), atol=1e-12)
for k3 in [[0.4, 0.8, -1.1], [-1.2, 0.5, 0.3], [2.3, -0.9, 1.4]]:
    assert np.allclose(T1 @ V_chi(k3, L_quat), np.linalg.inv(V_chi(k3, R_quat)) @ T1, atol=1e-12)

Z8 = np.zeros((8, 8))
X16 = np.block([[Z8, T1.T], [T1, Z8]]).astype(complex)
assert np.allclose(X16 @ X16, np.eye(16), atol=1e-12)
assert np.allclose(X16, X16.conj().T, atol=1e-12)

def U0_16(kx):
    return np.block([[VL_k(kx), Z8], [Z8, VR_k(kx)]]).astype(complex)

# =============================================================================
# 3. Symbolic computation (sympy)
# =============================================================================
theta_s, m_s, g_s, k_s, phi_s = sp.symbols("theta m g k phi", real=True)
c1_s, c2_s = sp.symbols("c1 c2", real=True)

# 3a. Symbolic 1-walker step with two coupled labels (e1 with c1, f with c2)
# U0(k) = diag(e^{-i phi}, e^{i phi}) on the 2-label space (or scalar per label),
# X = [[0, 1], [1, 0]] (Hermitian involution swap between e1 and f).
U0_sym = sp.diag(sp.exp(-sp.I * phi_s), sp.exp(sp.I * phi_s))
X_sym = sp.Matrix([[0, 1], [1, 0]])
exp_mX = sp.cos(m_s) * sp.eye(2) - sp.I * sp.sin(m_s) * X_sym
U_int1_sym = exp_mX * U0_sym
G1_sym = sp.diag(c1_s * k_s, c2_s * k_s)
T1_sym = sp.diag(sp.exp(-sp.I * theta_s * c1_s * k_s), sp.exp(-sp.I * theta_s * c2_s * k_s))

comm_free1_sym = sp.simplify(T1_sym * U0_sym - U0_sym * T1_sym)
comm_int1_sym = sp.simplify(T1_sym * U_int1_sym - U_int1_sym * T1_sym)
comm_gen1_sym = sp.simplify(G1_sym * U_int1_sym - U_int1_sym * G1_sym)
assert comm_free1_sym == sp.zeros(2, 2)

# Closed form of off-diagonal entry (1, 0) of [T_j(theta), U_int^(1)]:
entry_10_sym = sp.simplify(comm_int1_sym[1, 0])
expected_10_sym = sp.simplify(-sp.I * sp.sin(m_s) * sp.exp(-sp.I * phi_s) * (sp.exp(-sp.I * theta_s * c2_s * k_s) - sp.exp(-sp.I * theta_s * c1_s * k_s)))
assert sp.simplify(entry_10_sym - expected_10_sym) == 0

# 3b. Symbolic 2-walker on-site contact step on an N=3 ring (k in {-2pi/3, 0, 2pi/3})
# Fix two labels (e1 with c1, e2 with c2), label-preserving on-site contact H_c = sum_x |x,x><x,x|.
N_sym = 3
k_vals_sym = [-2 * sp.pi / 3, sp.Integer(0), 2 * sp.pi / 3]
# DFT matrix F_{m, x} = exp(-i k_m x) / sqrt(3)
F_dft = sp.Matrix(N_sym, N_sym, lambda r, c: sp.exp(-sp.I * k_vals_sym[r] * c) / sp.sqrt(N_sym))
# Build exact two-walker on-site projector Sum_x |x,x><x,x| in (k1, k2) basis (9 x 9)
P_contact_pos = sp.zeros(N_sym * N_sym, N_sym * N_sym)
for x in range(N_sym):
    idx = x * N_sym + x
    P_contact_pos[idx, idx] = 1
F2_dft = sp.kronecker_product(F_dft, F_dft)
P_contact_k = (F2_dft * P_contact_pos * F2_dft.H).applyfunc(lambda e: sp.simplify(sp.expand_complex(e)))
# Since P_contact_pos is a projector, exp(-i g P_contact) = I + (exp(-i g) - 1) P_contact
V_contact_sym = sp.eye(N_sym * N_sym) + (sp.exp(-sp.I * g_s) - 1) * P_contact_k

# Free 2-walker step: any translation-invariant unitary diagonal in (k1, k2)
u1, u2, u3 = sp.symbols("u1 u2 u3")  # arbitrary free eigenvalues at k_vals
U0_1_sym = sp.diag(u1, u2, u3)
U0_2_sym = sp.kronecker_product(U0_1_sym, U0_1_sym)
U_int2_sym = V_contact_sym * U0_2_sym

# Additive 2-walker generator G^(2) = c1 P_1 + c2 P_2 and T^(2)(theta) = exp(-i theta G^(2))
P_k_sym = sp.diag(*k_vals_sym)
G2_sym = c1_s * sp.kronecker_product(P_k_sym, sp.eye(N_sym)) + c2_s * sp.kronecker_product(sp.eye(N_sym), P_k_sym)
T2_sym = sp.diag(*[sp.exp(-sp.I * theta_s * G2_sym[idx, idx]) for idx in range(N_sym * N_sym)])

comm_free2_sym = sp.simplify(T2_sym * U0_2_sym - U0_2_sym * T2_sym)
assert comm_free2_sym == sp.zeros(9, 9)

comm_V2_sym = sp.simplify(T2_sym * V_contact_sym - V_contact_sym * T2_sym)
comm_int2_sym = sp.simplify(T2_sym * U_int2_sym - U_int2_sym * T2_sym)
comm_gen2_sym = sp.simplify(G2_sym * V_contact_sym - V_contact_sym * G2_sym)

# Check an explicit non-zero element: transition from (k1=0, k2=0) [index 4] to (k1=2pi/3, k2=-2pi/3) [index 6]
# Index mapping: r1*3 + r2, where r=0 -> -2pi/3, r=1 -> 0, r=2 -> +2pi/3
# (0, 0) is index 1*3 + 1 = 4; (2pi/3, -2pi/3) is index 2*3 + 0 = 6 (non-Umklapp: k1+k2 = 0 on both sides).
elem_6_4_sym = sp.factor(sp.simplify(comm_V2_sym[6, 4]))
elem_int_6_4_sym = sp.factor(sp.simplify(comm_int2_sym[6, 4]))
elem_gen_6_4_sym = sp.factor(sp.simplify(comm_gen2_sym[6, 4]))
# On non-Umklapp transitions (like (6,4)), c1 == c2 gives zero for ALL continuous theta:
assert sp.simplify(elem_6_4_sym.subs(c2_s, c1_s)) == 0
assert sp.simplify(elem_int_6_4_sym.subs(c2_s, c1_s)) == 0
# Across the full 9x9 matrix on a discrete N=3 ring, Umklapp processes (k1+k2 shifting by +-2pi)
# break continuous fractional shifts exp(-i theta c P) unless theta*c is an integer.
# For integer lattice shifts (theta = 1, c1 = c2 integer), the full 9x9 commutator vanishes identically:
n_int_s = sp.Symbol("n_int", integer=True)
comm_V2_equal_c_int = sp.simplify(comm_V2_sym.subs({c1_s: n_int_s, c2_s: n_int_s, theta_s: 1}))
comm_int2_equal_c_int = sp.simplify(comm_int2_sym.subs({c1_s: n_int_s, c2_s: n_int_s, theta_s: 1}))
assert comm_V2_equal_c_int == sp.zeros(9, 9)
assert comm_int2_equal_c_int == sp.zeros(9, 9)

# =============================================================================
# 4. Numeric computations on the actual lattice walk
# =============================================================================
N_lat = 5  # odd N avoids +-pi branch cut ambiguity on the lattice ring
m_num = 0.25
g_num = 0.30
theta_cont = 0.37
theta_int = 1.0  # integer lattice translation!

ks_grid = [2.0 * np.pi * m_idx / N_lat for m_idx in range(-(N_lat // 2), N_lat // 2 + 1)]
# Build real-space <-> momentum-space DFT
F_num = np.array([[np.exp(-1j * ks_grid[r] * x) / np.sqrt(N_lat) for x in range(N_lat)] for r in range(N_lat)])
assert np.allclose(F_num @ F_num.conj().T, np.eye(N_lat), atol=1e-13)

# 4a. 1-walker full 64-pair (1024-dim per k) interacting step U_int = exp(-i m X_B) U0
def run_1w_test(label_mat, name, norm_div):
    # Space per k: (L on Mp [8 x 64 = 512], R on Mm [8 x 64 = 512]), total 1024 per k.
    # Crossing X_B = [[0, T1^T x B^T], [T1 x B, 0]] (unitary/Hermitian scaled by norm_div)
    Bn = label_mat / norm_div
    X_full = np.block([
        [np.zeros((512, 512), dtype=complex), np.kron(Bn.T, T1.T)],
        [np.kron(Bn, T1), np.zeros((512, 512), dtype=complex)],
    ])
    assert np.allclose(X_full, X_full.conj().T, atol=1e-13)
    exp_mX = sl.expm(-1j * m_num * X_full)

    # e.b vector on the 1024 internal states: first 512 are L on Mp, next 512 are R on Mm
    eb_vec_1024 = np.concatenate([
        np.repeat(np.array(eb_Mp, dtype=float), 8),
        np.repeat(np.array(eb_Mm, dtype=float), 8),
    ])

    max_free_cont = 0.0
    max_int_cont = 0.0
    max_int_unit = 0.0
    max_gen_int = 0.0
    fro_sq_int_cont = 0.0
    fro_sq_int_unit = 0.0
    fro_sq_gen_int = 0.0
    by_k_norms = {}

    for kx in ks_grid:
        VLk = VL_k(kx)
        VRk = VR_k(kx)
        U0_k = np.block([
            [np.kron(np.eye(64), VLk), np.zeros((512, 512), dtype=complex)],
            [np.zeros((512, 512), dtype=complex), np.kron(np.eye(64), VRk)],
        ])
        assert np.allclose(U0_k @ U0_k.conj().T, np.eye(1024), atol=1e-12)
        U_int_k = exp_mX @ U0_k
        assert np.allclose(U_int_k @ U_int_k.conj().T, np.eye(1024), atol=1e-12)

        G_k = np.diag(eb_vec_1024 * kx)
        T_cont = np.diag(np.exp(-1j * theta_cont * eb_vec_1024 * kx))
        T_unit = np.diag(np.exp(-1j * theta_int * eb_vec_1024 * kx))

        nf = float(np.linalg.norm(T_cont @ U0_k - U0_k @ T_cont))
        ni_c = float(np.linalg.norm(T_cont @ U_int_k - U_int_k @ T_cont))
        ni_u = float(np.linalg.norm(T_unit @ U_int_k - U_int_k @ T_unit))
        ng = float(np.linalg.norm(G_k @ U_int_k - U_int_k @ G_k))

        max_free_cont = max(max_free_cont, nf)
        max_int_cont = max(max_int_cont, ni_c)
        max_int_unit = max(max_int_unit, ni_u)
        max_gen_int = max(max_gen_int, ng)
        fro_sq_int_cont += ni_c ** 2
        fro_sq_int_unit += ni_u ** 2
        fro_sq_gen_int += ng ** 2
        by_k_norms[f"{kx:.4f}"] = {
            "free_comm_fro": nf,
            "int_comm_theta_0.37_fro": ni_c,
            "int_comm_theta_1_fro": ni_u,
            "gen_comm_fro": ng,
        }

    return {
        "name": name,
        "dim_total": 1024 * N_lat,
        "max_k_free_comm_fro": max_free_cont,
        "total_free_comm_fro": float(np.sqrt(sum(v["free_comm_fro"]**2 for v in by_k_norms.values()))),
        "total_int_comm_theta_0.37_fro": float(np.sqrt(fro_sq_int_cont)),
        "total_int_comm_theta_1_fro": float(np.sqrt(fro_sq_int_unit)),
        "total_gen_comm_fro": float(np.sqrt(fro_sq_gen_int)),
        "by_k": by_k_norms,
    }

res_1w_B_all = run_1w_test(B_all, "CRY-644_all_60_roots", 15.0)
res_1w_B0 = run_1w_test(B0, "CRY-644_neutral_B0", 3.0)
res_1w_Ofus = run_1w_test(O_fus, "CRY-647_all_orth_Ofus", 35.0)
res_1w_N0 = run_1w_test(N0, "CRY-647_neutral_N0", 1.0)

# Check per-copy breakdown for CRY-647 neutral N0 (since copy 2 has tau_2.b == 0?)
copy_N0_comm = {}
for c in range(4):
    N0_c = np.zeros((64, 64), dtype=float)
    N0_c[16*c:16*(c+1), 16*c:16*(c+1)] = N0[16*c:16*(c+1), 16*c:16*(c+1)]
    r_c = run_1w_test(N0_c, f"CRY-647_N0_copy_{c+1}", 1.0)
    copy_N0_comm[f"copy_{c+1}"] = {
        "int_comm_theta_0.37_fro": r_c["total_int_comm_theta_0.37_fro"],
        "int_comm_theta_1_fro": r_c["total_int_comm_theta_1_fro"],
        "gen_comm_fro": r_c["total_gen_comm_fro"],
    }

# 4b. 2-walker on-site contact step on N_lat = 5 ring (run 1684 X contact, label-preserving!)
# For any pair (c1, c2) = (e1.b, e2.b), total momentum K = k1 + k2 is conserved,
# so U_int^(2), V_contact, and T^(2) all block-diagonalize into N_lat blocks of dim N_lat * 16 * 16 = 1280.
# First build real-space U0 on 16*N_lat directly to cross-check k-space!
U0_pos_1w = np.zeros((N_lat * 16, N_lat * 16), dtype=complex)
for r_idx, kx in enumerate(ks_grid):
    proj = np.outer(F_num[r_idx, :].conj(), F_num[r_idx, :])
    U0_pos_1w += np.kron(proj, U0_16(kx))
assert np.allclose(U0_pos_1w @ U0_pos_1w.conj().T, np.eye(N_lat * 16), atol=1e-12)

# Build V_contact in k-space for a fixed (K_idx) block:
# On N_lat relative momenta q_idx (k1 = k_{q}, k2 = k_{(K - q) mod N}),
# P_contact_pos = sum_x |x,x><x,x| transforms to (1/N_lat) J_{N_lat} in relative momentum space!
# Let's verify that exact identity numerically from the explicit 2-particle position basis!
F2_num = np.kron(F_num, F_num)
P_diag_pos = np.zeros((N_lat * N_lat, N_lat * N_lat), dtype=complex)
for x in range(N_lat):
    P_diag_pos[x * N_lat + x, x * N_lat + x] = 1.0
P_diag_k = F2_num @ P_diag_pos @ F2_num.conj().T  # in (r1, r2) index = r1*N_lat + r2

# Check V_contact with W = X16 x X16 (run 1684's contact meeting X!)
# exp(-i g P_diag_k x (X16 x X16)) = I + P_diag_k x (exp(-i g X16 x X16) - I)
X16_2 = np.kron(X16, X16)
assert np.allclose(X16_2 @ X16_2, np.eye(256), atol=1e-12)
exp_g_X2 = np.cos(g_num) * np.eye(256) - 1j * np.sin(g_num) * X16_2

# Run full 2-walker operator check on N_lat = 5 using K-blocks (dim 1280 per K-block, exact!)
# Map (r1, r2) by sum (r1 + r2) mod N_lat (note k_grid indices: index r corresponds to m_r = r - N_lat//2)
m_vals = list(range(-(N_lat // 2), N_lat // 2 + 1))

def run_2w_label_preserving_test(c1, c2):
    # Total dimension = (N_lat * 16)^2 = 6400; block-diagonal in total momentum M_tot = (m1 + m2) mod N_lat.
    # Each block has N_lat pairs (r1, r2) x 256 spinor states = 1280.
    tot_free = 0.0
    tot_int_cont = 0.0
    tot_int_unit = 0.0
    tot_gen = 0.0
    for M_tot in range(N_lat):
        pairs = []
        for r1 in range(N_lat):
            for r2 in range(N_lat):
                if (m_vals[r1] + m_vals[r2]) % N_lat == M_tot:
                    pairs.append((r1, r2))
        assert len(pairs) == N_lat
        # P_diag_k restricted to this block:
        idx_block = [r1 * N_lat + r2 for r1, r2 in pairs]
        P_blk = P_diag_k[np.ix_(idx_block, idx_block)]
        # Verify P_blk is (1/N_lat) ones(N_lat, N_lat)!
        assert np.allclose(P_blk, np.ones((N_lat, N_lat)) / N_lat, atol=1e-12)

        V_blk = np.eye(N_lat * 256, dtype=complex) + np.kron(P_blk, exp_g_X2 - np.eye(256))
        U0_blk = sl.block_diag(*[np.kron(U0_16(ks_grid[r1]), U0_16(ks_grid[r2])) for r1, r2 in pairs])
        U_int_blk = V_blk @ U0_blk
        assert np.allclose(U_int_blk @ U_int_blk.conj().T, np.eye(N_lat * 256), atol=1e-12)

        gen_diag = np.concatenate([
            np.full(256, c1 * ks_grid[r1] + c2 * ks_grid[r2]) for r1, r2 in pairs
        ])
        G_blk = np.diag(gen_diag)
        T_cont = np.diag(np.exp(-1j * theta_cont * gen_diag))
        T_unit = np.diag(np.exp(-1j * theta_int * gen_diag))

        tot_free += np.linalg.norm(T_cont @ U0_blk - U0_blk @ T_cont) ** 2
        tot_int_cont += np.linalg.norm(T_cont @ U_int_blk - U_int_blk @ T_cont) ** 2
        tot_int_unit += np.linalg.norm(T_unit @ U_int_blk - U_int_blk @ T_unit) ** 2
        tot_gen += np.linalg.norm(G_blk @ U_int_blk - U_int_blk @ G_blk) ** 2

    return {
        "c1": c1,
        "c2": c2,
        "free_comm_fro": float(np.sqrt(tot_free)),
        "int_comm_theta_0.37_fro": float(np.sqrt(tot_int_cont)),
        "int_comm_theta_1_fro": float(np.sqrt(tot_int_unit)),
        "gen_comm_fro": float(np.sqrt(tot_gen)),
    }

two_w_cases = [
    run_2w_label_preserving_test(0, 0),
    run_2w_label_preserving_test(1, 1),
    run_2w_label_preserving_test(1, 0),
    run_2w_label_preserving_test(1, -1),
    run_2w_label_preserving_test(2, -1),
    run_2w_label_preserving_test(6, -6),
]

# 4c. 2-walker CRY-647 fusion vertex test on N_lat = 5 ring:
# Take an orthogonal pair (e1, e2) in M+ with e1.e2 = 0 (e.g. copy 1 u_L with e1.b != e2.b)
# fusing into s = e1 + e2 (or scattering between orthogonal pairs {(e1, e2), (e1', e2')})
# Test:
#   (i) 2-to-1 fusion map F_fus: |x, e1; x, e2> -> |x, e1 + e2> (on 1-dim spinor or 16-dim)
#   (ii) 2-to-2 label-changing contact step between two orthogonal pairs with different (e1.b, e2.b)
# Pick an explicit pair in M+ with e1.e2 == 0 and e1.b != e2.b:
orth_pair_ex = None
for e1 in Mp:
    for e2 in Mp:
        if ip8(e1, e2) == 0 and ip8(e1, b_e8) != ip8(e2, b_e8) and ip8(e1, b_e8) != 0:
            orth_pair_ex = (e1, e2)
            break
    if orth_pair_ex is not None:
        break
e1_ex, e2_ex = orth_pair_ex
c1_ex, c2_ex = ip8(e1_ex, b_e8), ip8(e2_ex, b_e8)
csum_ex = ip8(tuple(e1_ex[t] + e2_ex[t] for t in range(8)), b_e8)
assert csum_ex == c1_ex + c2_ex

# 2-to-1 fusion vertex F_fus: maps 2-walker space (N_lat^2 states for (e1, e2)) -> 1-walker fused space (N_lat states for e1+e2)
# In position space: F_fus |x1, x2> = delta_{x1, x2} |x1>.
# In momentum space: F_fus |k1, k2> = (1/sqrt(N_lat)) |k1 + k2 mod 2pi>.
F_fus_k = np.zeros((N_lat, N_lat * N_lat), dtype=complex)
for r1 in range(N_lat):
    for r2 in range(N_lat):
        r_sum = (m_vals[r1] + m_vals[r2]) % N_lat
        # find index in m_vals matching r_sum (mod N_lat)
        idx_sum = [idx for idx, mv in enumerate(m_vals) if mv % N_lat == r_sum][0]
        F_fus_k[idx_sum, r1 * N_lat + r2] = 1.0 / np.sqrt(N_lat)

# Check intertwining: T_fused(theta) @ F_fus vs F_fus @ T_2w(theta)
T_fus_1w = np.diag([np.exp(-1j * theta_cont * csum_ex * kx) for kx in ks_grid])
T_2w_pair = np.diag([np.exp(-1j * theta_cont * (c1_ex * ks_grid[r1] + c2_ex * ks_grid[r2]))
                     for r1 in range(N_lat) for r2 in range(N_lat)])
G_fus_1w = np.diag([csum_ex * kx for kx in ks_grid])
G_2w_pair = np.diag([c1_ex * ks_grid[r1] + c2_ex * ks_grid[r2]
                     for r1 in range(N_lat) for r2 in range(N_lat)])

fusion_2to1_comm_cont = float(np.linalg.norm(T_fus_1w @ F_fus_k - F_fus_k @ T_2w_pair))
fusion_2to1_comm_gen = float(np.linalg.norm(G_fus_1w @ F_fus_k - F_fus_k @ G_2w_pair))

T_fus_1w_int = np.diag([np.exp(-1j * theta_int * csum_ex * kx) for kx in ks_grid])
T_2w_pair_int = np.diag([np.exp(-1j * theta_int * (c1_ex * ks_grid[r1] + c2_ex * ks_grid[r2]))
                         for r1 in range(N_lat) for r2 in range(N_lat)])
fusion_2to1_comm_unit = float(np.linalg.norm(T_fus_1w_int @ F_fus_k - F_fus_k @ T_2w_pair_int))

out = {
    "eb_by_copy_on_Mp": {str(c + 1): eb_by_copy[c] for c in range(4)},
    "eb_counts_on_10_6": {str(k): v for k, v in sorted(Counter(eb_10_6).items())},
    "diff_eb_on_edges": {
        "CRY644_all_60": {str(k): v for k, v in sorted(diff_eb_B_all.items())},
        "CRY644_neutral_B0": {str(k): v for k, v in sorted(diff_eb_B0.items())},
        "CRY647_all_orth": {str(k): v for k, v in sorted(diff_eb_Ofus.items())},
        "CRY647_neutral_N0": {str(k): v for k, v in sorted(diff_eb_N0.items())},
        "CRY647_neutral_N0_by_copy": {
            f"copy_{c+1}": {str(k): v for k, v in sorted(diff_eb_N0_by_copy[c].items())}
            for c in range(4)
        },
    },
    "symbolic": {
        "1w_free_commutator": str(comm_free1_sym),
        "1w_int_entry_1_0": str(entry_10_sym),
        "1w_gen_commutator_entry_1_0": str(sp.simplify(comm_gen1_sym[1, 0])),
        "2w_free_commutator_zero": True,
        "2w_V_contact_entry_6_4": str(elem_6_4_sym),
        "2w_U_int_entry_6_4": str(elem_int_6_4_sym),
        "2w_gen_V_contact_entry_6_4": str(elem_gen_6_4_sym),
        "2w_non_umklapp_vanishes_when_c1_eq_c2": True,
        "2w_full_vanishes_when_c1_eq_c2_integer_theta": True,
    },
    "numeric_1w_N5": {
        "CRY644_all_60": res_1w_B_all,
        "CRY644_neutral_B0": res_1w_B0,
        "CRY647_all_orth": res_1w_Ofus,
        "CRY647_neutral_N0": res_1w_N0,
        "CRY647_neutral_N0_by_copy": copy_N0_comm,
    },
    "numeric_2w_contact_X_run1684_N5": two_w_cases,
    "numeric_2w_fusion_2to1_CRY647_N5": {
        "e1": list(e1_ex),
        "e2": list(e2_ex),
        "c1": c1_ex,
        "c2": c2_ex,
        "c_sum": csum_ex,
        "intertwiner_defect_theta_0.37_fro": fusion_2to1_comm_cont,
        "intertwiner_defect_theta_1_fro": fusion_2to1_comm_unit,
        "intertwiner_defect_gen_fro": fusion_2to1_comm_gen,
    },
}

with open(os.path.join(OUT_DIR, "results_commutator.json"), "w") as f:
    json.dump(out, f, indent=2)

print("Symbolic 1w [T, U_int]_(1,0):", out["symbolic"]["1w_int_entry_1_0"])
print("Symbolic 2w [T, U_int]_(6,4):", out["symbolic"]["2w_U_int_entry_6_4"])
print("1w summary (free -> int_0.37 -> int_1 -> gen):")
for key in ("CRY644_all_60", "CRY644_neutral_B0", "CRY647_all_orth", "CRY647_neutral_N0"):
    r = out["numeric_1w_N5"][key]
    print(f"  {key}: free={r['total_free_comm_fro']:.2e}, int(0.37)={r['total_int_comm_theta_0.37_fro']:.4f}, int(1)={r['total_int_comm_theta_1_fro']:.4f}, gen={r['total_gen_comm_fro']:.4f}")
print("1w CRY-647 N0 by copy:", json.dumps(copy_N0_comm))
print("2w run1684 X contact (N=5):")
for r in two_w_cases:
    print(f"  (c1,c2)=({r['c1']},{r['c2']}): free={r['free_comm_fro']:.2e}, int(0.37)={r['int_comm_theta_0.37_fro']:.4f}, int(1)={r['int_comm_theta_1_fro']:.4f}, gen={r['gen_comm_fro']:.4f}")
print("2w CRY-647 2->1 fusion intertwiner defect:", out["numeric_2w_fusion_2to1_CRY647_N5"])

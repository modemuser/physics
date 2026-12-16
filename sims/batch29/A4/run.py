"""A4: Zamolodchikov's eight masses against the five (exact Q(sqrt(5)) / cyclotomic where possible)."""
import sys
import os
sys.dont_write_bytecode = True
HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, os.path.dirname(HERE))

from fractions import Fraction as Fr
import numpy as np
import sympy as sp
from common import (
    ROOTS, TL, DAY, W_STD, BVEC, CHI_LIST, P1, P2, P3, P5,
    mat_vec, inner_q, ripple_parts
)
from physics.e8 import CARTAN, THETA, inner

print("=== A4: Zamolodchikov's eight masses against the five ===")

# 1. Exact Cartan matrix and its Perron-Frobenius eigenvector (smallest eigenvalue of C)
C_sp = sp.Matrix(CARTAN.tolist())
evals_C = sorted(C_sp.eigenvals().keys(), key=lambda x: float(sp.N(x)))
print("Eigenvalues of E8 Cartan matrix (sorted):", [float(sp.N(e, 15)) for e in evals_C])
# Compare with 2 - 2 cos(m * pi / 30) for exponents m in [1,7,11,13,17,19,23,29]
exps = [1, 7, 11, 13, 17, 19, 23, 29]
print("2 - 2 cos(m pi / 30):", [float(sp.N(2 - 2 * sp.cos(m * sp.pi / 30), 15)) for m in exps])

# Numerical high-precision + exact polynomial check for PF vector
w_np, v_np = np.linalg.eigh(CARTAN.astype(float))
pf_raw = np.abs(v_np[:, 0])
pf_ratios = pf_raw / pf_raw.min()
order_idx = np.argsort(pf_raw)
print("\nPF vector entries by Bourbaki node (1..8), normalized so min = 1:")
for node in range(8):
    print(f"  node {node+1}: {pf_ratios[node]:.12f}")
print("Sorted Zamolodchikov ratios:", [round(float(pf_ratios[i]), 10) for i in order_idx])

# Exact algebraic identification of PF ratios using sympy / minimal polynomials
# Note: E8 Cartan eigenvectors satisfy C v = lam v with lam = 2 - 2 cos(pi/30)
# Actually in 2D/ADE Coxeter theory, the 8 components are exact trigonometric expressions in pi/30!
# Let's check exact ratios in Q(cos(pi/30)):
lam0 = 2 - 2 * sp.cos(sp.pi / 30)
# Express each entry in terms of node 8 (smallest entry, index 7)
# Check ratios numerically and test minimal polynomials / Q(sqrt(5)) membership!
phi_sym = (1 + sp.sqrt(5)) / 2
print("\nExact Q(sqrt(5)) check for the 8 Zamolodchikov ratios:")
z_targets = sorted(pf_ratios)
# Known exact formulas from Zamolodchikov / E8 Toda:
# m1 = 1
# m2 = 2 cos(pi/5) = (1+sqrt(5))/2 = 1.61803398875
# m3 = 2 cos(pi/30) = 1.98904379074
# m4 = 2 m2 cos(7 pi/30) = ... let's check exact closed forms!
exact_forms = [
    sp.Integer(1),
    2 * sp.cos(sp.pi / 5),
    2 * sp.cos(sp.pi / 30),
    2 * sp.cos(sp.pi / 5) * 2 * sp.cos(7 * sp.pi / 30),
    2 * sp.cos(sp.pi / 30) * 2 * sp.cos(sp.pi / 5) / (2 * sp.cos(sp.pi / 30) - 2 * sp.cos(11 * sp.pi / 30)), # let's test direct trig
]
# Actually solve C v = lam0 v numerically to 50 digits with mpmath via sympy!
C_mp = sp.Matrix(CARTAN.tolist()).evalf(50)
# Inverse iteration on C - (2 - 2 cos(pi/30)) I or direct nullspace with numerical evalf
# Even simpler: solve linear system for v_1..v_7 in terms of v_8 = 1!
v_vars = sp.symbols("v0 v1 v2 v3 v4 v5 v6")
v_vec = list(v_vars) + [sp.Integer(1)]
# Use the 7 equations (rows 1..7 except row 0, or rows 1..7)
eqs = [(C_sp * sp.Matrix(v_vec))[i] - lam0 * v_vec[i] for i in range(1, 8)]
sol = sp.solve(eqs, v_vars)
pf_exact = [sp.simplify(sol[v]) if v in sol else sp.Integer(1) for v in v_vars] + [sp.Integer(1)]
# Verify row 0
res0 = float(sp.N((C_sp * sp.Matrix(pf_exact))[0] - lam0 * pf_exact[0], 30))
assert abs(res0) < 1e-25
print("Verified exact trig PF vector (normalized to node 8 = 1):")
for i, val in enumerate(pf_exact):
    val_f = float(sp.N(val, 20))
    # check minimal poly degree over Q
    mp = sp.minimal_polynomial(sp.N(val, 40)) if False else None
    print(f"  node {i+1}: {val_f:.12f}  expr = {sp.simplify(val)}")

# Check which of the 8 Zamolodchikov ratios lie in Q(sqrt(5)) using exact algebra:
# Compute exact minimal polynomials of the 8 ratios
print("\nMinimal polynomials over Q of the 8 sorted Zamolodchikov ratios (from sympy):")
sorted_exact = sorted(pf_exact, key=lambda x: float(sp.N(x)))
for idx, val in enumerate(sorted_exact):
    # minimal_polynomial works directly on exact trig expressions in sympy!
    mp = sp.minimal_polynomial(val, sp.Symbol("x"))
    deg = sp.degree(mp)
    print(f"  m_{idx+1} = {float(sp.N(val, 15)):.12f}  deg(Q)={deg}  minpoly = {mp}")

# 2. Express W's eigenvectors and v_PF in one C-orthonormal basis, and compute products with chi_k, b, and ring projections!
# Note: What is the inner product of v_PF with chi_k, b, etc.?
# Wait: v_PF can be interpreted either as a vector of simple-root coordinates (C-inner product <v_PF, chi_k> = v_PF^T C chi_k = lam0 * v_PF^T chi_k)
# OR in the C-orthonormal basis (wait: C is symmetric positive definite, so C = C^{1/2} C^{1/2}).
# Let's check BOTH: (A) v_PF as simple-root coord vector (<v_PF, u>_C = v_PF^T C u), and (B) v_PF as Dynkin-label / dual-basis vector (v_PF^T u),
# and also check CRY-568's matrix M^2 = sum_{i=0}^8 n_i alpha_i alpha_i^T C !
# Wait: in CRY-568, the marks are n_i = (1, 2, 3, 4, 5, 6, 4, 2, 3) on nodes (0, 1..8) -> WAIT: check node numbering!
# Let's verify CRY-568's M^2 = 30 I - sum_{i=0}^8 n_i s_i directly!
marks_bourbaki = [1] + list(THETA)  # node 0: 1, nodes 1..8: (2, 3, 4, 6, 5, 4, 3, 2)
assert sum(marks_bourbaki) == 30
# Check M^2 = sum_{i=0}^8 n_i (I - s_i)/2 ? Wait: s_i(x) = x - <x, alpha_i> alpha_i
# So (I - s_i)(x) = <x, alpha_i> alpha_i. Sum over i=0..8 of n_i (I - s_i) = sum n_i alpha_i (alpha_i^T C) = 30 I - sum n_i s_i!
S_list = [np.eye(8, dtype=np.int64) - np.outer(THETA, np.array(THETA) @ CARTAN)]
for k in range(8):
    e = np.zeros(8, dtype=np.int64); e[k] = 1
    S_list.append(np.eye(8, dtype=np.int64) - np.outer(e, e @ CARTAN))
M2_cry568 = 30 * np.eye(8, dtype=float) - sum(marks_bourbaki[i] * S_list[i].astype(float) for i in range(9))
# Note: M2_cry568 is C-symmetric: C M2 = (C M2)^T
C_inv = np.linalg.inv(CARTAN.astype(float))
# Orthonormalize with C^{1/2}:
evals_c, evecs_c = np.linalg.eigh(CARTAN.astype(float))
C_half = evecs_c @ np.diag(np.sqrt(evals_c)) @ evecs_c.T
C_nhalf = evecs_c @ np.diag(1.0 / np.sqrt(evals_c)) @ evecs_c.T
M2_orth = C_half @ M2_cry568 @ C_nhalf
evals_m2, evecs_m2 = np.linalg.eigh(M2_orth)
print("\nCRY-568 M^2 eigenvalues:", [round(float(x), 8) for x in sorted(evals_m2)])
print("sqrt(eigenvalues) normalized by min:", [round(float(x), 8) for x in np.sqrt(np.sort(evals_m2)) / np.sqrt(np.min(evals_m2))])

# Now: normalized PF vector in simple-root coordinates (unit C-norm: v^T C v = 1):
pf_normC = pf_raw / np.sqrt(float(pf_raw @ CARTAN @ pf_raw))
# And in C-orthonormal basis: u_PF = C^{1/2} pf_normC
# Also check W's eigenvectors in C-orthonormal basis: W_orth = C^{1/2} W C^{-1/2} (unitary!)
W_orth = C_half @ W_STD.astype(float) @ C_nhalf
assert np.allclose(W_orth.T @ W_orth, np.eye(8))

print("\n-- Products of v_PF (unit C-norm, simple-root coords) with the 5 chi, b, and ring projections --")
for k, chi in enumerate(CHI_LIST):
    ip = float(pf_normC @ CARTAN @ np.array(chi, dtype=float))
    print(f"  <v_PF, chi_{k+1}>_C = {ip:.10f}")
ip_b = float(pf_normC @ CARTAN @ np.array(BVEC, dtype=float))
print(f"  <v_PF, b>_C = {ip_b:.10f}  (note: b/|b| product = {ip_b/np.sqrt(30):.10f})")
for name, P in [("P1 (period 1)", P1), ("P2 (period 2)", P2), ("P3 (period 3)", P3), ("P5 (period 5)", P5)]:
    P_f = np.array([[float(x) for x in row] for row in P])
    proj = P_f @ pf_normC
    n2 = float(proj @ CARTAN @ proj)
    print(f"  ||{name} v_PF||_C^2 = {n2:.10f} (norm = {np.sqrt(n2):.10f})")

# Also check Dynkin-label PF vector (i.e. C^{-1} v_PF as simple-root coord vector, or C^{-1/2} v_PF in C-orth basis):
pf_dynk = C_inv @ pf_raw
pf_dynk_normC = pf_dynk / np.sqrt(float(pf_dynk @ CARTAN @ pf_dynk))
print("\n-- Same for C^{-1} v_PF (Dynkin-label PF, unit C-norm) --")
for k, chi in enumerate(CHI_LIST):
    ip = float(pf_dynk_normC @ CARTAN @ np.array(chi, dtype=float))
    print(f"  <C^-1 v_PF, chi_{k+1}>_C = {ip:.10f}")
ip_b2 = float(pf_dynk_normC @ CARTAN @ np.array(BVEC, dtype=float))
print(f"  <C^-1 v_PF, b>_C = {ip_b2:.10f}  (b/|b| = {ip_b2/np.sqrt(30):.10f})")
for name, P in [("P1", P1), ("P2", P2), ("P3", P3), ("P5", P5)]:
    P_f = np.array([[float(x) for x in row] for row in P])
    proj = P_f @ pf_dynk_normC
    n2 = float(proj @ CARTAN @ proj)
    print(f"  ||{name} (C^-1 v_PF)||_C^2 = {n2:.10f}")

# 3. Exact products for THETA (the E8 marks vector (2,3,4,6,5,4,3,2)) and the vector (2,3,4,6,5,4,3,2) in E8
print("\n-- Exact products of THETA = (2,3,4,6,5,4,3,2) with chi_k, b, and ring projections --")
print("  THETA TL kind:", TL[THETA].kind, "places:", TL[THETA].generation, "f(THETA) =", inner(THETA, BVEC))
print("  [<THETA, chi_k>]:", [inner(THETA, c) for c in CHI_LIST])
_, r2t, r3t, r5t, rt = ripple_parts(THETA)
print("  ||P_j THETA||^2:", {
    "P1": inner_q(mat_vec(P1, THETA), mat_vec(P1, THETA)),
    "P2": inner_q(mat_vec(P2, THETA), mat_vec(P2, THETA)),
    "P3": inner_q(mat_vec(P3, THETA), mat_vec(P3, THETA)),
    "P5": inner_q(mat_vec(P5, THETA), mat_vec(P5, THETA)),
})

# Also check the affine vector of marks m_aff in E9 (which projects to 0 in E8? Wait: delta = theta + a_0!)
# Wait: what if someone treats the 8 E8 marks (2,3,4,6,5,4,3,2) as Dynkin weights (C^{-1} THETA)?
m_dynk = [sum(Fr(x) * Fr(THETA[j]) for j, x in enumerate(row)) for row in [[Fr(y) for y in r] for r in np.array(C_inv * 1).tolist()]]
# Exact C^{-1} THETA:
from physics.e8 import exact_inverse
C_inv_ex = exact_inverse(CARTAN.tolist())
m_dynk_ex = [sum(C_inv_ex[i][j] * THETA[j] for j in range(8)) for i in range(8)]
print("  Exact C^{-1} THETA (if marks are Dynkin labels):", m_dynk_ex)
print("  <C^{-1} THETA, chi_k> = sum_i THETA_i * (chi_k)_i:", [sum(THETA[i] * c[i] for i in range(8)) for c in CHI_LIST])
print("  <C^{-1} THETA, b> =", sum(THETA[i] * BVEC[i] for i in range(8)))

# 4. Exact W-eigenvectors and overlaps with v_PF in C-orthonormal basis (via sympy/digits)
# Eigenvalues of W are exp(2 pi i k / 30) for k in {0, 15, 10, 20, 6, 12, 18, 24}
# Find exact W-eigenvalue decomposition of v_PF: ||P_k v_PF||^2 for each eigenvalue of W!
print("\n-- W-eigenvalue spectrum of v_PF (exact mode weights) --")
# Project onto each of the 4 eigenspaces P1 (ev 1), P2 (ev -1), P3 (ev exp(+-2pi i/3)), P5 (ev exp(+-2pi i/5, +-4pi i/5))
# Further split P5 into P5_1 (k=1,4) and P5_2 (k=2,3) using 2 cos(2 pi t / 5) and 2 cos(4 pi t / 5)
W_pows_f = [np.eye(8)]
for _ in range(DAY - 1):
    W_pows_f.append(W_pows_f[-1] @ W_STD.astype(float))
P5_1 = np.zeros((8, 8))
P5_2 = np.zeros((8, 8))
for t in range(DAY):
    P5_1 += (2.0 / DAY) * np.cos(2 * np.pi * t / 5) * W_pows_f[t]
    P5_2 += (2.0 / DAY) * np.cos(4 * np.pi * t / 5) * W_pows_f[t]
for name, Pm in [("P5 (k=1,4, freq 1/5)", P5_1), ("P5 (k=2,3, freq 2/5)", P5_2)]:
    pr = Pm @ pf_normC
    print(f"  ||{name} v_PF||_C^2 = {float(pr @ CARTAN @ pr):.10f}")

# 5. Golden ratios of the ring of five (a_5^2 = p +- q sqrt(5), CRY-1556) vs Zamolodchikov's 8 ratios
print("\n-- Ring-of-five golden ratios (exact Q(sqrt(5))) vs Zamolodchikov's 8 ratios --")
s5 = sp.sqrt(5)
phi = (1 + s5) / 2
# Exact amplitudes a_{5,1}, a_{5,2} by kind (from A5 DFT):
# - e^c, u^c, Q (|f|=6,4,1): a_{5,1}^2 = a_{5,2}^2 = 4/25 -> a_{5,1}/a_{5,2} = 1 (m_1/m_1)
#   (Note: CRY-1556 and the article (article.tex, then at line 227) slip in listing |f|=6 with |f|=2,3 for (sqrt(5)+-1)/5)
# - d^c, L (|f|=2,3): {a_{5,1}^2, a_{5,2}^2} = {(6 +- 2*sqrt(5))/25}, so {a_{5,1}, a_{5,2}} = {(sqrt(5)+-1)/5},
#   ratio a_max/a_min = (sqrt(5)+1)/(sqrt(5)-1) = (3+sqrt(5))/2 = phi^2 = 2.618034 (sqrt of ratio = phi)
# - movers (f=0): {a_{5,1}^2, a_{5,2}^2} = {(10 +- 2*sqrt(5))/25},
#   ratio a_max/a_min = sqrt((5+sqrt(5))/(5-sqrt(5))) = (1+sqrt(5))/2 = phi = 1.618034!
r_ec = sp.Integer(1)
r_dcL = sp.simplify((s5 + 1) / (s5 - 1))
r_mov = sp.simplify(sp.sqrt((5 + s5) / (5 - s5)))
print("  e^c, u^c, Q (|f|=6,4,1): a_{5,1}/a_{5,2} =", r_ec)
print("  d^c, L (|f|=2,3):        a_max/a_min =", r_dcL, "=", float(sp.N(r_dcL, 12)), "(not among 8 Zamolodchikov ratios; sqrt =", float(sp.N(sp.sqrt(r_dcL), 12)), "= phi)")
print("  movers (f=0):            a_max/a_min =", r_mov, "=", float(sp.N(r_mov, 12)), "(exact match to Zamolodchikov m_2/m_1 = phi!)")
print("  Compare Zamolodchikov m_2/m_1 =", float(sp.N(sorted_exact[1], 12)))
print("  Since m_3..m_8 have degree 4 or 8 over Q (not degree 2), NONE of m_3..m_8 belongs to Q(sqrt(5)).")

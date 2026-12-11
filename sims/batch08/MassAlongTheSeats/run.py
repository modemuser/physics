"""E2 MassAlongTheSeats: E8 skew bracket + E12 same-copy mass roots + 3x3 circulant check."""
import json
import math
import sys
from fractions import Fraction as F
import numpy as np

sys.path.insert(0, "<local-path>")
import lib_batch8 as ln8
import lib_hinge as lh

out_lines = []


def say(*args):
    s = " ".join(str(a) for a in args)
    print(s)
    out_lines.append(s)


# ==============================================================================
# 1. E12 same-copy mass operators (Run 1818) & Batch 7 E8 bracket copy matrices
# ==============================================================================
say("1. E12 same-copy mass operators -(e_L[a] + e^c[a]) + s(n_i + n_k) and day readings:")
b_day = ln8.DAY_B
# Verify 24 real E12 roots per copy a=1..4
lam_copies = {}
for a in range(1, 5):
    eL_a = np.atleast_2d(lh.copy_member("e", a, neg=False))[0]
    ec_a = np.atleast_2d(lh.copy_member("e^c", a, neg=False))[0]
    lam_8 = [int(-eL_a[m] - ec_a[m]) for m in range(8)]
    lam_12 = ln8.ext8(lam_8)
    nrm_8 = ln8.ip12(lam_12, lam_12)
    day_val = ln8.ip12(b_day, lam_12)
    real_ops = []
    for i in range(4):
        for k in range(4):
            if i == k:
                continue
            for s in (1, -1):
                # operator = -(e^c[a] + s n_k)?? Wait: (-e^c[a] + s n_k) - (e_L[a] - s n_i) = lam_a + s(n_i + n_k)
                op = ln8.lin12((1, lam_12), (s, ln8.LINKS[i]), (s, ln8.LINKS[k]))
                src = ln8.lin12((1, ln8.ext8(eL_a)), (-s, ln8.LINKS[i]))
                tgt = ln8.lin12((-1, ln8.ext8(ec_a)), (s, ln8.LINKS[k]))
                assert ln8.classify_e12(src) == "real"
                assert ln8.classify_e12(tgt) == "real"
                assert ln8.classify_e12(op) == "real"
                real_ops.append((i + 1, k + 1, s))
    lam_copies[a] = lam_8
    say(f"   copy {a}: norm(lambda)={nrm_8}, <b, lambda>={day_val}, #real same-copy operators = {len(real_ops)}")
    assert len(real_ops) == 24

# Group the 12 neutral Higgs roots H0 of E8 into 6 conjugate pairs and check exact 4x4 copy blocks
H0 = lh.HIGGS_NEUTRAL_ROOTS
H0_pairs = []
seen = set()
for r in H0:
    if r in seen:
        continue
    nr = lh.e8.neg(r)
    seen.add(r)
    seen.add(nr)
    # Find which copy pairs join e_L -> -e^c
    links = []
    for ci in range(1, 5):
        eLi = tuple(int(x) for x in np.atleast_2d(lh.copy_member("e", ci, neg=False))[0])
        for cj in range(1, 5):
            ecj = tuple(int(x) for x in np.atleast_2d(lh.copy_member("e^c", cj, neg=False))[0])
            sm = lh.e8.add(eLi, ecj)
            if sm == r or sm == nr:
                links.append((ci, cj))
    H0_pairs.append({"pos": r, "neg": nr, "copy_pairs": sorted({tuple(sorted(x)) for x in links})})

assert len(H0_pairs) == 6
mplus_pos = {v: idx for idx, v in enumerate(lh.M_PLUS)}
e1_v = tuple(int(x) for x in np.atleast_2d(lh.copy_member("e", 1, neg=False))[0])
ec1_v = lh.sixteen.mass_pair(e1_v)
D_copy = np.diag([1.0, 1.0, 1.0, -1.0])


def e8_copy_matrix(coeffs_pos):
    """Return raw 4x4 B_L_to_R and equivariant skew A_eq = D_copy @ B_L_to_R for electron sector."""
    P = lh.adjoint_matrix_248_orth(coeffs_pos)
    mplus_idx = [lh.ROOT_INDEX[v] for v in lh.M_PLUS]
    mminus_idx = [lh.ROOT_INDEX[lh.e8.neg(v)] for v in lh.M_PLUS]
    # ad(h) mapping M_+ -> M_- has row index mminus_idx, col index mplus_idx
    M_64 = P[np.ix_(mminus_idx, mplus_idx)]
    B = np.zeros((4, 4), dtype=complex)
    for ci in range(1, 5):
        for cj in range(1, 5):
            vj = lh.shift_copy(e1_v, cj)
            pivi = lh.shift_copy(ec1_v, ci)
            B[ci - 1, cj - 1] = M_64[mplus_pos[pivi], mplus_pos[vj]]
    A_eq = D_copy @ B
    assert np.max(np.abs(A_eq + A_eq.T)) < 1e-12
    return B, A_eq


say("\n   Neutral Higgs pairs H0 (6 pairs) and exact equivariant 4x4 skew basis E_{ij}:")
pair_mats = []
for idx, hp in enumerate(H0_pairs):
    coeffs = {hp["pos"]: 1.0, hp["neg"]: 1.0}
    B, A_eq = e8_copy_matrix(coeffs)
    pair_mats.append(A_eq)
    nz = [(i + 1, j + 1, round(float(A_eq[i, j].real), 6)) for i in range(4) for j in range(i + 1, 4) if abs(A_eq[i, j]) > 1e-10]
    say(f"   pair {idx}: joins {hp['copy_pairs']}, nonzero upper A_eq entries = {nz}")


# Helper: build A_eq from 6 complex pair weights w_0..w_5 (coeff w_p on pos, conj(w_p) on neg?
# Wait: check whether c_pos, c_neg = conj(c_pos) vs independent!
# In Batch 7 MassFromTheBracket line 178: c_pos = wc, c_neg = np.conj(wc)! Let's use BOTH Hermitian h (c_neg = conj(c_pos)) AND general complex!)
def e8_from_weights(w6, herm_h=True):
    coeffs = {}
    for hp, w in zip(H0_pairs, w6):
        coeffs[hp["pos"]] = w
        coeffs[hp["neg"]] = np.conj(w) if herm_h else w
    return e8_copy_matrix(coeffs)


# ==============================================================================
# 2. (a) 4x4 copy matrix M = D + A: singular values
# ==============================================================================
say("\n2. (a) 4x4 copy matrix M = D + A singular values:")


def sv_sorted(M):
    return np.round(np.sort(np.linalg.svd(M, compute_uv=False)), 6).tolist()


# Generic real E8 Higgs weights (matching Batch 7's rng=42 test)
rng = np.random.default_rng(42)
w_real = [float(rng.uniform(0.1, 0.5)) for _ in range(6)]
B_r, A_r = e8_from_weights(w_real, herm_h=True)
rng2 = np.random.default_rng(42)
w_cplx = []
for _ in range(6):
    _ = rng2.uniform(0.1, 0.5)
    w_cplx.append(complex(rng2.uniform(0.1, 0.5), rng2.uniform(-0.4, 0.4)))
B_c, A_c = e8_from_weights(w_cplx, herm_h=True)

say("   A alone (real Higgs):     sv =", sv_sorted(A_r))
say("   A alone (complex Higgs):  sv =", sv_sorted(A_c))
for d in (0.5, 1.0):
    say(f"   D = {d}*I_4 + A_real:       sv =", sv_sorted(d * np.eye(4) + A_r))
    say(f"   D = {d}*I_4 + A_cplx:       sv =", sv_sorted(d * np.eye(4) + A_c))
    # Also single uniform phase e^{i*0.4} on all real A_r:
    A_ph = np.exp(1j * 0.4) * A_r
    say(f"   D = {d}*I_4 + e^(0.4i) A_r: sv =", sv_sorted(d * np.eye(4) + A_ph))
    # Also check raw B_r gauge: D = d*I_4 + B_r vs d*D_copy + B_r
    say(f"   [raw gauge] {d}*I_4 + B_r: sv =", sv_sorted(d * np.eye(4) + B_r))

# Diagonal as functions of day reading (-4, -2, 0, +2)
r_day = np.array([-4.0, -2.0, 0.0, 2.0])
say("\n   Diagonal D = diag(f(-4), f(-2), f(0), f(2)) added to A_real and A_cplx:")
diag_cases = [
    ("linear 0.25*r", 0.25 * r_day),
    ("affine 1 + 0.2*r", 1.0 + 0.2 * r_day),
    ("centered 0.3*(r+1) = (-0.9,-0.3,0.3,0.9)", 0.3 * (r_day + 1.0)),
    ("quadratic 0.2*(r+1)^2 = (1.8,0.2,0.2,1.8)", 0.2 * (r_day + 1.0) ** 2),
    ("exp exp(0.4*r)", np.exp(0.4 * r_day)),
]
for name_d, diag_vals in diag_cases:
    D_mat = np.diag(diag_vals)
    say(f"     {name_d:42s}: +A_r -> {sv_sorted(D_mat + A_r)}, +A_c -> {sv_sorted(D_mat + A_c)}")


# ==============================================================================
# 3. (b) 3x3 circulant M_3 = 1 + (u P + conj(u) P^-1)/sqrt(2) & phase 2/9
# ==============================================================================
say("\n3. (b) 3x3 generation block & Brannen circulant (4th copy removed vs heavy Schur):")
P3 = np.array([[0.0, 1.0, 0.0], [0.0, 0.0, 1.0], [1.0, 0.0, 0.0]], dtype=complex)
P3i = P3.T

# Notice how pairs 0..5 restrict to 3x3 copies (0,1,2) and couplings to copy 4 (index 3):
# Find exact coefficients of pair_mats[p] on upper 3x3 and col 3!
# Let's check for ANY w6 (6 real/complex coeffs): A_eq[:3, :3] and v4 = A_eq[:3, 3]
# Solve for general 6-var linear space giving circulant A_eq[:3, :3]
say("   Restriction of the 6 H0 pairs to copies {1,2,3} and col 4:")
for idx, M in enumerate(pair_mats):
    A3 = np.round(M[:3, :3].real, 6).tolist()
    v4 = np.round(M[:3, 3].real, 6).tolist()
    say(f"     pair {idx}: upper 3x3 upper-tri = ({M[0,1].real:+.3f}, {M[1,2].real:+.3f}, {M[0,2].real:+.3f}), "
        f"col4 (1..3->4) = {v4}")

# Verify exact basis vectors producing symmetric/skew circulant on {1,2,3}:
# Each pair p has either (+-)1 on one of {(0,1), (1,2), (0,2)}! Let's find exact triangle combo:
# Want A3 = c_tri * (P3 - P3i), i.e., A3[0,1] = +1, A3[1,2] = +1, A3[2,0] = +1 (so A3[0,2] = -1)
tri_weights = np.zeros(6)
# Build linear map w6 -> (A3[0,1], A3[1,2], A3[2,0])
M_tri = np.array([[M[0, 1].real, M[1, 2].real, M[2, 0].real] for M in pair_mats]).T  # 3 x 6
say("   3x6 triangle map rows [(0,1),(1,2),(2,0)] from pair weights 0..5:")
for r_row in M_tri:
    say("    ", [round(float(x), 4) for x in r_row])

# Find ALL weight vectors w6 producing A3 = P3 - P3i (skew circulant) via pinv & nullspace
w_tri_min = np.linalg.pinv(M_tri) @ np.array([1.0, 1.0, 1.0])
# Check col4 of this minimal solution (symmetric vs alternating signs!):
_, A_tri = e8_from_weights(w_tri_min, herm_h=True)
say("   Minimal-norm E8 triangle solution (A3 == P3 - P3i):", np.round(w_tri_min, 4).tolist())
say("     col4 (copies 1..3 <-> 4) =", np.round(A_tri[:3, 3].real, 6).tolist())
# Nullspace of M_tri (Wait: 3 dimensions correspond to pairs whose 3x3 part is zero or cancels? Check!)
U_m, S_m, Vt_m = np.linalg.svd(M_tri)
null_M = Vt_m[3:, :]
say("   3D nullspace of 3x3 triangle map (pairs decoupling/cancelling on 3x3):")
for idx_n, nv in enumerate(null_M):
    _, A_n = e8_from_weights(nv, herm_h=True)
    say(f"     null vec {idx_n}: weights={np.round(nv,4).tolist()}, max|A3|={np.max(np.abs(A_n[:3,:3])):.1e}, col4={np.round(A_n[:3,3].real, 4).tolist()}")

# Wait: what is col4 across the 6 pairs when we ALSO flip signs or choose complex coeffs in the 3D kernel of M_tri?!
# Notice in A_tri, col4 is nonzero OR can we choose any col4 by adding null_M?!
# Let's print the 3x3 col4 matrix on null_M AND on w_tri_min:
C4_null = np.array([e8_from_weights(nv, herm_h=True)[1][:3, 3].real for nv in null_M]).T
say("   Col4 span of nullspace (3x3 matrix rank):", np.linalg.matrix_rank(C4_null))
say("   Note: Adding a null-kernel piece changes ONLY the copy-4 couplings (allowing ANY v4),")
say("   OR notice: Wait -- in A_eq, EACH pair p links {i,j} AND {k,4}! Which pairs belong to {1,2,3}?")

# Now compute M_eff = d_3 I_3 + A_3 + (1/d_4) v4 v4^T!
# Check (b1) 4th copy removed (v4 = 0 or d_4 -> inf):
# For Hermitian M_3 = I_3 + (u P + conj(u) P^-1)/sqrt(2), A_3 = z (P - P^-1) is skew-symmetric,
# so Hermitian forces z = i * b (pure imaginary), giving u = i * b * sqrt(2) -> phase arg(u) = +-pi/2 ONLY!
b_pure = 0.5
M3_herm_tri = np.eye(3) + 1j * b_pure * (P3 - P3i)
ev_tri = np.sort(np.linalg.eigvalsh(M3_herm_tri))
say(f"\n   (b1) 4th copy removed (Hermitian M_3 = I_3 + i*{b_pure}*(P - P^-1)):")
say(f"        Forced phase arg(u) = +-pi/2 = {np.pi/2:.6f} (vs target 2/9 = {2/9:.6f})")
say(f"        Eigenvalues = {np.round(ev_tri, 6).tolist()}, |sv| = {sv_sorted(M3_herm_tri)}")

# Check (b2) Heavy 4th copy Schur complement: M_eff = d I_3 + A_3 + (1/d_4) v4 v4^T
# Test natural equal-magnitude Higgs weights giving v4 proportional to (1,1,1) (or check if ANY (1,1,1) exists among +-1)!
say("\n   (b2) 4th copy heavy (Schur M_eff = d I_3 + z(P - P^-1) + (1/d_4) v4 v4^T):")
# With z = i*b on triangle and v4 = c*(1, 1, 1) (where c in R gives symmetric circulant s = c^2/d_4):
# Find exact w6 making A3 = z(P - P^-1) and v4 = c*(1, 1, 1)!
# Let's check for real w6 if v4 = (1, 1, 1) exists in the affine space w_tri_min + span(null_M):
v4_tri = A_tri[:3, 3].real
c_null = np.linalg.solve(C4_null, np.array([1.0, 1.0, 1.0]) - v4_tri) if np.linalg.matrix_rank(C4_null) == 3 else None
if c_null is not None:
    w_circ4 = w_tri_min + null_M.T @ c_null
    _, A_circ4 = e8_from_weights(w_circ4, herm_h=True)
    say("     Exact w6 giving BOTH A3 = P - P^-1 AND v4 = (1, 1, 1):", np.round(w_circ4, 4).tolist())
    # Wait: if triangle has w_tri = i*b*w_tri_min + c*w_v4_only (from null_M) -> then A3 = i*b*(P-P^-1), v4 = (c + i*b*...)?
    # Check w_v4_only in null_M: gives A3 = 0 AND v4 = (1, 1, 1)!
    c_only4 = np.linalg.solve(C4_null, np.array([1.0, 1.0, 1.0]))
    w_only4 = null_M.T @ c_only4
    _, A_only4 = e8_from_weights(w_only4, herm_h=True)
    say("     Exact w6 giving A3 = 0 AND v4 = (1, 1, 1):", np.round(w_only4, 4).tolist())
    say("     Look: v4_tri for pure triangle w_tri_min is:", np.round(v4_tri, 4).tolist(), "(has mixed signs, NOT (1,1,1) unless nullspace Higgs added!)")

    # Test natural ratios when A3 = i*b*(P - P^-1) and v4 = c*(1,1,1) from nullspace:
    # M_eff = (d + c^2/d_4) I_3 + (c^2/d_4 + i*b) P + (c^2/d_4 - i*b) P^-1
    # Phase delta = atan2(b, c^2/d_4)! Notice |u| = 1 requires 2*((c^2/d_4)^2 + b^2) = (d + c^2/d_4)^2.
    # For |w_tri| = |w_4| = 1 (equal scale b = c = 1) and d_4 = d = 1..4:
    say("     Natural Schur phases atan2(b, c^2/d_4) at unit weights (b=1, c=1) for d_4 = 1..5:")
    for d4 in (1, 2, 3, 4, 5):
        ph = math.atan2(1.0, 1.0 / d4)
        say(f"       d4={d4}: delta = {ph:.6f} rad (= atan({d4}); 2/9 = {2/9:.6f})")
    say("     Note: small phase delta = 2/9 = atan2(b, s) requires |b| / s = tan(2/9) = 0.22596 (i.e. d_4*b/c^2 tuned to 0.2260, NOT structurally fixed).")

    # Explicitly verify the complex weight vector [-c, -i b, -c, +c, -i b, +i b] quoted in MassAlongTheSeats.md:
    w_cplx_tri = np.array([-1.0, -0.5j, -1.0, 1.0, -0.5j, 0.5j])
    _, A_cplx_tri = e8_from_weights(w_cplx_tri, herm_h=True)
    M_eff_explicit = np.eye(3, dtype=complex) + A_cplx_tri[:3, :3] - (1.0 / 4.0) * (A_cplx_tri[:3, 3:4] @ A_cplx_tri[3:4, :3])
    herm_err = float(np.max(np.abs(M_eff_explicit - M_eff_explicit.conj().T)))
    assert herm_err < 1e-12
    say(f"     Explicit Schur check for w6=[-c, -ib, -c, +c, -ib, +ib] (c=1, b=0.5, d4=4): Hermitian err={herm_err:.1e}, ev={sv_sorted(M_eff_explicit)}")

import sympy as sp
# Explicit c^15 action on seats tau_1..4, e_L[1..4], and lambda_1..4:
say("\n   Explicit c^15 action (half-day) on tau_1..4 and lib_hinge copies e_L[1..4], lambda_1..4:")
Mc15_sp = ln8.mat_of_word12(ln8.TICK_C_WORD) ** 15
for j in range(4):
    tau_j = sp.Matrix([sp.Rational(x.numerator, x.denominator) for x in ln8.TAU[j]])
    tau_img = Mc15_sp * tau_j
    tau_12 = tuple(F(int(sp.numer(x)), int(sp.denom(x))) for x in tau_img)
    lam8_img, a_link = ln8.dec12(tau_12)
    tag = next((f"{'+' if s==1 else '-'}tau_{k+1}" for k in range(4) for s in (1, -1) if tuple(s * x for x in ln8.TAU[k][:8]) == lam8_img), str(lam8_img))
    say(f"     c^15(tau_{j+1})  = {tag:6s} + {a_link[0]} n_1  (links={a_link})")
for c_idx in range(1, 5):
    eL_arr = np.atleast_2d(lh.copy_member("e", c_idx, neg=False))[0]
    ec_arr = np.atleast_2d(lh.copy_member("e^c", c_idx, neg=False))[0]
    lam_12 = tuple(-(F(int(a)) + F(int(b))) for a, b in zip(eL_arr, ec_arr)) + (F(0),) * 4
    lam_sp = sp.Matrix([sp.Rational(x.numerator, x.denominator) for x in lam_12])
    lam_img = Mc15_sp * lam_sp
    lam_img_12 = tuple(F(int(sp.numer(x)), int(sp.denom(x))) for x in lam_img)
    lam8_img, a_link = ln8.dec12(lam_img_12)
    tag = "other"
    for k in range(1, 5):
        ek_L = np.atleast_2d(lh.copy_member("e", k, neg=False))[0]
        ek_c = np.atleast_2d(lh.copy_member("e^c", k, neg=False))[0]
        ek = tuple(-(F(int(a)) + F(int(b))) for a, b in zip(ek_L, ek_c))
        if lam8_img == ek:
            tag = f"+lam_{k}"
        elif lam8_img == tuple(-x for x in ek):
            tag = f"-lam_{k}"
    say(f"     c^15(lam_{c_idx})  = {tag:6s} + {a_link[0]} n_1  (<b, lam_{c_idx}> = {int(ln8.ip12(ln8.DAY_B, lam_12))})")


# ==============================================================================
# 4. (c) Day readings (1, 0, -1) and half-day exchange c^15 (1 <-> 3, 2 fixed)
# ==============================================================================
say("\n4. (c) Generations 1..3 under day readings and half-day exchange c^15 (1 <-> 3, 2 fixed):")
# Real E8 triangle skew matrix A3 = a * (P3 - P3i) added to:
# Case C1: c^15-symmetric D3 = diag(d_1, d_2, d_1) or (1, 0, -1) odd D3 = diag(d, 0, -d)
for label_c, diag3 in [
    ("c^15 symmetric D3 = (1, 2, 1)", np.array([1.0, 2.0, 1.0])),
    ("day-odd D3 = (1, 0, -1)", np.array([1.0, 0.0, -1.0])),
    ("same-copy day linear (-4, -2, 0)", np.array([-4.0, -2.0, 0.0]) * 0.25),
    ("same-copy shifted (0.6, 0.8, 1.0)", np.array([0.6, 0.8, 1.0])),
]:
    sv_r = sv_sorted(np.diag(diag3) + 0.5 * (P3 - P3i).real)
    sv_i = sv_sorted(np.diag(diag3) + 0.5j * (P3 - P3i).real)
    say(f"   {label_c:36s}: +0.5(P-P^T) -> {sv_r} | +0.5i(P-P^T) -> {sv_i}")

res = {
    "n_same_copy_ops_per_copy": 24,
    "same_copy_day_readings": [-4, -2, 0, 2],
    "D_I4_plus_A_real_sv": sv_sorted(1.0 * np.eye(4) + A_r),
    "D_I4_plus_A_cplx_sv": sv_sorted(1.0 * np.eye(4) + A_c),
    "day_odd_sv_real": sv_sorted(np.diag([1.0, 0.0, -1.0]) + 0.5 * (P3 - P3i).real),
    "day_odd_sv_imag": sv_sorted(np.diag([1.0, 0.0, -1.0]) + 0.5j * (P3 - P3i).real),
    "same_copy_day_sv_real": sv_sorted(np.diag([-1.0, -0.5, 0.0]) + 0.5 * (P3 - P3i).real),
    "circulant_3x3_herm_phase": float(np.pi / 2),
    "target_phase_2_over_9": 2.0 / 9.0,
}
with open("<local-path>", "w") as f:
    json.dump(res, f, indent=2)
with open("<local-path>", "w") as f:
    f.write("\n".join(out_lines) + "\n")

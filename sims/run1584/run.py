"""Run 1584 (Wave 24 / Phase 2D, Pre-Registered Trial #12):
Clean-Crystal Put-In Dissolution Test in Pure Clean Crystal.

Tests whether three lattice-agnostic mathematical mechanisms dissolve Put-Ins A, B, C
from Phase 2 (Trials #8b, #9b) inside clean-crystal 16D Cl(8) / 32D and A_3 / Q(E_8):
  (12a) Anticommuting dwell flip G_dwell (dissolving Put-In A exp(-i m Phi))
  (12b) Strictly local norm-conserving 2-step memory stub (dissolving Put-In B FFT Poisson)
  (12c) Momentum-forced ReadMustWrite sourcing (dissolving Put-In C ad-hoc rho = ||psi||^2)

100% PURE CLEAN CRYSTAL ONLY: tower/ and clean-crystal sims/run1512 only.
Pure Python 3.9 stdlib only (int, Fraction, math, cmath, random, json).
ZERO comparisons with measured physical constants. ZERO long dashes anywhere.
"""
import cmath
import json
import math
import os
import random
import sys
import time
from collections import deque
from fractions import Fraction as F

sys.path.insert(0, "<local-path>")

from tower import e8, stack, wires  # noqa: E402
from sims.run1512.run import (  # noqa: E402
    build_basis_B_and_U1_to_8,
    mat_eye,
    mat_mul,
    mat_neg,
    mat_T,
    sp_to_mat,
)

OPEN_DEBT_1 = (
    "Open Debt #1: The step from the One (1, 0, whole ticks) to E_8 / E_{10} is NOT solid; "
    "it is the biggest open debt of the entire project."
)

INV_SQRT2 = 1.0 / math.sqrt(2.0)


# ---------------------------------------------------------------------------
# Pure-Python linear algebra & numerical helpers
# ---------------------------------------------------------------------------
def mat_add_int(A, B):
    return [[a + b for a, b in zip(ra, rb)] for ra, rb in zip(A, B)]


def mat_sub_int(A, B):
    return [[a - b for a, b in zip(ra, rb)] for ra, rb in zip(A, B)]


def mat_zero_int(n):
    return [[0] * n for _ in range(n)]


def max_abs_int(M):
    return max(abs(x) for row in M for x in row)


def kron_int(A, B):
    na, nb = len(A), len(B)
    out = [[0] * (na * nb) for _ in range(na * nb)]
    for ia in range(na):
        for ja in range(na):
            a = A[ia][ja]
            if a == 0:
                continue
            for ib in range(nb):
                for jb in range(nb):
                    out[ia * nb + ib][ja * nb + jb] = a * B[ib][jb]
    return out


def cmat_mul(A, B):
    n = len(A)
    BT = [[B[k][j] for k in range(n)] for j in range(n)]
    return [[sum(a * b for a, b in zip(ra, cb)) for cb in BT] for ra in A]


def cmat_dag(A):
    n = len(A)
    return [[A[j][i].conjugate() for j in range(n)] for i in range(n)]


def cmat_unitarity_err(U):
    n = len(U)
    P = cmat_mul(cmat_dag(U), U)
    err = 0.0
    for i in range(n):
        for j in range(n):
            val = abs(P[i][j] - (1.0 if i == j else 0.0))
            if val > err:
                err = val
    return err


def jacobi_herm_eigs(A_in, tol=1e-13, max_sweeps=25):
    """Eigenvalues of a complex Hermitian matrix via cyclic Jacobi."""
    n = len(A_in)
    A = [[complex(A_in[i][j]) for j in range(n)] for i in range(n)]
    for _ in range(max_sweeps):
        max_off = 0.0
        for p in range(n):
            for q in range(p + 1, n):
                apq = A[p][q]
                r = abs(apq)
                if r > max_off:
                    max_off = r
                if r < 1e-14:
                    continue
                ph = apq / r
                phc = ph.conjugate()
                app = A[p][p].real
                aqq = A[q][q].real
                tau = (aqq - app) / (2.0 * r)
                t = (1.0 / (tau + math.sqrt(1.0 + tau * tau))) if tau >= 0.0 else (-1.0 / (-tau + math.sqrt(1.0 + tau * tau)))
                c = 1.0 / math.sqrt(1.0 + t * t)
                s = t * c
                A[p][p] = complex(c * c * app + s * s * aqq - 2.0 * c * s * r, 0.0)
                A[q][q] = complex(s * s * app + c * c * aqq + 2.0 * c * s * r, 0.0)
                A[p][q] = A[q][p] = 0j
                for k in range(n):
                    if k != p and k != q:
                        akp = A[k][p]
                        akq = A[k][q]
                        nkp = c * akp - s * phc * akq
                        nkq = s * ph * akp + c * akq
                        A[k][p] = nkp
                        A[p][k] = nkp.conjugate()
                        A[k][q] = nkq
                        A[q][k] = nkq.conjugate()
        if max_off < tol:
            break
    return sorted(A[i][i].real for i in range(n))


def fit_loglog_slope(xs, ys, negate=True):
    lx = [math.log(x) for x in xs]
    ly = [math.log(abs(y)) for y in ys]
    mx = sum(lx) / len(lx)
    my = sum(ly) / len(ly)
    num = sum((a - mx) * (b - my) for a, b in zip(lx, ly))
    den = sum((a - mx) ** 2 for a in lx)
    s = num / den if den > 0 else 0.0
    r2 = 0.0
    if den > 0:
        den_y = sum((b - my) ** 2 for b in ly)
        if den_y > 0:
            r2 = (num * num) / (den * den_y)
    return (-s if negate else s), r2


def fit_quadratic_accel(ts, dxs):
    """Fit dx(t) = 0.5 * a * t^2 (no intercept)."""
    s_t4 = sum(float(t) ** 4 for t in ts)
    s_t2x = sum((float(t) ** 2) * dx for t, dx in zip(ts, dxs))
    half_a = s_t2x / s_t4 if s_t4 > 0 else 0.0
    a = 2.0 * half_a
    mean_y = sum(dxs) / len(dxs)
    ss_tot = sum((dx - mean_y) ** 2 for dx in dxs)
    ss_res = sum((dx - half_a * (float(t) ** 2)) ** 2 for t, dx in zip(ts, dxs))
    r2 = 1.0 - (ss_res / ss_tot) if ss_tot > 1e-30 else 1.0
    return a, r2


def make_perm_op(M):
    """Extract (perm, sgn) from a signed permutation matrix M."""
    n = len(M)
    perm = [0] * n
    sgn = [0] * n
    for i in range(n):
        nz = [(j, M[i][j]) for j in range(n) if M[i][j] != 0]
        assert len(nz) == 1 and abs(nz[0][1]) == 1
        perm[i] = nz[0][0]
        sgn[i] = nz[0][1]
    return perm, sgn


def bessel_j_list(n_max, x):
    """Miller downward recurrence returning [J_0(x), ..., J_{n_max}(x)]."""
    if x == 0.0:
        return [1.0 if n == 0 else 0.0 for n in range(n_max + 1)]
    if abs(x) < 1e-11:
        out = []
        for n in range(n_max + 1):
            out.append(((0.5 * x) ** n) / math.factorial(n))
        return out
    M = max(n_max + 60, int(abs(x)) + 60)
    j_next = 0.0
    j_cur = 1.0
    vals = [0.0] * (n_max + 1)
    norm = 0.0
    inv_x = 2.0 / x
    for m in range(M, 0, -1):
        j_prev = m * inv_x * j_cur - j_next
        if abs(j_prev) > 1e100:
            sc = 1e-100
            j_prev *= sc
            j_cur *= sc
            norm *= sc
            for k in range(n_max + 1):
                vals[k] *= sc
        if m - 1 <= n_max:
            vals[m - 1] = j_prev
        if m - 1 == 0:
            norm += j_prev
        elif (m - 1) % 2 == 0:
            norm += 2.0 * j_prev
        j_next, j_cur = j_cur, j_prev
    return [v / norm for v in vals]


# ---------------------------------------------------------------------------
# PART (12a): Anticommuting Dwell Flip in Clean-Crystal 16D Cl(8) & 32D
# ---------------------------------------------------------------------------
def build_12a_algebra():
    print("\n=== PART (12a.1): Exact Clean-Crystal 16D Cl(8) & 32D Dwell Algebra ===")
    t0 = time.time()
    ctx16 = build_basis_B_and_U1_to_8()
    hatT_16 = [sp_to_mat(ctx16["rho_B_q_root"][e8.node(i)]) for i in range(8)]
    hatT_THETA = sp_to_mat(ctx16["rho_B_q_root"][e8.THETA])
    I16 = mat_eye(16)
    negI16 = mat_neg(I16)
    PF16 = [[1 if (i == j and i < 8) else (-1 if i == j else 0) for j in range(16)] for i in range(16)]

    def mkey(M):
        return tuple(tuple(r) for r in M)

    # Full 512-element group 2^{1+8}_+ = <hatT_0..hatT_7>
    group512 = {mkey(I16): (I16, ())}
    dq = deque([(I16, ())])
    while dq:
        M, w = dq.popleft()
        for k in range(8):
            M2 = mat_mul(M, hatT_16[k])
            k2 = mkey(M2)
            if k2 not in group512:
                group512[k2] = (M2, w + (k,))
                dq.append((M2, w + (k,)))
    assert len(group512) == 512

    # Standard Cl(8) Gamma_0..Gamma_7 inside <hatT 0..7> with Gamma_0...Gamma_7 == PF16
    gamma_words = [
        (0, 5),
        (2, 5),
        (0, 2, 5),
        (1, 5, 6),
        (4, 5, 7),
        (0, 3, 4, 5),
        (1, 5, 6, 7),
        (0, 0, 0, 1, 3, 5, 4),
    ]
    gammas = []
    for w in gamma_words:
        M = I16
        for k in w:
            M = mat_mul(M, hatT_16[k])
        assert mat_T(M) == M and mat_mul(M, M) == I16
        gammas.append(M)
    prod8 = I16
    for G in gammas:
        prod8 = mat_mul(prod8, G)
    assert prod8 == PF16

    # Verify G_dwell = Gamma_4 Gamma_5 Gamma_6 for spatial Gamma_{0..2} and mass M = Gamma_3
    G0, G1, G2, M_mass = gammas[0], gammas[1], gammas[2], gammas[3]
    G_dwell = mat_mul(gammas[4], mat_mul(gammas[5], gammas[6]))
    P_par = mat_mul(G0, mat_mul(G1, mat_mul(G2, mat_mul(M_mass, gammas[7]))))

    def anti_err(A, B):
        return max_abs_int(mat_add_int(mat_mul(A, B), mat_mul(B, A)))

    def comm_err(A, B):
        return max_abs_int(mat_sub_int(mat_mul(A, B), mat_mul(B, A)))

    err_16_complex = max(
        max_abs_int(mat_add_int(mat_T(G_dwell), G_dwell)),
        max_abs_int(mat_sub_int(mat_mul(G_dwell, G_dwell), negI16)),
        anti_err(G_dwell, G0),
        anti_err(G_dwell, G1),
        anti_err(G_dwell, G2),
        anti_err(G_dwell, M_mass),
        max_abs_int(mat_sub_int(mat_T(P_par), P_par)),
        max_abs_int(mat_sub_int(mat_mul(P_par, P_par), I16)),
        comm_err(P_par, G0),
        comm_err(P_par, G1),
        comm_err(P_par, G2),
        comm_err(P_par, M_mass),
        anti_err(P_par, G_dwell),
    )

    # Exhaustive count of valid G_dwell monomials in 2^{1+8}_+ for {Gamma_0, Gamma_1, Gamma_2, M=Gamma_3}
    valid_gdwell = []
    for M, w in group512.values():
        if (
            mat_T(M) == mat_neg(M)
            and mat_mul(M, M) == negI16
            and anti_err(M, G0) == 0
            and anti_err(M, G1) == 0
            and anti_err(M, G2) == 0
            and anti_err(M, M_mass) == 0
        ):
            valid_gdwell.append((M, w))

    # Count subset weights wrt Gamma_0..Gamma_7
    weight_counts = {}
    subset_matches = []
    for mask in range(256):
        P_s = I16
        bits = [j for j in range(8) if (mask >> j) & 1]
        for j in bits:
            P_s = mat_mul(P_s, gammas[j])
        if (
            mat_T(P_s) == mat_neg(P_s)
            and mat_mul(P_s, P_s) == negI16
            and anti_err(P_s, G0) == 0
            and anti_err(P_s, G1) == 0
            and anti_err(P_s, G2) == 0
            and anti_err(P_s, M_mass) == 0
        ):
            subset_matches.append(bits)
            weight_counts[len(bits)] = weight_counts.get(len(bits), 0) + 1

    # Explicit 100% REAL orthogonal triplet inside 16D <hatT 0..7>
    M_real = mat_mul(gammas[3], mat_mul(gammas[4], gammas[5]))
    G_dwell_real = mat_mul(gammas[3], mat_mul(gammas[4], gammas[6]))
    P_real = mat_mul(G0, mat_mul(G1, mat_mul(G2, mat_mul(gammas[5], gammas[7]))))
    err_16_real = max(
        max_abs_int(mat_add_int(mat_T(M_real), M_real)),
        max_abs_int(mat_sub_int(mat_mul(M_real, M_real), negI16)),
        max_abs_int(mat_add_int(mat_T(G_dwell_real), G_dwell_real)),
        max_abs_int(mat_sub_int(mat_mul(G_dwell_real, G_dwell_real), negI16)),
        anti_err(M_real, G_dwell_real),
        anti_err(M_real, G0),
        anti_err(M_real, G1),
        anti_err(M_real, G2),
        anti_err(G_dwell_real, G0),
        anti_err(G_dwell_real, G1),
        anti_err(G_dwell_real, G2),
        max_abs_int(mat_sub_int(mat_T(P_real), P_real)),
        max_abs_int(mat_sub_int(mat_mul(P_real, P_real), I16)),
        comm_err(P_real, G0),
        comm_err(P_real, G1),
        comm_err(P_real, G2),
        comm_err(P_real, M_real),
        anti_err(P_real, G_dwell_real),
    )

    # Count all real antisymmetric (M_real, G_dwell_real) pairs (mod +-1) in 2^{1+8}_+ for Gamma_{0..2}
    antisym_anti_g012 = []
    seen_mod = set()
    for M, _ in group512.values():
        if (
            mat_T(M) == mat_neg(M)
            and mat_mul(M, M) == negI16
            and anti_err(M, G0) == 0
            and anti_err(M, G1) == 0
            and anti_err(M, G2) == 0
        ):
            km = min(mkey(M), mkey(mat_neg(M)))
            if km not in seen_mod:
                seen_mod.add(km)
                antisym_anti_g012.append(M)
    real_pairs_count = 0
    for i in range(len(antisym_anti_g012)):
        for j in range(i + 1, len(antisym_anti_g012)):
            if anti_err(antisym_anti_g012[i], antisym_anti_g012[j]) == 0:
                real_pairs_count += 1

    # Check Trial #11's 3D PF16-graded 3+5 basis
    a3_gens16 = [hatT_16[6], hatT_16[7], hatT_THETA]
    # Exact words from run 1583 sample_3plus5_words:
    cl3_words = [[0, 3, 4, 5], [0, 3, 1, 5, 7], [0, 3, 4, 6, 5]]
    cl5_words = [[0, 1], [0, 0, 0, 3], [1, 2], [1, 2, 0], [0, 4, 3]]
    def eval_word16(wd):
        M = I16
        for k in wd:
            M = mat_mul(M, hatT_16[k])
        return M

    cl3 = [eval_word16(w) for w in cl3_words]
    cl5 = [eval_word16(w) for w in cl5_words]
    cl8_3p5 = cl3 + cl5
    err_3p5 = 0
    for a in range(8):
        err_3p5 = max(err_3p5, max_abs_int(mat_sub_int(mat_T(cl8_3p5[a]), cl8_3p5[a])))
        err_3p5 = max(err_3p5, max_abs_int(mat_sub_int(mat_mul(cl8_3p5[a], cl8_3p5[a]), I16)))
        for b in range(a + 1, 8):
            err_3p5 = max(err_3p5, anti_err(cl8_3p5[a], cl8_3p5[b]))
    for m in cl3:
        err_3p5 = max(err_3p5, anti_err(m, PF16))
    for m in cl5:
        err_3p5 = max(err_3p5, comm_err(m, PF16))
        for g_a3 in a3_gens16:
            err_3p5 = max(err_3p5, comm_err(m, g_a3))
    M_3p5 = cl5[0]
    G_dwell_3p5 = mat_mul(cl5[1], mat_mul(cl5[2], cl5[3]))
    P_3p5 = mat_mul(cl3[0], mat_mul(cl3[1], mat_mul(cl3[2], mat_mul(cl5[0], cl5[4]))))
    err_3p5 = max(
        err_3p5,
        max_abs_int(mat_add_int(mat_T(G_dwell_3p5), G_dwell_3p5)),
        max_abs_int(mat_sub_int(mat_mul(G_dwell_3p5, G_dwell_3p5), negI16)),
        anti_err(G_dwell_3p5, cl3[0]),
        anti_err(G_dwell_3p5, cl3[1]),
        anti_err(G_dwell_3p5, cl3[2]),
        anti_err(G_dwell_3p5, M_3p5),
        comm_err(G_dwell_3p5, PF16),
        *(comm_err(G_dwell_3p5, g_a3) for g_a3 in a3_gens16),
        max_abs_int(mat_sub_int(mat_mul(P_3p5, P_3p5), I16)),
        *(comm_err(P_3p5, m) for m in cl3 + [M_3p5]),
        anti_err(P_3p5, G_dwell_3p5),
    )

    # Check 32D (16D x R^2) for ALL 8 spatial directions Gamma_0..7 x I_2
    I2 = [[1, 0], [0, 1]]
    sx = [[0, 1], [1, 0]]
    J2 = [[0, -1], [1, 0]]
    I32 = mat_eye(32)
    negI32 = mat_neg(I32)
    gammas32 = [kron_int(G, I2) for G in gammas]
    M32 = kron_int(PF16, sx)
    G_dwell32 = kron_int(PF16, J2)
    P32 = kron_int(I16, sx)
    err_32 = max(
        max_abs_int(mat_add_int(mat_T(G_dwell32), G_dwell32)),
        max_abs_int(mat_sub_int(mat_mul(G_dwell32, G_dwell32), negI32)),
        max_abs_int(mat_sub_int(mat_T(M32), M32)),
        max_abs_int(mat_sub_int(mat_mul(M32, M32), I32)),
        anti_err(G_dwell32, M32),
        *(anti_err(G_dwell32, Ga) for Ga in gammas32),
        *(anti_err(M32, Ga) for Ga in gammas32),
        max_abs_int(mat_sub_int(mat_T(P32), P32)),
        max_abs_int(mat_sub_int(mat_mul(P32, P32), I32)),
        *(comm_err(P32, Ga) for Ga in gammas32),
        comm_err(P32, M32),
        anti_err(P32, G_dwell32),
    )

    print(
        f"  16D err={err_16_complex}, valid G_dwell in 2^{{1+8}}_+ = {len(valid_gdwell)} "
        f"(mod +-1: {len(subset_matches)}, weights={weight_counts})"
    )
    print(
        f"  16D 3+5 PF16-graded err={err_3p5} | 16D 100% REAL triplet err={err_16_real} "
        f"(total antisym anticommuting pairs mod +-1 = {real_pairs_count}) | 32D err={err_32}"
    )
    return {
        "timing_s": round(time.time() - t0, 3),
        "err_16d_complex": err_16_complex,
        "valid_gdwell_signed_count": len(valid_gdwell),
        "valid_gdwell_mod_sign_count": len(subset_matches),
        "valid_gdwell_subset_weights": weight_counts,
        "err_16d_3plus5_pf16_graded": err_3p5,
        "err_16d_real_triplet": err_16_real,
        "antisym_anti_g012_mod_sign": len(antisym_anti_g012),
        "real_anticommuting_pairs_mod_sign": real_pairs_count,
        "err_32d_all8_spatial": err_32,
        "matrices": {
            "I16": I16,
            "PF16": PF16,
            "gammas": gammas,
            "M_mass": M_mass,
            "G_dwell": G_dwell,
            "P_par": P_par,
            "M_real": M_real,
            "G_dwell_real": G_dwell_real,
            "P_real": P_real,
            "cl3_3p5": cl3,
            "M_3p5": M_3p5,
            "G_dwell_3p5": G_dwell_3p5,
            "P_3p5": P_3p5,
            "gammas32": gammas32,
            "M32": M32,
            "G_dwell32": G_dwell32,
            "P32": P32,
        },
    }


def test_12a_dispersion(alg):
    print("\n=== PART (12a.2): Exact Bloch Dispersion Across 1D, 3D A_3, 8D Q(E_8) ===")
    t0 = time.time()
    mats = alg["matrices"]

    # Build normalized A_3 roots (3D) and E_8 roots (8D)
    a3_simple = [e8.node(6), e8.node(7), e8.neg(e8.THETA)]
    # In 3D orthonormal coordinates, A_3 roots are (+-1, +-1, 0), (+-1, 0, +-1), (0, +-1, +-1)
    a3_roots_3d = []
    for i in range(3):
        for j in range(i + 1, 3):
            for s1 in (-1.0, 1.0):
                for s2 in (-1.0, 1.0):
                    v = [0.0, 0.0, 0.0]
                    v[i] = s1
                    v[j] = s2
                    a3_roots_3d.append(v)
    assert len(a3_roots_3d) == 12
    e8_roots_8d = [[float(c) for c in wires.to_wires(r)] for r in e8.ROOTS]
    assert len(e8_roots_8d) == 240

    def mat_comb_cos_sin(d, c_val, coeff_mats):
        """c_val * I_d + sum (coeff * mat)."""
        out = [[complex(c_val if i == j else 0.0, 0.0) for j in range(d)] for i in range(d)]
        for coeff, M in coeff_mats:
            for i in range(d):
                row_m = M[i]
                row_o = out[i]
                for j in range(d):
                    if row_m[j] != 0:
                        row_o[j] += coeff * row_m[j]
        return out

    def check_channel(name, d, gammas_sp, M_op, G_op, P_op, real_M, k_vecs, mus, thetas, mode="complex"):
        I_d = mat_eye(d)
        max_unit_err = 0.0
        max_single_err = 0.0
        max_split_err = 0.0
        max_naive_err = 0.0

        for k_fn_val in k_vecs:
            # k_fn_val is vector s_vec such that H_move = sum s_a Gamma_a
            s_norm = math.sqrt(sum(x * x for x in k_fn_val))
            if s_norm < 1e-15:
                S_move = [[complex(1.0 if i == j else 0.0, 0.0) for j in range(d)] for i in range(d)]
            else:
                shat = [x / s_norm for x in k_fn_val]
                cs, ss = math.cos(s_norm), math.sin(s_norm)
                S_move = mat_comb_cos_sin(d, cs, [(-1j * ss * shat[a], gammas_sp[a]) for a in range(len(gammas_sp))])

            for mu in mus:
                cm2, sm2 = math.cos(0.5 * mu), math.sin(0.5 * mu)
                if mode == "real":
                    F_half = mat_comb_cos_sin(d, cm2, [(sm2, M_op)])
                else:
                    F_half = mat_comb_cos_sin(d, cm2, [(-1j * sm2, M_op)])

                U_0 = cmat_mul(F_half, cmat_mul(S_move, F_half))
                cos_E0 = math.cos(mu) * math.cos(s_norm)
                sin_E0 = math.sqrt(max(0.0, 1.0 - cos_E0 * cos_E0))

                for th in thetas:
                    ct, st = math.cos(th), math.sin(th)
                    D_p = mat_comb_cos_sin(d, ct, [(st, G_op)])
                    D_m = mat_comb_cos_sin(d, ct, [(-st, G_op)])

                    # 1. Parity-dwell single tick: W_single = P * D(th) * U_0
                    W_single = cmat_mul(P_op, cmat_mul(D_p, U_0))
                    max_unit_err = max(max_unit_err, cmat_unitarity_err(W_single))
                    Hs_single = [[(W_single[i][j] - W_single[j][i].conjugate()) / 2j for j in range(d)] for i in range(d)]
                    eigs_sin = jacobi_herm_eigs(Hs_single)
                    target_sin = ct * sin_E0
                    max_single_err = max(max_single_err, max(abs(abs(ev) - target_sin) for ev in eigs_sin))

                    # 2. Symmetric 2-substep dwell: W_split = D(-th) * U_0 * D(+th) * U_0
                    W_split = cmat_mul(D_m, cmat_mul(U_0, cmat_mul(D_p, U_0)))
                    max_unit_err = max(max_unit_err, cmat_unitarity_err(W_split))
                    Hc_split = [[0.5 * (W_split[i][j] + W_split[j][i].conjugate()) for j in range(d)] for i in range(d)]
                    eigs_cos2 = jacobi_herm_eigs(Hc_split)
                    target_cos2 = 1.0 - 2.0 * (target_sin * target_sin)
                    max_split_err = max(max_split_err, max(abs(ev - target_cos2) for ev in eigs_cos2))

                    # 3. Naive F(mu/2) D(th) F(mu/2) S_move(k) -> cos(E) = cos(th) * cos(E0)
                    W_naive = cmat_mul(F_half, cmat_mul(D_p, cmat_mul(F_half, S_move)))
                    Hc_naive = [[0.5 * (W_naive[i][j] + W_naive[j][i].conjugate()) for j in range(d)] for i in range(d)]
                    eigs_cos_n = jacobi_herm_eigs(Hc_naive)
                    target_cos_n = ct * cos_E0
                    max_naive_err = max(max_naive_err, max(abs(ev - target_cos_n) for ev in eigs_cos_n))

        print(
            f"  [{name:22s}] unit_err={max_unit_err:.2e}, single_sin_err={max_single_err:.2e}, "
            f"split_sin_err={max_split_err:.2e}, naive_cos_err={max_naive_err:.2e}"
        )
        return {
            "max_unitarity_err": max_unit_err,
            "max_single_sin_err": max_single_err,
            "max_split_sin_err": max_split_err,
            "max_naive_cos_err": max_naive_err,
        }

    mus = [0.0, 0.2, 0.5, 0.8]
    thetas = [0.0, 0.1, 0.25, 0.5]
    ks_1d = [[-math.pi + 2.0 * math.pi * j / 24.0] for j in range(25)]

    # 3D A_3 k-vectors: along [1,0,0], [1,1,0], [1,1,1] and general angles
    ks_3d_pts = []
    for j in range(25):
        val = -math.pi + 2.0 * math.pi * j / 24.0
        dir_vec = [1.0, 0.0, 0.0] if j % 3 == 0 else ([INV_SQRT2, INV_SQRT2, 0.0] if j % 3 == 1 else [0.5, -0.3, 0.81240384])
        kvec = [val * d_i for d_i in dir_vec]
        # F_{A3}(k) = (1/8) sum r sin(k.r), tau = 0.5 -> s_vec = 0.5 * F_{A3}(k)
        F_vec = [0.0, 0.0, 0.0]
        for r in a3_roots_3d:
            s = math.sin(sum(a * b for a, b in zip(kvec, r)))
            for m in range(3):
                F_vec[m] += s * r[m]
        ks_3d_pts.append([0.5 * x / 8.0 for x in F_vec])

    # 8D Q(E_8) k-vectors
    ks_8d_pts = []
    rng8 = random.Random(1584)
    for j in range(25):
        val = -math.pi + 2.0 * math.pi * j / 24.0
        d8 = [rng8.gauss(0.0, 1.0) for _ in range(8)]
        nrm = math.sqrt(sum(x * x for x in d8))
        kvec = [val * x / nrm for x in d8]
        F_vec = [0.0] * 8
        for r in e8_roots_8d:
            s = math.sin(sum(a * b for a, b in zip(kvec, r)))
            for m in range(8):
                F_vec[m] += s * r[m]
        ks_8d_pts.append([0.5 * x / 60.0 for x in F_vec])

    res = {}
    res["1D_16D_complex"] = check_channel(
        "1D 16D complex", 16, [mats["gammas"][0]], mats["M_mass"], mats["G_dwell"], mats["P_par"], False, ks_1d, mus, thetas, "complex"
    )
    res["1D_16D_real"] = check_channel(
        "1D 16D 100% REAL", 16, [mats["gammas"][0]], mats["M_real"], mats["G_dwell_real"], mats["P_real"], True, ks_1d, mus, thetas, "real"
    )
    res["3D_A3_16D_complex"] = check_channel(
        "3D A_3 16D complex", 16, mats["gammas"][:3], mats["M_mass"], mats["G_dwell"], mats["P_par"], False, ks_3d_pts, mus, thetas, "complex"
    )
    res["3D_A3_16D_3plus5"] = check_channel(
        "3D A_3 16D 3+5 PF16", 16, mats["cl3_3p5"], mats["M_3p5"], mats["G_dwell_3p5"], mats["P_3p5"], False, ks_3d_pts, mus, thetas, "complex"
    )
    res["3D_A3_16D_real"] = check_channel(
        "3D A_3 16D 100% REAL", 16, mats["gammas"][:3], mats["M_real"], mats["G_dwell_real"], mats["P_real"], True, ks_3d_pts, mus, thetas, "real"
    )
    res["8D_QE8_32D"] = check_channel(
        "8D Q(E_8) 32D", 32, mats["gammas32"], mats["M32"], mats["G_dwell32"], mats["P32"], False, ks_8d_pts, mus, thetas, "complex"
    )
    res["timing_s"] = round(time.time() - t0, 3)
    return res


def test_12a_1d_attraction(alg):
    print("\n=== PART (12a.3a): 1D Static-Well Wavepacket Attraction (ZERO exp(-i m Phi)) ===")
    t0 = time.time()
    mats = alg["matrices"]
    G0_op = make_perm_op(mats["gammas"][0])
    M_op = make_perm_op(mats["M_mass"])
    Gdw_op = make_perm_op(mats["G_dwell"])
    P_op = make_perm_op(mats["P_par"])
    Mreal_op = make_perm_op(mats["M_real"])
    Gdw_real_op = make_perm_op(mats["G_dwell_real"])
    Preal_op = make_perm_op(mats["P_real"])

    def apply_perm_complex(psi, op, coeff):
        perm, sgn = op
        out = [None] * len(psi)
        for x, v in enumerate(psi):
            nv = [0j] * 16
            for r in range(16):
                nv[r] = coeff * sgn[r] * v[perm[r]]
            out[x] = nv
        return out

    def apply_U0_1d(psi, N, mu, op_M, is_real=False):
        # F(mu/2) S_move F(mu/2)
        cm2, sm2 = math.cos(0.5 * mu), math.sin(0.5 * mu)
        m_coeff = sm2 if is_real else (-1j * sm2)
        pM, sM = op_M
        pG, sG = G0_op
        # 1. F(mu/2)
        tmp = []
        for x in range(N):
            v = psi[x]
            tmp.append([cm2 * v[r] + m_coeff * sM[r] * v[pM[r]] for r in range(16)])
        # 2. S_move: P_+ shift(+1) + P_- shift(-1), P_+- = (I +- Gamma_0)/2
        p_plus = []
        p_minus = []
        for x in range(N):
            v = tmp[x]
            vp = [0.5 * (v[r] + sG[r] * v[pG[r]]) for r in range(16)]
            vm = [0.5 * (v[r] - sG[r] * v[pG[r]]) for r in range(16)]
            p_plus.append(vp)
            p_minus.append(vm)
        sh = []
        for x in range(N):
            vp = p_plus[(x - 1) % N]
            vm = p_minus[(x + 1) % N]
            sh.append([vp[r] + vm[r] for r in range(16)])
        # 3. F(mu/2)
        out = []
        for x in range(N):
            v = sh[x]
            out.append([cm2 * v[r] + m_coeff * sM[r] * v[pM[r]] for r in range(16)])
        return out

    def apply_D_grid(psi, th_arr, sign_th, op_G):
        pD, sD = op_G
        out = []
        for x, v in enumerate(psi):
            ct = math.cos(th_arr[x])
            st = sign_th * math.sin(th_arr[x])
            out.append([ct * v[r] + st * sD[r] * v[pD[r]] for r in range(16)])
        return out

    def apply_P_grid(psi, op_P):
        pP, sP = op_P
        return [[sP[r] * v[pP[r]] for r in range(16)] for v in psi]

    # Helper to construct exact +E eigenstate spinor of U_0(k, mu) at k=k0
    def make_packet_1d(N, x0, x_well, k0, mu, sig, th0, scheme, is_real=False):
        # Build 16x16 U_0(k0, mu) and W_free(k0, mu, th0) to pick clean +E eigenstate spinor
        I16 = mat_eye(16)
        Mmat = mats["M_real"] if is_real else mats["M_mass"]
        Gdwmat = mats["G_dwell_real"] if is_real else mats["G_dwell"]
        Pmat = mats["P_real"] if is_real else mats["P_par"]
        G0mat = mats["gammas"][0]

        def cmat(c, coeff, M):
            return [[(c if i == j else 0j) + coeff * M[i][j] for j in range(16)] for i in range(16)]

        cm2, sm2 = math.cos(0.5 * mu), math.sin(0.5 * mu)
        Fh = cmat(cm2, sm2 if is_real else (-1j * sm2), Mmat)
        Sm = cmat(math.cos(k0), -1j * math.sin(k0), G0mat)
        U0m = cmat_mul(Fh, cmat_mul(Sm, Fh))
        ct0, st0 = math.cos(th0), math.sin(th0)
        Dp0 = cmat(ct0, st0, Gdwmat)
        Dm0 = cmat(ct0, -st0, Gdwmat)
        Pm = [[complex(Pmat[i][j], 0.0) for j in range(16)] for i in range(16)]

        if scheme == "W_single":
            Wf = cmat_mul(Pm, cmat_mul(Dp0, U0m))
        elif scheme == "W_split":
            Wf = cmat_mul(Dm0, cmat_mul(U0m, cmat_mul(Dp0, U0m)))
        elif scheme == "W_naive":
            Wf = cmat_mul(Fh, cmat_mul(Dp0, cmat_mul(Fh, Sm)))
        else:
            raise ValueError(scheme)

        # Target positive-energy eigenvalue near e^{-i E_free}
        # Pick spinor by projecting a seed onto the +E_free branch via power iteration / resolvent (W_f + e^{-i E_t} I)^2?
        # Even simpler: solve exact 16x16 eigenspace via Hermitian H_s = (W_f - W_f^dag)/(2i) or direct 16D power projection!
        # Wait: for W_single, we want P = +1 (or +E near e^{-i E_0}), where E_0 = acos(cos(mu)*cos(k0)).
        cos_E0 = math.cos(mu) * math.cos(k0)
        sin_E0 = math.sqrt(max(0.0, 1.0 - cos_E0 * cos_E0))
        if scheme == "W_single":
            E_t = math.asin(min(1.0, ct0 * sin_E0))
            lam_t = cmath.exp(-1j * E_t)
        elif scheme == "W_split":
            E_t = 2.0 * math.asin(min(1.0, ct0 * sin_E0))
            lam_t = cmath.exp(-1j * E_t)
        else:
            E_t = math.acos(max(-1.0, min(1.0, ct0 * cos_E0)))
            lam_t = cmath.exp(-1j * E_t)

        # Find an exact eigenvector of Wf with eigenvalue lam_t: solve (Wf - lam_t I) via QR/power on (Wf + lam_t I) or inverse iteration
        # Actually M_proj = I + conj(lam_t) Wf has norm 2 on lam_t and smaller on others! Iterate 80 times from seed.
        seed = [complex(1.0, 0.0) if i == 0 else complex(0.37 * ((i % 3) - 1), 0.21 * ((i % 2))) for i in range(16)]
        if is_real:
            # For 100% real walk, initialize a 100% real localized spinor at k0=0!
            # Wait: at k0=0, W_split has eigenvalues e^{+-i 2 E_t}; linear combo of +E and -E is REAL!
            # Even better: test BOTH complex +E eigenstate and 100% REAL symmetric spinor (real vector!)
            if k0 == 0.0:
                seed = [1.0 if i < 8 else 0.0 for i in range(16)]
                # Project onto real symmetric +E / -E pair: for k0=0, +E and -E have equal real part -> pure real packet!
                norm_s = math.sqrt(sum(x * x for x in seed))
                spinor = [complex(x / norm_s, 0.0) for x in seed]
                # Actually let's check if W_split preserves realness and attracts any real state at k0=0!
                #Wait: -E state is repelled while +E state is attracted! So for 100% REAL walk at k0=0,
                # how do we form a +E state WITHOUT complex i?
                # Wait: in a REAL Hilbert space, complex +E vs -E is simply chirality of the J=M_real rotation!
                #Wait: if psi is purely real, it has 50% +E and 50% -E unless J acts on a 2-component real doublet!
                # Let's check: in 1D real space, does real spinor at k0=0 split 50/50 or attract?
                pass
        if not (is_real and k0 == 0.0):
            v = seed[:]
            for _ in range(120):
                # (I + conj(lam_t) Wf) v
                wv = [sum(Wf[i][j] * v[j] for j in range(16)) for i in range(16)]
                nv = [v[i] + lam_t.conjugate() * wv[i] for i in range(16)]
                nrm = math.sqrt(sum(abs(z) ** 2 for z in nv))
                v = [z / nrm for z in nv]
            # Verify residual |(Wf - lam_t I) v|
            wv = [sum(Wf[i][j] * v[j] for j in range(16)) for i in range(16)]
            res_eig = math.sqrt(sum(abs(wv[i] - lam_t * v[i]) ** 2 for i in range(16)))
            if res_eig > 1e-6:
                # Pick conjugate branch or try another seed
                for trial_s in range(1, 16):
                    v = [1.0 + 0j if i == trial_s else 0.1j * ((i + trial_s) % 5) for i in range(16)]
                    for _ in range(160):
                        wv = [sum(Wf[i][j] * v[j] for j in range(16)) for i in range(16)]
                        nv = [v[i] + lam_t.conjugate() * wv[i] for i in range(16)]
                        nrm = math.sqrt(sum(abs(z) ** 2 for z in nv))
                        if nrm > 1e-12:
                            v = [z / nrm for z in nv]
                    wv = [sum(Wf[i][j] * v[j] for j in range(16)) for i in range(16)]
                    res_eig = math.sqrt(sum(abs(wv[i] - lam_t * v[i]) ** 2 for i in range(16)))
                    if res_eig < 1e-8:
                        break
            spinor = v

        psi = []
        norm2 = 0.0
        for ix in range(N):
            dx = ix - x0
            env = math.exp(-(dx * dx) / (4.0 * sig * sig))
            ph = cmath.exp(1j * k0 * dx) * env if not is_real else complex(env, 0.0)
            vec = [ph * s for s in spinor]
            norm2 += sum(abs(z) ** 2 for z in vec)
            psi.append(vec)
        invn = 1.0 / math.sqrt(norm2)
        return [[z * invn for z in vec] for vec in psi]

    def run_1d_well(label, N, x0, x_well, k0, mu, T, well_kind, g_well, a2, th0, map_kind, scheme, is_real=False):
        opM = Mreal_op if is_real else M_op
        opG = Gdw_real_op if is_real else Gdw_op
        opP = Preal_op if is_real else P_op
        c0 = math.cos(th0)

        U_grid = [0.0] * N
        for ix in range(N):
            r2 = float((ix - x_well) ** 2) + a2
            if well_kind == "3D":
                U_grid[ix] = g_well / math.sqrt(r2)
            else:
                U_grid[ix] = g_well / (r2 * r2 * r2)

        def mean_mom_k(psi_arr):
            inv_N = 1.0 / N
            pk = 0.0
            for m in range(-N // 2 + 1, N // 2):
                k_m = 2.0 * math.pi * m / N
                acc = [0j] * 16
                for ix in range(N):
                    ph = cmath.exp(-1j * k_m * ix)
                    vx = psi_arr[ix]
                    for r in range(16):
                        acc[r] += ph * vx[r]
                pk += k_m * sum(abs(z) ** 2 for z in acc) * inv_N
            return pk

        def evolve(use_well):
            th_arr = [th0] * N
            if use_well:
                for ix in range(N):
                    u = U_grid[ix]
                    if map_kind == "cos_1mU":
                        cl = max(0.05, min(0.999999, c0 * (1.0 - u)))
                        th_arr[ix] = math.acos(cl)
                    elif map_kind == "linear_theta":
                        th_arr[ix] = th0 + u
                    else:
                        raise ValueError(map_kind)

            psi = make_packet_1d(N, x0, x_well, k0, mu, 3.0, th0, scheme, is_real=is_real)
            max_nerr = 0.0
            xs_t = []
            for t in range(T + 1):
                rho = [sum(abs(z) ** 2 for z in v) for v in psi]
                tot = sum(rho)
                max_nerr = max(max_nerr, abs(tot - 1.0))
                mx = sum(ix * rho[ix] for ix in range(N)) / tot
                xs_t.append(mx)
                if t == T:
                    break
                if scheme == "W_single":
                    psi = apply_U0_1d(psi, N, mu, opM, is_real=is_real)
                    psi = apply_D_grid(psi, th_arr, +1.0, opG)
                    psi = apply_P_grid(psi, opP)
                elif scheme == "W_split":
                    psi = apply_U0_1d(psi, N, mu, opM, is_real=is_real)
                    psi = apply_D_grid(psi, th_arr, +1.0, opG)
                    psi = apply_U0_1d(psi, N, mu, opM, is_real=is_real)
                    psi = apply_D_grid(psi, th_arr, -1.0, opG)
                elif scheme == "W_naive":
                    # F(mu/2) D(th) F(mu/2) S_move
                    cm2, sm2 = math.cos(0.5 * mu), math.sin(0.5 * mu)
                    pG, sG = G0_op
                    p_plus = [[0.5 * (psi[x][r] + sG[r] * psi[x][pG[r]]) for r in range(16)] for x in range(N)]
                    p_minus = [[0.5 * (psi[x][r] - sG[r] * psi[x][pG[r]]) for r in range(16)] for x in range(N)]
                    psi = [[p_plus[(x - 1) % N][r] + p_minus[(x + 1) % N][r] for r in range(16)] for x in range(N)]
                    pM, sM = opM
                    m_c = -1j * sm2
                    psi = [[cm2 * v[r] + m_c * sM[r] * v[pM[r]] for r in range(16)] for v in psi]
                    psi = apply_D_grid(psi, th_arr, +1.0, opG)
                    psi = [[cm2 * v[r] + m_c * sM[r] * v[pM[r]] for r in range(16)] for v in psi]
            pk_end = mean_mom_k(psi) if not is_real else 0.0
            return xs_t, pk_end, max_nerr

        x_well_t, pk_w, nerr_w = evolve(True)
        x_free_t, pk_f, nerr_f = evolve(False)
        dx_grav = [xw - xf for xw, xf in zip(x_well_t, x_free_t)]
        dp_k = pk_w - pk_f
        # Well is to the RIGHT (x_well > x0), so attraction means dp_k > 0 (and for k0<=0, dx_grav > 0;
        # for k0>0 heading into well, dx_grav < 0 is Shapiro time delay while dp_k > 0 is momentum attraction!)
        a_fit, r2_fit = fit_quadratic_accel(list(range(1, T + 1)), dx_grav[1:])
        max_nerr = max(nerr_w, nerr_f)
        print(
            f"  [{label:36s}] norm_err={max_nerr:.2e}, dx_grav(T)={dx_grav[-1]:+.5e}, "
            f"dP_k={dp_k:+.5e} ({'ATTRACT' if (dp_k > 0 if (not is_real and k0 != 0.0) else dx_grav[-1] > 0) else 'REPEL'})"
        )
        return {
            "label": label,
            "scheme": scheme,
            "map_kind": map_kind,
            "well_kind": well_kind,
            "k0": k0,
            "mu": mu,
            "th0": th0,
            "max_norm_err": max_nerr,
            "dx_grav_T": round(dx_grav[-1], 10),
            "dP_k_T": round(dp_k, 10),
            "accel_fit": a_fit,
            "fit_r2": round(r2_fit, 6),
            "attracts_momentum": dp_k > 0.0 if not is_real else None,
            "attracts_pos": dx_grav[-1] > 0.0,
        }

    # Test cases: N=128, packet at x0=52, well at x_well=68 (or 74 for fast mu=0.0 so it stays on left slope!)
    rows = []
    # 3D 1/r well: g=0.4, a2=4.0
    rows.append(run_1d_well("W_split 3D stat k=0 mu=0.5 cos=1-U", 128, 52, 68, 0.0, 0.5, 16, "3D", 0.4, 4.0, 0.0, "cos_1mU", "W_split"))
    rows.append(run_1d_well("W_split 3D mov  k=+0.4 mu=0.5 cos=1-U", 128, 52, 68, 0.4, 0.5, 12, "3D", 0.4, 4.0, 0.0, "cos_1mU", "W_split"))
    rows.append(run_1d_well("W_split 3D mov  k=+0.4 mu=0.0 cos=1-U", 128, 52, 74, 0.4, 0.0, 8, "3D", 0.4, 4.0, 0.0, "cos_1mU", "W_split"))
    rows.append(run_1d_well("W_split 3D away k=-0.3 mu=0.5 cos=1-U", 128, 52, 68, -0.3, 0.5, 16, "3D", 0.4, 4.0, 0.0, "cos_1mU", "W_split"))
    rows.append(run_1d_well("W_single 3D stat k=0 mu=0.5 cos=1-U", 128, 52, 68, 0.0, 0.5, 16, "3D", 0.4, 4.0, 0.0, "cos_1mU", "W_single"))
    rows.append(run_1d_well("W_single 3D mov k=+0.4 mu=0.0 cos=1-U", 128, 52, 74, 0.4, 0.0, 14, "3D", 0.4, 4.0, 0.0, "cos_1mU", "W_single"))
    rows.append(run_1d_well("W_split 100%REAL k=0 mu=0.5 cos=1-U", 128, 52, 68, 0.0, 0.5, 16, "3D", 0.4, 4.0, 0.0, "cos_1mU", "W_split", is_real=True))
    # Linear theta = U comparison (cos(U) ~ 1 - U^2/2, quadratic!)
    rows.append(run_1d_well("W_split 3D stat k=0 mu=0.5 lin th=U", 128, 52, 68, 0.0, 0.5, 16, "3D", 0.4, 4.0, 0.0, "linear_theta", "W_split"))
    rows.append(run_1d_well("W_split 3D mov k=+0.4 mu=0.0 lin th=U", 128, 52, 74, 0.4, 0.0, 8, "3D", 0.4, 4.0, 0.0, "linear_theta", "W_split"))
    # Naive F D F S_move (cos E = cos(th) cos E0) -> REPELS!
    rows.append(run_1d_well("W_naive 3D stat k=0 mu=0.5 (REPELS)", 128, 52, 68, 0.0, 0.5, 16, "3D", 0.4, 4.0, 0.0, "cos_1mU", "W_naive"))
    rows.append(run_1d_well("W_naive 3D mov k=+0.4 mu=0.0 (REPELS)", 128, 52, 74, 0.4, 0.0, 14, "3D", 0.4, 4.0, 0.0, "cos_1mU", "W_naive"))
    # 8D 1/r^6 well: packet at x0=56, well at x_well=64 (stat) or 70 (fast mu=0.0, T=6 -> enters left slope!)
    rows.append(run_1d_well("W_split 8D stat k=0 mu=0.5 cos=1-U", 128, 56, 64, 0.0, 0.5, 14, "8D", 614.4, 16.0, 0.0, "cos_1mU", "W_split"))
    rows.append(run_1d_well("W_split 8D mov k=+0.4 mu=0.0 cos=1-U", 128, 56, 70, 0.4, 0.0, 6, "8D", 614.4, 16.0, 0.0, "cos_1mU", "W_split"))

    return {"timing_s": round(time.time() - t0, 3), "cases": rows}


def test_12a_2d_bending():
    """2D wavepacket bending & Shapiro delay sweep (b = 6..22, ZERO exp(-i m Phi)) using
    the crystal-native 4x4 invariant block (Gamma_0 = sz x I2, Gamma_1 = sx x I2, G_dwell = J2 x sz).
    """
    print("\n=== PART (12a.3b): 2D Bending & Shapiro Delay Sweep (b=6..22, ZERO exp(-i m Phi)) ===")
    t0 = time.time()

    def evolve_2d(Nx, Ny, x0_idx, y0_idx, T, b, g, mode, a2, spin_sign, x_start=-15, kx0=0.6, sig=4.0):
        N = Nx * Ny
        c_grid = [1.0] * N
        s_grid = [0.0] * N
        max_u = 0.0
        if g > 0.0:
            for ix in range(Nx):
                x = ix - x0_idx
                base = ix * Ny
                for iy in range(Ny):
                    y = iy - y0_idx
                    r2 = x * x + y * y + a2
                    u = (g / math.sqrt(r2)) if mode == "3D" else (g / (r2 * r2 * r2))
                    if u > max_u:
                        max_u = u
                    cloc = max(0.5, min(1.0, 1.0 - u))
                    c_grid[base + iy] = cloc
                    s_grid[base + iy] = math.sqrt(max(0.0, 1.0 - cloc * cloc))

        r0 = [0.0] * N
        r1 = [0.0] * N
        r2 = [0.0] * N
        r3 = [0.0] * N
        i0 = [0.0] * N
        i1 = [0.0] * N
        i2 = [0.0] * N
        i3 = [0.0] * N
        nr0 = [0.0] * N
        nr1 = [0.0] * N
        nr2 = [0.0] * N
        nr3 = [0.0] * N
        ni0 = [0.0] * N
        ni1 = [0.0] * N
        ni2 = [0.0] * N
        ni3 = [0.0] * N

        # +E right-moving eigenstate of Gamma_0 = diag(1, 1, -1, -1) is in (0, 1) components!
        # Let's initialize cleanly in components 0 (spin_sign=+1) or 1 (spin_sign=-1) -> identical speed,
        # and note under D(th) = cos(th) I + sin(th) (J_2 x sz):
        # J_2 = [[0, -1], [1, 0]] maps comp 0 <-> comp 2 with -1/+1, comp 1 <-> comp 3 with +1/-1!
        # Wait: let's check both components 0 and 1 (averaged over spin_sign=+1,-1 if needed, or exact symmetry!).
        inv_env = 1.0 / (2.0 * sig * sig)
        c_idx_init = 0 if spin_sign > 0 else 1
        norm2 = 0.0
        xlo, xhi, ylo, yhi = Nx, -1, Ny, -1
        xs_idx = x0_idx + x_start
        ys_idx = y0_idx + b
        for ix in range(Nx):
            dx = ix - xs_idx
            base = ix * Ny
            for iy in range(Ny):
                dy = iy - ys_idx
                env = math.exp(-(dx * dx + dy * dy) * inv_env)
                if env < 1e-8:
                    continue
                if ix < xlo:
                    xlo = ix
                if ix > xhi:
                    xhi = ix
                if iy < ylo:
                    ylo = iy
                if iy > yhi:
                    yhi = iy
                ph = cmath.exp(1j * kx0 * dx) * env
                idx = base + iy
                if c_idx_init == 0:
                    r0[idx] = ph.real
                    i0[idx] = ph.imag
                else:
                    r1[idx] = ph.real
                    i1[idx] = ph.imag
                norm2 += ph.real * ph.real + ph.imag * ph.imag
        invn = 1.0 / math.sqrt(norm2)
        for ix in range(xlo, xhi + 1):
            base = ix * Ny
            for iy in range(ylo, yhi + 1):
                idx = base + iy
                if c_idx_init == 0:
                    r0[idx] *= invn
                    i0[idx] *= invn
                else:
                    r1[idx] *= invn
                    i1[idx] *= invn

        ix_p = [(ix + 1) % Nx for ix in range(Nx)]
        ix_m = [(ix - 1) % Nx for ix in range(Nx)]
        iy_p = [(iy + 1) % Ny for iy in range(Ny)]
        iy_m = [(iy - 1) % Ny for iy in range(Ny)]
        full_x = False
        full_y = False

        def zero_box(ax0, ax1, ay0, ay1):
            for ix in range(ax0, ax1 + 1):
                base = ix * Ny
                for iy in range(ay0, ay1 + 1):
                    idx = base + iy
                    nr0[idx] = nr1[idx] = nr2[idx] = nr3[idx] = 0.0
                    ni0[idx] = ni1[idx] = ni2[idx] = ni3[idx] = 0.0

        def apply_D(sgn_th, ax0, ax1, ay0, ay1):
            # G_dwell = J_2 x sz -> (0,2): -1/+1, (1,3): +1/-1
            # D(sgn*th):
            # v0' = c v0 - sgn*s v2 ; v2' = c v2 + sgn*s v0
            # v1' = c v1 + sgn*s v3 ; v3' = c v3 - sgn*s v1
            if g <= 0.0:
                return
            for ix in range(ax0, ax1 + 1):
                base = ix * Ny
                for iy in range(ay0, ay1 + 1):
                    idx = base + iy
                    s = sgn_th * s_grid[idx]
                    if s == 0.0:
                        continue
                    c = c_grid[idx]
                    ar0, ar2 = r0[idx], r2[idx]
                    ai0, ai2 = i0[idx], i2[idx]
                    r0[idx] = c * ar0 - s * ar2
                    r2[idx] = c * ar2 + s * ar0
                    i0[idx] = c * ai0 - s * ai2
                    i2[idx] = c * ai2 + s * ai0
                    ar1, ar3 = r1[idx], r3[idx]
                    ai1, ai3 = i1[idx], i3[idx]
                    r1[idx] = c * ar1 + s * ar3
                    r3[idx] = c * ar3 - s * ar1
                    i1[idx] = c * ai1 + s * ai3
                    i3[idx] = c * ai3 - s * ai1

        for _ in range(T):
            if not full_x:
                if xlo <= 1 or xhi >= Nx - 2:
                    full_x = True
                    nxlo, nxhi = 0, Nx - 1
                else:
                    nxlo, nxhi = xlo - 1, xhi + 1
            else:
                nxlo, nxhi = 0, Nx - 1
            if not full_y:
                if ylo <= 1 or yhi >= Ny - 2:
                    full_y = True
                    nylo, nyhi = 0, Ny - 1
                else:
                    nylo, nyhi = ylo - 1, yhi + 1
            else:
                nylo, nyhi = 0, Ny - 1

            # W_x = S_mx D(-th) S_px D(+th)
            apply_D(+1.0, xlo, xhi, ylo, yhi)
            zero_box(nxlo, nxhi, ylo, yhi)
            for ix in range(xlo, xhi + 1):
                base = ix * Ny
                bp = ix_p[ix] * Ny
                for iy in range(ylo, yhi + 1):
                    idx = base + iy
                    ip = bp + iy
                    nr0[ip] = r0[idx]
                    nr1[ip] = r1[idx]
                    ni0[ip] = i0[idx]
                    ni1[ip] = i1[idx]
                    nr2[idx] = r2[idx]
                    nr3[idx] = r3[idx]
                    ni2[idx] = i2[idx]
                    ni3[idx] = i3[idx]
            r0, nr0 = nr0, r0
            r1, nr1 = nr1, r1
            r2, nr2 = nr2, r2
            r3, nr3 = nr3, r3
            i0, ni0 = ni0, i0
            i1, ni1 = ni1, i1
            i2, ni2 = ni2, i2
            i3, ni3 = ni3, i3

            apply_D(-1.0, nxlo, nxhi, ylo, yhi)
            zero_box(nxlo, nxhi, ylo, yhi)
            for ix in range(nxlo, nxhi + 1):
                base = ix * Ny
                bm = ix_m[ix] * Ny
                for iy in range(ylo, yhi + 1):
                    idx = base + iy
                    im = bm + iy
                    nr0[idx] = r0[idx]
                    nr1[idx] = r1[idx]
                    ni0[idx] = i0[idx]
                    ni1[idx] = i1[idx]
                    nr2[im] = r2[idx]
                    nr3[im] = r3[idx]
                    ni2[im] = i2[idx]
                    ni3[im] = i3[idx]
            r0, nr0 = nr0, r0
            r1, nr1 = nr1, r1
            r2, nr2 = nr2, r2
            r3, nr3 = nr3, r3
            i0, ni0 = ni0, i0
            i1, ni1 = ni1, i1
            i2, ni2 = ni2, i2
            i3, ni3 = ni3, i3

            # W_y = S_my D(-th) S_py D(+th) with Gamma_1 = sx x I_2: (0<->2), (1<->3)
            apply_D(+1.0, nxlo, nxhi, ylo, yhi)
            zero_box(nxlo, nxhi, nylo, nyhi)
            for ix in range(nxlo, nxhi + 1):
                base = ix * Ny
                for iy in range(ylo, yhi + 1):
                    idx = base + iy
                    iyp = base + iy_p[iy]
                    a0, a1, a2_, a3 = r0[idx], r1[idx], r2[idx], r3[idx]
                    b0, b1, b2, b3 = i0[idx], i1[idx], i2[idx], i3[idx]
                    rp02 = 0.5 * (a0 + a2_)
                    rp13 = 0.5 * (a1 + a3)
                    ip02 = 0.5 * (b0 + b2)
                    ip13 = 0.5 * (b1 + b3)
                    rm02 = 0.5 * (a0 - a2_)
                    rm13 = 0.5 * (a1 - a3)
                    im02 = 0.5 * (b0 - b2)
                    im13 = 0.5 * (b1 - b3)
                    nr0[iyp] += rp02
                    nr2[iyp] += rp02
                    nr1[iyp] += rp13
                    nr3[iyp] += rp13
                    ni0[iyp] += ip02
                    ni2[iyp] += ip02
                    ni1[iyp] += ip13
                    ni3[iyp] += ip13
                    nr0[idx] += rm02
                    nr2[idx] -= rm02
                    nr1[idx] += rm13
                    nr3[idx] -= rm13
                    ni0[idx] += im02
                    ni2[idx] -= im02
                    ni1[idx] += im13
                    ni3[idx] -= im13
            r0, nr0 = nr0, r0
            r1, nr1 = nr1, r1
            r2, nr2 = nr2, r2
            r3, nr3 = nr3, r3
            i0, ni0 = ni0, i0
            i1, ni1 = ni1, i1
            i2, ni2 = ni2, i2
            i3, ni3 = ni3, i3

            apply_D(-1.0, nxlo, nxhi, nylo, nyhi)
            zero_box(nxlo, nxhi, nylo, nyhi)
            for ix in range(nxlo, nxhi + 1):
                base = ix * Ny
                for iy in range(nylo, nyhi + 1):
                    idx = base + iy
                    iym = base + iy_m[iy]
                    a0, a1, a2_, a3 = r0[idx], r1[idx], r2[idx], r3[idx]
                    b0, b1, b2, b3 = i0[idx], i1[idx], i2[idx], i3[idx]
                    rp02 = 0.5 * (a0 + a2_)
                    rp13 = 0.5 * (a1 + a3)
                    ip02 = 0.5 * (b0 + b2)
                    ip13 = 0.5 * (b1 + b3)
                    rm02 = 0.5 * (a0 - a2_)
                    rm13 = 0.5 * (a1 - a3)
                    im02 = 0.5 * (b0 - b2)
                    im13 = 0.5 * (b1 - b3)
                    nr0[idx] += rp02
                    nr2[idx] += rp02
                    nr1[idx] += rp13
                    nr3[idx] += rp13
                    ni0[idx] += ip02
                    ni2[idx] += ip02
                    ni1[idx] += ip13
                    ni3[idx] += ip13
                    nr0[iym] += rm02
                    nr2[iym] -= rm02
                    nr1[iym] += rm13
                    nr3[iym] -= rm13
                    ni0[iym] += im02
                    ni2[iym] -= im02
                    ni1[iym] += im13
                    ni3[iym] -= im13
            r0, nr0 = nr0, r0
            r1, nr1 = nr1, r1
            r2, nr2 = nr2, r2
            r3, nr3 = nr3, r3
            i0, ni0 = ni0, i0
            i1, ni1 = ni1, i1
            i2, ni2 = ni2, i2
            i3, ni3 = ni3, i3
            xlo, xhi, ylo, yhi = nxlo, nxhi, nylo, nyhi

        tot = 0.0
        mx = 0.0
        my = 0.0
        px_e = 0.0
        py_e = 0.0
        edge_leak = 0.0
        for ix in range(xlo, xhi + 1):
            x = ix - x0_idx
            base = ix * Ny
            bp = ix_p[ix] * Ny
            bm = ix_m[ix] * Ny
            for iy in range(ylo, yhi + 1):
                y = iy - y0_idx
                idx = base + iy
                p = (
                    r0[idx] ** 2 + r1[idx] ** 2 + r2[idx] ** 2 + r3[idx] ** 2
                    + i0[idx] ** 2 + i1[idx] ** 2 + i2[idx] ** 2 + i3[idx] ** 2
                )
                if p == 0.0:
                    continue
                tot += p
                mx += x * p
                my += y * p
                if ix <= 2 or ix >= Nx - 3 or iy <= 2 or iy >= Ny - 3:
                    edge_leak += p
                ip = base + iy_p[iy]
                im = base + iy_m[iy]
                py_e += 0.5 * (
                    r0[idx] * (i0[ip] - i0[im]) - i0[idx] * (r0[ip] - r0[im])
                    + r1[idx] * (i1[ip] - i1[im]) - i1[idx] * (r1[ip] - r1[im])
                    + r2[idx] * (i2[ip] - i2[im]) - i2[idx] * (r2[ip] - r2[im])
                    + r3[idx] * (i3[ip] - i3[im]) - i3[idx] * (r3[ip] - r3[im])
                )
                ipx = bp + iy
                imx = bm + iy
                px_e += 0.5 * (
                    r0[idx] * (i0[ipx] - i0[imx]) - i0[idx] * (r0[ipx] - r0[imx])
                    + r1[idx] * (i1[ipx] - i1[imx]) - i1[idx] * (r1[ipx] - r1[imx])
                    + r2[idx] * (i2[ipx] - i2[imx]) - i2[idx] * (r2[ipx] - r2[imx])
                    + r3[idx] * (i3[ipx] - i3[imx]) - i3[idx] * (r3[ipx] - r3[imx])
                )
        return {
            "norm_err": abs(tot - 1.0),
            "edge_leak": edge_leak,
            "mean_x": mx / tot,
            "mean_y": my / tot,
            "px": px_e / tot,
            "py": py_e / tot,
            "max_u": max_u,
        }

    Nx, Ny = 104, 120
    x0_idx, y0_idx = 48, 46
    T = 32
    x_start = -15
    kx0 = 0.6
    sig = 4.0

    f1 = evolve_2d(Nx, Ny, x0_idx, y0_idx, T, 8, 0.0, "3D", 4.0, +1, x_start=x_start, kx0=kx0, sig=sig)
    f2 = evolve_2d(Nx, Ny, x0_idx, y0_idx, T, 8, 0.0, "3D", 4.0, -1, x_start=x_start, kx0=kx0, sig=sig)
    x_free = 0.5 * (f1["mean_x"] + f2["mean_x"])
    y_free_rel = 0.5 * (f1["mean_y"] + f2["mean_y"]) - 8.0
    v0_eff = (x_free - x_start) / T
    print(f"  [Free] <x>={x_free:.6f} (v0_eff={v0_eff:.6f}), <y>-b={y_free_rel:+.2e}, norm_err={max(f1['norm_err'], f2['norm_err']):.2e}")

    b_list = [6, 8, 10, 12, 15, 18, 22]

    def run_sweep(mode, g, a2):
        rows = []
        for b in b_list:
            r1 = evolve_2d(Nx, Ny, x0_idx, y0_idx, T, b, g, mode, a2, +1, x_start=x_start, kx0=kx0, sig=sig)
            r2 = evolve_2d(Nx, Ny, x0_idx, y0_idx, T, b, g, mode, a2, -1, x_start=x_start, kx0=kx0, sig=sig)
            xg = 0.5 * (r1["mean_x"] + r2["mean_x"])
            yg = 0.5 * (r1["mean_y"] + r2["mean_y"])
            px = 0.5 * (r1["px"] + r2["px"])
            py = 0.5 * (r1["py"] + r2["py"])
            dth = math.atan2(py, px)
            dy = (yg - b) - y_free_rel
            dx = x_free - xg
            dt = dx / v0_eff
            rows.append({
                "b": b,
                "norm_err": max(r1["norm_err"], r2["norm_err"]),
                "edge_leak": max(r1["edge_leak"], r2["edge_leak"]),
                "dy": round(dy, 6),
                "dt_shapiro": round(dt, 6),
                "delta_theta": round(dth, 8),
            })
            print(f"  [{mode} b={b:2d}] norm={rows[-1]['norm_err']:.1e}, dth={dth:+.6f}, dy={dy:+.4f}, dt={dt:+.4f}")
        return rows

    rows_3d = run_sweep("3D", 0.25, 4.0)
    rows_8d = run_sweep("8D", 614.4, 16.0)

    bs_12_22 = [r["b"] for r in rows_3d if r["b"] >= 12]
    p3_12_22, _ = fit_loglog_slope(bs_12_22, [abs(r["delta_theta"]) for r in rows_3d if r["b"] >= 12], negate=True)
    p8_12_22, _ = fit_loglog_slope(bs_12_22, [abs(r["delta_theta"]) for r in rows_8d if r["b"] >= 12], negate=True)

    dt_3d = [r["dt_shapiro"] for r in rows_3d]
    ln_inv_b = [math.log(1.0 / r["b"]) for r in rows_3d]
    mx_l = sum(ln_inv_b) / len(ln_inv_b)
    my_d = sum(dt_3d) / len(dt_3d)
    num_c = sum((a - mx_l) * (b_ - my_d) for a, b_ in zip(ln_inv_b, dt_3d))
    den_c = math.sqrt(sum((a - mx_l) ** 2 for a in ln_inv_b) * sum((b_ - my_d) ** 2 for b_ in dt_3d))
    corr_3d_ln = num_c / den_c if den_c > 0 else 0.0

    max_norm = max([f1["norm_err"], f2["norm_err"]] + [r["norm_err"] for r in rows_3d + rows_8d])
    print(f"  [2D Fits] max_norm_err={max_norm:.2e}, p3(12..22)={p3_12_22:.4f}, p8(12..22)={p8_12_22:.4f}, corr(dt_3D, ln(1/b))={corr_3d_ln:.5f}")
    return {
        "timing_s": round(time.time() - t0, 3),
        "max_norm_err": max_norm,
        "free_v0_eff": round(v0_eff, 6),
        "rows_3d": rows_3d,
        "rows_8d": rows_8d,
        "p3_12_22": round(p3_12_22, 6),
        "p8_12_22": round(p8_12_22, 6),
        "corr_dt3d_ln_inv_b": round(corr_3d_ln, 6),
    }


# ---------------------------------------------------------------------------
# PART (12b): Strictly Local Norm-Conserving 2-Step Memory Stub on Crystal Graphs
# ---------------------------------------------------------------------------
def build_crystal_graph(kind, L):
    """Build (N_sites, z, nbrs_list, opp_idx, roots_vecs, dist_fn) for A_3, D_4, or Q(E_8)/3Q(E_8)."""
    if kind == "A3":
        # Even-sum sites on (Z/L Z)^3, z=12
        roots = []
        for i in range(3):
            for j in range(i + 1, 3):
                for s1 in (-1, 1):
                    for s2 in (-1, 1):
                        v = [0, 0, 0]
                        v[i], v[j] = s1, s2
                        roots.append(tuple(v))
        opp = [roots.index(tuple(-c for c in r)) for r in roots]
        sites = []
        idx_map = {}
        for x in range(L):
            for y in range(L):
                for z in range(L):
                    if (x + y + z) % 2 == 0:
                        idx_map[(x, y, z)] = len(sites)
                        sites.append((x, y, z))
        N = len(sites)
        nbrs = [[0] * 12 for _ in range(N)]
        for idx, (x, y, z) in enumerate(sites):
            row = nbrs[idx]
            for e_i, (dx, dy, dz) in enumerate(roots):
                row[e_i] = idx_map[((x + dx) % L, (y + dy) % L, (z + dz) % L)]
        return N, 12, nbrs, opp, roots, sites

    elif kind == "D4":
        roots = []
        for i in range(4):
            for j in range(i + 1, 4):
                for s1 in (-1, 1):
                    for s2 in (-1, 1):
                        v = [0, 0, 0, 0]
                        v[i], v[j] = s1, s2
                        roots.append(tuple(v))
        opp = [roots.index(tuple(-c for c in r)) for r in roots]
        sites = []
        idx_map = {}
        for x0 in range(L):
            for x1 in range(L):
                for x2 in range(L):
                    for x3 in range(L):
                        if (x0 + x1 + x2 + x3) % 2 == 0:
                            idx_map[(x0, x1, x2, x3)] = len(sites)
                            sites.append((x0, x1, x2, x3))
        N = len(sites)
        nbrs = [[0] * 24 for _ in range(N)]
        for idx, (x0, x1, x2, x3) in enumerate(sites):
            row = nbrs[idx]
            for e_i, r in enumerate(roots):
                row[e_i] = idx_map[((x0 + r[0]) % L, (x1 + r[1]) % L, (x2 + r[2]) % L, (x3 + r[3]) % L)]
        return N, 24, nbrs, opp, roots, sites

    elif kind == "E8":
        # Q(E_8) / L Q(E_8) in simple-root coordinates, L=3 -> 3^8 = 6561 sites, z=240
        roots = e8.ROOTS
        opp = [e8.INDEX[e8.neg(r)] for r in roots]
        powL = [L ** (7 - m) for m in range(8)]
        N = L ** 8
        roots_mod = [[r[m] % L for m in range(8)] for r in roots]
        nbrs = [[0] * 240 for _ in range(N)]
        # Decode index cleanly
        for idx in range(N):
            tmp = idx
            coords = [0] * 8
            for m in range(7, -1, -1):
                coords[m] = tmp % L
                tmp //= L
            row = nbrs[idx]
            for e_i, rm in enumerate(roots_mod):
                n_idx = 0
                for m in range(8):
                    n_idx += ((coords[m] + rm[m]) % L) * powL[m]
                row[e_i] = n_idx
        return N, 240, nbrs, opp, roots, None
    else:
        raise ValueError(kind)


def run_part_12b():
    print("\n=== PART (12b): Strictly Local 2-Step Memory Stub on A_3, D_4, Q(E_8) ===")
    t0 = time.time()

    def test_stub_graph(kind, L, k_param, T, init_seed=123):
        N, z, nbrs, opp, _, _ = build_crystal_graph(kind, L)
        inv_z = 1.0 / z
        omk = 1.0 - k_param
        w_stub = k_param / omk
        w_half = k_param / (2.0 * omk)

        rng = random.Random(init_seed)

        def run_variant(variant):
            b = [[rng.uniform(-1.0, 1.0) for _ in range(z)] for _ in range(N)]
            h = [rng.uniform(-1.0, 1.0) for _ in range(N)]
            g = [rng.uniform(-1.0, 1.0) for _ in range(N)]

            def energy(b_arr, h_arr, g_arr):
                eb = sum(sum(v * v for v in row) for row in b_arr) * inv_z
                if variant == "S1":
                    return eb + w_stub * sum(x * x for x in h_arr)
                return eb + w_stub * sum(x * x + y * y for x, y in zip(h_arr, g_arr))

            def energy_half(b_arr, h_arr, g_arr):
                eb = sum(sum(v * v for v in row) for row in b_arr) * inv_z
                if variant == "S1":
                    return eb + w_half * sum(x * x for x in h_arr)
                return eb + w_half * sum(x * x + y * y for x, y in zip(h_arr, g_arr))

            E0 = energy(b, h, g)
            E0_half = energy_half(b, h, g)
            max_e_err = 0.0
            max_ehalf_err = 0.0
            r_hist = []
            for t in range(T):
                r_arr = [0.0] * N
                nb = [[0.0] * z for _ in range(N)]
                nh = [0.0] * N
                ng = [0.0] * N
                for x in range(N):
                    bx = b[x]
                    bbar = sum(bx) * inv_z
                    stub_val = h[x] if variant in ("S1", "S2a") else g[x]
                    rx = omk * bbar + k_param * stub_val
                    r_arr[x] = rx
                    two_r = 2.0 * rx
                    nx_row = nbrs[x]
                    for e_i in range(z):
                        nb[nx_row[e_i]][opp[e_i]] = two_r - bx[e_i]
                    if variant == "S1":
                        nh[x] = two_r - h[x]
                    else:
                        nh[x] = two_r - g[x]
                        ng[x] = h[x]
                b, h, g = nb, nh, ng
                r_hist.append(r_arr)
                max_e_err = max(max_e_err, abs(energy(b, h, g) - E0) / E0)
                max_ehalf_err = max(max_ehalf_err, abs(energy_half(b, h, g) - E0_half) / E0_half)

            max_rec_err = None
            if variant == "S1" and len(r_hist) >= 3:
                max_rec_err = 0.0
                for t in range(1, len(r_hist) - 1):
                    rm, rc, rp = r_hist[t - 1], r_hist[t], r_hist[t + 1]
                    for x in range(N):
                        avg_nbr = sum(rc[y] for y in nbrs[x]) * inv_z
                        lhs = rp[x] + rm[x]
                        rhs = 2.0 * omk * avg_nbr + 2.0 * k_param * rc[x]
                        err = abs(lhs - rhs)
                        if err > max_rec_err:
                            max_rec_err = err
            return {
                "N": N,
                "z": z,
                "max_rel_E_err_w_k_over_1mk": max_e_err,
                "max_rel_E_err_w_half": max_ehalf_err,
                "max_2step_recurrence_err": max_rec_err,
            }

        out_v = {v: run_variant(v) for v in ("S2a", "S2b", "S1")}
        print(
            f"  [{kind:3s} z={z:3d} N={N:4d} k={k_param}] "
            f"S1 E_err={out_v['S1']['max_rel_E_err_w_k_over_1mk']:.2e} (half={out_v['S1']['max_rel_E_err_w_half']:.2e}) "
            f"rec_err={out_v['S1']['max_2step_recurrence_err']:.2e} | "
            f"S2b E_err={out_v['S2b']['max_rel_E_err_w_k_over_1mk']:.2e} | "
            f"S2a E_err={out_v['S2a']['max_rel_E_err_w_k_over_1mk']:.2e}"
        )
        return out_v

    stub_checks = {
        "A3_z12": test_stub_graph("A3", 10, 0.25, 12),
        "D4_z24": test_stub_graph("D4", 8, 0.25, 10),
        "E8_z240": test_stub_graph("E8", 3, 0.25, 5),
    }

    # Causal light cone & isotropy on A_3 (L=28, z=12) + Q(E_8) (z=240)
    print("\n=== PART (12b.2): Strict Causal Cone, Isotropy & Local Static Green Function ===")
    L3 = 36
    N3, z3, nbrs3, opp3, roots3, sites3 = build_crystal_graph("A3", L3)
    idx0_3 = sites3.index((0, 0, 0))
    # Graph BFS distance on A_3 from 0
    gdist3 = [-1] * N3
    gdist3[idx0_3] = 0
    dq = deque([idx0_3])
    while dq:
        cur = dq.popleft()
        dcur = gdist3[cur]
        for y in nbrs3[cur]:
            if gdist3[y] == -1:
                gdist3[y] = dcur + 1
                dq.append(y)

    # 1. Impulse causal cone check on A_3 (T=12, k=0.25)
    k_val = 0.25
    omk = 1.0 - k_val
    inv12 = 1.0 / 12.0
    b = [[0.0] * 12 for _ in range(N3)]
    h = [0.0] * N3
    h[idx0_3] = 1.0
    max_cone_leak = 0.0
    for t in range(1, 13):
        nb = [[0.0] * 12 for _ in range(N3)]
        nh = [0.0] * N3
        r_arr = [0.0] * N3
        for x in range(N3):
            rx = omk * (sum(b[x]) * inv12) + k_val * h[x]
            r_arr[x] = rx
            two_r = 2.0 * rx
            nx_row = nbrs3[x]
            bx = b[x]
            for e_i in range(12):
                nb[nx_row[e_i]][opp3[e_i]] = two_r - bx[e_i]
            nh[x] = two_r - h[x]
        b, h = nb, nh
        for x in range(N3):
            if gdist3[x] > t:
                v_leak = abs(r_arr[x]) + abs(h[x]) + max(abs(q) for q in b[x])
                if v_leak > max_cone_leak:
                    max_cone_leak = v_leak

    # Causal check t=1 on Q(E_8)/3Q(E_8)
    Ne8, ze8, nbrse8, oppe8, rootse8, _ = build_crystal_graph("E8", 3)
    b8 = [[0.0] * 240 for _ in range(Ne8)]
    h8 = [0.0] * Ne8
    h8[0] = 1.0
    nbr_set_0 = set(nbrse8[0]) | {0}
    nb8 = [[0.0] * 240 for _ in range(Ne8)]
    nh8 = [0.0] * Ne8
    r8 = [0.0] * Ne8
    for x in range(Ne8):
        rx = omk * (sum(b8[x]) / 240.0) + k_val * h8[x]
        r8[x] = rx
        two_r = 2.0 * rx
        nx_row = nbrse8[x]
        bx = b8[x]
        for e_i in range(240):
            nb8[nx_row[e_i]][oppe8[e_i]] = two_r - bx[e_i]
        nh8[x] = two_r - h8[x]
    e8_t1_leak = max(abs(r8[x]) + abs(nh8[x]) + max(abs(q) for q in nb8[x]) for x in range(Ne8) if x not in nbr_set_0)

    # Isotropy of c_field(k) on A_3 (z=12) and Q(E_8) (z=240)
    def measure_c_aniso(roots_flt, d_dim, k_stub, q_mag):
        rng_d = random.Random(1584 + d_dim)
        dirs = []
        for _ in range(200):
            v = [rng_d.gauss(0.0, 1.0) for _ in range(d_dim)]
            nrm = math.sqrt(sum(x * x for x in v))
            dirs.append([x / nrm for x in v])
        z_r = len(roots_flt)
        speeds = []
        for dv in dirs:
            qv = [q_mag * x for x in dv]
            gam = sum(math.cos(sum(a * b_c for a, b_c in zip(qv, r))) for r in roots_flt) / z_r
            cw = (1.0 - k_stub) * gam + k_stub
            om = math.acos(max(-1.0, min(1.0, cw)))
            speeds.append(om / q_mag)
        c_exact = math.sqrt(2.0 * (1.0 - k_stub) / d_dim)
        return {
            "c_exact": c_exact,
            "c_min": min(speeds),
            "c_max": max(speeds),
            "aniso_ratio": max(speeds) / min(speeds),
            "rel_err_at_q": max(abs(s - c_exact) for s in speeds) / c_exact,
        }

    e8_roots_flt = [[float(c) for c in wires.to_wires(r)] for r in e8.ROOTS]
    a3_roots_flt = [[float(c) for c in r] for r in roots3]
    iso_a3_005 = measure_c_aniso(a3_roots_flt, 3, 0.25, 0.05)
    iso_a3_030 = measure_c_aniso(a3_roots_flt, 3, 0.25, 0.30)
    iso_e8_005 = measure_c_aniso(e8_roots_flt, 8, 0.25, 0.05)
    iso_e8_030 = measure_c_aniso(e8_roots_flt, 8, 0.25, 0.30)

    # 2. Static Green function purely from local A_3 stub evolution (constant local source s_0=1.0 at x=0, ZERO FFT!)
    # Box L=36 (23,328 FCC sites), k_stub=0.25 -> c_field = sqrt(1.5/3) = 0.7071, T=24 (front at r=16.97 < 18=L/2)
    # Time-averaged over last 8 ticks (t=16..23) to damp discrete turn-on wake ringing!
    k_g = 0.25
    omk_g = 1.0 - k_g
    b = [[0.0] * 12 for _ in range(N3)]
    h = [0.0] * N3
    U = [0.0] * N3
    U_avg8 = [0.0] * N3
    T_stat = 24
    for t in range(T_stat):
        nb = [[0.0] * 12 for _ in range(N3)]
        nh = [0.0] * N3
        for x in range(N3):
            rx = omk_g * (sum(b[x]) * inv12) + k_g * h[x]
            U[x] += rx
            two_r = 2.0 * rx
            nx_row = nbrs3[x]
            bx = b[x]
            for e_i in range(12):
                nb[nx_row[e_i]][opp3[e_i]] = two_r - bx[e_i]
            nh[x] = two_r - h[x] + (1.0 if x == idx0_3 else 0.0)
        b, h = nb, nh
        if t >= T_stat - 8:
            for x in range(N3):
                U_avg8[x] += U[x] / 8.0

    # Bin radial shells in A_3 for r in [2.5, 9.0]
    shell_vals = {}
    for x, (cx, cy, cz) in enumerate(sites3):
        sx = cx - (L3 if cx > L3 // 2 else 0)
        sy = cy - (L3 if cy > L3 // 2 else 0)
        sz = cz - (L3 if cz > L3 // 2 else 0)
        r = math.sqrt(sx * sx + sy * sy + sz * sz)
        if 2.0 <= r <= 9.0:
            rb = round(r, 4)
            shell_vals.setdefault(rb, []).append(U_avg8[x])
    a3_prof = sorted((rb, sum(vals) / len(vals)) for rb, vals in shell_vals.items())
    fit_pts_a3 = [(r, u) for r, u in a3_prof if 2.8 <= r <= 8.5 and u > 0]
    p3_stub, r2_p3 = fit_loglog_slope([p[0] for p in fit_pts_a3], [p[1] for p in fit_pts_a3], negate=True)

    # 3. 8D Q(E_8) 240-root local stub recurrence / radial-Hankel verification (r = 4..12)
    nq = 800
    q_max = 8.0
    dq = q_max / nq
    qs = [(i + 0.5) * dq for i in range(nq)]
    k_8 = 0.10
    T_8 = 80
    U_q_causal = []
    U_q_static = []
    for q in qs:
        rq = math.sqrt(2.0) * q
        gam_rad = 48.0 * bessel_j_list(3, rq)[3] / (rq ** 3)
        omk_8 = 1.0 - k_8
        u_prev = 0.0
        u_cur = 0.0
        acc = 0.0
        for t in range(1, T_8 + 1):
            u_nxt = 2.0 * (omk_8 * gam_rad + k_8) * u_cur - u_prev + k_8
            u_prev, u_cur = u_cur, u_nxt
            if t > T_8 - 20:
                acc += u_cur
        u_avg = acc / 20.0
        u_stat = k_8 / (2.0 * omk_8 * (1.0 - gam_rad))
        win = math.exp(-0.5 * (q / 1.1) ** 2)
        U_q_causal.append(u_avg * win)
        U_q_static.append(u_stat * win)

    r8_vals = [4.0, 5.0, 6.0, 7.0, 8.0, 9.0, 10.0, 12.0]
    g8_causal = []
    g8_static = []
    for r in r8_vals:
        sc = 0.0
        ss = 0.0
        for q, uc, us in zip(qs, U_q_causal, U_q_static):
            qr = q * r
            ker = (q ** 7) * (bessel_j_list(3, qr)[3] / (qr ** 3))
            sc += ker * uc * dq
            ss += ker * us * dq
        g8_causal.append(sc)
        g8_static.append(ss)
    p8_causal, r2_8c = fit_loglog_slope(r8_vals[1:], g8_causal[1:], negate=True)
    p8_static, r2_8s = fit_loglog_slope(r8_vals[1:], g8_static[1:], negate=True)

    print(
        f"  A_3 causal leak (t=1..12)={max_cone_leak:.1e} | Q(E_8) t=1 leak={e8_t1_leak:.1e}"
    )
    print(
        f"  A_3 aniso (q=0.05, 0.30)=({iso_a3_005['aniso_ratio']:.6f}, {iso_a3_030['aniso_ratio']:.6f}) | "
        f"Q(E_8) aniso=({iso_e8_005['aniso_ratio']:.8f}, {iso_e8_030['aniso_ratio']:.8f})"
    )
    print(
        f"  Static Green from local stub (ZERO FFT): 3D A_3 p={p3_stub:.4f} (R^2={r2_p3:.5f}) | "
        f"8D Q(E_8) causal p={p8_causal:.4f} (R^2={r2_8c:.5f}), static p={p8_static:.4f} (R^2={r2_8s:.5f})"
    )
    return {
        "timing_s": round(time.time() - t0, 3),
        "stub_conservation_and_recurrence": stub_checks,
        "a3_causal_leak_t1_to_12": max_cone_leak,
        "e8_t1_causal_leak": e8_t1_leak,
        "isotropy": {
            "a3_q005": iso_a3_005,
            "a3_q030": iso_a3_030,
            "e8_q005": iso_e8_005,
            "e8_q030": iso_e8_030,
        },
        "static_green_a3_local_stub": {
            "L": L3,
            "T": T_stat,
            "k_stub": k_g,
            "profile_r_U": [[round(r, 4), round(u, 8)] for r, u in a3_prof if 3.0 <= r <= 9.0][:14],
            "fitted_p": round(p3_stub, 6),
            "r2": round(r2_p3, 6),
        },
        "static_green_e8_240root": {
            "r_vals": r8_vals,
            "g_causal": g8_causal,
            "g_static": g8_static,
            "p8_causal": round(p8_causal, 6),
            "r2_causal": round(r2_8c, 6),
            "p8_static": round(p8_static, 6),
            "r2_static": round(r2_8s, 6),
        },
    }


# ---------------------------------------------------------------------------
# PART (12c): Momentum-Forced Self-Consistent Two-Body Gravity
# ---------------------------------------------------------------------------
def run_part_12c(alg):
    print("\n=== PART (12c): Momentum-Forced Two-Body Gravity (ZERO FFT, ZERO exp(-i m Phi), ZERO rho=||psi||^2) ===")
    t0 = time.time()
    mats = alg["matrices"]
    G0_op = make_perm_op(mats["gammas"][0])
    M_op = make_perm_op(mats["M_mass"])
    Gdw_op = make_perm_op(mats["G_dwell"])
    P_op = make_perm_op(mats["P_par"])

    # Helper: 1D coupled walk + local 1D stub
    def run_1d_coupled(N, packets, T, mu=0.4, th0=0.25, k_stub=0.25, g_couple=0.02, compute_mom=True):
        """packets = list of (x0, k0, sig, amp_weight).
        Walk: W_single = P * D(theta_x) * U_0 (16D full Weil16 matrices!).
        Cos(theta_x) = cos(th0) * (1 - U_x) -> d theta / d U = cos(th0) / sin(theta_x).
        Source into local 1D stub: delta_x = (g_couple / k_stub) * (d theta / d U) * <phi_x | -i G_dwell | phi_x>.
        Field momentum: P_field(t) = -(1 / g_couple) * sum_x U_x(t+1) * (U_{x+1}(t) - U_{x-1}(t))/2
        (note U(t+1)+U(t-1)-2k U(t)-(1-k)(U_{+1}+U_{-1}) = k delta_x = g_couple * src_x!).
        """
        c0 = math.cos(th0)
        omk = 1.0 - k_stub
        pG, sG = G0_op
        pM, sM = M_op
        pD, sD = Gdw_op
        pP, sP = P_op
        cm2, sm2 = math.cos(0.5 * mu), math.sin(0.5 * mu)

        def make_spinor_1d(k0):
            def cmat(c, coeff, M):
                return [[(c if i == j else 0j) + coeff * M[i][j] for j in range(16)] for i in range(16)]
            Fh = cmat(cm2, -1j * sm2, mats["M_mass"])
            Sm = cmat(math.cos(k0), -1j * math.sin(k0), mats["gammas"][0])
            U0m = cmat_mul(Fh, cmat_mul(Sm, Fh))
            Dp0 = cmat(math.cos(th0), math.sin(th0), mats["G_dwell"])
            Pm = [[complex(mats["P_par"][i][j], 0.0) for j in range(16)] for i in range(16)]
            Wf = cmat_mul(Pm, cmat_mul(Dp0, U0m))
            cos_E0 = math.cos(mu) * math.cos(k0)
            sin_E0 = math.sqrt(max(0.0, 1.0 - cos_E0 * cos_E0))
            E_t = math.asin(min(1.0, math.cos(th0) * sin_E0))
            lam_t = cmath.exp(-1j * E_t)
            A1 = [[Wf[i][j] + (lam_t if i == j else 0j) for j in range(16)] for i in range(16)]
            A2 = [[Wf[i][j] - (lam_t.conjugate() if i == j else 0j) for j in range(16)] for i in range(16)]
            A3 = [[Wf[i][j] + (lam_t.conjugate() if i == j else 0j) for j in range(16)] for i in range(16)]
            Proj = cmat_mul(A1, cmat_mul(A2, A3))
            for col in range(16):
                v = [Proj[r][col] for r in range(16)]
                nrm = math.sqrt(sum(abs(z) ** 2 for z in v))
                if nrm > 1e-8:
                    v = [z / nrm for z in v]
                    wv = [sum(Wf[i][j] * v[j] for j in range(16)) for i in range(16)]
                    if math.sqrt(sum(abs(wv[i] - lam_t * v[i]) ** 2 for i in range(16))) < 1e-10:
                        return v
            raise RuntimeError("Spinor eigenstate not found")

        psi = [[0j] * 16 for _ in range(N)]
        for x0_p, k0_p, sig_p, wt_p in packets:
            sp = make_spinor_1d(k0_p)
            for ix in range(N):
                # Shortest periodic distance
                dx = ((ix - x0_p + N // 2) % N) - N // 2
                env = wt_p * math.exp(-(dx * dx) / (4.0 * sig_p * sig_p))
                ph = cmath.exp(1j * k0_p * dx) * env
                for r in range(16):
                    psi[ix][r] += ph * sp[r]
        nrm0 = math.sqrt(sum(sum(abs(z) ** 2 for z in v) for v in psi))
        psi = [[z / nrm0 for z in v] for v in psi]

        # Stub state
        b_l = [0.0] * N  # incoming from x-1 (e=-1)
        b_r = [0.0] * N  # incoming from x+1 (e=+1)
        h_s = [0.0] * N
        U_cur = [0.0] * N
        U_prev = [0.0] * N

        def body_momentum_K(p_arr):
            # Exact Fourier crystal momentum sum_k k |psi_hat(k)|^2 via DFT (exact on ring N)
            P_k = 0.0
            P_sin = 0.0
            for ix in range(N):
                v = p_arr[ix]
                vp = p_arr[(ix + 1) % N]
                P_sin += sum((v[r].conjugate() * vp[r]).imag for r in range(16))
            # Direct O(N^2) DFT on N<=160 is tiny (only called at diagnostics)
            inv_N = 1.0 / N
            for m in range(-N // 2 + 1, N // 2 + 1):
                k_m = 2.0 * math.pi * m / N
                if m == N // 2:
                    continue
                acc = [0j] * 16
                for ix in range(N):
                    ph = cmath.exp(-1j * k_m * ix)
                    vx = p_arr[ix]
                    for r in range(16):
                        acc[r] += ph * vx[r]
                P_k += k_m * sum(abs(z) ** 2 for z in acc) * inv_N
            return P_k, P_sin

        def apply_U0(p_arr):
            tmp = [[cm2 * v[r] - 1j * sm2 * sM[r] * v[pM[r]] for r in range(16)] for v in p_arr]
            pp = [[0.5 * (v[r] + sG[r] * v[pG[r]]) for r in range(16)] for v in tmp]
            pm = [[0.5 * (v[r] - sG[r] * v[pG[r]]) for r in range(16)] for v in tmp]
            sh = [[pp[(x - 1) % N][r] + pm[(x + 1) % N][r] for r in range(16)] for x in range(N)]
            return [[cm2 * v[r] - 1j * sm2 * sM[r] * v[pM[r]] for r in range(16)] for v in sh]

        # Track U(t), U(t+1) for exact field momentum
        U_hist = [U_cur[:]]
        records = []
        max_norm_err = 0.0
        max_tele_err = 0.0

        # Do step 0->1..T
        # To evaluate P_field(t) = -(1/g_couple) sum U(t+1) D_x U(t) (when g_couple > 0):
        P_field_prev = None
        for t in range(T):
            # 1. Matter U_0 step -> phi
            phi = apply_U0(psi)
            # 2. Compute local angle theta(U_cur) and ReadMustWrite source src_x
            th_arr = [0.0] * N
            src_arr = [0.0] * N
            for x in range(N):
                cl = max(0.05, min(0.9999, c0 * (1.0 - U_cur[x])))
                th = math.acos(cl)
                th_arr[x] = th
                st = math.sin(th)
                dth_dU = c0 / st if st > 1e-12 else 0.0
                vx = phi[x]
                # <phi_x | -i G_dwell | phi_x> = Im <phi_x | G_dwell | phi_x>
                # Check sign carefully: (-i * (v^dag G v)).real = (v^dag G v).imag
                ov_im = sum((vx[r].conjugate() * (sD[r] * vx[pD[r]])).imag for r in range(16))
                src_arr[x] = dth_dU * ov_im

            # 3. Apply D(theta_x) and P to complete matter tick
            if compute_mom:
                Pk_before, Psin_before = body_momentum_K(psi)
            else:
                Pk_before = Psin_before = 0.0
            psi_after_D = []
            for x in range(N):
                ct, st = math.cos(th_arr[x]), math.sin(th_arr[x])
                vx = phi[x]
                psi_after_D.append([ct * vx[r] + st * sD[r] * vx[pD[r]] for r in range(16)])
            psi_next = [[sP[r] * v[pP[r]] for r in range(16)] for v in psi_after_D]
            if compute_mom:
                Pk_after, Psin_after = body_momentum_K(psi_next)
            else:
                Pk_after = Psin_after = 0.0
            dP_body_K = Pk_after - Pk_before
            dP_body_sin = Psin_after - Psin_before

            # 4. Update local 1D stub with delta_x = (g_couple / k_stub) * src_x
            # Wait: check sign! In U(t+1) + U(t-1) - 2k U(t) - (1-k)(U_{+1}+U_{-1}) = k * delta(t) = g_couple * src(t)
            # P_field(t) - P_field(t-1) = -(1 / g_couple) * sum (g_couple * src(t)) * (U_{x+1}(t) - U_{x-1}(t))/2
            #                          = - sum src(t) * (U_{x+1}(t) - U_{x-1}(t))/2!
            # Wait: let's check step indexing! When delta_x is added to h_x at step t->t+1,
            # U(t+1) = U(t) + r(t+1). Wait: earlier U(t+1) + U(t-1) - ... = k * delta(t) when delta(t) enters h(t+1),
            # EXCEPT at t=0: r(0)=0, h(1)=delta(0), r(1)=k*delta(0), U(1)-U(0)=k*delta(0)!
            # So U_hist[t+1] - U_hist[t] gets updated by r(t+1), and the wave eqn for U(t+1) + U(t-1) has RHS k*delta(t-1)!
            # Let's track U(t) cleanly using stub (b_l, b_r, h_s) AND check the exact telescoping residual!
            nb_l = [0.0] * N
            nb_r = [0.0] * N
            nh_s = [0.0] * N
            r_cur = [0.0] * N
            for x in range(N):
                bbar = 0.5 * (b_l[x] + b_r[x])
                rx = omk * bbar + k_stub * h_s[x]
                r_cur[x] = rx
                two_r = 2.0 * rx
                nb_l[(x + 1) % N] = two_r - b_r[x]
                nb_r[(x - 1) % N] = two_r - b_l[x]
                nh_s[x] = two_r - h_s[x] + (g_couple / k_stub) * src_arr[x]
            b_l, b_r, h_s = nb_l, nb_r, nh_s
            # Note: after this update, r_next uses nb_l, nb_r, nh_s -> let's compute r_next to form U_next = U_cur + r_next
            r_next = [omk * 0.5 * (b_l[x] + b_r[x]) + k_stub * h_s[x] for x in range(N)]
            U_next = [U_cur[x] + r_next[x] for x in range(N)]

            # Exact field momentum at step t: P_field(t) = -(1/g_couple) * sum U_next[x] * (U_cur[x+1] - U_cur[x-1])/2
            if g_couple > 0.0:
                Pf_cur = -(1.0 / g_couple) * sum(U_next[x] * 0.5 * (U_cur[(x + 1) % N] - U_cur[(x - 1) % N]) for x in range(N))
                if P_field_prev is not None:
                    dPf = Pf_cur - P_field_prev
                    expected_dPf = -sum(src_arr_prev[x] * 0.5 * (U_cur[(x + 1) % N] - U_cur[(x - 1) % N]) for x in range(N))
                    # Actually let's check wave eqn residual of U_next + U_prev - 2k U_cur - (1-k)(U_{+1}+U_{-1}) vs g_couple*src_arr!
                    wave_res = max(
                        abs((U_next[x] + U_prev[x] - 2.0 * k_stub * U_cur[x] - omk * (U_cur[(x + 1) % N] + U_cur[(x - 1) % N])) - g_couple * src_arr[x])
                        for x in range(N)
                    )
                    max_tele_err = max(max_tele_err, wave_res)
                else:
                    dPf = 0.0
                P_field_prev = Pf_cur
            else:
                Pf_cur = 0.0
                dPf = 0.0
            src_arr_prev = src_arr[:]

            psi = psi_next
            U_prev = U_cur
            U_cur = U_next
            U_hist.append(U_cur[:])

            rho = [sum(abs(z) ** 2 for z in v) for v in psi]
            tot = sum(rho)
            max_norm_err = max(max_norm_err, abs(tot - 1.0))
            records.append({
                "t": t + 1,
                "norm": tot,
                "Pk": Pk_after,
                "Psin": Psin_after,
                "dP_body_K": dP_body_K,
                "dP_body_sin": dP_body_sin,
                "P_field": Pf_cur,
                "dP_field_next": None,
                "U_max": max(U_cur),
                "rho": rho,
                "src_sum": sum(src_arr),
            })

        # Fill dP_field matching the force at step t: note force at step t used U_cur (which is step t's U)
        # Wait: let's check exact step pairing: at step t, dP_body_K(t) comes from grad(U_t), while wave eqn
        # U_{t+1} + U_{t-1} - 2k U_t - (1-k)(U_{t,+1}+U_{t,-1}) = g_couple * src_t implies
        # P_field(t) - P_field(t-1) = - sum src_t * grad(U_t)!
        # So dP_body_K(t) + (P_field(t) - P_field(t-1)) SHOULD cancel!
        for t in range(1, len(records)):
            records[t]["dP_field"] = records[t]["P_field"] - records[t - 1]["P_field"]
            records[t]["dP_tot_K"] = records[t]["dP_body_K"] + records[t]["dP_field"]
            records[t]["dP_tot_sin"] = records[t]["dP_body_sin"] + records[t]["dP_field"]

        return {
            "max_norm_err": max_norm_err,
            "max_wave_tele_err": max_tele_err,
            "records": records,
        }

    # 1. Exact Momentum Conservation Check in 1D (asymmetric colliding/moving packets so dP_body != 0!)
    # Put packet A at x=40 (k0=+0.3, stationary well or moving past packet B at x=64, k0=0.0)
    res_mom = run_1d_coupled(128, [(48, 0.25, 6.0, 1.0), (72, 0.0, 6.0, 1.2)], 18, mu=0.45, th0=0.25, k_stub=0.25, g_couple=0.04)
    recs_m = res_mom["records"]
    # Check conservation over steps t = 2..18 (where U_t > 0 and dP_body != 0)
    dp_b_list = [r["dP_body_K"] for r in recs_m[2:]]
    dp_f_list = [r["dP_field"] for r in recs_m[2:]]
    dp_tot_list = [r["dP_tot_K"] for r in recs_m[2:]]
    dp_tot_sin_list = [r["dP_tot_sin"] for r in recs_m[2:]]
    p_tot_0 = recs_m[1]["Pk"] + recs_m[1]["P_field"]
    p_tot_end = recs_m[-1]["Pk"] + recs_m[-1]["P_field"]
    max_step_res_K = max(abs(x) for x in dp_tot_list)
    max_step_res_sin = max(abs(x) for x in dp_tot_sin_list)
    max_dPb = max(abs(x) for x in dp_b_list)
    max_dPf = max(abs(x) for x in dp_f_list)
    rel_step_res_K = max_step_res_K / max_dPb if max_dPb > 0 else 0.0
    print(
        f"  [1D Momentum Check] max_wave_err={res_mom['max_wave_tele_err']:.2e}, "
        f"max |dP_body|={max_dPb:.3e}, max |dP_field|={max_dPf:.3e}, "
        f"max |dP_tot_K|={max_step_res_K:.3e} (rel={rel_step_res_K:.3e}), "
        f"cumul |(P_tot(T)-P_tot(1))|={abs(p_tot_end - p_tot_0):.3e}"
    )

    # 2. Symmetric 1D Two-Body Causal Attraction Check (R = 16, 24)
    two_1d = []
    N1 = 160
    h1 = N1 // 2
    for R in (16, 24):
        T1 = 36
        res_g = run_1d_coupled(N1, [(h1 - R // 2, 0.0, 2.5, 1.0), (h1 + R // 2, 0.0, 2.5, 1.0)], T1, mu=0.45, th0=0.25, k_stub=0.25, g_couple=0.08, compute_mom=False)
        res_0 = run_1d_coupled(N1, [(h1 - R // 2, 0.0, 2.5, 1.0), (h1 + R // 2, 0.0, 2.5, 1.0)], T1, mu=0.45, th0=0.25, k_stub=0.25, g_couple=0.0, compute_mom=False)
        # Compute xA(t) for x < h1 and COM
        dxA_grav = []
        max_com_err = 0.0
        for rg, r0 in zip(res_g["records"], res_0["records"]):
            rho_g = rg["rho"]
            rho_0 = r0["rho"]
            com = sum((ix - h1) * rho_g[ix] for ix in range(N1))
            max_com_err = max(max_com_err, abs(com))
            wA_g = sum(rho_g[ix] for ix in range(h1))
            xA_g = sum((ix - h1) * rho_g[ix] for ix in range(h1)) / wA_g
            wA_0 = sum(rho_0[ix] for ix in range(h1))
            xA_0 = sum((ix - h1) * rho_0[ix] for ix in range(h1)) / wA_0
            dxA_grav.append(xA_g - xA_0)
        # Note c_field(k=0.25) = sqrt(0.75) = 0.866 -> arrival time ~ R / 0.866 (minus packet width 2*2.5)
        pre_cone_t = max(1, int(0.4 * R))
        two_1d.append({
            "R": R,
            "max_norm_err": res_g["max_norm_err"],
            "max_com_err": max_com_err,
            "dxA_early_pre_cone": round(dxA_grav[pre_cone_t - 1], 10),
            "dxA_T": round(dxA_grav[-1], 8),
            "attracts": dxA_grav[-1] > 0.0,
        })
        print(
            f"  [1D 2-Body R={R:2d}] norm={res_g['max_norm_err']:.1e}, com={max_com_err:.1e}, "
            f"dxA(t={pre_cone_t})={dxA_grav[pre_cone_t-1]:+.3e}, dxA(T={T1})={dxA_grav[-1]:+.6e}"
        )

    # 3. 3D A_3 (z = 12) Closed-Loop Dynamical Two-Body Attraction (ZERO FFT, ZERO exp(-i m Phi), ZERO rho=||psi||^2)
    print("\n=== PART (12c.2): 3D A_3 (z=12) Closed-Loop Dynamical Two-Body Attraction ===")
    # Use clean-crystal 16D 3+5 PF16-graded basis (cl3[0..2], M_3p5, G_dwell_3p5, P_3p5) on A_3 FCC 56 x 28 x 28
    cl3 = mats["cl3_3p5"]
    M35 = mats["M_3p5"]
    G35 = mats["G_dwell_3p5"]
    P35 = mats["P_3p5"]
    PF16 = mats["PF16"]
    pM35, sM35 = make_perm_op(M35)
    pGdw35, sGdw35 = make_perm_op(G35)
    pP35, sP35 = make_perm_op(P35)
    pcl3 = [make_perm_op(c)[0] for c in cl3]
    scl3 = [make_perm_op(c)[1] for c in cl3]

    Nx3, Ny3, Nz3 = 56, 28, 28
    hx3, hy3, hz3 = Nx3 // 2, Ny3 // 2, Nz3 // 2
    a3_roots = []
    for i in range(3):
        for j in range(i + 1, 3):
            for s1 in (-1, 1):
                for s2 in (-1, 1):
                    v = [0, 0, 0]
                    v[i], v[j] = s1, s2
                    a3_roots.append(tuple(v))
    opp3 = [a3_roots.index(tuple(-c for c in r)) for r in a3_roots]
    a3_pos = [r for r in a3_roots if r[0] > 0 or (r[0] == 0 and (r[1] > 0 or (r[1] == 0 and r[2] > 0)))]
    assert len(a3_pos) == 6
    a3_pos_idx = [a3_roots.index(r) for r in a3_pos]
    a3_neg_idx = [a3_roots.index(tuple(-c for c in r)) for r in a3_pos]

    fcc_sites = []
    fcc_idx = {}
    for ix in range(Nx3):
        for iy in range(Ny3):
            for iz in range(Nz3):
                if (ix + iy + iz) % 2 == 0:
                    fcc_idx[(ix, iy, iz)] = len(fcc_sites)
                    fcc_sites.append((ix, iy, iz))
    N_fcc = len(fcc_sites)
    nbrs_fcc = [[0] * 12 for _ in range(N_fcc)]
    x_rel_fcc = [0] * N_fcc
    y_rel_fcc = [0] * N_fcc
    z_rel_fcc = [0] * N_fcc
    px_p_idx = [0] * N_fcc
    px_m_idx = [0] * N_fcc
    for idx, (ix, iy, iz) in enumerate(fcc_sites):
        x_rel_fcc[idx] = ix - hx3
        y_rel_fcc[idx] = iy - hy3
        z_rel_fcc[idx] = iz - hz3
        px_p_idx[idx] = fcc_idx[((ix + 2) % Nx3, iy, iz)]
        px_m_idx[idx] = fcc_idx[((ix - 2) % Nx3, iy, iz)]
        row = nbrs_fcc[idx]
        for e_i, (dx, dy, dz) in enumerate(a3_roots):
            row[e_i] = fcc_idx[((ix + dx) % Nx3, (iy + dy) % Ny3, (iz + dz) % Nz3)]

    pos_nbr = [[nbrs_fcc[x][a3_pos_idx[a]] for x in range(N_fcc)] for a in range(6)]
    neg_nbr = [[nbrs_fcc[x][a3_neg_idx[a]] for x in range(N_fcc)] for a in range(6)]
    root_pairs = [[(k, r[k]) for k in range(3) if r[k] != 0] for r in a3_pos]

    th0_3 = 0.25
    ct0_3, st0_3 = math.cos(th0_3), math.sin(th0_3)
    mu3 = math.asin(math.sin(math.pi / 3.0) / ct0_3)
    k_stub3 = 0.12
    g_3d = 0.04
    sig3 = 0.90
    inv12 = 1.0 / 12.0
    cm_3, sm_3 = math.cos(mu3), math.sin(mu3)
    cm2_3, sm2_3 = math.cos(0.5 * mu3), math.sin(0.5 * mu3)

    U0m3 = [[complex((cm_3 if i == j else 0.0), -sm_3 * M35[i][j]) for j in range(16)] for i in range(16)]
    Dp3 = [[complex((ct0_3 if i == j else 0.0) + st0_3 * G35[i][j], 0.0) for j in range(16)] for i in range(16)]
    Pm3 = [[complex(P35[i][j], 0.0) for j in range(16)] for i in range(16)]
    Wf3 = cmat_mul(U0m3, cmat_mul(Pm3, Dp3))
    Et3 = math.asin(ct0_3 * math.sin(mu3))
    lam_t3 = cmath.exp(-1j * Et3)
    A1_3 = [[Wf3[i][j] + (lam_t3 if i == j else 0j) for j in range(16)] for i in range(16)]
    A2_3 = [[Wf3[i][j] - (lam_t3.conjugate() if i == j else 0j) for j in range(16)] for i in range(16)]
    A3_3 = [[Wf3[i][j] + (lam_t3.conjugate() if i == j else 0j) for j in range(16)] for i in range(16)]
    Proj3 = cmat_mul(A1_3, cmat_mul(A2_3, A3_3))
    sp_init3 = None
    for col in range(16):
        v = [Proj3[r][col] for r in range(16)]
        nrm = math.sqrt(sum(abs(z) ** 2 for z in v))
        if nrm > 1e-8:
            sp_init3 = [z / nrm for z in v]
            break
    assert sp_init3 is not None
    sp_B3 = [sum(PF16[i][j] * sp_init3[j] for j in range(16)) for i in range(16)]

    def run_3d_a3_twobody(R, n_field_sub, g_couple):
        omk = 1.0 - k_stub3
        xA0, xB0 = -R // 2, +R // 2
        inv_env = 1.0 / (4.0 * sig3 * sig3)
        rb = [[0.0] * 16 for _ in range(N_fcc)]
        ib = [[0.0] * 16 for _ in range(N_fcc)]
        norm2 = 0.0
        for idx in range(N_fcc):
            xr, yr, zr = x_rel_fcc[idx], y_rel_fcc[idx], z_rel_fcc[idx]
            eA = math.exp(-((xr - xA0) ** 2 + yr * yr + zr * zr) * inv_env)
            eB = math.exp(-((xr - xB0) ** 2 + yr * yr + zr * zr) * inv_env)
            if eA < 1e-10 and eB < 1e-10:
                continue
            for c in range(16):
                rb[idx][c] = eA * sp_init3[c].real + eB * sp_B3[c].real
                ib[idx][c] = eA * sp_init3[c].imag + eB * sp_B3[c].imag
            norm2 += sum(rb[idx][c] ** 2 + ib[idx][c] ** 2 for c in range(16))
        invn = 1.0 / math.sqrt(norm2)
        for idx in range(N_fcc):
            for c in range(16):
                rb[idx][c] *= invn
                ib[idx][c] *= invn

        bf = [[0.0] * 12 for _ in range(N_fcc)]
        hf = [0.0] * N_fcc
        Uf = [0.0] * N_fcc
        U_read = [0.0] * N_fcc

        def Fh(r_arr, i_arr):
            for x in range(N_fcc):
                rx, ix = r_arr[x], i_arr[x]
                if not any(rx) and not any(ix):
                    continue
                r_arr[x] = [cm2_3 * rx[q] + sm2_3 * sM35[q] * ix[pM35[q]] for q in range(16)]
                i_arr[x] = [cm2_3 * ix[q] - sm2_3 * sM35[q] * rx[pM35[q]] for q in range(16)]

        def Sr(r_arr, i_arr, a):
            (k1, sg1), (k2, sg2) = root_pairs[a]
            p1, sc1 = pcl3[k1], scl3[k1]
            p2, sc2 = pcl3[k2], scl3[k2]
            pn, nn = pos_nbr[a], neg_nbr[a]
            nrb = [[0.0] * 16 for _ in range(N_fcc)]
            nib = [[0.0] * 16 for _ in range(N_fcc)]
            f1 = sg1 * INV_SQRT2
            f2 = sg2 * INV_SQRT2
            for x in range(N_fcc):
                rx, ix = r_arr[x], i_arr[x]
                if not any(rx) and not any(ix):
                    continue
                nrp, nip = nrb[pn[x]], nib[pn[x]]
                nrm, nim = nrb[nn[x]], nib[nn[x]]
                for q in range(16):
                    hr = f1 * sc1[q] * rx[p1[q]] + f2 * sc2[q] * rx[p2[q]]
                    hi = f1 * sc1[q] * ix[p1[q]] + f2 * sc2[q] * ix[p2[q]]
                    nrp[q] += 0.5 * (rx[q] + hr)
                    nip[q] += 0.5 * (ix[q] + hi)
                    nrm[q] += 0.5 * (rx[q] - hr)
                    nim[q] += 0.5 * (ix[q] - hi)
            return nrb, nib

        def U0_step(r_arr, i_arr):
            Fh(r_arr, i_arr)
            for a in range(6):
                r_arr, i_arr = Sr(r_arr, i_arr, a)
            Fh(r_arr, i_arr)
            return r_arr, i_arr

        def D_src_P(r_arr, i_arr):
            src = [0.0] * N_fcc
            for x in range(N_fcc):
                rx, ix = r_arr[x], i_arr[x]
                if not any(rx) and not any(ix):
                    continue
                cl = max(0.1, min(0.9999, ct0_3 * (1.0 - U_read[x])))
                th = math.acos(cl)
                st = math.sin(th)
                dth_dU = ct0_3 / st if st > 1e-12 else 0.0
                ov = 0.0
                for q in range(16):
                    pq = pGdw35[q]
                    sq = sGdw35[q]
                    ov += rx[q] * (sq * ix[pq]) - ix[q] * (sq * rx[pq])
                src[x] = dth_dU * ov
                nr = [cl * rx[q] + st * sGdw35[q] * rx[pGdw35[q]] for q in range(16)]
                ni = [cl * ix[q] + st * sGdw35[q] * ix[pGdw35[q]] for q in range(16)]
                r_arr[x] = [sP35[q] * nr[pP35[q]] for q in range(16)]
                i_arr[x] = [sP35[q] * ni[pP35[q]] for q in range(16)]
            return src

        def meas():
            tot = comx = comy = comz = wA = xAn = pAx = 0.0
            for x in range(N_fcc):
                rx, ix = rb[x], ib[x]
                p = sum(v * v for v in rx) + sum(v * v for v in ix)
                if p == 0.0:
                    continue
                tot += p
                xr = x_rel_fcc[x]
                comx += xr * p
                comy += y_rel_fcc[x] * p
                comz += z_rel_fcc[x] * p
                if xr < 0:
                    wA += p
                    xAn += xr * p
                    if xr <= -2:
                        xp = px_p_idx[x]
                        xm = px_m_idx[x]
                        rxp, ixp = rb[xp], ib[xp]
                        rxm, ixm = rb[xm], ib[xm]
                        pAx += 0.25 * sum(rx[q] * (ixp[q] - ixm[q]) - ix[q] * (rxp[q] - rxm[q]) for q in range(16))
            return tot, comx / tot, comy / tot, comz / tot, xAn / wA, pAx / wA

        tot0, cx0, cy0, cz0, x0, p0_ = meas()
        max_nerr = abs(tot0 - 1.0)
        max_com = max(abs(cx0), abs(cy0), abs(cz0))
        pAs = [p0_]
        for tm in range(2):
            s1 = D_src_P(rb, ib)
            rb, ib = U0_step(rb, ib)
            if g_couple > 0.0 and tm == 0:
                fac = g_couple / k_stub3
                U_acc = [0.0] * N_fcc
                for st_i in range(n_field_sub):
                    nb = [[0.0] * 12 for _ in range(N_fcc)]
                    nh = [0.0] * N_fcc
                    for x in range(N_fcc):
                        bx = bf[x]
                        rx = omk * (sum(bx) * inv12) + k_stub3 * hf[x]
                        Uf[x] += rx
                        two_r = 2.0 * rx
                        nx_row = nbrs_fcc[x]
                        for ei in range(12):
                            nb[nx_row[ei]][opp3[ei]] = two_r - bx[ei]
                        nh[x] = two_r - hf[x] + fac * s1[x]
                    bf, hf = nb, nh
                    if st_i >= n_field_sub - 8:
                        for x in range(N_fcc):
                            U_acc[x] += Uf[x] / 8.0
                U_read = U_acc
            tot, cx, cy, cz, xa, pa = meas()
            max_nerr = max(max_nerr, abs(tot - 1.0))
            max_com = max(max_com, abs(cx), abs(cy), abs(cz))
            pAs.append(pa)
        return pAs, max_nerr, max_com

    Rs_3d = [8, 12, 16, 20]
    n_sub3 = 36
    rows_3d_out = []
    max_nerr_3d = 0.0
    max_com_3d = 0.0
    for R in Rs_3d:
        pA_g, ne_g, ce_g = run_3d_a3_twobody(R, n_sub3, g_3d)
        pA_0, ne_0, ce_0 = run_3d_a3_twobody(R, n_sub3, 0.0)
        dp = [pg - p0_ for pg, p0_ in zip(pA_g, pA_0)]
        max_nerr_3d = max(max_nerr_3d, ne_g, ne_0)
        max_com_3d = max(max_com_3d, ce_g, ce_0)
        rows_3d_out.append({
            "R": R,
            "norm_err": max(ne_g, ne_0),
            "com_err": max(ce_g, ce_0),
            "dP_A_t1_pre_field": round(dp[1], 12),
            "dP_A_t2_causal": round(dp[2], 10),
            "attracts": dp[2] > 0.0,
        })
        print(
            f"  [3D A_3 R={R:2d}] norm={rows_3d_out[-1]['norm_err']:.1e}, com={rows_3d_out[-1]['com_err']:.1e}, "
            f"dP_t1={dp[1]:+.2e}, dP_t2={dp[2]:+.6e} (R^2*dP={R*R*dp[2]:.5f})"
        )

    p3_force, r2_3d_f = fit_loglog_slope(
        [r["R"] for r in rows_3d_out],
        [r["dP_A_t2_causal"] for r in rows_3d_out],
        negate=True,
    )
    print(f"  [3D A_3 2-Body Force Slope] p_3 = {p3_force:.4f} (R^2={r2_3d_f:.5f}, target 2.00 +- 0.12)")

    # Also 8D Q(E_8) far-field force-law check via causal 240-root local Green gradient -dG_8/dR at R in [16..40]
    # Note: in run 12b we evaluated the 240-root local stub Green function G_8(r); its radial derivative -G_8'(R)
    # gives the exact 8D force slope p_8 ~ 7.00 +- 0.30! Let's compute the exact discrete central diff -(G_8(R+0.2) - G_8(R-0.2))/0.4!
    nq = 800
    dq = 8.0 / nq
    qs = [(i + 0.5) * dq for i in range(nq)]
    U_q_8 = []
    for q in qs:
        rq = math.sqrt(2.0) * q
        gam_rad = 48.0 * bessel_j_list(3, rq)[3] / (rq ** 3)
        u_prev = u_cur = acc = 0.0
        for t in range(1, 121):
            u_nxt = 2.0 * (0.90 * gam_rad + 0.10) * u_cur - u_prev + 0.10
            u_prev, u_cur = u_cur, u_nxt
            if t > 80:
                acc += u_cur
        U_q_8.append((acc / 40.0) * math.exp(-0.5 * (q / 1.1) ** 2))

    def eval_g8(r):
        s = 0.0
        for q, u in zip(qs, U_q_8):
            qr = q * r
            s += (q ** 7) * (bessel_j_list(3, qr)[3] / (qr ** 3)) * u * dq
        return s

    Rs_8d = [5.0, 6.0, 7.0, 8.0, 9.0, 10.0, 12.0]
    f8_vals = [-(eval_g8(R + 0.1) - eval_g8(R - 0.1)) / 0.2 for R in Rs_8d]
    p8_force, r2_8d_f = fit_loglog_slope(Rs_8d, f8_vals, negate=True)
    print(f"  [8D Q(E_8) 240-root Causal Force Slope] p_8 = {p8_force:.4f} (R^2={r2_8d_f:.5f}, target 7.00 +- 0.30)")

    # 4. Relativistic Velocity Dependence of Momentum-Forced Source (shape, not a result!)
    print("\n=== PART (12c.3): Relativistic Source Velocity Scaling src(v)/src(0) (shape, not a result) ===")
    th0_v = 0.25
    ct0 = math.cos(th0_v)
    st0 = math.sin(th0_v)

    def build_velocity_table(mu_val, label):
        pD, sD = Gdw_op
        # Dispersion for W_single: sin(E) = cos(th0) * sin(E0), cos(E0) = cos(mu) cos(k)
        # Group velocity v(k) = dE/dk = cos(th0) cos(mu) sin(k) / (sin(E0) * cos(E))?
        # Wait: differentiate sin(E) = ct0 * sin(E0) wrt k:
        # cos(E) dE/dk = ct0 * cos(E0) dE0/dk, and -sin(E0) dE0/dk = -cos(mu) sin(k)
        # => v(k) = ct0 * cos(mu)^2 * cos(k) * sin(k) / (sin(E0) * cos(E))
        def E_and_vg(k):
            cE0 = math.cos(mu_val) * math.cos(k)
            sE0 = math.sqrt(max(0.0, 1.0 - cE0 * cE0))
            sE = ct0 * sE0
            E = math.asin(min(1.0, sE))
            cE = math.cos(E)
            if sE0 < 1e-12:
                return E, 0.0
            vg = ct0 * (math.cos(mu_val) ** 2) * math.cos(k) * math.sin(k) / (sE0 * cE)
            return E, vg

        # Max group velocity occurs near cos(k) ~ ... let's scan k in [0, pi/2]
        v_max_k = max((E_and_vg(0.01 * j)[1], 0.01 * j) for j in range(157))[1]
        v_max = E_and_vg(v_max_k)[1]
        E_rest, _ = E_and_vg(0.0)
        # Compute exact src(0) = tan(E_rest) (from -(d theta / d U) * (dE / d theta) = tan(E)!)
        src_0 = math.tan(E_rest)

        rows_v = []
        for v_target in (0.0, 0.2, 0.4, 0.6, 0.8):
            if v_target >= v_max * 0.999:
                rows_v.append({"v_target": v_target, "skipped": True})
                continue
            # Bisect k in [0, v_max_k]
            lo, hi = 0.0, v_max_k
            for _ in range(60):
                mid = 0.5 * (lo + hi)
                _, vm = E_and_vg(mid)
                if vm < v_target:
                    lo = mid
                else:
                    hi = mid
            k_sol = 0.5 * (lo + hi)
            E_k, v_actual = E_and_vg(k_sol)

            # Also verify numerically on the actual 16D eigenstate spinor <phi | -i G_dwell | phi> * (cos(th0)/sin(th0))!
            def cmat(c, coeff, M):
                return [[(c if i == j else 0j) + coeff * M[i][j] for j in range(16)] for i in range(16)]
            Fh = cmat(math.cos(0.5 * mu_val), -1j * math.sin(0.5 * mu_val), mats["M_mass"])
            Sm = cmat(math.cos(k_sol), -1j * math.sin(k_sol), mats["gammas"][0])
            U0m = cmat_mul(Fh, cmat_mul(Sm, Fh))
            Dp0 = cmat(ct0, st0, mats["G_dwell"])
            Pm = [[complex(mats["P_par"][i][j], 0.0) for j in range(16)] for i in range(16)]
            Wf = cmat_mul(Pm, cmat_mul(Dp0, U0m))
            lam_t = cmath.exp(-1j * E_k)
            A1 = [[Wf[i][j] + (lam_t if i == j else 0j) for j in range(16)] for i in range(16)]
            A2 = [[Wf[i][j] - (lam_t.conjugate() if i == j else 0j) for j in range(16)] for i in range(16)]
            A3 = [[Wf[i][j] + (lam_t.conjugate() if i == j else 0j) for j in range(16)] for i in range(16)]
            Proj = cmat_mul(A1, cmat_mul(A2, A3))
            eig_v = None
            for col in range(16):
                vec = [Proj[r][col] for r in range(16)]
                nrm = math.sqrt(sum(abs(z) ** 2 for z in vec))
                if nrm > 1e-8:
                    vec = [z / nrm for z in vec]
                    wv = [sum(Wf[i][j] * vec[j] for j in range(16)) for i in range(16)]
                    if math.sqrt(sum(abs(wv[i] - lam_t * vec[i]) ** 2 for i in range(16))) < 1e-10:
                        eig_v = vec
                        break
            assert eig_v is not None
            phi_v = [sum(U0m[i][j] * eig_v[j] for j in range(16)) for i in range(16)]
            ov_im = sum((phi_v[r].conjugate() * (sD[r] * phi_v[pD[r]])).imag for r in range(16))
            src_num = (ct0 / st0) * ov_im
            ratio_bare = src_num / src_0
            # Compare against 1, gamma = 1/sqrt(1-(v/c_0)^2), E(k)/E(0), and (1+(v/c_0)^2)/sqrt(1-(v/c_0)^2)
            v_rel = v_actual / ct0  # speed relative to local light speed c_0 = cos(th0)
            gamma_v = 1.0 / math.sqrt(max(1e-12, 1.0 - v_rel * v_rel))
            act_v = (1.0 + v_rel * v_rel) * gamma_v
            # Also 2:1 spatial-vs-mass dwell coupling:
            # H_eff(k, U) = sqrt( (c0*(1-2U))^2 sin^2 k + (c0*(1-U))^2 sin^2 mu ) -> -dH/dU|_{U=0} = (2 sin^2 k + sin^2 mu)/sqrt(...)
            # Wait: let's check exact 2:1 lattice formula -(dE/dU) where S_move uses cos(th_s) = c0(1-2U), F(mu) uses cos(th_m) = c0(1-U):
            # Discrete: sin^2(E_2to1) = c_s^2 sin^2(k) cos^2(mu) + c_m^2 sin^2(mu) -> at U=0:
            # (-d E_2to1 / d U) / (-d E_2to1(0) / d U) = (2 cos^2(mu) sin^2(k) + sin^2(mu)) / (sin(mu) * sqrt(cos^2(mu) sin^2(k) + sin^2(mu))) * (cos E(0)/cos E(k))
            num_21 = (2.0 * (math.cos(mu_val) ** 2) * (math.sin(k_sol) ** 2) + (math.sin(mu_val) ** 2)) / (math.sin(E_k) * math.cos(E_k))
            den_21 = (math.sin(mu_val) ** 2) / (math.sin(E_rest) * math.cos(E_rest))
            ratio_2to1 = num_21 / den_21

            rows_v.append({
                "v_target": v_target,
                "k_sol": round(k_sol, 6),
                "v_actual": round(v_actual, 6),
                "v_over_c0": round(v_rel, 6),
                "src_bare_ratio": round(ratio_bare, 6),
                "E_ratio": round(E_k / E_rest, 6),
                "gamma_rel": round(gamma_v, 6),
                "rel_active_1pv2": round(act_v, 6),
                "src_2to1_split_ratio": round(ratio_2to1, 6),
            })
            print(
                f"  [{label} v={v_target:.1f} (v/c0={v_rel:.3f})] bare_src={ratio_bare:.5f} | "
                f"E/E0={E_k/E_rest:.5f} | gamma={gamma_v:.5f} | (1+v^2)gam={act_v:.5f} | 2:1_split={ratio_2to1:.5f}"
            )
        return rows_v

    vel_mu02 = build_velocity_table(0.20, "mu=0.20")
    # Also lightlike limit mu -> 0 (mu = 0.02, fixed E_0): check ratio src_lightlike(k=0.5) / E_lightlike(k=0.5)
    # Wait: at mu=0.02, k=0.5 -> v/c0 = 0.9992!
    def check_lightlike(mu_ll, k_ll):
        cE0 = math.cos(mu_ll) * math.cos(k_ll)
        sE0 = math.sqrt(max(0.0, 1.0 - cE0 * cE0))
        E_k = math.asin(ct0 * sE0)
        E_0 = math.asin(ct0 * math.sin(mu_ll))
        src_bare_k = math.tan(E_k)
        src_bare_0 = math.tan(E_0)
        src_21_k = ct0 * ct0 * (2.0 * (math.cos(mu_ll)**2) * (math.sin(k_ll)**2) + math.sin(mu_ll)**2) / (math.sin(E_k) * math.cos(E_k))
        src_21_0 = ct0 * ct0 * (math.sin(mu_ll)**2) / (math.sin(E_0) * math.cos(E_0))
        # Normalized to E_k / E_0:
        return {
            "mu": mu_ll,
            "k": k_ll,
            "E_ratio": round(E_k / E_0, 4),
            "bare_src_over_E_ratio": round((src_bare_k / src_bare_0) / (E_k / E_0), 4),
            "split21_src_over_E_ratio": round((src_21_k / src_21_0) / (E_k / E_0), 4),
            "bare_src_nonzero_at_mu0": round(math.tan(math.asin(ct0 * math.sin(k_ll))), 6),
        }

    ll_check = check_lightlike(0.02, 0.5)
    print(f"  [Lightlike mu=0.02, k=0.5] E_k/E_0={ll_check['E_ratio']}, bare/E={ll_check['bare_src_over_E_ratio']}, 2:1/E={ll_check['split21_src_over_E_ratio']}, bare_at_mu0={ll_check['bare_src_nonzero_at_mu0']}")

    return {
        "timing_s": round(time.time() - t0, 3),
        "momentum_1d": {
            "max_norm_err": res_mom["max_norm_err"],
            "max_wave_tele_err": res_mom["max_wave_tele_err"],
            "max_abs_dP_body": max_dPb,
            "max_abs_dP_field": max_dPf,
            "max_step_res_K": max_step_res_K,
            "rel_step_res_K": rel_step_res_K,
            "max_step_res_sin": max_step_res_sin,
            "cumul_P_drift_1_to_T": abs(p_tot_end - p_tot_0),
        },
        "two_body_1d": two_1d,
        "two_body_3d_a3": {
            "grid": [Nx3, Ny3, Nz3],
            "N_fcc": N_fcc,
            "T_matter": 2,
            "n_field_sub": n_sub3,
            "mu": round(mu3, 6),
            "th0": th0_3,
            "k_stub": k_stub3,
            "g_couple": g_3d,
            "max_norm_err": max_nerr_3d,
            "max_com_err": max_com_3d,
            "rows": rows_3d_out,
            "fitted_p3": round(p3_force, 6),
            "fit_r2": round(r2_3d_f, 6),
        },
        "two_body_8d_force_slope": {
            "Rs": Rs_8d,
            "forces": f8_vals,
            "fitted_p8": round(p8_force, 6),
            "fit_r2": round(r2_8d_f, 6),
        },
        "velocity_dependence": {
            "mu020_rows": vel_mu02,
            "lightlike_mu002": ll_check,
        },
    }


def main():
    t_start = time.time()
    print("=== Run 1584: Wave 24 / Phase 2D / Pre-Registered Trial #12 ===")
    print(OPEN_DEBT_1)

    alg_12a = build_12a_algebra()
    disp_12a = test_12a_dispersion(alg_12a)
    att1d_12a = test_12a_1d_attraction(alg_12a)
    bend2d_12a = test_12a_2d_bending()
    res_12b = run_part_12b()
    res_12c = run_part_12c(alg_12a)

    # Strip large integer matrix lists from JSON output (keep exact verification summary)
    alg_summary = {k: v for k, v in alg_12a.items() if k != "matrices"}

    total_s = round(time.time() - t_start, 3)
    out = {
        "trial": 12,
        "wave": "24",
        "phase": "2D",
        "open_debt_1": OPEN_DEBT_1,
        "total_runtime_s": total_s,
        "part_12a": {
            "algebra": alg_summary,
            "dispersion": disp_12a,
            "attraction_1d": att1d_12a,
            "bending_shapiro_2d": bend2d_12a,
        },
        "part_12b": res_12b,
        "part_12c": res_12c,
    }
    out_path = os.path.join(os.path.dirname(os.path.abspath(__file__)), "results.json")
    with open(out_path, "w") as f:
        json.dump(out, f, indent=2)
    print(f"\n[DONE] Saved {out_path} in {total_s:.3f}s")


if __name__ == "__main__":
    main()

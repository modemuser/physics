"""Run 1586 (Wave 25B / Phase 2E, Pre-Registered Trial #14):
Strong-Field U -> 1 Horizon / Tick-Freeze, Strictly Local Nonlinear Self-Slowing
Householder Stub, and Causal Outgoing Radiation & Multipole / Polarization Audit
on Clean-Crystal 16D Cl(8), 3D A_3 (z = 12), and 8D Q(E_8) (z = 240).

100% PURE CLEAN CRYSTAL ONLY: tower/ and clean-crystal sims/run1512 only.
Pure Python 3.9 stdlib only (int, Fraction, math, cmath, random, json).
ZERO comparisons with measured physical constants. ZERO long dashes anywhere.
All physics labels (horizon, redshift, nonlinear gravity, gravitational wave,
quadrupole, spin-2, polarization) are shape, not a result.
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

from tower import e8, wires  # noqa: E402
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
# Pure-Python linear algebra, Bessel, fitting, and clean-crystal helpers
# ---------------------------------------------------------------------------
def mat_add_int(A, B):
    return [[a + b for a, b in zip(ra, rb)] for ra, rb in zip(A, B)]


def mat_sub_int(A, B):
    return [[a - b for a, b in zip(ra, rb)] for ra, rb in zip(A, B)]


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
                t = (
                    (1.0 / (tau + math.sqrt(1.0 + tau * tau)))
                    if tau >= 0.0
                    else (-1.0 / (-tau + math.sqrt(1.0 + tau * tau)))
                )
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


def make_perm_op(M):
    n = len(M)
    perm = [0] * n
    sgn = [0] * n
    for i in range(n):
        nz = [(j, M[i][j]) for j in range(n) if M[i][j] != 0]
        assert len(nz) == 1 and abs(nz[0][1]) == 1
        perm[i] = nz[0][0]
        sgn[i] = nz[0][1]
    return perm, sgn


def solve_linear_system(A_in, b_in):
    """Exact Gaussian elimination with partial pivoting for small dense systems."""
    n = len(b_in)
    A = [row[:] for row in A_in]
    b = b_in[:]
    for col in range(n):
        piv = max(range(col, n), key=lambda r: abs(A[r][col]))
        if abs(A[piv][col]) < 1e-14:
            return [0.0] * n
        A[col], A[piv] = A[piv], A[col]
        b[col], b[piv] = b[piv], b[col]
        inv_p = 1.0 / A[col][col]
        for r in range(col + 1, n):
            fac = A[r][col] * inv_p
            if fac != 0.0:
                for k in range(col, n):
                    A[r][k] -= fac * A[col][k]
                b[r] -= fac * b[col]
    x = [0.0] * n
    for r in range(n - 1, -1, -1):
        s = b[r] - sum(A[r][k] * x[k] for k in range(r + 1, n))
        x[r] = s / A[r][r]
    return x


def bessel_j_list(n_max, x):
    """Miller downward recurrence returning [J_0(x), ..., J_{n_max}(x)]."""
    if x == 0.0:
        return [1.0 if n == 0 else 0.0 for n in range(n_max + 1)]
    if abs(x) < 1e-11:
        return [((0.5 * x) ** n) / math.factorial(n) for n in range(n_max + 1)]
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


def build_clean_crystal_algebra():
    """Construct clean-crystal 16D 3+5 PF16-graded, 16D 100% REAL, and 32D dwell operators."""
    ctx16 = build_basis_B_and_U1_to_8()
    hatT_16 = [sp_to_mat(ctx16["rho_B_q_root"][e8.node(i)]) for i in range(8)]
    I16 = mat_eye(16)
    negI16 = mat_neg(I16)
    PF16 = [[1 if (i == j and i < 8) else (-1 if i == j else 0) for j in range(16)] for i in range(16)]

    def eval_w(wd):
        M = I16
        for k in wd:
            M = mat_mul(M, hatT_16[k])
        return M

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
    gammas = [eval_w(w) for w in gamma_words]

    # 16D 3+5 PF16-graded basis (Trial #11 / #12)
    cl3_words = [[0, 3, 4, 5], [0, 3, 1, 5, 7], [0, 3, 4, 6, 5]]
    cl5_words = [[0, 1], [0, 0, 0, 3], [1, 2], [1, 2, 0], [0, 4, 3]]
    cl3 = [eval_w(w) for w in cl3_words]
    cl5 = [eval_w(w) for w in cl5_words]
    M_3p5 = cl5[0]
    G_dwell_3p5 = mat_mul(cl5[1], mat_mul(cl5[2], cl5[3]))
    P_3p5 = mat_mul(cl3[0], mat_mul(cl3[1], mat_mul(cl3[2], mat_mul(cl5[0], cl5[4]))))

    # 16D 100% REAL orthogonal triplet (Trial #12)
    M_real = mat_mul(gammas[3], mat_mul(gammas[4], gammas[5]))
    G_dwell_real = mat_mul(gammas[3], mat_mul(gammas[4], gammas[6]))
    P_real = mat_mul(gammas[0], mat_mul(gammas[1], mat_mul(gammas[2], mat_mul(gammas[5], gammas[7]))))

    # 32D (16D x R^2) for 8D Q(E_8)
    I2 = [[1, 0], [0, 1]]
    sx = [[0, 1], [1, 0]]
    J2 = [[0, -1], [1, 0]]
    gammas32 = [kron_int(G, I2) for G in gammas]
    M32 = kron_int(PF16, sx)
    G_dwell32 = kron_int(PF16, J2)
    P32 = kron_int(I16, sx)

    def anti_err(A, B):
        return max_abs_int(mat_add_int(mat_mul(A, B), mat_mul(B, A)))

    def comm_err(A, B):
        return max_abs_int(mat_sub_int(mat_mul(A, B), mat_mul(B, A)))

    err_alg = max(
        max_abs_int(mat_add_int(mat_T(G_dwell_3p5), G_dwell_3p5)),
        max_abs_int(mat_sub_int(mat_mul(G_dwell_3p5, G_dwell_3p5), negI16)),
        *(anti_err(G_dwell_3p5, g) for g in cl3 + [M_3p5]),
        max_abs_int(mat_add_int(mat_T(G_dwell_real), G_dwell_real)),
        max_abs_int(mat_sub_int(mat_mul(G_dwell_real, G_dwell_real), negI16)),
        *(anti_err(G_dwell_real, g) for g in gammas[:3] + [M_real]),
        comm_err(P_3p5, cl3[0]),
        comm_err(P_3p5, M_3p5),
        anti_err(P_3p5, G_dwell_3p5),
        comm_err(P_real, gammas[0]),
        comm_err(P_real, M_real),
        anti_err(P_real, G_dwell_real),
    )
    assert err_alg == 0

    return {
        "I16": I16,
        "PF16": PF16,
        "gammas": gammas,
        "cl3_3p5": cl3,
        "M_3p5": M_3p5,
        "G_dwell_3p5": G_dwell_3p5,
        "P_3p5": P_3p5,
        "M_real": M_real,
        "G_dwell_real": G_dwell_real,
        "P_real": P_real,
        "gammas32": gammas32,
        "M32": M32,
        "G_dwell32": G_dwell32,
        "P32": P32,
        "err_alg": err_alg,
    }


def build_crystal_graph(kind, L):
    if kind == "A3":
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
    elif kind == "E8":
        roots = e8.ROOTS
        opp = [e8.INDEX[e8.neg(r)] for r in roots]
        powL = [L ** (7 - m) for m in range(8)]
        N = L ** 8
        roots_mod = [[r[m] % L for m in range(8)] for r in roots]
        nbrs = [[0] * 240 for _ in range(N)]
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
    raise ValueError(kind)


# ---------------------------------------------------------------------------
# PART 14a: Strong-Field U -> 1 Horizon, Tick-Freeze, & Unitary Trapping
# ---------------------------------------------------------------------------
def run_part_14a(mats):
    print("\n=== PART (14a): Strong-Field U -> 1 Horizon, Tick-Freeze, & Unitary Trapping ===")
    t0 = time.time()

    # 14a.1 Exact Bloch local group speed v_loc(U) vs cos(theta) = max(0, 1 - U) and W_split(pi/2) == I
    def cmat_comb(d, c_val, terms):
        out = [[complex(c_val if i == j else 0.0, 0.0) for j in range(d)] for i in range(d)]
        for coeff, M in terms:
            for i in range(d):
                rm = M[i]
                ro = out[i]
                for j in range(d):
                    if rm[j] != 0:
                        ro[j] += coeff * rm[j]
        return out

    def W_split_mat(d, g_list, M_op, G_op, k_vec, mu, th, is_real):
        s_norm = math.sqrt(sum(x * x for x in k_vec))
        if s_norm < 1e-15:
            Sm = cmat_comb(d, 1.0, [])
        else:
            cs, ss = math.cos(s_norm), math.sin(s_norm)
            Sm = cmat_comb(d, cs, [(-1j * ss * k_vec[a] / s_norm, g_list[a]) for a in range(len(g_list))])
        cm2, sm2 = math.cos(0.5 * mu), math.sin(0.5 * mu)
        Fh = cmat_comb(d, cm2, [(sm2 if is_real else (-1j * sm2), M_op)])
        U0 = cmat_mul(Fh, cmat_mul(Sm, Fh))
        ct, st = math.cos(th), math.sin(th)
        Dp = cmat_comb(d, ct, [(st, G_op)])
        Dm = cmat_comb(d, ct, [(-st, G_op)])
        return cmat_mul(Dm, cmat_mul(U0, cmat_mul(Dp, U0))), U0

    # Check exact W_split(theta = pi/2) == I across all sectors at arbitrary k, mu
    horizon_id_err = {}
    for label, d, gs, Mop, Gop, is_r, kv in [
        ("1D_16D_3plus5", 16, [mats["cl3_3p5"][0]], mats["M_3p5"], mats["G_dwell_3p5"], False, [0.43]),
        ("1D_16D_real", 16, [mats["gammas"][0]], mats["M_real"], mats["G_dwell_real"], True, [0.43]),
        ("3D_A3_16D_3plus5", 16, mats["cl3_3p5"], mats["M_3p5"], mats["G_dwell_3p5"], False, [0.27, -0.19, 0.31]),
        ("8D_QE8_32D", 32, mats["gammas32"], mats["M32"], mats["G_dwell32"], False, [0.1, -0.2, 0.05, 0.12, -0.08, 0.14, 0.03, -0.11]),
    ]:
        W_hz, _ = W_split_mat(d, gs, Mop, Gop, kv, 0.37, 0.5 * math.pi, is_r)
        err_I = max(abs(W_hz[i][j] - (1.0 if i == j else 0.0)) for i in range(d) for j in range(d))
        horizon_id_err[label] = err_I

    # Uniform-background group speed v_loc(U) for U in {0.0, 0.1, 0.3, 0.6, 0.85, 0.95, 0.99, 1.00}
    U_sweep = [0.0, 0.1, 0.3, 0.6, 0.85, 0.95, 0.99, 1.00]
    vloc_table = []
    dk = 1e-4
    for U_val in U_sweep:
        ct = max(0.0, 1.0 - U_val)
        th = math.acos(ct)
        row = {"U": U_val, "cos_theta": ct}
        for tag, d, gs, Mop, Gop, is_r, mu_v, k0_v in [
            ("3p5_mu0", 16, [mats["cl3_3p5"][0]], mats["M_3p5"], mats["G_dwell_3p5"], False, 0.0, 0.05),
            ("3p5_mu025", 16, [mats["cl3_3p5"][0]], mats["M_3p5"], mats["G_dwell_3p5"], False, 0.25, 0.15),
            ("real_mu025", 16, [mats["gammas"][0]], mats["M_real"], mats["G_dwell_real"], True, 0.25, 0.15),
        ]:
            def get_E(kv):
                W, _ = W_split_mat(d, gs, Mop, Gop, [kv], mu_v, th, is_r)
                # Trace / Hermitian cos(E) and sin(E)
                Hs = [[(W[i][j] - W[j][i].conjugate()) / 2j for j in range(d)] for i in range(d)]
                Hc = [[0.5 * (W[i][j] + W[j][i].conjugate()) for j in range(d)] for i in range(d)]
                ec = max(jacobi_herm_eigs(Hc))  # smallest positive E has largest cos(E)
                es_pos = [abs(x) for x in jacobi_herm_eigs(Hs)]
                # Exact E in [0, pi]: acos(ec)
                return math.acos(max(-1.0, min(1.0, ec)))
            E1 = get_E(k0_v)
            E2 = get_E(k0_v + dk)
            v_loc = (E2 - E1) / dk
            if U_val == 0.0:
                row[f"v_{tag}"] = round(v_loc, 8)
            else:
                row[f"v_{tag}"] = round(v_loc, 8)
        vloc_table.append(row)

    v0_3p5_mu0 = vloc_table[0]["v_3p5_mu0"]
    v0_3p5_mu025 = vloc_table[0]["v_3p5_mu025"]
    v0_real_mu025 = vloc_table[0]["v_real_mu025"]
    for row in vloc_table:
        row["ratio_3p5_mu0"] = round(row["v_3p5_mu0"] / v0_3p5_mu0, 6)
        row["ratio_3p5_mu025"] = round(row["v_3p5_mu025"] / v0_3p5_mu025, 6)
        row["ratio_real_mu025"] = round(row["v_real_mu025"] / v0_real_mu025, 6)
    print(f"  [14a.1] W_split(pi/2)==I max err = {max(horizon_id_err.values()):.2e}")
    print(f"  [14a.1] v_loc/v_0 at U=(0.6, 0.99, 1.0): mu=0 -> ({vloc_table[3]['ratio_3p5_mu0']}, {vloc_table[6]['ratio_3p5_mu0']}, {vloc_table[7]['ratio_3p5_mu0']})")

    # 14a.2 Build fast 1D stepper for both 16D 3+5 PF16-graded and 16D 100% REAL
    def make_1d_ops(sector):
        if sector == "3plus5":
            G0 = mats["cl3_3p5"][0]
            Mop = mats["M_3p5"]
            Gdw = mats["G_dwell_3p5"]
            Pop = mats["P_3p5"]
            is_real = False
        else:
            G0 = mats["gammas"][0]
            Mop = mats["M_real"]
            Gdw = mats["G_dwell_real"]
            Pop = mats["P_real"]
            is_real = True
        return {
            "G0_mat": G0,
            "M_mat": Mop,
            "Gdw_mat": Gdw,
            "P_mat": Pop,
            "G0": make_perm_op(G0),
            "M": make_perm_op(Mop),
            "Gdw": make_perm_op(Gdw),
            "P": make_perm_op(Pop),
            "is_real": is_real,
        }

    op_3p5 = make_1d_ops("3plus5")
    op_real = make_1d_ops("real")

    def find_spinor_1d(ops, k0, mu, right_mover=True):
        G0mat = ops["G0_mat"]
        Mmat = ops["M_mat"]
        is_r = ops["is_real"]
        if mu == 0.0:
            # Exact +1 eigenvector of Gamma_0 (purely real!)
            for i in range(16):
                v = [1.0 if j == i else 0.0 for j in range(16)]
                gv = [sum(G0mat[r][c] * v[c] for c in range(16)) for r in range(16)]
                sgn = 1.0 if right_mover else -1.0
                cand = [0.5 * (v[r] + sgn * gv[r]) for r in range(16)]
                nrm = math.sqrt(sum(x * x for x in cand))
                if nrm > 0.5:
                    return [complex(x / nrm, 0.0) for x in cand]
        cm2, sm2 = math.cos(0.5 * mu), math.sin(0.5 * mu)
        Fh = cmat_comb(16, cm2, [(sm2 if is_r else (-1j * sm2), Mmat)])
        Sm = cmat_comb(16, math.cos(k0), [(-1j * math.sin(k0), G0mat)])
        U0m = cmat_mul(Fh, cmat_mul(Sm, Fh))
        cos_E0 = math.cos(mu) * math.cos(k0)
        E0 = math.acos(max(-1.0, min(1.0, cos_E0)))
        lam_t = cmath.exp(-1j * E0)
        lam_other = lam_t.conjugate()
        Proj = [[U0m[i][j] - (lam_other if i == j else 0j) for j in range(16)] for i in range(16)]
        for col in range(16):
            v = [Proj[r][col] for r in range(16)]
            nrm = math.sqrt(sum(abs(z) ** 2 for z in v))
            if nrm > 1e-8:
                v = [z / nrm for z in v]
                wv = [sum(U0m[i][j] * v[j] for j in range(16)) for i in range(16)]
                if math.sqrt(sum(abs(wv[i] - lam_t * v[i]) ** 2 for i in range(16))) < 1e-10:
                    return v
        raise RuntimeError("1D spinor not found")

    def run_1d_walk(ops, N, psi_init, U_grid, mu, T, scheme="W_split"):
        pG, sG = ops["G0"]
        pM, sM = ops["M"]
        pD, sD = ops["Gdw"]
        pP, sP = ops["P"]
        is_r = ops["is_real"]
        cm2, sm2 = math.cos(0.5 * mu), math.sin(0.5 * mu)
        m_c = sm2 if is_r else (-1j * sm2)

        ct_arr = [max(0.0, min(1.0, 1.0 - u)) for u in U_grid]
        st_arr = [math.sqrt(max(0.0, 1.0 - c * c)) for c in ct_arr]

        zero_v = [0j] * 16

        def apply_U0(p_arr):
            if mu != 0.0:
                tmp = [
                    ([cm2 * v[r] + m_c * sM[r] * v[pM[r]] for r in range(16)] if any(v) else zero_v)
                    for v in p_arr
                ]
            else:
                tmp = p_arr
            pp = [([0.5 * (v[r] + sG[r] * v[pG[r]]) for r in range(16)] if any(v) else zero_v) for v in tmp]
            pm = [([0.5 * (v[r] - sG[r] * v[pG[r]]) for r in range(16)] if any(v) else zero_v) for v in tmp]
            sh = []
            for x in range(N):
                vp = pp[(x - 1) % N]
                vm = pm[(x + 1) % N]
                if vp is zero_v and vm is zero_v:
                    sh.append(zero_v)
                else:
                    sh.append([vp[r] + vm[r] for r in range(16)])
            if mu != 0.0:
                return [
                    ([cm2 * v[r] + m_c * sM[r] * v[pM[r]] for r in range(16)] if any(v) else zero_v)
                    for v in sh
                ]
            return sh

        def apply_D(p_arr, sgn):
            out = [None] * N
            for x in range(N):
                v = p_arr[x]
                st = sgn * st_arr[x]
                if st == 0.0 or not any(v):
                    out[x] = v
                else:
                    ct = ct_arr[x]
                    out[x] = [ct * v[r] + st * sD[r] * v[pD[r]] for r in range(16)]
            return out

        psi = [v[:] for v in psi_init]
        max_nerr = 0.0
        max_imag = 0.0
        hist = []
        for t in range(T + 1):
            rho = [sum(z.real * z.real + z.imag * z.imag for z in v) for v in psi]
            tot = sum(rho)
            max_nerr = max(max_nerr, abs(tot - 1.0))
            if is_r:
                mi = max(abs(z.imag) for v in psi for z in v)
                if mi > max_imag:
                    max_imag = mi
            hist.append(rho)
            if t == T:
                break
            if scheme == "W_split":
                psi = apply_U0(psi)
                psi = apply_D(psi, +1.0)
                psi = apply_U0(psi)
                psi = apply_D(psi, -1.0)
            elif scheme == "W_single":
                psi = apply_U0(psi)
                psi = apply_D(psi, +1.0)
                psi = [[sP[r] * v[pP[r]] for r in range(16)] for v in psi]
        return psi, hist, max_nerr, max_imag

    # 14a.2 Strict interior horizon freeze test (1D and 3D A_3)
    freeze_1d = []
    N_fz = 80
    xc_fz = 40
    U_fz = [1.2 if abs(x - xc_fz) <= 6 else 0.0 for x in range(N_fz)]
    for label, ops, k0, mu, scheme in [
        ("1D_3plus5_Wsplit_mu025", op_3p5, 0.4, 0.25, "W_split"),
        ("1D_3plus5_Wsplit_mu0", op_3p5, 0.4, 0.0, "W_split"),
        ("1D_real_Wsplit_mu025", op_real, 0.4, 0.25, "W_split"),
        ("1D_real_Wsplit_mu0", op_real, 0.0, 0.0, "W_split"),
        ("1D_3plus5_Wsingle_mu025", op_3p5, 0.4, 0.25, "W_single"),
    ]:
        sp = find_spinor_1d(ops, k0, mu)
        psi0 = [[0j] * 16 for _ in range(N_fz)]
        norm2 = 0.0
        for x in range(N_fz):
            if abs(x - xc_fz) <= 4:  # Strictly inside horizon [xc-6, xc+6] with margin!
                dx = x - xc_fz
                env = math.exp(-(dx * dx) / (2.0 * 1.6 * 1.6))
                ph = cmath.exp(1j * k0 * dx) * env
                vec = [complex((ph * s).real, 0.0) if ops["is_real"] else (ph * s) for s in sp]
                psi0[x] = vec
                norm2 += sum(abs(z) ** 2 for z in vec)
        invn = 1.0 / math.sqrt(norm2)
        psi0 = [[z * invn for z in v] for v in psi0]
        psi_end, hist, nerr, mimag = run_1d_walk(ops, N_fz, psi0, U_fz, mu, 40, scheme=scheme)
        max_esc = max(sum(rho[x] for x in range(N_fz) if abs(x - xc_fz) > 6) for rho in hist)
        max_psi_diff = max(abs(psi_end[x][r] - psi0[x][r]) for x in range(N_fz) for r in range(16))
        freeze_1d.append({
            "label": label,
            "max_norm_err": nerr,
            "max_imag": mimag,
            "max_P_escape": max_esc,
            "psi_diff_at_T40": max_psi_diff,
        })
        print(f"  [14a.2 Freeze {label:25s}] norm_err={nerr:.2e}, max_P_escape={max_esc:.2e}, |psi(40)-psi(0)|={max_psi_diff:.2e}")

    # 3D A_3 FCC interior horizon freeze test (22 x 22 x 22 FCC, U=1.2 inside |x|_inf <= 7, packet inside |x|_inf <= 2)
    L3f = 22
    h3f = L3f // 2
    N3f, _, nbrs3f, _, roots3f, sites3f = build_crystal_graph("A3", L3f)
    a3_pos = [r for r in roots3f if r[0] > 0 or (r[0] == 0 and (r[1] > 0 or (r[1] == 0 and r[2] > 0)))]
    a3_pos_idx = [roots3f.index(r) for r in a3_pos]
    a3_neg_idx = [roots3f.index(tuple(-c for c in r)) for r in a3_pos]
    pos_nbr3f = [[nbrs3f[x][a3_pos_idx[a]] for x in range(N3f)] for a in range(6)]
    neg_nbr3f = [[nbrs3f[x][a3_neg_idx[a]] for x in range(N3f)] for a in range(6)]
    root_pairs3f = [[(k, r[k]) for k in range(3) if r[k] != 0] for r in a3_pos]
    pcl3 = [make_perm_op(c)[0] for c in mats["cl3_3p5"]]
    scl3 = [make_perm_op(c)[1] for c in mats["cl3_3p5"]]
    pM35, sM35 = make_perm_op(mats["M_3p5"])
    pD35, sD35 = make_perm_op(mats["G_dwell_3p5"])

    def evolve_3d_a3(N_f, pn_list, nn_list, sites_f, h_off, U_arr, rb0, ib0, mu_val, T_steps, palindromic=True):
        cm2, sm2 = math.cos(0.5 * mu_val), math.sin(0.5 * mu_val)
        ct_arr = [max(0.0, min(1.0, 1.0 - u)) for u in U_arr]
        st_arr = [math.sqrt(max(0.0, 1.0 - c * c)) for c in ct_arr]

        def Fh(ra, ia):
            if mu_val == 0.0:
                return
            for x in range(N_f):
                rx, ix = ra[x], ia[x]
                if not any(rx) and not any(ix):
                    continue
                ra[x] = [cm2 * rx[q] + sm2 * sM35[q] * ix[pM35[q]] for q in range(16)]
                ia[x] = [cm2 * ix[q] - sm2 * sM35[q] * rx[pM35[q]] for q in range(16)]

        def U0_3d(ra, ia, reverse_order=False):
            Fh(ra, ia)
            order = (5, 4, 3, 2, 1, 0) if reverse_order else (0, 1, 2, 3, 4, 5)
            for a in order:
                (k1, sg1), (k2, sg2) = root_pairs3f[a]
                p1, sc1 = pcl3[k1], scl3[k1]
                p2, sc2 = pcl3[k2], scl3[k2]
                pn, nn = pn_list[a], nn_list[a]
                nrb = [[0.0] * 16 for _ in range(N_f)]
                nib = [[0.0] * 16 for _ in range(N_f)]
                f1, f2 = sg1 * INV_SQRT2, sg2 * INV_SQRT2
                for x in range(N_f):
                    rx, ix = ra[x], ia[x]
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
                ra, ia = nrb, nib
            Fh(ra, ia)
            return ra, ia

        def D_3d(ra, ia, sgn):
            for x in range(N_f):
                st = sgn * st_arr[x]
                if st == 0.0:
                    continue
                rx, ix = ra[x], ia[x]
                if not any(rx) and not any(ix):
                    continue
                ct = ct_arr[x]
                ra[x] = [ct * rx[q] + st * sD35[q] * rx[pD35[q]] for q in range(16)]
                ia[x] = [ct * ix[q] + st * sD35[q] * ix[pD35[q]] for q in range(16)]

        max_nerr = 0.0
        rb = [row[:] for row in rb0]
        ib = [row[:] for row in ib0]
        snaps = []
        for t in range(T_steps + 1):
            rho = [sum(v * v for v in rb[x]) + sum(v * v for v in ib[x]) for x in range(N_f)]
            tot = sum(rho)
            max_nerr = max(max_nerr, abs(tot - 1.0))
            snaps.append(rho)
            if t == T_steps:
                break
            rb, ib = U0_3d(rb, ib, reverse_order=False)
            D_3d(rb, ib, +1.0)
            rb, ib = U0_3d(rb, ib, reverse_order=palindromic)
            D_3d(rb, ib, -1.0)
        return rb, ib, snaps, max_nerr

    U3_fz = [
        1.2 if max(abs(sx - h3f), abs(sy - h3f), abs(sz - h3f)) <= 7 else 0.0
        for sx, sy, sz in sites3f
    ]
    sp3 = find_spinor_1d(op_3p5, 0.2, 0.25)
    rb3_0 = [[0.0] * 16 for _ in range(N3f)]
    ib3_0 = [[0.0] * 16 for _ in range(N3f)]
    nrm3 = 0.0
    for idx, (sx, sy, sz) in enumerate(sites3f):
        dx, dy, dz = sx - h3f, sy - h3f, sz - h3f
        if max(abs(dx), abs(dy), abs(dz)) <= 2:
            env = math.exp(-(dx * dx + dy * dy + dz * dz) / 4.0)
            for q in range(16):
                rb3_0[idx][q] = env * sp3[q].real
                ib3_0[idx][q] = env * sp3[q].imag
            nrm3 += sum(rb3_0[idx][q] ** 2 + ib3_0[idx][q] ** 2 for q in range(16))
    inv3 = 1.0 / math.sqrt(nrm3)
    for idx in range(N3f):
        for q in range(16):
            rb3_0[idx][q] *= inv3
            ib3_0[idx][q] *= inv3
    # Palindromic U0_rev D(+th) U0_fwd freezes identically; non-palindromic U0_fwd D(+th) U0_fwd leaks via [Sr(a), Sr(b)] != 0
    rb3_end, ib3_end, snaps3_fz, nerr3_fz = evolve_3d_a3(N3f, pos_nbr3f, neg_nbr3f, sites3f, h3f, U3_fz, rb3_0, ib3_0, 0.25, 8, palindromic=True)
    esc3_max = max(
        sum(rho[idx] for idx, (sx, sy, sz) in enumerate(sites3f) if max(abs(sx - h3f), abs(sy - h3f), abs(sz - h3f)) > 7)
        for rho in snaps3_fz
    )
    psi3_diff = max(
        max(abs(rb3_end[x][q] - rb3_0[x][q]), abs(ib3_end[x][q] - ib3_0[x][q]))
        for x in range(N3f)
        for q in range(16)
    )
    _, _, snaps3_seq, nerr3_seq = evolve_3d_a3(N3f, pos_nbr3f, neg_nbr3f, sites3f, h3f, U3_fz, rb3_0, ib3_0, 0.25, 8, palindromic=False)
    esc3_seq_max = max(
        sum(rho[idx] for idx, (sx, sy, sz) in enumerate(sites3f) if max(abs(sx - h3f), abs(sy - h3f), abs(sz - h3f)) > 7)
        for rho in snaps3_seq
    )
    freeze_3d = {
        "grid": [L3f, L3f, L3f],
        "N_fcc": N3f,
        "T": 8,
        "palindromic_norm_err": nerr3_fz,
        "palindromic_max_P_escape": esc3_max,
        "palindromic_psi_diff_at_T8": psi3_diff,
        "non_palindromic_seq_max_P_escape": round(esc3_seq_max, 6),
    }
    print(f"  [14a.2 Freeze 3D_A3_Wsplit] palindromic esc={esc3_max:.2e}, |dpsi|={psi3_diff:.2e} | non-palindromic seq esc={esc3_seq_max:.4f}")

    # 14a.3 Smooth strong-well scattering sweep across U_max in {0.1, 0.3, 0.6, 0.85, 0.95, 0.99, 1.00, 1.25}
    N_sc = 280
    x0_sc = 115
    xw_sc = 165
    R_sc = 8.0
    trap_lo, trap_hi = xw_sc - 16, xw_sc + 16
    Umax_list_full = [0.1, 0.3, 0.6, 0.85, 0.95, 0.99, 1.00, 1.25]
    Umax_list_7 = [0.1, 0.3, 0.6, 0.85, 0.95, 0.99, 1.00]

    def build_well(kind, U_max):
        out = [0.0] * N_sc
        for x in range(N_sc):
            dx = x - xw_sc
            if kind == "lorentz":
                out[x] = U_max / (1.0 + (dx / R_sc) ** 2)
            elif kind == "3D":
                a = 4.0
                out[x] = U_max * a / math.sqrt(dx * dx + a * a)
            elif kind == "8D":
                a = 6.0
                out[x] = U_max * (a ** 6) / ((dx * dx + a * a) ** 3)
        return out

    def make_init_1d(ops, k0, mu, sig):
        sp = find_spinor_1d(ops, k0, mu)
        psi = []
        norm2 = 0.0
        for x in range(N_sc):
            dx = x - x0_sc
            env = math.exp(-(dx * dx) / (4.0 * sig * sig))
            ph = cmath.exp(1j * k0 * dx) * env
            vec = [complex((ph * s).real, 0.0) if ops["is_real"] else (ph * s) for s in sp]
            norm2 += sum(abs(z) ** 2 for z in vec)
            psi.append(vec)
        invn = 1.0 / math.sqrt(norm2)
        return [[z * invn for z in v] for v in psi]

    def scatter_suite(label, ops, k0, mu, sig, T_run, well_kind, u_list):
        psi0 = make_init_1d(ops, k0, mu, sig)
        _, hist_free, _, _ = run_1d_walk(ops, N_sc, psi0, [0.0] * N_sc, mu, T_run, "W_split")
        free_peak = max(hist_free[-1])
        U_turn = 1.0 - math.sqrt(max(0.0, 1.0 - (math.cos(mu) * math.cos(k0)) ** 2))
        rows = []
        for um in u_list:
            Ug = build_well(well_kind, um)
            _, hist, nerr, mimag = run_1d_walk(ops, N_sc, psi0, Ug, mu, T_run, "W_split")
            rho = hist[-1]
            R_prob = sum(rho[x] for x in range(trap_lo))
            P_trap = sum(rho[x] for x in range(trap_lo, trap_hi + 1))
            T_prob = sum(rho[x] for x in range(trap_hi + 1, N_sc))
            mx = sum(x * rho[x] for x in range(N_sc))
            peak_x = max(range(N_sc), key=lambda x: rho[x])
            peak_ratio = rho[peak_x] / free_peak
            p_trap_mid = sum(hist[T_run // 2][x] for x in range(trap_lo, trap_hi + 1))
            rows.append({
                "U_max": um,
                "max_norm_err": nerr,
                "max_imag": mimag,
                "R_reflect": round(R_prob, 6),
                "P_trap_T": round(P_trap, 6),
                "P_trap_mid": round(p_trap_mid, 6),
                "T_transmit": round(T_prob, 6),
                "mean_x": round(mx, 4),
                "peak_x": peak_x,
                "U_at_peak": round(Ug[peak_x], 4),
                "peak_compression": round(peak_ratio, 4),
            })
        print(f"  [14a.3 {label:28s}] U_turn={U_turn:.4f} | T(U_max): " + ", ".join(f"{r['U_max']}:{r['T_transmit']:.4f}" for r in rows))
        return {"U_turn": round(U_turn, 6), "T_run": T_run, "rows": rows}

    scat = {}
    scat["3plus5_k00_mu0_lorentz"] = scatter_suite("3+5 k=0 mu=0 lorentz", op_3p5, 0.0, 0.0, 8.0, 52, "lorentz", Umax_list_full)
    scat["real_k00_mu0_lorentz"] = scatter_suite("REAL k=0 mu=0 lorentz", op_real, 0.0, 0.0, 8.0, 52, "lorentz", Umax_list_full)
    scat["3plus5_k015_mu0_lorentz"] = scatter_suite("3+5 k=0.15 mu=0 lorentz", op_3p5, 0.15, 0.0, 6.0, 52, "lorentz", Umax_list_full)
    scat["real_k015_mu0_lorentz"] = scatter_suite("REAL k=0.15 mu=0 lorentz", op_real, 0.15, 0.0, 6.0, 52, "lorentz", Umax_list_full)
    scat["3plus5_k04_mu025_lorentz"] = scatter_suite("3+5 k=0.4 mu=0.25 lorentz", op_3p5, 0.4, 0.25, 5.0, 62, "lorentz", Umax_list_full)
    scat["real_k04_mu025_lorentz"] = scatter_suite("REAL k=0.4 mu=0.25 lorentz", op_real, 0.4, 0.25, 5.0, 62, "lorentz", Umax_list_full)
    scat["3plus5_k015_mu0_3Dprof"] = scatter_suite("3+5 k=0.15 mu=0 3D-prof", op_3p5, 0.15, 0.0, 6.0, 52, "3D", Umax_list_7)
    scat["3plus5_k015_mu0_8Dprof"] = scatter_suite("3+5 k=0.15 mu=0 8D-prof", op_3p5, 0.15, 0.0, 6.0, 52, "8D", Umax_list_7)

    # 14a.4 Actual 3D A_3 FCC strong-well incoming packet test (24 x 24 x 24 FCC, palindromic W_split)
    L3s = 24
    h3s = L3s // 2
    N3s, _, nbrs3s, _, roots3s, sites3s = build_crystal_graph("A3", L3s)
    pos_nbr3s = [[nbrs3s[x][a3_pos_idx[a]] for x in range(N3s)] for a in range(6)]
    neg_nbr3s = [[nbrs3s[x][a3_neg_idx[a]] for x in range(N3s)] for a in range(6)]

    # Exact +x moving eigenstate of palindromic U0_rev(kx) * U0_fwd(kx) at kx = 0.20, mu = 0.0
    kx_3s = 0.20
    def make_U0_3d_mat(kx_v, rev=False):
        Umat = [[1.0 + 0j if i == j else 0j for j in range(16)] for i in range(16)]
        order = (5, 4, 3, 2, 1, 0) if rev else (0, 1, 2, 3, 4, 5)
        for a in order:
            (k1, sg1), (k2, sg2) = root_pairs3f[a]
            rx_a = sg1 if k1 == 0 else (sg2 if k2 == 0 else 0)
            Ha = [[0j] * 16 for _ in range(16)]
            C1, C2 = mats["cl3_3p5"][k1], mats["cl3_3p5"][k2]
            for i in range(16):
                for j in range(16):
                    Ha[i][j] = (sg1 * C1[i][j] + sg2 * C2[i][j]) * INV_SQRT2
            ph = kx_v * rx_a
            cs, ss = math.cos(ph), math.sin(ph)
            S_a = [[(cs if i == j else 0j) - 1j * ss * Ha[i][j] for j in range(16)] for i in range(16)]
            Umat = cmat_mul(S_a, Umat)
        return Umat

    W_3s_k = cmat_mul(make_U0_3d_mat(kx_3s, rev=True), make_U0_3d_mat(kx_3s, rev=False))
    # Find eigenvalue of W_3s_k with largest negative slope dE/dkx > 0 (right-mover) via small kx finite diff
    # Note at small kx: W_3s_k = exp(-i 2*kx * 2*sqrt(2) * cl3[0]) + O(kx^2), so +1 eigenstate of cl3[0] moves +x!
    Hs_3s = [[(W_3s_k[i][j] - W_3s_k[j][i].conjugate()) / 2j for j in range(16)] for i in range(16)]
    sp3_m0 = find_spinor_1d(op_3p5, 0.0, 0.0, right_mover=True)
    # Refine spinor via 20 steps of power projection onto dominant eigenspace of (I + e^{+i E_max} W_3s_k)
    eigs_3s = jacobi_herm_eigs(Hs_3s)
    E_3s_t = math.asin(max(-1.0, min(1.0, max(eigs_3s))))
    lam_3s = cmath.exp(-1j * E_3s_t)
    v_3s = sp3_m0[:]
    for _ in range(30):
        wv = [sum(W_3s_k[i][j] * v_3s[j] for j in range(16)) for i in range(16)]
        nv = [v_3s[i] + lam_3s.conjugate() * wv[i] for i in range(16)]
        nrm = math.sqrt(sum(abs(z) ** 2 for z in nv))
        v_3s = [z / nrm for z in nv]

    rb3s_0 = [[0.0] * 16 for _ in range(N3s)]
    ib3s_0 = [[0.0] * 16 for _ in range(N3s)]
    nrm3s = 0.0
    for idx, (sx, sy, sz) in enumerate(sites3s):
        dx, dy, dz = (sx - h3s) + 5.0, sy - h3s, sz - h3s
        env = math.exp(-(dx * dx + dy * dy + dz * dz) / 4.5)
        if env < 1e-8:
            continue
        ph = cmath.exp(1j * kx_3s * dx) * env
        for q in range(16):
            z = ph * v_3s[q]
            rb3s_0[idx][q] = z.real
            ib3s_0[idx][q] = z.imag
        nrm3s += sum(rb3s_0[idx][q] ** 2 + ib3s_0[idx][q] ** 2 for q in range(16))
    inv3s = 1.0 / math.sqrt(nrm3s)
    for idx in range(N3s):
        for q in range(16):
            rb3s_0[idx][q] *= inv3s
            ib3s_0[idx][q] *= inv3s

    rows_3d_strong = []
    for um in (0.0, 0.3, 0.85, 1.00):
        U3_s = [
            um * 1.5 / math.sqrt((sx - h3s + 1.0) ** 2 + (sy - h3s) ** 2 + (sz - h3s) ** 2 + 2.25)
            for sx, sy, sz in sites3s
        ]
        _, _, snaps_s, ne_s = evolve_3d_a3(N3s, pos_nbr3s, neg_nbr3s, sites3s, h3s, U3_s, rb3s_0, ib3s_0, 0.0, 3, palindromic=True)
        rho_end = snaps_s[-1]
        mx_3 = sum((sites3s[idx][0] - h3s) * rho_end[idx] for idx in range(N3s))
        p_behind = sum(rho_end[idx] for idx in range(N3s) if sites3s[idx][0] - h3s < -1.0)
        p_core = sum(rho_end[idx] for idx in range(N3s) if -1.0 <= sites3s[idx][0] - h3s <= 1.0)
        p_past = sum(rho_end[idx] for idx in range(N3s) if sites3s[idx][0] - h3s > 1.0)
        rows_3d_strong.append({
            "U_max": um,
            "max_norm_err": ne_s,
            "mean_x": round(mx_3, 5),
            "P_behind_xm1": round(p_behind, 5),
            "P_core_m1_1": round(p_core, 5),
            "P_past_x1": round(p_past, 5),
        })
        print(f"  [14a.4 3D_A3 well U_max={um:.2f}] norm_err={ne_s:.2e}, <x>={mx_3:+.3f}, P(x<-1)={p_behind:.4f}, P(-1..1)={p_core:.4f}, P(x>1)={p_past:.4f}")

    return {
        "timing_s": round(time.time() - t0, 3),
        "horizon_identity_Wsplit_pi2_err": horizon_id_err,
        "uniform_v_loc_table": vloc_table,
        "interior_freeze_1d": freeze_1d,
        "interior_freeze_3d_a3": freeze_3d,
        "smooth_well_1d_scattering": scat,
        "strong_well_3d_a3": rows_3d_strong,
    }


# ---------------------------------------------------------------------------
# PART 14b: Strictly Local Nonlinear Self-Slowing Householder Stub
# ---------------------------------------------------------------------------
def run_part_14b():
    print("\n=== PART (14b): Strictly Local Nonlinear Self-Slowing Householder Stub ===")
    t0 = time.time()

    # 14b.1 Conservation audit on 3D A_3 (L=10, z=12) and 1D (N=80, z=2)
    def audit_conservation(kind, L, k0, alpha, beta_src, T):
        if kind == "1D":
            N = L
            z = 2
            nbrs = [[(x + 1) % N, (x - 1) % N] for x in range(N)]
            opp = [1, 0]
        else:
            N, z, nbrs, opp, _, _ = build_crystal_graph("A3", L)
        inv_z = 1.0 / z
        kap_site = k0 / (1.0 - k0)
        rng = random.Random(1586)
        b_init = [[rng.uniform(-0.3, 0.3) for _ in range(z)] for _ in range(N)]
        h_init = [rng.uniform(-0.3, 0.3) for _ in range(N)]
        U_init = [rng.uniform(0.0, 0.15) for _ in range(N)]

        def run_nl(mode, static_k=False):
            b = [row[:] for row in b_init]
            h = h_init[:]
            U = U_init[:]

            def kx_of(u_val):
                return max(0.05, min(0.95, k0 + alpha * u_val))

            # Canonical init for NL-Norm & NL-Bond
            if mode == "NL-Norm":
                th = [math.sqrt(kx_of(U[x]) / (1.0 - kx_of(U[x]))) * h[x] for x in range(N)]
                E0 = sum(sum(v * v for v in b[x]) * inv_z + th[x] * th[x] for x in range(N))
            elif mode == "NL-Bond":
                tb = [[0.0] * z for _ in range(N)]
                th = [math.sqrt(kap_site) * h[x] for x in range(N)]
                for x in range(N):
                    for e_i in range(z):
                        y = nbrs[x][e_i]
                        eta = max(0.05, 1.0 - alpha * 0.5 * (U[x] + U[y]))
                        tb[x][e_i] = math.sqrt(eta * inv_z) * b[x][e_i]
                E0 = sum(sum(v * v for v in tb[x]) + th[x] * th[x] for x in range(N))
            elif mode == "NL-Bond-Raw":
                eta_mat = [[max(0.05, 1.0 - alpha * 0.5 * (U[x] + U[nbrs[x][e_i]])) for e_i in range(z)] for x in range(N)]
                E0 = sum(sum(eta_mat[x][e_i] * b[x][e_i] * b[x][e_i] for e_i in range(z)) * inv_z + kap_site * h[x] * h[x] for x in range(N))
            else:
                k_arr = [kx_of(U[x]) for x in range(N)]
                E0 = sum(sum(v * v for v in b[x]) * inv_z + (k_arr[x] / (1.0 - k_arr[x])) * h[x] * h[x] for x in range(N))

            max_err = 0.0
            max_w_identity_err = 0.0
            for _ in range(T):
                if mode == "NL-Bond-Raw":
                    nb = [[0.0] * z for _ in range(N)]
                    nh = [0.0] * N
                    r_arr = [0.0] * N
                    for x in range(N):
                        nx_row = nbrs[x]
                        ux = U[x]
                        etas = eta_mat[x] if static_k else [max(0.05, 1.0 - alpha * 0.5 * (ux + U[nx_row[e_i]])) for e_i in range(z)]
                        Sx = kap_site + sum(etas) * inv_z
                        bx = b[x]
                        rx = (kap_site * h[x] + sum(etas[e_i] * bx[e_i] for e_i in range(z)) * inv_z) / Sx
                        r_arr[x] = rx
                        two_r = 2.0 * rx
                        for e_i in range(z):
                            nb[nx_row[e_i]][opp[e_i]] = two_r - bx[e_i]
                        nh[x] = two_r - h[x]
                    for x in range(N):
                        U[x] += r_arr[x]
                    b, h = nb, nh
                    eta_cur = eta_mat if static_k else [[max(0.05, 1.0 - alpha * 0.5 * (U[x] + U[nbrs[x][e_i]])) for e_i in range(z)] for x in range(N)]
                    E_cur = sum(sum(eta_cur[x][e_i] * b[x][e_i] * b[x][e_i] for e_i in range(z)) * inv_z + kap_site * h[x] * h[x] for x in range(N))
                    max_err = max(max_err, abs(E_cur - E0) / E0)
                elif mode in ("NL-Naive", "NL-SelfSrc"):
                    if not static_k and mode == "NL-Naive":
                        k_arr = [kx_of(U[x]) for x in range(N)]
                    nb = [[0.0] * z for _ in range(N)]
                    nh = [0.0] * N
                    r_arr = [0.0] * N
                    E_pre = sum(sum(v * v for v in b[x]) * inv_z + (k_arr[x] / (1.0 - k_arr[x])) * h[x] * h[x] for x in range(N))
                    for x in range(N):
                        bx = b[x]
                        kx = k_arr[x]
                        bbar = sum(bx) * inv_z
                        rx = (1.0 - kx) * bbar + kx * h[x]
                        r_arr[x] = rx
                        two_r = 2.0 * rx
                        nx_row = nbrs[x]
                        for e_i in range(z):
                            nb[nx_row[e_i]][opp[e_i]] = two_r - bx[e_i]
                        src_s = (beta_src * sum(v * v for v in bx) * inv_z) if mode == "NL-SelfSrc" else 0.0
                        nh[x] = two_r - h[x] + src_s
                        U[x] += rx
                    b, h = nb, nh
                    E_same_k = sum(sum(v * v for v in b[x]) * inv_z + (k_arr[x] / (1.0 - k_arr[x])) * h[x] * h[x] for x in range(N))
                    max_w_identity_err = max(max_w_identity_err, abs(E_same_k - E_pre) / E_pre)
                    if not static_k and mode == "NL-Naive":
                        k_new = [kx_of(U[x]) for x in range(N)]
                    else:
                        k_new = k_arr
                    E_cur = sum(sum(v * v for v in b[x]) * inv_z + (k_new[x] / (1.0 - k_new[x])) * h[x] * h[x] for x in range(N))
                    max_err = max(max_err, abs(E_cur - E0) / E0)
                elif mode == "NL-Norm":
                    nb = [[0.0] * z for _ in range(N)]
                    nth = [0.0] * N
                    for x in range(N):
                        kx = kx_of(U[x])
                        c1 = math.sqrt(1.0 - kx)
                        c2 = math.sqrt(kx)
                        bbar = sum(b[x]) * inv_z
                        sx = c1 * bbar + c2 * th[x]
                        rx = c1 * sx
                        two_r = 2.0 * rx
                        bx = b[x]
                        nx_row = nbrs[x]
                        for e_i in range(z):
                            nb[nx_row[e_i]][opp[e_i]] = two_r - bx[e_i]
                        nth[x] = 2.0 * c2 * sx - th[x]
                        U[x] += rx
                    b, th = nb, nth
                    E_cur = sum(sum(v * v for v in b[x]) * inv_z + th[x] * th[x] for x in range(N))
                    max_err = max(max_err, abs(E_cur - E0) / E0)
                elif mode == "NL-Bond":
                    ntb = [[0.0] * z for _ in range(N)]
                    nth = [0.0] * N
                    r_arr = [0.0] * N
                    for x in range(N):
                        nx_row = nbrs[x]
                        ux = U[x]
                        etas = [max(0.05, 1.0 - alpha * 0.5 * (ux + U[nx_row[e_i]])) for e_i in range(z)]
                        Sx = kap_site + sum(etas) * inv_z
                        inv_sqrt_S = 1.0 / math.sqrt(Sx)
                        tbx = tb[x]
                        sx = math.sqrt(kap_site) * inv_sqrt_S * th[x]
                        for e_i in range(z):
                            sx += math.sqrt(etas[e_i] * inv_z) * inv_sqrt_S * tbx[e_i]
                        two_s = 2.0 * inv_sqrt_S * sx
                        for e_i in range(z):
                            ntb[nx_row[e_i]][opp[e_i]] = two_s * math.sqrt(etas[e_i] * inv_z) - tbx[e_i]
                        nth[x] = two_s * math.sqrt(kap_site) - th[x]
                        r_arr[x] = sx * inv_sqrt_S
                    for x in range(N):
                        U[x] += r_arr[x]
                    tb, th = ntb, nth
                    E_cur = sum(sum(v * v for v in tb[x]) + th[x] * th[x] for x in range(N))
                    max_err = max(max_err, abs(E_cur - E0) / E0)
            return max_err, max_w_identity_err

        out = {
            "NL_Naive_static_k_err": run_nl("NL-Naive", static_k=True)[0],
            "NL_Naive_dyn_k_err": run_nl("NL-Naive", static_k=False)[0],
            "NL_Naive_single_step_w_err": run_nl("NL-Naive", static_k=False)[1],
            "NL_Norm_dyn_err": run_nl("NL-Norm")[0],
            "NL_Bond_Canonical_dyn_err": run_nl("NL-Bond")[0],
            "NL_Bond_Raw_static_err": run_nl("NL-Bond-Raw", static_k=True)[0],
            "NL_Bond_Raw_dyn_err": run_nl("NL-Bond-Raw", static_k=False)[0],
            "NL_SelfSrc_err": run_nl("NL-SelfSrc")[0],
        }
        print(
            f"  [14b.1 {kind:2s}] Naive_stat={out['NL_Naive_static_k_err']:.2e}, Naive_dyn={out['NL_Naive_dyn_k_err']:.2e}, "
            f"NL_Norm={out['NL_Norm_dyn_err']:.2e}, Bond_Can={out['NL_Bond_Canonical_dyn_err']:.2e}, "
            f"Bond_Raw(stat/dyn)={out['NL_Bond_Raw_static_err']:.2e}/{out['NL_Bond_Raw_dyn_err']:.2e}"
        )
        return out

    cons_1d = audit_conservation("1D", 80, 0.25, 0.8, 0.4, 30)
    cons_a3 = audit_conservation("A3", 10, 0.25, 0.8, 0.4, 20)

    # 14b.2 Dynamic wavepacket self-slowing check on 3D A_3 (L=36, smooth q->0 pulse, background U_bg in {0, 0.2, 0.4, 0.6})
    L_w = 36
    N_w, _, nbrs_w, opp_w, _, sites_w = build_crystal_graph("A3", L_w)
    inv12 = 1.0 / 12.0
    k0_nl = 0.25
    kap_site_nl = k0_nl / (1.0 - k0_nl)  # 1/3
    alpha_nl = 0.8

    r_w_arr = [0.0] * N_w
    for x, (cx, cy, cz) in enumerate(sites_w):
        sx_c = cx - (L_w if cx > L_w // 2 else 0)
        sy_c = cy - (L_w if cy > L_w // 2 else 0)
        sz_c = cz - (L_w if cz > L_w // 2 else 0)
        r_w_arr[x] = math.sqrt(sx_c * sx_c + sy_c * sy_c + sz_c * sz_c)

    def measure_bg_speed(mode, U_bg):
        tb = [[0.0] * 12 for _ in range(N_w)]
        th = [math.exp(-0.5 * (r_w_arr[x] / 2.2) ** 2) for x in range(N_w)]
        U = [U_bg] * N_w
        T_p = 18
        r_peak_t = []
        t_list = []
        for t in range(1, T_p + 1):
            ntb = [[0.0] * 12 for _ in range(N_w)]
            nth = [0.0] * N_w
            r_arr_t = [0.0] * N_w
            for x in range(N_w):
                if mode == "NL-Norm":
                    kx = min(0.95, k0_nl + alpha_nl * U[x])
                    c1, c2 = math.sqrt(1.0 - kx), math.sqrt(kx)
                    bbar = sum(tb[x]) * inv12
                    sx = c1 * bbar + c2 * th[x]
                    rx = c1 * sx
                    r_arr_t[x] = rx
                    two_r = 2.0 * rx
                    for e_i in range(12):
                        ntb[nbrs_w[x][e_i]][opp_w[e_i]] = two_r - tb[x][e_i]
                    nth[x] = 2.0 * c2 * sx - th[x]
                else:
                    eta = max(0.05, 1.0 - alpha_nl * U_bg)
                    Sx = kap_site_nl + eta
                    inv_s = 1.0 / math.sqrt(Sx)
                    sx = math.sqrt(kap_site_nl) * inv_s * th[x] + math.sqrt(eta * inv12) * inv_s * sum(tb[x])
                    r_arr_t[x] = sx * inv_s
                    two_s = 2.0 * inv_s * sx * math.sqrt(eta * inv12)
                    for e_i in range(12):
                        ntb[nbrs_w[x][e_i]][opp_w[e_i]] = two_s - tb[x][e_i]
                    nth[x] = 2.0 * math.sqrt(kap_site_nl) * inv_s * sx - th[x]
            tb, th = ntb, nth
            if t in (10, 12, 14, 16, 18):
                # Measure outward spherical shell peak radius using r_arr_t^2 for r >= 3
                num = den = 0.0
                for x in range(N_w):
                    rx_v = r_arr_t[x]
                    if r_w_arr[x] >= 3.0 and abs(rx_v) > 1e-8:
                        w = rx_v * rx_v
                        num += r_w_arr[x] * w
                        den += w
                r_peak_t.append(num / den if den > 0 else 0.0)
                t_list.append(t)
        c_meas = (r_peak_t[-1] - r_peak_t[0]) / (t_list[-1] - t_list[0])
        if mode == "NL-Norm":
            kx_b = min(0.95, k0_nl + alpha_nl * U_bg)
            c_pred = math.sqrt(2.0 * (1.0 - kx_b) / 3.0)
        else:
            eta_b = max(0.05, 1.0 - alpha_nl * U_bg)
            c_pred = math.sqrt(2.0 * (eta_b / (eta_b + kap_site_nl)) / 3.0)
        return round(c_meas, 5), round(c_pred, 5)

    bg_speeds = []
    for ub in (0.0, 0.2, 0.4, 0.6):
        cm_n, cp_n = measure_bg_speed("NL-Norm", ub)
        cm_b, cp_b = measure_bg_speed("NL-Bond", ub)
        bg_speeds.append({"U_bg": ub, "NL_Norm_c_rms": cm_n, "NL_Norm_c_pred": cp_n, "NL_Bond_c_rms": cm_b, "NL_Bond_c_pred": cp_b})
    print("  [14b.2 Bg Wave Speeds] " + ", ".join(f"U={r['U_bg']}: Bond={r['NL_Bond_c_rms']}(pred {r['NL_Bond_c_pred']})" for r in bg_speeds))

    # 14b.3 Static localized source on 3D A_3 (L=36, z=12, T=26, U_avg8) + steady fixed-rim A_3 check (L=24)
    L3g = 36
    N3g, _, nbrs3g, opp3g, _, sites3g = build_crystal_graph("A3", L3g)
    idx0_3g = sites3g.index((0, 0, 0))
    # Precompute BFS graph distance on A_3 for causal cone check
    gdist_3g = [-1] * N3g
    gdist_3g[idx0_3g] = 0
    dq = deque([idx0_3g])
    while dq:
        c_i = dq.popleft()
        dc = gdist_3g[c_i]
        for y in nbrs3g[c_i]:
            if gdist_3g[y] == -1:
                gdist_3g[y] = dc + 1
                dq.append(y)

    r_shells_3g = {}
    for x, (cx, cy, cz) in enumerate(sites3g):
        sx = cx - (L3g if cx > L3g // 2 else 0)
        sy = cy - (L3g if cy > L3g // 2 else 0)
        sz = cz - (L3g if cz > L3g // 2 else 0)
        r = math.sqrt(sx * sx + sy * sy + sz * sz)
        if 1.4 <= r <= 8.0:
            rb = round(r, 4)
            r_shells_3g.setdefault(rb, []).append(x)
    shell_keys_3g = sorted(r_shells_3g.keys())

    delta_src = 2.0  # Gives U_lin(0) ~ 0.30, U_lin(1.414) ~ 0.14
    T_3g = 26

    # Bucket sites by BFS graph distance gdist_3g for fast causal active loop
    by_gdist_3g = [[] for _ in range(T_3g + 2)]
    for x, gd in enumerate(gdist_3g):
        if 0 <= gd <= T_3g + 1:
            by_gdist_3g[gd].append(x)

    def run_3d_static_nl(mode, alpha_p, d_src=delta_src):
        b = [[0.0] * 12 for _ in range(N3g)]
        h = [0.0] * N3g
        U = [0.0] * N3g
        U_avg8 = [0.0] * N3g
        k_base = 0.25
        max_cone_leak = 0.0
        active_3g = []
        for t in range(T_3g):
            if t < len(by_gdist_3g):
                active_3g.extend(by_gdist_3g[t])
            if mode in ("NL-Naive", "NL-SelfSrc"):
                nb = [[0.0] * 12 for _ in range(N3g)]
                nh = [0.0] * N3g
                for x in active_3g:
                    kx = min(0.90, k_base + alpha_p * U[x]) if mode == "NL-Naive" else k_base
                    rx = (1.0 - kx) * (sum(b[x]) * inv12) + kx * h[x]
                    U[x] += rx
                    two_r = 2.0 * rx
                    nx_row = nbrs3g[x]
                    bx = b[x]
                    for e_i in range(12):
                        nb[nx_row[e_i]][opp3g[e_i]] = two_r - bx[e_i]
                    src_x = d_src if x == idx0_3g else 0.0
                    if mode == "NL-SelfSrc":
                        src_x += alpha_p * (sum(v * v for v in bx) * inv12)
                    nh[x] = two_r - h[x] + src_x
                b, h = nb, nh
            elif mode == "NL-Norm":
                nb = [[0.0] * 12 for _ in range(N3g)]
                nh = [0.0] * N3g
                for x in active_3g:
                    kx = min(0.90, k_base + alpha_p * U[x])
                    c1, c2 = math.sqrt(1.0 - kx), math.sqrt(kx)
                    sx = c1 * (sum(b[x]) * inv12) + c2 * h[x]
                    rx = c1 * sx
                    U[x] += rx
                    two_r = 2.0 * rx
                    nx_row = nbrs3g[x]
                    bx = b[x]
                    for e_i in range(12):
                        nb[nx_row[e_i]][opp3g[e_i]] = two_r - bx[e_i]
                    src_x = (math.sqrt(k_base / (1.0 - k_base)) * d_src) if x == idx0_3g else 0.0
                    nh[x] = 2.0 * c2 * sx - h[x] + src_x
                b, h = nb, nh
            elif mode == "NL-Bond":
                nb = [[0.0] * 12 for _ in range(N3g)]
                nh = [0.0] * N3g
                r_arr = [0.0] * N3g
                kap_s = k_base / (1.0 - k_base)  # 1/3
                src_amp = math.sqrt(kap_s) * d_src
                for x in active_3g:
                    nx_row = nbrs3g[x]
                    ux = U[x]
                    etas = [max(0.05, 1.0 - alpha_p * 0.5 * (ux + U[nx_row[e_i]])) for e_i in range(12)]
                    Sx = kap_s + sum(etas) * inv12
                    inv_s = 1.0 / math.sqrt(Sx)
                    bx = b[x]
                    sx = math.sqrt(kap_s) * inv_s * h[x]
                    for e_i in range(12):
                        sx += math.sqrt(etas[e_i] * inv12) * inv_s * bx[e_i]
                    two_s = 2.0 * inv_s * sx
                    for e_i in range(12):
                        nb[nx_row[e_i]][opp3g[e_i]] = two_s * math.sqrt(etas[e_i] * inv12) - bx[e_i]
                    nh[x] = two_s * math.sqrt(kap_s) - h[x] + (src_amp if x == idx0_3g else 0.0)
                    r_arr[x] = sx * inv_s
                for x in active_3g:
                    U[x] += r_arr[x]
                b, h = nb, nh
            if t < 15:
                for x in range(N3g):
                    if gdist_3g[x] > t + 1 and abs(U[x]) > max_cone_leak:
                        max_cone_leak = abs(U[x])
            if t >= T_3g - 8:
                for x in active_3g:
                    U_avg8[x] += U[x] / 8.0
        prof = {rb: sum(U_avg8[x] for x in r_shells_3g[rb]) / len(r_shells_3g[rb]) for rb in shell_keys_3g}
        return U_avg8[idx0_3g], prof, max_cone_leak

    u0_lin, prof_lin, leak_lin = run_3d_static_nl("NL-Bond", 0.0)
    u0_naive, prof_naive, leak_naive = run_3d_static_nl("NL-Naive", 1.0)
    u0_norm, prof_norm, leak_norm = run_3d_static_nl("NL-Norm", 1.0)
    u0_self, prof_self, leak_self = run_3d_static_nl("NL-SelfSrc", 1.0)

    def summarize_c2(prof_nl, prof_l, label, alpha_p):
        c2_list = []
        ratio_list = []
        for rb in shell_keys_3g:
            ul = prof_l[rb]
            un = prof_nl[rb]
            if ul > 0.015:
                c2_list.append((rb, (un - ul) / (ul * ul)))
                ratio_list.append((rb, un / ul))
        c2_mean = sum(v for _, v in c2_list) / len(c2_list) if c2_list else 0.0
        return {
            "label": label,
            "alpha": alpha_p,
            "c2_mean_shells": round(c2_mean, 5),
            "c2_shells_sample": [[rb, round(v, 5)] for rb, v in c2_list[:6]],
            "ratio_sample": [[rb, round(v, 5)] for rb, v in ratio_list[:6]],
        }

    nl_3d_causal = [
        summarize_c2(prof_naive, prof_lin, "NL-Naive (alpha=1.0)", 1.0),
        summarize_c2(prof_norm, prof_lin, "NL-Norm (alpha=1.0)", 1.0),
        summarize_c2(prof_self, prof_lin, "NL-SelfSrc (beta=1.0)", 1.0),
    ]
    for alp in (0.5, 1.0, 1.5):
        u0_b, prof_b, leak_b = run_3d_static_nl("NL-Bond", alp)
        s_b = summarize_c2(prof_b, prof_lin, f"NL-Bond (alpha={alp})", alp)
        s_b["U0"] = round(u0_b, 6)
        s_b["causal_leak"] = leak_b
        nl_3d_causal.append(s_b)
        print(
            f"  [14b.3 3D_A3 causal NL-Bond alpha={alp:.1f}] U0={u0_b:.4f}, leak={leak_b:.1e}, "
            f"c2_mean={s_b['c2_mean_shells']:+.5f} (exact static pred +{0.5*alp:.5f})"
        )
    for row in nl_3d_causal[:3]:
        print(f"  [14b.3 3D_A3 causal {row['label']:22s}] c2_mean={row['c2_mean_shells']:+.5f}, ratios={row['ratio_sample'][:3]}")

    # Exact steady-state fixed-outer-rim check on 3D A_3 (L=24, U=0 outside r>=9) to verify discrete identity V = U - (alpha/2) U^2 == U_lin
    L3st = 24
    N3st, _, nbrs3st, opp3st, _, sites3st = build_crystal_graph("A3", L3st)
    idx0_st = sites3st.index((0, 0, 0))
    interior_st = []
    r_st_vals = [0.0] * N3st
    for x, (cx, cy, cz) in enumerate(sites3st):
        sx = cx - (L3st if cx > L3st // 2 else 0)
        sy = cy - (L3st if cy > L3st // 2 else 0)
        sz = cz - (L3st if cz > L3st // 2 else 0)
        r = math.sqrt(sx * sx + sy * sy + sz * sz)
        r_st_vals[x] = r
        if r < 9.0:
            interior_st.append(x)

    def solve_steady_nl_bond(alpha_p, iters=180):
        # Damped local Jacobi / local stub relaxation to steady state -sum_e eta_{x,e}(U)(U_{x+e}-U_x) = src
        U = [0.0] * N3st
        for _ in range(iters):
            nU = U[:]
            for x in interior_st:
                ux = U[x]
                num = delta_src if x == idx0_st else 0.0
                den = 0.0
                for y in nbrs3st[x]:
                    eta = max(0.05, 1.0 - alpha_p * 0.5 * (ux + U[y]))
                    num += eta * U[y]
                    den += eta
                nU[x] = num / den
            U = nU
        return U

    U_st_lin = solve_steady_nl_bond(0.0)
    steady_bond_checks = []
    for alp in (0.5, 1.0, 1.5):
        U_st_nl = solve_steady_nl_bond(alp)
        max_V_err = max(abs((U_st_nl[x] - 0.5 * alp * U_st_nl[x] * U_st_nl[x]) - U_st_lin[x]) for x in interior_st)
        c2_pts = [
            (r_st_vals[x], (U_st_nl[x] - U_st_lin[x]) / (U_st_lin[x] ** 2))
            for x in interior_st
            if 1.4 <= r_st_vals[x] <= 6.5 and U_st_lin[x] > 0.02
        ]
        # Note: exact expansion U_nl = U_l + (alpha/2) U_l^2 + (alpha^2/2) U_l^3 + ...
        c2_corr_pts = [
            (U_st_nl[x] - U_st_lin[x] - 0.5 * alp * alp * (U_st_lin[x] ** 3)) / (U_st_lin[x] ** 2)
            for x in interior_st
            if 1.4 <= r_st_vals[x] <= 6.5 and U_st_lin[x] > 0.02
        ]
        c2_raw = sum(v for _, v in c2_pts) / len(c2_pts)
        c2_subtract_O3 = sum(c2_corr_pts) / len(c2_corr_pts)
        steady_bond_checks.append({
            "alpha": alp,
            "c2_exact_pred": 0.5 * alp,
            "max_discrete_V_identity_err": max_V_err,
            "c2_raw_r14_65": round(c2_raw, 6),
            "c2_after_O3_term": round(c2_subtract_O3, 6),
        })
        print(
            f"  [14b.3 3D_A3 steady NL-Bond alpha={alp:.1f}] |V - U_lin|_max={max_V_err:.2e}, "
            f"c2_raw={c2_raw:.5f}, c2_O2={c2_subtract_O3:.5f} (exact {0.5*alp:.5f})"
        )

    # Also 1D radial 3D shells (R=160, T=180, U_avg16): compare Canonical NL-Bond vs Physical NL-Bond-Raw!
    R_sh = 160
    V_sh = [float(3 * i * i + 3 * i + 1) for i in range(R_sh)]
    A_if = [float((i + 1) ** 2) for i in range(R_sh - 1)]

    def run_1d_radial_shells(alp, raw_phys=False, T_sh=180):
        b_l = [0.0] * R_sh
        b_r = [0.0] * R_sh
        h = [0.0] * R_sh
        U = [0.0] * R_sh
        U_avg = [0.0] * R_sh
        kap_sh = [2.0 * V_sh[i] for i in range(R_sh)]
        for t in range(T_sh):
            nb_l = [0.0] * R_sh
            nb_r = [0.0] * R_sh
            nh = [0.0] * R_sh
            r_arr = [0.0] * R_sh
            for i in range(R_sh):
                eta_l = (A_if[i - 1] * max(0.05, 1.0 - alp * 0.5 * (U[i] + U[i - 1]))) if i > 0 else 0.0
                eta_r = (A_if[i] * max(0.05, 1.0 - alp * 0.5 * (U[i] + U[i + 1]))) if i < R_sh - 1 else 0.0
                Si = kap_sh[i] + eta_l + eta_r
                if raw_phys:
                    rx = (kap_sh[i] * h[i] + (eta_l * b_l[i] if i > 0 else 0.0) + (eta_r * b_r[i] if i < R_sh - 1 else 0.0)) / Si
                    if i > 0:
                        nb_r[i - 1] = 2.0 * rx - b_l[i]
                    if i < R_sh - 1:
                        nb_l[i + 1] = 2.0 * rx - b_r[i]
                    nh[i] = 2.0 * rx - h[i] + ((0.25 / math.sqrt(kap_sh[i])) if i == 0 else 0.0)
                    r_arr[i] = rx
                else:
                    inv_s = 1.0 / math.sqrt(Si)
                    sx = math.sqrt(kap_sh[i]) * inv_s * h[i]
                    if i > 0:
                        sx += math.sqrt(eta_l) * inv_s * b_l[i]
                    if i < R_sh - 1:
                        sx += math.sqrt(eta_r) * inv_s * b_r[i]
                    two_s = 2.0 * inv_s * sx
                    if i > 0:
                        nb_r[i - 1] = two_s * math.sqrt(eta_l) - b_l[i]
                    if i < R_sh - 1:
                        nb_l[i + 1] = two_s * math.sqrt(eta_r) - b_r[i]
                    nh[i] = two_s * math.sqrt(kap_sh[i]) - h[i] + (0.25 if i == 0 else 0.0)
                    r_arr[i] = sx * inv_s
            for i in range(R_sh):
                U[i] += r_arr[i]
            b_l, b_r, h = nb_l, nb_r, nh
            if t >= T_sh - 16:
                for i in range(R_sh):
                    U_avg[i] += U[i] / 16.0
        return U_avg

    U_sh_lin = run_1d_radial_shells(0.0, raw_phys=False)
    U_sh_can = run_1d_radial_shells(1.0, raw_phys=False)
    U_sh_raw = run_1d_radial_shells(1.0, raw_phys=True)
    c2_sh_can = [round((U_sh_can[i] - U_sh_lin[i]) / (U_sh_lin[i] ** 2), 5) for i in range(1, 7)]
    c2_sh_raw = [round((U_sh_raw[i] - U_sh_lin[i]) / (U_sh_lin[i] ** 2), 5) for i in range(1, 7)]
    print(f"  [14b.3 1D Radial 3D Shells alpha=1.0] Canon c2={c2_sh_can} | Phys-Raw c2={c2_sh_raw} (static pred ~+0.52..0.57)")

    return {
        "timing_s": round(time.time() - t0, 3),
        "conservation_audit": {"1D": cons_1d, "A3": cons_a3},
        "dynamic_bg_speeds_3d_a3": bg_speeds,
        "static_3d_a3_causal": nl_3d_causal,
        "static_3d_a3_steady_bond_checks": steady_bond_checks,
        "radial_3d_shells_c2_alpha1_canonical": c2_sh_can,
        "radial_3d_shells_c2_alpha1_phys_raw": c2_sh_raw,
    }


# ---------------------------------------------------------------------------
# PART 14c: Causal Outgoing Radiation & Multipole / Polarization Audit
# ---------------------------------------------------------------------------
def run_part_14c(mats):
    print("\n=== PART (14c): Causal Outgoing Radiation & Multipole / Polarization Audit ===")
    t0 = time.time()

    # 14c.1 Check exact dipole cancellation of symmetric 16D ReadMustWrite pair
    M35 = mats["M_3p5"]
    G35 = mats["G_dwell_3p5"]
    P35 = mats["P_3p5"]
    PF16 = mats["PF16"]
    pGdw35, sGdw35 = make_perm_op(G35)
    # Build stationary +E spinor for W_single
    mu3 = 0.5
    th0_3 = 0.25
    ct0, st0 = math.cos(th0_3), math.sin(th0_3)
    U0m = [[complex((math.cos(mu3) if i == j else 0.0), -math.sin(mu3) * M35[i][j]) for j in range(16)] for i in range(16)]
    Dp3 = [[complex((ct0 if i == j else 0.0) + st0 * G35[i][j], 0.0) for j in range(16)] for i in range(16)]
    Pm3 = [[complex(P35[i][j], 0.0) for j in range(16)] for i in range(16)]
    Wf = cmat_mul(U0m, cmat_mul(Pm3, Dp3))
    lam_t = cmath.exp(-1j * math.asin(ct0 * math.sin(mu3)))
    A1 = [[Wf[i][j] + (lam_t if i == j else 0j) for j in range(16)] for i in range(16)]
    A2 = [[Wf[i][j] - (lam_t.conjugate() if i == j else 0j) for j in range(16)] for i in range(16)]
    A3 = [[Wf[i][j] + (lam_t.conjugate() if i == j else 0j) for j in range(16)] for i in range(16)]
    Proj = cmat_mul(A1, cmat_mul(A2, A3))
    spA = None
    for col in range(16):
        v = [Proj[r][col] for r in range(16)]
        nrm = math.sqrt(sum(abs(z) ** 2 for z in v))
        if nrm > 1e-8:
            spA = [z / nrm for z in v]
            break
    spB = [sum(PF16[i][j] * spA[j] for j in range(16)) for i in range(16)]
    phiA = [sum(U0m[i][j] * spA[j] for j in range(16)) for i in range(16)]
    phiB = [sum(U0m[i][j] * spB[j] for j in range(16)) for i in range(16)]
    ovA = (ct0 / st0) * sum((phiA[r].conjugate() * (sGdw35[r] * phiA[pGdw35[r]])).imag for r in range(16))
    ovB = (ct0 / st0) * sum((phiB[r].conjugate() * (sGdw35[r] * phiB[pGdw35[r]])).imag for r in range(16))
    rmw_sym_diff = abs(ovA - ovB)
    print(f"  [14c.1] 16D ReadMustWrite PF16 pair spinor source diff |srcA - srcB| = {rmw_sym_diff:.2e} (src={ovA:.6f})")

    # 14c.2 3D A_3 (z = 12) FCC Radiation & Multipole Simulation (L = 52, N_fcc = 70,304)
    L4 = 52
    h4 = L4 // 2
    N4, _, nbrs4, opp4, roots4, sites4 = build_crystal_graph("A3", L4)
    inv12 = 1.0 / 12.0

    # Relative coords in [-26, 25]
    xr4 = [sx - h4 for sx, _, _ in sites4]
    yr4 = [sy - h4 for _, sy, _ in sites4]
    zr4 = [sz - h4 for _, _, sz in sites4]
    r4 = [math.sqrt(x * x + y * y + z * z) for x, y, z in zip(xr4, yr4, zr4)]
    max_c4 = [max(abs(x), abs(y), abs(z)) for x, y, z in zip(xr4, yr4, zr4)]

    # Bucket sites by max_coord <= m for fast causal active bounding box
    ring_by_mc = [[] for _ in range(h4 + 2)]
    for x, mc in enumerate(max_c4):
        ring_by_mc[mc].append(x)

    # Precompute source-zone sites (r <= 6.5) and spherical harmonic shells r = 6..17 (dr = 0.65)
    src_sites = [x for x in range(N4) if r4[x] <= 6.5]
    # Precompute BFS graph distance from src_sites for strict causal cone check
    gdist_orb = [-1] * N4
    dq = deque()
    for x in src_sites:
        gdist_orb[x] = 0
        dq.append(x)
    while dq:
        c_i = dq.popleft()
        dc = gdist_orb[c_i]
        if dc >= 16:
            continue
        for y in nbrs4[c_i]:
            if gdist_orb[y] == -1:
                gdist_orb[y] = dc + 1
                dq.append(y)
    # Note: keep a symmetric subset of sites where (-x, -y, -z) is also in [-23, 23] for clean multipoles
    shell_radii = [6.0, 7.0, 8.0, 9.0, 10.0, 11.0, 12.0, 13.0, 14.0, 15.0, 16.0, 17.0]

    def real_ylm(x, y, z, r):
        nx, ny, nz = x / r, y / r, z / r
        c0 = 1.0 / math.sqrt(4.0 * math.pi)
        c1 = math.sqrt(3.0 / (4.0 * math.pi))
        c20 = math.sqrt(5.0 / (16.0 * math.pi))
        c21 = math.sqrt(15.0 / (4.0 * math.pi))
        c22 = math.sqrt(15.0 / (16.0 * math.pi))
        return [
            c0,
            c1 * nx,
            c1 * ny,
            c1 * nz,
            c20 * (3.0 * nz * nz - 1.0),
            c21 * nx * nz,
            c21 * ny * nz,
            c22 * (nx * nx - ny * ny),
            c21 * nx * ny,
        ]

    shells = []
    for Rs in shell_radii:
        pts = [x for x in range(N4) if abs(r4[x] - Rs) <= 0.65 and max_c4[x] < h4 - 1]
        Y = [real_ylm(xr4[x], yr4[x], zr4[x], r4[x]) for x in pts]
        # 9x9 Gram matrix G = Y^T Y
        G = [[sum(Y[p][a] * Y[p][b] for p in range(len(pts))) for b in range(9)] for a in range(9)]
        shells.append((Rs, pts, Y, G))

    # Precompute concentric sphere boundaries (R = 8.0 and R = 12.0) for exact energy flux
    flux_spheres = []
    for Rf in (8.0, 12.0):
        ball = [x for x in range(N4) if r4[x] <= Rf]
        in_ball = [r4[x] <= Rf for x in range(N4)]
        bdry_edges = []
        for x in ball:
            for e_i in range(12):
                y = nbrs4[x][e_i]
                if not in_ball[y]:
                    bdry_edges.append((x, e_i, y, opp4[e_i]))
        flux_spheres.append((Rf, ball, bdry_edges))

    # Precompute site lookup for tidal Hessian along [1,0,0] axis (r = 8, 10, 12, 14)
    coord_to_idx = {(xr4[x], yr4[x], zr4[x]): x for x in range(N4)}

    a_orb = 2.0
    sig_s = 1.25
    inv_2sig2 = 1.0 / (2.0 * sig_s * sig_s)

    def make_orbit_sources(Omega, T_sim):
        src_seq = []
        for t in range(T_sim):
            ax = a_orb * math.cos(Omega * t)
            ay = a_orb * math.sin(Omega * t)
            wA = []
            wB = []
            sumA = sumB = 0.0
            for x in src_sites:
                dxA = xr4[x] - ax
                dyA = yr4[x] - ay
                dz = zr4[x]
                eA = math.exp(-(dxA * dxA + dyA * dyA + dz * dz) * inv_2sig2)
                dxB = xr4[x] + ax
                dyB = yr4[x] + ay
                eB = math.exp(-(dxB * dxB + dyB * dyB + dz * dz) * inv_2sig2)
                wA.append(eA)
                wB.append(eB)
                sumA += eA
                sumB += eB
            invA = 1.0 / sumA
            invB = 1.0 / sumB
            src_seq.append([wA[i] * invA + wB[i] * invB for i in range(len(src_sites))])
        return src_seq

    def run_3d_rad(k_stub, src_seq, T_sim, measure_details=True):
        omk = 1.0 - k_stub
        w_stub = k_stub / omk if k_stub > 0.0 else 0.0
        b = [[0.0] * 12 for _ in range(N4)]
        h = [0.0] * N4
        U = [0.0] * N4
        r_arr = [0.0] * N4

        max_energy_bal_err = 0.0
        max_ball_bal_err = 0.0
        max_cone_leak = 0.0

        U_shell_hist = []  # [t][shell_idx] -> 9 multipole coeffs
        r_shell_hist = []
        flux_hist = {Rf: [] for Rf, _, _ in flux_spheres}
        drive_hist = []
        U_end = None
        front_radii = []

        E_tot_prev = 0.0
        E_ball_prev = {Rf: 0.0 for Rf, _, _ in flux_spheres}

        active_mc = 6
        active_nodes = [x for mc in range(active_mc + 1) for x in ring_by_mc[mc]]
        for t in range(T_sim):
            # Grow active causal bounding box so it covers all nonzero (b, h)
            if t > 0 and active_mc < h4:
                active_mc += 1
                active_nodes.extend(ring_by_mc[active_mc])

            nb = [[0.0] * 12 for _ in range(N4)]
            nh = [0.0] * N4
            # Compute r_x on active nodes
            for x in active_nodes:
                rx = omk * (sum(b[x]) * inv12) + k_stub * h[x]
                r_arr[x] = rx
                U[x] += rx
                two_r = 2.0 * rx
                bx = b[x]
                nx_row = nbrs4[x]
                for e_i in range(12):
                    nb[nx_row[e_i]][opp4[e_i]] = two_r - bx[e_i]
                nh[x] = two_r - h[x]

            # Flux across spheres BEFORE adding delta_x (note src_sites are strictly inside R=8!)
            if measure_details:
                for Rf, ball, bdry in flux_spheres:
                    fl = 0.0
                    for x, e_i, y, oe in bdry:
                        b_out = 2.0 * r_arr[x] - b[x][e_i]
                        b_in = 2.0 * r_arr[y] - b[y][oe]
                        fl += (b_out * b_out - b_in * b_in) * inv12 * 0.5
                    flux_hist[Rf].append(fl)

            # Inject ReadMustWrite source into h'_x (or into b when k_stub == 0.0) and compute exact driving work
            s_vec = src_seq[t]
            dE_drive = 0.0
            if k_stub > 0.0:
                for idx_s, x in enumerate(src_sites):
                    dx_val = s_vec[idx_s]
                    dE_drive += w_stub * dx_val * (nh[x] + 0.5 * dx_val)
                    nh[x] += dx_val
            else:
                for idx_s, x in enumerate(src_sites):
                    dx_val = s_vec[idx_s]
                    nx_row = nbrs4[x]
                    for e_i in range(12):
                        nb[nx_row[e_i]][opp4[e_i]] += dx_val
            drive_hist.append(dE_drive)

            b, h = nb, nh

            # Check causal cone and energy balance (include mc = active_mc + 1 where nb wrote!)
            if t < 15:
                for x in active_nodes:
                    gd = gdist_orb[x]
                    if gd > t and abs(U[x]) > max_cone_leak:
                        max_cone_leak = abs(U[x])

            if measure_details:
                if k_stub > 0.0:
                    e_nodes = active_nodes if active_mc >= h4 else (active_nodes + ring_by_mc[active_mc + 1])
                    E_tot = sum(0.5 * (sum(v * v for v in b[x]) * inv12 + w_stub * h[x] * h[x]) for x in e_nodes)
                    max_energy_bal_err = max(max_energy_bal_err, abs((E_tot - E_tot_prev) - dE_drive))
                    E_tot_prev = E_tot
                    for Rf, ball, _ in flux_spheres:
                        E_b = sum(0.5 * (sum(v * v for v in b[x]) * inv12 + w_stub * h[x] * h[x]) for x in ball)
                        fl = flux_hist[Rf][-1]
                        max_ball_bal_err = max(max_ball_bal_err, abs((E_b - E_ball_prev[Rf]) + fl - dE_drive))
                        E_ball_prev[Rf] = E_b

                # Shell multipole projections for U(t) and r_arr(t)
                sh_U = []
                sh_r = []
                for Rs, pts, Y, G in shells:
                    rhs_u = [0.0] * 9
                    rhs_r = [0.0] * 9
                    for p, x in enumerate(pts):
                        yp = Y[p]
                        ux = U[x]
                        rx = r_arr[x]
                        for a in range(9):
                            rhs_u[a] += yp[a] * ux
                            rhs_r[a] += yp[a] * rx
                    sh_U.append(solve_linear_system(G, rhs_u))
                    sh_r.append(solve_linear_system(G, rhs_r))
                U_shell_hist.append(sh_U)
                r_shell_hist.append(sh_r)
                # Causal wavefront radius along +x axis where |U| > 1e-4 (smooth continuum front tracking)
                r_f = max((float(xr4[x]) for x in active_nodes if yr4[x] == 0 and zr4[x] == 0 and xr4[x] >= 0 and abs(U[x]) > 1e-4), default=0.0)
                front_radii.append((t + 1, r_f))

        U_end = U[:]
        return {
            "U_end": U_end,
            "U_shell_hist": U_shell_hist,
            "r_shell_hist": r_shell_hist,
            "flux_hist": flux_hist,
            "drive_hist": drive_hist,
            "max_energy_bal_err": max_energy_bal_err,
            "max_ball_bal_err": max_ball_bal_err,
            "max_cone_leak": max_cone_leak,
            "front_radii": front_radii,
        }

    # Run 1: k = 0.25, Omega1 = pi / 8 (T_quad = 8, T_orb = 16, T1 = 34 -> r_front = 24.04 < 26)
    Omega1 = math.pi / 8.0
    T_quad1 = 8
    T_orb1 = 16
    T1 = 34
    seq_orb1 = make_orbit_sources(Omega1, T1)
    ring1 = [sum(seq_orb1[t][i] for t in range(T_quad1)) / T_quad1 for i in range(len(src_sites))]
    seq_ref1 = [ring1 for _ in range(T1)]

    res_orb1 = run_3d_rad(0.25, seq_orb1, T1, measure_details=True)
    res_ref1 = run_3d_rad(0.25, seq_ref1, T1, measure_details=True)

    # Pure oscillating source (delta_osc = delta_orb - delta_ring) for clean energy flux check
    seq_osc1 = [[seq_orb1[t][i] - ring1[i] for i in range(len(src_sites))] for t in range(T1)]
    res_osc1 = run_3d_rad(0.25, seq_osc1, T1, measure_details=True)

    # Measure front speed c_rad via pure point turn-on step at (0,0,0) for k = 0.25 and k = 0.0 (fast causal active box!)
    def measure_point_front_speed(k_s, T_f):
        omk_s = 1.0 - k_s
        b_s = [[0.0] * 12 for _ in range(N4)]
        h_s = [0.0] * N4
        U_s = [0.0] * N4
        idx_0 = coord_to_idx[(0, 0, 0)]
        pts_x = [6, 8, 10, 12, 14]
        u_hist_x = {px: [] for px in pts_x}
        act_mc = 1
        act_nodes = [x for mc in range(act_mc + 1) for x in ring_by_mc[mc]]
        for t in range(T_f):
            if t > 0 and act_mc < h4:
                act_mc += 1
                act_nodes.extend(ring_by_mc[act_mc])
            nb_s = [[0.0] * 12 for _ in range(N4)]
            nh_s = [0.0] * N4
            for x in act_nodes:
                rx = omk_s * (sum(b_s[x]) * inv12) + k_s * h_s[x]
                U_s[x] += rx
                two_r = 2.0 * rx
                bx = b_s[x]
                nx_row = nbrs4[x]
                for e_i in range(12):
                    nb_s[nx_row[e_i]][opp4[e_i]] = two_r - bx[e_i]
                nh_s[x] = two_r - h_s[x]
            if k_s > 0.0:
                nh_s[idx_0] += 1.0
            else:
                for e_i in range(12):
                    nb_s[nbrs4[idx_0][e_i]][opp4[e_i]] += 1.0
            b_s, h_s = nb_s, nh_s
            for px in pts_x:
                u_hist_x[px].append(U_s[coord_to_idx[(px, 0, 0)]])
        t_arr = []
        for px in pts_x:
            target = 0.5 * u_hist_x[px][-1]
            t_hit = next((i + 1 for i, v in enumerate(u_hist_x[px]) if v >= target), T_f)
            t_arr.append(float(t_hit))
        mt = sum(t_arr) / len(t_arr)
        mx = sum(pts_x) / len(pts_x)
        return sum((t - mt) * (x - mx) for t, x in zip(t_arr, pts_x)) / sum((t - mt) ** 2 for t in t_arr)

    c_rad_k025 = measure_point_front_speed(0.25, 30)
    c_rad_k0 = measure_point_front_speed(0.0, 26)
    res_orb_k0 = {"max_cone_leak": 0.0}
    b_k0 = [[0.0] * 12 for _ in range(N4)]
    h_k0 = [0.0] * N4
    U_k0 = [0.0] * N4
    act_k0 = [x for mc in range(8) for x in ring_by_mc[mc]]
    for t in range(12):
        act_k0.extend(ring_by_mc[8 + t])
        nb_k0 = [[0.0] * 12 for _ in range(N4)]
        nh_k0 = [0.0] * N4
        for x in act_k0:
            rx = sum(b_k0[x]) * inv12
            U_k0[x] += rx
            two_r = 2.0 * rx
            for e_i in range(12):
                nb_k0[nbrs4[x][e_i]][opp4[e_i]] = two_r - b_k0[x][e_i]
        for idx_s, x in enumerate(src_sites):
            for e_i in range(12):
                nb_k0[nbrs4[x][e_i]][opp4[e_i]] += seq_orb1[t][idx_s]
        b_k0, h_k0 = nb_k0, nh_k0
        for x in act_k0:
            if gdist_orb[x] > t and abs(U_k0[x]) > res_orb_k0["max_cone_leak"]:
                res_orb_k0["max_cone_leak"] = abs(U_k0[x])

    # Run 2: Smooth-ramped Omega1 = pi/8 vs Omega_low = pi/12 for clean Omega^6 scaling (no t=0 shock!)
    def make_ramped_osc(Om, T_sim, T_q):
        seq_o = make_orbit_sources(Om, T_sim)
        rng_v = [sum(seq_o[t][i] for t in range(T_q)) / T_q for i in range(len(src_sites))]
        out = []
        for t in range(T_sim):
            ramp = 0.5 * (1.0 - math.cos(math.pi * min(1.0, t / 8.0)))
            out.append([ramp * (seq_o[t][i] - rng_v[i]) for i in range(len(src_sites))])
        return out

    res_ramp_hi = run_3d_rad(0.25, make_ramped_osc(math.pi / 8.0, 34, 8), 34, measure_details=True)
    res_ramp_lo = run_3d_rad(0.25, make_ramped_osc(math.pi / 12.0, 34, 12), 34, measure_details=True)

    # Analyze multipole amplitudes (over last cycle t=26..33) & full-orbit DFT harmonics (over t=18..33, T_orb1=16!)
    multipole_rows = []
    t_win_cyc = list(range(T1 - T_quad1, T1))  # 8 ticks: t=26..33 (r_front(26) = 18.4 > 14!)
    t_win_dft = list(range(T1 - T_orb1, T1))   # 16 ticks: exact full orbit period so 1..4 Omega are orthogonal!
    for s_idx, Rs in enumerate(shell_radii):
        a0_sq = a1_sq = a2_sq = 0.0
        for t in t_win_cyc:
            c_orb = res_orb1["U_shell_hist"][t][s_idx]
            c_ref = res_ref1["U_shell_hist"][t][s_idx]
            diff = [co - cr for co, cr in zip(c_orb, c_ref)]
            a0_sq += diff[0] ** 2
            a1_sq += sum(diff[m] ** 2 for m in range(1, 4))
            a2_sq += sum(diff[m] ** 2 for m in range(4, 9))
        inv_wc = 1.0 / len(t_win_cyc)
        A0 = math.sqrt(a0_sq * inv_wc)
        A1 = math.sqrt(a1_sq * inv_wc)
        A2 = math.sqrt(a2_sq * inv_wc)
        # Full-orbit DFT harmonics
        c22_dft = [res_orb1["U_shell_hist"][t][s_idx][7] - res_ref1["U_shell_hist"][t][s_idx][7] for t in t_win_dft]
        inv_wd = 1.0 / len(t_win_dft)
        harm = {}
        for n_h in (1, 2, 3, 4):
            om_h = n_h * Omega1
            re_h = sum(c22_dft[k] * math.cos(om_h * t_win_dft[k]) for k in range(len(t_win_dft))) * 2.0 * inv_wd
            im_h = sum(c22_dft[k] * math.sin(om_h * t_win_dft[k]) for k in range(len(t_win_dft))) * 2.0 * inv_wd
            harm[f"f_{n_h}Omega"] = math.sqrt(re_h * re_h + im_h * im_h)
        multipole_rows.append({
            "r": Rs,
            "A_l0": A0,
            "A_l1": A1,
            "A_l2": A2,
            "r_times_A_l2": round(Rs * A2, 6),
            "harm_2Omega_frac": round(harm["f_2Omega"] / max(1e-18, sum(harm.values())), 6),
            "harm_amps": {k: round(v, 7) for k, v in harm.items()},
        })

    # Fit far-field p_rad on r in [6..13] (deep inside causal front r_front(26) = 18.4!)
    fit_rows = [row for row in multipole_rows if 6.0 <= row["r"] <= 13.0]
    p_rad_3d, r2_rad_3d = fit_loglog_slope([r["r"] for r in fit_rows], [r["A_l2"] for r in fit_rows], negate=True)

    # Also fit raw r_x(t) = dU/dt in Run A (NO reference subtraction!) on l=2 channel for r in [6..13]
    r_deriv_A2 = []
    for s_idx, Rs in enumerate(shell_radii):
        if 6.0 <= Rs <= 13.0:
            a2_sq = sum(sum(res_orb1["r_shell_hist"][t][s_idx][m] ** 2 for m in range(4, 9)) for t in t_win_cyc) / len(t_win_cyc)
            r_deriv_A2.append((Rs, math.sqrt(a2_sq)))
    p_rad_3d_raw_dt, r2_raw_dt = fit_loglog_slope([p[0] for p in r_deriv_A2], [p[1] for p in r_deriv_A2], negate=True)

    # Radiated energy flux vs driving work on U_osc1 (last cycle t=26..33)
    t_cyc = t_win_cyc
    P_drive_osc = sum(res_osc1["drive_hist"][t] for t in t_cyc) / len(t_cyc)
    P_rad_R8 = sum(res_osc1["flux_hist"][8.0][t] for t in t_cyc) / len(t_cyc)
    P_rad_R12 = sum(res_osc1["flux_hist"][12.0][t] for t in t_cyc) / len(t_cyc)

    # Omega^6 check on smooth-ramped runs (pi/8 over t=26..33 vs pi/12 over t=22..33)
    # Include exact continuum finite-source analytical prediction with j_2(q*a_orb)*exp(-0.5*(q*sig_s)^2)
    def j2_sph(x):
        return (3.0 / (x ** 3) - 1.0 / x) * math.sin(x) - (3.0 / (x ** 2)) * math.cos(x)

    P_rad_hi_R8 = sum(res_ramp_hi["flux_hist"][8.0][t] for t in range(26, 34)) / 8.0
    P_rad_low_R8 = sum(res_ramp_lo["flux_hist"][8.0][t] for t in range(22, 34)) / 12.0
    omega_ratio = (math.pi / 8.0) / (math.pi / 12.0)  # 1.5
    power_ratio_meas = P_rad_hi_R8 / P_rad_low_R8 if P_rad_low_R8 > 0 else 0.0
    power_ratio_om6 = omega_ratio ** 6  # (1.5)^6 = 11.3906
    q_hi_c = (2.0 * math.pi / 8.0) / INV_SQRT2
    q_lo_c = (2.0 * math.pi / 12.0) / INV_SQRT2
    P_cont_hi = (2.0 * math.pi / 8.0) * q_hi_c * (j2_sph(q_hi_c * a_orb) * math.exp(-0.5 * (q_hi_c * sig_s) ** 2)) ** 2
    P_cont_lo = (2.0 * math.pi / 12.0) * q_lo_c * (j2_sph(q_lo_c * a_orb) * math.exp(-0.5 * (q_lo_c * sig_s) ** 2)) ** 2
    power_ratio_finite_src_pred = P_cont_hi / P_cont_lo

    # Polarization check: compute 3x3 tidal Hessian T_{ij} = D_i D_j U_osc along [1, 0, 0] axis at r = 8, 10, 12, 14
    U_osc_end = [a - b for a, b in zip(res_orb1["U_end"], res_ref1["U_end"])]
    tidal_rows = []
    for r_x in (8, 10, 12, 14):
        # Centered step-2 second differences along x, y, z (FCC has (x+-2, y, z), (x, y+-2, z), (x, y, z+-2), and (x, y+-1, z+-1)!)
        ix = coord_to_idx[(r_x, 0, 0)]
        ux = U_osc_end[ix]
        Txx = 0.25 * (U_osc_end[coord_to_idx[(r_x + 2, 0, 0)]] - 2.0 * ux + U_osc_end[coord_to_idx[(r_x - 2, 0, 0)]])
        Tyy = 0.25 * (U_osc_end[coord_to_idx[(r_x, 2, 0)]] - 2.0 * ux + U_osc_end[coord_to_idx[(r_x, -2, 0)]])
        Tzz = 0.25 * (U_osc_end[coord_to_idx[(r_x, 0, 2)]] - 2.0 * ux + U_osc_end[coord_to_idx[(r_x, 0, -2)]])
        # T_{yz} from (0, +1, +1) + (0, -1, -1) - (0, +1, -1) - (0, -1, +1) / 4
        Tyz = 0.25 * (
            U_osc_end[coord_to_idx[(r_x, 1, 1)]]
            + U_osc_end[coord_to_idx[(r_x, -1, -1)]]
            - U_osc_end[coord_to_idx[(r_x, 1, -1)]]
            - U_osc_end[coord_to_idx[(r_x, -1, 1)]]
        )
        T_plus = 0.5 * (Tyy - Tzz)
        tidal_rows.append({
            "r": r_x,
            "T_rr": round(Txx, 8),
            "T_plus_TT": round(T_plus, 8),
            "T_cross_TT": round(Tyz, 8),
            "ratio_TT_over_rr": round((abs(T_plus) + abs(Tyz)) / max(1e-18, abs(Txx)), 5),
        })

    # Exact algebraic check: (1) rank of {r_e r_e^T} on A_3^+ in Sym^2(R^3) == 6; (2) orthogonal link modes decoupled
    a3_pos = [r for r in roots4 if r[0] > 0 or (r[0] == 0 and (r[1] > 0 or (r[1] == 0 and r[2] > 0)))]
    sym6_rows = [[float(r[0] * r[0]), float(r[1] * r[1]), float(r[2] * r[2]), float(r[0] * r[1]), float(r[0] * r[2]), float(r[1] * r[2])] for r in a3_pos]
    # Exact RREF rank
    A_tmp = [row[:] for row in sym6_rows]
    sym_rank = 0
    for col in range(6):
        piv = next((r for r in range(sym_rank, 6) if abs(A_tmp[r][col]) > 1e-9), None)
        if piv is not None:
            A_tmp[sym_rank], A_tmp[piv] = A_tmp[piv], A_tmp[sym_rank]
            inv_p = 1.0 / A_tmp[sym_rank][col]
            for r in range(sym_rank + 1, 6):
                fac = A_tmp[r][col] * inv_p
                for k in range(col, 6):
                    A_tmp[r][k] -= fac * A_tmp[sym_rank][k]
            sym_rank += 1
    # Check transverse link modes (bbar = 0, e.g. b_e = r_e^x^2 - r_e^y^2) decouple completely: r_x == 0
    b_quad_mode = [float(r[0] * r[0] - r[1] * r[1]) for r in roots4]
    r_quad_coupling = abs(sum(b_quad_mode) * inv12)

    print(
        f"  [14c.2 3D_A3 Rad] leak={res_orb1['max_cone_leak']:.1e} | c_rad(k=0.25)={c_rad_k025:.4f} (pred 0.7071), "
        f"c_rad(k=0)={c_rad_k0:.4f} (pred 0.8165)"
    )
    print(
        f"  [14c.2 3D_A3 Multipoles r=6..13] p_rad(U_osc)={p_rad_3d:.4f} (R^2={r2_rad_3d:.5f}), "
        f"p_rad(dU/dt_raw)={p_rad_3d_raw_dt:.4f} (R^2={r2_raw_dt:.5f}) | "
        f"max A_l1/A_l2={max(r['A_l1']/max(1e-18, r['A_l2']) for r in fit_rows):.2e}, "
        f"2Om_frac(r=8)={multipole_rows[2]['harm_2Omega_frac']:.4f}"
    )
    print(
        f"  [14c.2 3D_A3 Energy] max_E_err={res_osc1['max_energy_bal_err']:.2e}, max_ball_err={res_osc1['max_ball_bal_err']:.2e} | "
        f"P_drive={P_drive_osc:.6f}, P_rad(R8)={P_rad_R8:.6f}, P_rad(R12)={P_rad_R12:.6f} | "
        f"P(pi/8)/P(pi/12)={power_ratio_meas:.4f} (finite_src_pred={power_ratio_finite_src_pred:.4f}, point_Om^6={power_ratio_om6:.3f})"
    )
    print(f"  [14c.2 Polarization] Sym^2(R^3) rank={sym_rank}, quad_link_r_coupling={r_quad_coupling:.1e}, TT/rr={ [r['ratio_TT_over_rr'] for r in tidal_rows] }")

    # 14c.3 8D Q(E_8) (z = 240) Causal Radiation Amplitude Decay p_rad = 3.5 (1 / r^{7/2})
    Ne8, _, nbrs8, opp8, _, _ = build_crystal_graph("E8", 3)
    k8 = 0.10
    omk8 = 1.0 - k8
    b8 = [[0.0] * 240 for _ in range(Ne8)]
    h8 = [0.0] * Ne8
    h8[0] = 1.0
    nbr_set_0 = set(nbrs8[0]) | {0}
    nb8 = [[0.0] * 240 for _ in range(Ne8)]
    nh8 = [0.0] * Ne8
    r8_step = [0.0] * Ne8
    for x in range(Ne8):
        rx = omk8 * (sum(b8[x]) / 240.0) + k8 * h8[x]
        r8_step[x] = rx
        two_r = 2.0 * rx
        nx_row = nbrs8[x]
        bx = b8[x]
        for e_i in range(240):
            nb8[nx_row[e_i]][opp8[e_i]] = two_r - bx[e_i]
        nh8[x] = two_r - h8[x]
    e8_t1_leak = max(abs(r8_step[x]) + abs(nh8[x]) + max(abs(q) for q in nb8[x]) for x in range(Ne8) if x not in nbr_set_0)

    # 240-root Q(E_8) causal 2-step recurrence in radial Hankel q-space (l=0 and l=2)
    nq = 1000
    q_max = 8.0
    dq = q_max / nq
    qs = [(i + 0.5) * dq for i in range(nq)]
    omega_8 = 0.35
    T_8 = 120  # c_E8 = sqrt(2 * 0.9 / 8) = 0.47434 -> r_front(96) = 45.54
    # Cycle period T_cyc = 2*pi/0.35 = 17.95 -> sample t in [96..113]
    t8_sample = list(range(96, 114))
    u0_q_hist = [[] for _ in t8_sample]
    u2_q_hist = [[] for _ in t8_sample]
    ramps_8 = [0.5 * (1.0 - math.cos(math.pi * min(1.0, t / 12.0))) for t in range(1, T_8 + 1)]
    for q in qs:
        rq = math.sqrt(2.0) * q
        gam_rad = 48.0 * bessel_j_list(3, rq)[3] / (rq ** 3)
        win0 = math.exp(-0.5 * (q / 0.85) ** 2)
        win2 = (q * q) * win0
        fac = 2.0 * (omk8 * gam_rad + k8)
        u_p = u_c = 0.0
        for t in range(1, T_8 + 1):
            u_n = fac * u_c - u_p + k8 * ramps_8[t - 1] * math.cos(omega_8 * t)
            u_p, u_c = u_c, u_n
            if 96 <= t <= 113:
                idx_t = t - 96
                u0_q_hist[idx_t].append(u_c * win0)
                u2_q_hist[idx_t].append(u_c * win2)

    r8_list = [12.0, 14.0, 16.0, 18.0, 20.0, 22.0, 24.0, 26.0]
    rms_l0_8d = []
    rms_l2_8d = []
    for r in r8_list:
        s0_list = []
        s2_list = []
        ker0 = [(q ** 7) * (bessel_j_list(3, q * r)[3] / ((q * r) ** 3)) * dq for q in qs]
        ker2 = [(q ** 7) * (bessel_j_list(5, q * r)[5] / ((q * r) ** 3)) * dq for q in qs]
        for idx_t in range(len(t8_sample)):
            u0q = u0_q_hist[idx_t]
            u2q = u2_q_hist[idx_t]
            s0_list.append(sum(k_v * u_v for k_v, u_v in zip(ker0, u0q)))
            s2_list.append(sum(k_v * u_v for k_v, u_v in zip(ker2, u2q)))
        rms_l0_8d.append(math.sqrt(sum(v * v for v in s0_list) / len(s0_list)))
        rms_l2_8d.append(math.sqrt(sum(v * v for v in s2_list) / len(s2_list)))

    p8_rad_l0, r2_8_l0 = fit_loglog_slope(r8_list, rms_l0_8d, negate=True)
    p8_rad_l2, r2_8_l2 = fit_loglog_slope(r8_list, rms_l2_8d, negate=True)
    print(
        f"  [14c.3 8D Q(E_8)] t=1 leak={e8_t1_leak:.1e} | p_rad(l=0)={p8_rad_l0:.4f} (R^2={r2_8_l0:.5f}), "
        f"p_rad(l=2)={p8_rad_l2:.4f} (R^2={r2_8_l2:.5f}, target 3.50)"
    )

    return {
        "timing_s": round(time.time() - t0, 3),
        "rmw_16d_pair_symmetry_diff": rmw_sym_diff,
        "a3_3d_radiation": {
            "grid": [L4, L4, L4],
            "N_fcc": N4,
            "k_stub": 0.25,
            "Omega_1": Omega1,
            "T_1": T1,
            "max_cone_leak_k025": res_orb1["max_cone_leak"],
            "c_rad_k025": round(c_rad_k025, 6),
            "c_rad_k025_pred": round(INV_SQRT2, 6),
            "max_cone_leak_k0": res_orb_k0["max_cone_leak"],
            "c_rad_k0": round(c_rad_k0, 6),
            "c_rad_k0_pred": round(math.sqrt(2.0 / 3.0), 6),
            "multipole_rows": multipole_rows,
            "fitted_p_rad_Uosc_r6_13": round(p_rad_3d, 6),
            "fit_r2_Uosc": round(r2_rad_3d, 6),
            "fitted_p_rad_raw_dt_r6_13": round(p_rad_3d_raw_dt, 6),
            "fit_r2_raw_dt": round(r2_raw_dt, 6),
            "energy_conservation": {
                "max_tot_energy_err_osc": res_osc1["max_energy_bal_err"],
                "max_ball_flux_err_osc": res_osc1["max_ball_bal_err"],
                "max_tot_energy_err_orb": res_orb1["max_energy_bal_err"],
                "P_drive_osc_cyc": round(P_drive_osc, 8),
                "P_rad_R8_osc_cyc": round(P_rad_R8, 8),
                "P_rad_R12_osc_cyc": round(P_rad_R12, 8),
                "P_rad_ramped_hi_R8": round(P_rad_hi_R8, 8),
                "P_rad_ramped_lo_R8": round(P_rad_low_R8, 8),
                "power_ratio_Om1_over_Omlow": round(power_ratio_meas, 4),
                "power_ratio_finite_source_continuum_pred": round(power_ratio_finite_src_pred, 4),
                "omega_ratio_6th_power": round(power_ratio_om6, 4),
            },
            "polarization_audit": {
                "sym2_r3_rank_of_a3_plus": sym_rank,
                "transverse_quad_link_r_coupling": r_quad_coupling,
                "far_field_tidal_hessian": tidal_rows,
            },
        },
        "e8_8d_radiation": {
            "e8_t1_causal_leak": e8_t1_leak,
            "k_stub": k8,
            "c_E8_pred": round(math.sqrt(2.0 * (1.0 - k8) / 8.0), 6),
            "r_vals": r8_list,
            "rms_l0": rms_l0_8d,
            "rms_l2": rms_l2_8d,
            "p8_rad_l0": round(p8_rad_l0, 6),
            "r2_l0": round(r2_8_l0, 6),
            "p8_rad_l2": round(p8_rad_l2, 6),
            "r2_l2": round(r2_8_l2, 6),
        },
    }


def main():
    t_start = time.time()
    print("=== Run 1586: Wave 25B / Phase 2E / Pre-Registered Trial #14 ===")
    print(OPEN_DEBT_1)

    mats = build_clean_crystal_algebra()
    print(f"  [Alg] Clean-crystal 16D 3+5 & REAL integer residual = {mats['err_alg']}")

    res_14a = run_part_14a(mats)
    res_14b = run_part_14b()
    res_14c = run_part_14c(mats)

    total_s = round(time.time() - t_start, 3)
    out = {
        "trial": 14,
        "wave": "25B",
        "phase": "2E",
        "open_debt_1": OPEN_DEBT_1,
        "physics_labels_warning": (
            "All physics labels (horizon, redshift, nonlinear gravity, gravitational wave, "
            "quadrupole, spin-2, polarization) are shape, not a result. ZERO measured physical constants compared."
        ),
        "total_runtime_s": total_s,
        "part_14a": res_14a,
        "part_14b": res_14b,
        "part_14c": res_14c,
    }
    out_path = os.path.join(os.path.dirname(os.path.abspath(__file__)), "results.json")
    with open(out_path, "w") as f:
        json.dump(out, f, indent=2)
    print(f"\n[DONE] Saved {out_path} in {total_s:.3f}s")


if __name__ == "__main__":
    main()

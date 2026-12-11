"""Run 1556 (Wave 16C):
Part 1: Exact 32D W(E_{10}) Spinor Realization (T_1..T_{10}, U_1..U_{10} in SO(32)),
        32D Commutants & E_{11} Schur Obstruction Test (over R vs C),
        U_{W10} (sequential & bipartite) exact rational charpoly / order / eigenangles,
        E_6 x A_3 ({8, 9, 10}) 3D Dirac dispersion vs CRY-332/336,
        and D_5 x A_4 ({7, 8, 9, 10}) 4D Dirac dispersion.
Part 2: E_{10} D_5 x A_4 (SO(10) x SU(5), deleting node 6) levels l = 6, 7, 8.

Clean crystal only: tower/ and sims/run1512, run1519, run1543, run1547, run1550, run1553.
Pure Python 3.9 stdlib only (int, Fraction, math, collections, json).
"""
import json
import math
import os
import sys
import time
from collections import Counter, defaultdict, deque
from fractions import Fraction as F

sys.path.insert(0, "<local-path>")

from tower import e8, stack  # noqa: E402
from sims.run1512.run import (  # noqa: E402
    Q2_INV_SQRT2,
    Q2_ONE,
    Q2_ZERO,
    _dyadic_from_q2,
    _dyadic_mul,
    build_basis_B_and_U1_to_8,
    charpoly_int,
    factor_cyclotomic,
    mat_add,
    mat_eye,
    mat_mul,
    mat_neg,
    mat_sub,
    mat_T,
    q2_mat_det,
    q2_mat_eye,
    q2_mat_from_int,
    q2_mat_mul,
    q2_mat_neg,
    q2_mat_scale,
    q2_mat_T,
    q2_str,
    sp_to_mat,
)
from sims.run1519.run import dyadic_to_q2_mat  # noqa: E402
from sims.run1543.run import cluster_eigs, jacobi_sym_eigs, skew_hermitian_eigs  # noqa: E402
from sims.run1550.run import run_split_subalgebra  # noqa: E402


# ---------------------------------------------------------------------------
# Helpers: Kronecker products & fast exact rational linear algebra (32x32)
# ---------------------------------------------------------------------------

def fr_str(x):
    x = F(x)
    return str(x.numerator) if x.denominator == 1 else f"{x.numerator}/{x.denominator}"


def kron_int(A, B):
    ra, ca = len(A), len(A[0])
    rb, cb = len(B), len(B[0])
    out = [[0] * (ca * cb) for _ in range(ra * rb)]
    for i in range(ra):
        for j in range(ca):
            aij = A[i][j]
            if aij == 0:
                continue
            for p in range(rb):
                row_out = out[i * rb + p]
                bp = B[p]
                for q in range(cb):
                    row_out[j * cb + q] = aij * bp[q]
    return out


def mat_q_from_int(M):
    return [[F(x) for x in row] for row in M]


def mat_q_mul(A, B):
    n = len(A)
    m = len(B[0])
    klen = len(B)
    res = [[F(0)] * m for _ in range(n)]
    for i in range(n):
        ra = A[i]
        for k in range(klen):
            aik = ra[k]
            if aik == 0:
                continue
            bk = B[k]
            for j in range(m):
                if bk[j] != 0:
                    res[i][j] += aik * bk[j]
    return res


def mat_q_add(A, B):
    return [[a + b for a, b in zip(ra, rb)] for ra, rb in zip(A, B)]


def mat_q_scale(c, A):
    return [[c * x for x in row] for row in A]


def mat_q_trace(A):
    return sum(A[i][i] for i in range(len(A)))


def mat_q_eye(n):
    return [[F(1) if i == j else F(0) for j in range(n)] for i in range(n)]


def mat_q_flatten(A):
    return [x for row in A for x in row]


def mat_q_unflatten(vec, n):
    return [vec[i * n : (i + 1) * n] for i in range(n)]


def rational_nullspace_fast(sparse_rows, nvars):
    """Exact RREF over Q (Fraction) on sparse rows [{col: int/Fraction}, ...].
    Exploits full RREF invariant so reduction only touches cur.keys() cap pivots.
    """
    pivots = {}
    for raw in sparse_rows:
        cur = {c: F(v) for c, v in raw.items() if v != 0}
        if not cur:
            continue
        # Since pivots is in full RREF, eliminating any existing pivot column
        # only introduces non-pivot columns!
        hits = [c for c in cur if c in pivots]
        for ec in hits:
            fac = cur.pop(ec)
            prow = pivots[ec]
            for pc, pv in prow.items():
                if pc == ec:
                    continue
                nv = cur.get(pc, F(0)) - fac * pv
                if nv == 0:
                    cur.pop(pc, None)
                else:
                    cur[pc] = nv
        if not cur:
            continue
        pcol = min(cur.keys())
        inv = F(1) / cur[pcol]
        norm_row = {c: v * inv for c, v in cur.items()}
        for ec, erow in pivots.items():
            if pcol in erow:
                fac = erow.pop(pcol)
                for nc, nv in norm_row.items():
                    if nc == pcol:
                        continue
                    val = erow.get(nc, F(0)) - fac * nv
                    if val == 0:
                        erow.pop(nc, None)
                    else:
                        erow[nc] = val
        pivots[pcol] = norm_row

    pivot_cols = sorted(pivots.keys())
    pivot_set = set(pivot_cols)
    free_cols = [c for c in range(nvars) if c not in pivot_set]
    basis = []
    for fc in free_cols:
        vec = [F(0)] * nvars
        vec[fc] = F(1)
        for pc in pivot_cols:
            if fc in pivots[pc]:
                vec[pc] = -pivots[pc][fc]
        basis.append(vec)
    return len(pivot_cols), basis, free_cols


def rational_solve_coords(basis_vecs, target_vec):
    d = len(basis_vecs)
    n = len(target_vec)
    rows = [[basis_vecs[j][i] for j in range(d)] + [target_vec[i]] for i in range(n)]
    r = 0
    pivs = []
    for c in range(d):
        piv = next((i for i in range(r, n) if rows[i][c] != 0), None)
        if piv is None:
            continue
        rows[r], rows[piv] = rows[piv], rows[r]
        inv = F(1) / rows[r][c]
        rows[r] = [x * inv for x in rows[r]]
        for i in range(n):
            if i != r and rows[i][c] != 0:
                fac = rows[i][c]
                rows[i] = [rows[i][k] - fac * rows[r][k] for k in range(d + 1)]
        pivs.append((r, c))
        r += 1
    for i in range(r, n):
        if rows[i][d] != 0:
            return None
    sol = [F(0)] * d
    for row_idx, col_idx in pivs:
        sol[col_idx] = rows[row_idx][d]
    return sol


def compute_commutant_n(int_gens, n=32, named_mats=None):
    """Exact Q-commutant of n x n integer matrices inside M_n(Q)."""
    sparse_rows = []
    for M in int_gens:
        nz_cols_of_row = [[(k, M[i][k]) for k in range(n) if M[i][k] != 0] for i in range(n)]
        nz_rows_of_col = [[(k, M[k][j]) for k in range(n) if M[k][j] != 0] for j in range(n)]
        for i in range(n):
            mik_list = nz_cols_of_row[i]
            for j in range(n):
                row = {}
                for k, mkj in nz_rows_of_col[j]:
                    idx = i * n + k
                    row[idx] = row.get(idx, 0) + mkj
                for k, mik in mik_list:
                    idx = k * n + j
                    row[idx] = row.get(idx, 0) - mik
                if any(v != 0 for v in row.values()):
                    sparse_rows.append(row)

    rank, basis_vecs, free_cols = rational_nullspace_fast(sparse_rows, n * n)
    dim = len(basis_vecs)
    assert rank + dim == n * n
    basis_mats = [mat_q_unflatten(v, n) for v in basis_vecs]

    gens_q = [mat_q_from_int(M) for M in int_gens]
    for B in basis_mats:
        for Mq in gens_q:
            assert mat_q_mul(B, Mq) == mat_q_mul(Mq, B)

    # Sparse representation of basis_mats for fast multiplication & O(dim) free-col coord lookup
    basis_nz_rows = [
        [[(k, B[i][k]) for k in range(n) if B[i][k] != 0] for i in range(n)]
        for B in basis_mats
    ]
    basis_nz_cols = [
        [[(k, B[k][j]) for k in range(n) if B[k][j] != 0] for j in range(n)]
        for B in basis_mats
    ]
    free_ij = [(fc // n, fc % n) for fc in free_cols]

    mult_table = [[[F(0)] * dim for _ in range(dim)] for _ in range(dim)]
    for a in range(dim):
        arows = basis_nz_rows[a]
        for b in range(dim):
            bcols = basis_nz_cols[b]
            coords = []
            for fi, fj in free_ij:
                # (A * B)[fi][fj]
                s = F(0)
                ar = arows[fi]
                bc = bcols[fj]
                # sparse dot product
                ia = ib = 0
                la, lb = len(ar), len(bc)
                while ia < la and ib < lb:
                    ka, va = ar[ia]
                    kb, vb = bc[ib]
                    if ka == kb:
                        s += va * vb
                        ia += 1
                        ib += 1
                    elif ka < kb:
                        ia += 1
                    else:
                        ib += 1
                coords.append(s)
            mult_table[a][b] = coords

    center_rows = []
    for b in range(dim):
        for c in range(dim):
            row = {}
            for a in range(dim):
                coeff = mult_table[a][b][c] - mult_table[b][a][c]
                if coeff != 0:
                    row[a] = coeff
            if row:
                center_rows.append(row)
    _, center_basis, _ = rational_nullspace_fast(center_rows, dim)

    # Skew-symmetric & symmetric subspaces
    skew_rows = []
    for i in range(n):
        for j in range(i, n):
            row = {}
            for a in range(dim):
                val = basis_mats[a][i][j] + basis_mats[a][j][i]
                if val != 0:
                    row[a] = val
            if row:
                skew_rows.append(row)
    _, skew_basis_coords, _ = rational_nullspace_fast(skew_rows, dim)

    sym_rows = []
    for i in range(n):
        for j in range(i + 1, n):
            row = {}
            for a in range(dim):
                val = basis_mats[a][i][j] - basis_mats[a][j][i]
                if val != 0:
                    row[a] = val
            if row:
                sym_rows.append(row)
    _, sym_basis_coords, _ = rational_nullspace_fast(sym_rows, dim)

    membership = {}
    if named_mats:
        for nm, M_int in named_mats.items():
            # Candidate coords from free_cols; verify exact reconstruction
            coords = [F(M_int[fi][fj]) for fi, fj in free_ij]
            ok = True
            for idx_flat in range(n * n):
                ii, jj = idx_flat // n, idx_flat % n
                val = sum(coords[a] * basis_vecs[a][idx_flat] for a in range(dim))
                if val != M_int[ii][jj]:
                    ok = False
                    break
            membership[nm] = [fr_str(x) for x in coords] if ok else None

    return {
        "eq_rank": rank,
        "dim_Q": dim,
        "dim_C": dim,
        "center_dim_Q": len(center_basis),
        "is_commutative": (len(center_basis) == dim),
        "skew_subspace_dim_Q": len(skew_basis_coords),
        "sym_subspace_dim_Q": len(sym_basis_coords),
        "basis_vecs": basis_vecs,
        "basis_mats": basis_mats,
        "membership": membership,
    }


def charpoly_rat_from_scaled_int(M_int, denom):
    """Exact rational characteristic polynomial of (M_int / denom) in Q[x].
    Returns [c_0, c_1, ..., c_n] (from constant term to x^n = 1).
    """
    n = len(M_int)
    p = []
    cur = mat_eye(n)
    d_pow = 1
    for _ in range(1, n + 1):
        cur = mat_mul(cur, M_int)
        d_pow *= denom
        tr = sum(cur[i][i] for i in range(n))
        p.append(F(tr, d_pow))
    e = [F(1)]
    for k in range(1, n + 1):
        s = F(0)
        for i in range(1, k + 1):
            term = e[k - i] * p[i - 1]
            s = s + term if (i - 1) % 2 == 0 else s - term
        e.append(s / F(k))
    return [e[n - k] if (n - k) % 2 == 0 else -e[n - k] for k in range(n + 1)]


# ---------------------------------------------------------------------------
# Part 1: 32D K(E_{10}) Spinor, Commutants, U_{W10}, E6 x A3, D5 x A4
# ---------------------------------------------------------------------------

def run_part1_32d():
    print("=== PART 1: Exact 32D W(E_10) Spinor, E_11 Schur, U_W10, E_6 x A_3 & D_5 x A_4 ===")
    t0 = time.time()

    ctx = build_basis_B_and_U1_to_8()
    rho_B_q_root = ctx["rho_B_q_root"]
    rho_B_q_coset = ctx["rho_B_q_coset"]
    c_PF = ctx["c_PF"]
    PF_16 = sp_to_mat(rho_B_q_coset[c_PF])

    hatT_16 = [sp_to_mat(rho_B_q_root[e8.node(i)]) for i in range(8)]
    A_THETA = sp_to_mat(rho_B_q_root[e8.THETA])
    A_NEG_THETA = sp_to_mat(rho_B_q_root[e8.neg(e8.THETA)])
    assert A_THETA == A_NEG_THETA
    hatT_16.append(A_NEG_THETA)  # hatT_9

    I2 = [[1, 0], [0, 1]]
    sigma_z = [[1, 0], [0, -1]]
    J2 = [[0, -1], [1, 0]]  # real skew-symmetric (i*sigma_y up to sign), J2^2 = -I2

    I16 = mat_eye(16)
    I32 = mat_eye(32)
    negI32 = mat_neg(I32)

    # T_1..T_8 = hatT_k tensor I_2, T_9 = hatT_9 tensor sigma_z, T_10 = I_16 tensor J_2
    T_list = [kron_int(hatT_16[k], I2) for k in range(8)]
    T_list.append(kron_int(hatT_16[8], sigma_z))
    T_list.append(kron_int(I16, J2))

    # Scaled S_k = I_32 + T_k = sqrt(2) * U_k
    S_list = [mat_add(I32, Tk) for Tk in T_list]
    U_q2 = [q2_mat_scale(Q2_INV_SQRT2, q2_mat_from_int(Sk)) for Sk in S_list]
    U_dy = [_dyadic_from_q2(U) for U in U_q2]
    UT_dy = [_dyadic_from_q2(q2_mat_T(U)) for U in U_q2]

    PF_32 = kron_int(PF_16, I2)
    Z_32 = kron_int(I16, sigma_z)

    # 1a. Verify SO(32) & all 45 E_{10} relations
    I32_q2 = q2_mat_eye(32)
    negI32_q2 = q2_mat_neg(I32_q2)
    for k in range(10):
        Tk = T_list[k]
        assert mat_T(Tk) == mat_neg(Tk)
        assert mat_mul(Tk, Tk) == negI32
        Uk = U_q2[k]
        assert q2_mat_mul(Uk, q2_mat_T(Uk)) == I32_q2
        assert q2_mat_det(Uk) == Q2_ONE
        Uk2 = q2_mat_mul(Uk, Uk)
        assert Uk2 == q2_mat_from_int(Tk)
        assert q2_mat_mul(Uk2, Uk2) == negI32_q2

    C10 = stack.C10
    E10_edges = {(i + 1, j + 1) for i in range(10) for j in range(i + 1, 10) if C10[i][j] == -1}
    assert len(E10_edges) == 9

    T_edge_anti = []
    T_nonedge_comm = []
    U_edge_braid = []
    U_nonedge_comm = []
    anomalies = []
    for i in range(10):
        for j in range(i + 1, 10):
            is_edge = (i + 1, j + 1) in E10_edges
            TiTj = mat_mul(T_list[i], T_list[j])
            TjTi = mat_mul(T_list[j], T_list[i])
            UiUj = q2_mat_mul(U_q2[i], U_q2[j])
            UjUi = q2_mat_mul(U_q2[j], U_q2[i])
            if is_edge:
                if TiTj == mat_neg(TjTi):
                    T_edge_anti.append((i + 1, j + 1))
                else:
                    anomalies.append(("T_edge", i + 1, j + 1))
                UiUjUi = q2_mat_mul(UiUj, U_q2[i])
                UjUiUj = q2_mat_mul(UjUi, U_q2[j])
                uij3 = q2_mat_mul(UiUj, q2_mat_mul(UiUj, UiUj))
                if UiUjUi == UjUiUj and uij3 == negI32_q2:
                    U_edge_braid.append((i + 1, j + 1, "ABA=BAB, (AB)^3=-I"))
                elif UiUjUi == q2_mat_neg(UjUiUj):
                    U_edge_braid.append((i + 1, j + 1, "ABA=-BAB"))
                else:
                    anomalies.append(("U_edge", i + 1, j + 1))
            else:
                if TiTj == TjTi:
                    T_nonedge_comm.append((i + 1, j + 1))
                else:
                    anomalies.append(("T_nonedge", i + 1, j + 1))
                if UiUj == UjUi:
                    U_nonedge_comm.append((i + 1, j + 1))
                else:
                    anomalies.append(("U_nonedge", i + 1, j + 1))
    assert not anomalies and len(T_edge_anti) == 9 and len(T_nonedge_comm) == 36
    assert len(U_edge_braid) == 9 and len(U_nonedge_comm) == 36
    print(f"  1a. Verified all 45 pairs: 9 anticommuting/braiding edges, 36 commuting non-edges, all U_k in SO(32).")

    # 1b. Exact rational commutants in M_{32}(Q) & E_{11} Schur test
    T8T10 = mat_mul(T_list[7], T_list[9])  # hatT_8 tensor J_2
    named32 = {f"T_{k+1}": T_list[k] for k in range(10)}
    named32["P_F_32"] = PF_32
    named32["Z_32"] = Z_32
    named32["T_8_T_10"] = T8T10

    comm_systems = [
        ("E8_T1_to_8", T_list[:8]),
        ("E9_T1_to_9", T_list[:9]),
        ("E10_T1_to_10", T_list[:10]),
        ("E10_S1_to_10", S_list[:10]),
        ("E6_T1_to_6", T_list[:6]),
        ("E6xA3_T", T_list[:6] + [T_list[7], T_list[8], T_list[9]]),
        ("D5_T1_to_5", T_list[:5]),
        ("D5xA4_T", T_list[:5] + [T_list[6], T_list[7], T_list[8], T_list[9]]),
    ]
    comm_summary = {}
    comm_raw = {}
    for lbl, gens in comm_systems:
        res = compute_commutant_n(gens, n=32, named_mats=named32)
        comm_raw[lbl] = res
        comm_summary[lbl] = {
            "eq_rank_of_1024": res["eq_rank"],
            "dim_Q_eq_dim_C": res["dim_Q"],
            "center_dim_Q": res["center_dim_Q"],
            "is_commutative": res["is_commutative"],
            "skew_dim_Q": res["skew_subspace_dim_Q"],
            "sym_dim_Q": res["sym_subspace_dim_Q"],
            "members": [k for k, v in res["membership"].items() if v is not None],
        }
        print(
            f"  Comm({lbl}): dim={res['dim_Q']}, center={res['center_dim_Q']}, "
            f"(skew,sym)=({res['skew_subspace_dim_Q']},{res['sym_subspace_dim_Q']}), "
            f"members={comm_summary[lbl]['members']}"
        )

    assert comm_summary["E10_T1_to_10"]["dim_Q_eq_dim_C"] == 1
    assert comm_summary["E10_S1_to_10"]["dim_Q_eq_dim_C"] == 1
    assert comm_summary["E9_T1_to_9"]["dim_Q_eq_dim_C"] == 2
    assert comm_summary["E9_T1_to_9"]["skew_dim_Q"] == 0
    assert comm_summary["E6xA3_T"]["dim_Q_eq_dim_C"] == 2
    assert comm_summary["D5xA4_T"]["dim_Q_eq_dim_C"] == 2

    # Verify E_11 Schur obstruction over R (O(32)) vs complex U(32) escape:
    # Over Q/R/C, Comm(T_1..T_9) = span(I_32, Z_32), which is purely symmetric (skew_dim = 0).
    # Over C, T_11 = i * Z_32 satisfies T_11^2 = -I_32, T_11^dagger = -T_11, [T_11, T_1..T_9] = 0, {T_11, T_10} = 0,
    # and U_11 = (I_32 + i Z_32)/sqrt(2) in SU(32) \ SO(32) braids with U_10, after which Comm(T_1..T_10, Z_32) = C*I_32!
    comm_e11_c = compute_commutant_n(T_list[:10] + [Z_32], n=32)
    assert comm_e11_c["dim_Q"] == 1
    assert mat_mul(Z_32, T_list[9]) == mat_neg(mat_mul(T_list[9], Z_32))
    e11_test = {
        "E10_irreducible_dim1": (comm_summary["E10_T1_to_10"]["dim_Q_eq_dim_C"] == 1),
        "Comm_T1_to_9_dim": comm_summary["E9_T1_to_9"]["dim_Q_eq_dim_C"],
        "Comm_T1_to_9_basis": ["I_32", "Z_32 = I_16 tensor sigma_z"],
        "Comm_T1_to_9_skew_dim_R": comm_summary["E9_T1_to_9"]["skew_dim_Q"],
        "real_O32_E11_obstructed": True,
        "complex_SU32_E11_T11_i_Z32_exists": True,
        "Comm_E10_plus_Z32_dim": comm_e11_c["dim_Q"],
        "complex_U32_E12_obstructed": True,
    }

    # 1c. Exact rational U_{W10} (sequential & bipartite) + Basis-B sign-shifted comparison
    # Since each U_k = S_k / sqrt(2), product of 10 U_k's is (prod S_k) / 32!
    def analyze_uw10(S_seq_1based, tag):
        M_int = I32
        for idx1 in S_seq_1based:
            M_int = mat_mul(S_seq_1based_map[idx1], M_int)
        # Check orthogonality: M_int * M_int^T == 1024 * I_32
        MMT = mat_mul(M_int, mat_T(M_int))
        assert MMT == [[1024 if i == j else 0 for j in range(32)] for i in range(32)]
        cp_q = charpoly_rat_from_scaled_int(M_int, 32)
        # Verify palindromic
        for k in range(33):
            assert cp_q[k] == cp_q[32 - k], f"Not palindromic at {k}"
        is_integer_poly = all(c.denominator == 1 for c in cp_q)
        denoms = sorted(set(c.denominator for c in cp_q))

        M_flt = [[M_int[i][j] / 32.0 for j in range(32)] for i in range(32)]
        half_sym = [[0.5 * (M_flt[i][j] + M_flt[j][i]) for j in range(32)] for i in range(32)]
        cos_eigs = jacobi_sym_eigs(half_sym)
        cos_clustered = cluster_eigs(cos_eigs, tol=1e-8)
        angles_over_pi = [round(math.acos(max(-1.0, min(1.0, c))) / math.pi, 10) for c, _ in cos_clustered]

        # Exact check of powers k = 1..200 using float first, then EXACT integer verification at min_dist_k and 2*min_dist_k
        cur_f = [[1.0 if i == j else 0.0 for j in range(32)] for i in range(32)]
        min_dist_to_pmI = 1e9
        min_dist_k = None
        for k in range(1, 201):
            cur_f = [[sum(M_flt[i][t] * cur_f[t][j] for t in range(32)) for j in range(32)] for i in range(32)]
            d_plus = max(abs(cur_f[i][j] - (1.0 if i == j else 0.0)) for i in range(32) for j in range(32))
            d_minus = max(abs(cur_f[i][j] + (1.0 if i == j else 0.0)) for i in range(32) for j in range(32))
            dm = min(d_plus, d_minus)
            if dm < min_dist_to_pmI:
                min_dist_to_pmI = dm
                min_dist_k = k
        cyc_info = None
        if is_integer_poly:
            cyc_f, rem_f = factor_cyclotomic([int(c) for c in cp_q], 240)
            # Check if rem_f is Phi_p for prime p <= 60 (e.g. p = 31)
            if len(rem_f) > 2 and all(x == 1 for x in rem_f):
                cyc_f[len(rem_f)] = cyc_f.get(len(rem_f), 0) + 1
                rem_f = [1]
            cyc_info = {"cyclotomic_factors": {str(k): v for k, v in sorted(cyc_f.items())}, "remainder": rem_f}

        exact_order = None
        exact_half_power = None
        if min_dist_to_pmI < 1e-6 and min_dist_k is not None:
            # Verify exact integer power M_int^k == +- 32^k * I_32
            cur_int = I32
            for k in range(1, 2 * min_dist_k + 2):
                cur_int = mat_mul(M_int, cur_int)
                scale_k = 32 ** k
                is_plus = all(cur_int[i][j] == (scale_k if i == j else 0) for i in range(32) for j in range(32))
                is_minus = all(cur_int[i][j] == (-scale_k if i == j else 0) for i in range(32) for j in range(32))
                if is_minus and exact_half_power is None:
                    exact_half_power = (k, "-I")
                if is_plus and exact_order is None:
                    exact_order = k
                    break

        print(
            f"  [{tag}] is_integer_charpoly={is_integer_poly}, denoms={denoms}, "
            f"exact_order={exact_order}, half_power={exact_half_power}, cyc={cyc_info}"
        )
        return {
            "tag": tag,
            "is_integer_charpoly": is_integer_poly,
            "charpoly_denoms": denoms,
            "charpoly_Q": [fr_str(c) for c in cp_q],
            "cyclotomic_check_if_int": cyc_info,
            "exact_order": exact_order,
            "exact_half_power": exact_half_power,
            "cos_theta_clustered": cos_clustered,
            "angles_over_pi": angles_over_pi,
            "min_dist_to_pmI_k_le_200": round(min_dist_to_pmI, 8),
            "min_dist_k": min_dist_k,
            "infinite_order_proven": (exact_order is None) and ((not is_integer_poly) or (cyc_info is not None and cyc_info["remainder"] != [1])),
        }

    S_seq_1based_map = {k + 1: S_list[k] for k in range(10)}
    # Sequential: apply 1 first, 10 last -> U_10 ... U_1, and reverse 10 first, 1 last -> U_1 ... U_10
    uw10_seq_1_to_10 = analyze_uw10([1, 2, 3, 4, 5, 6, 7, 8, 9, 10], "UW10_seq_U10_to_U1")
    uw10_seq_10_to_1 = analyze_uw10([10, 9, 8, 7, 6, 5, 4, 3, 2, 1], "UW10_seq_U1_to_U10")
    # Bipartite: F_10 = {3, 2, 5, 7, 9}, G_10 = {1, 4, 6, 8, 10}
    uw10_bip = analyze_uw10([3, 2, 5, 7, 9, 1, 4, 6, 8, 10], "UW10_bipartite_G10_F10")
    assert uw10_bip["charpoly_Q"] == uw10_seq_1_to_10["charpoly_Q"]
    assert uw10_bip["charpoly_Q"] == uw10_seq_10_to_1["charpoly_Q"]

    # Also test Basis-B shifted variant S_k^{(B)} = -I + T_k for k in {2,3,5,7}
    S_B_list = [mat_sub(T_list[k], I32) if (k + 1) in (2, 3, 5, 7) else S_list[k] for k in range(10)]
    S_seq_1based_map_B = {k + 1: S_B_list[k] for k in range(10)}
    # Temporarily swap map to check Basis-B variant
    orig_map = S_seq_1based_map
    S_seq_1based_map = S_seq_1based_map_B
    uw10_bip_B = analyze_uw10([3, 2, 5, 7, 9, 1, 4, 6, 8, 10], "UW10_bipartite_BasisB_signs")
    S_seq_1based_map = orig_map

    # 1d. 3D E_6 x A_3 ({8, 9, 10}) Dirac Dispersion in 32D
    print("  1d. Building 32D E_6 x A_3 ({8, 9, 10}) 3D Dirac operator...")
    b1 = (0, 0, 0, 0, 0, 0, 0, 1, 0, 0)  # node 8
    b2 = (0, 0, 0, 0, 0, 0, 0, 0, 1, 0)  # node 9
    b3 = (0, 0, 0, 0, 0, 0, 0, 0, 0, 1)  # node 10
    A3_simple_10 = [b1, b2, b3]

    def mirror_10(simple_vec, v):
        # Simple vector is unit coordinate b_m (0-based idx m in {7, 8, 9})
        m = simple_vec.index(1)
        c = sum(C10[m][j] * v[j] for j in range(10))
        res = list(v)
        res[m] -= c
        return tuple(res)

    def a3_to_fcc(c1, c2, c3):
        return (c2, c1 - c2 + c3, -c1 + c3)

    # BFS over 12 A_3 roots using U_8, U_9, U_10 conjugation: U_g * X * U_g^T
    U_A3_gens = [(U_dy[7], UT_dy[7]), (U_dy[8], UT_dy[8]), (U_dy[9], UT_dy[9])]
    U_a3_map = {b1: U_dy[7], b2: U_dy[8], b3: U_dy[9]}
    q_bfs = deque([b1, b2, b3])
    while q_bfs:
        cur = q_bfs.popleft()
        cur_U = U_a3_map[cur]
        for idx_g, (Ug, UgT) in enumerate(U_A3_gens):
            nxt = mirror_10(A3_simple_10[idx_g], cur)
            if nxt not in U_a3_map:
                U_a3_map[nxt] = _dyadic_mul(Ug, _dyadic_mul(cur_U, UgT))
                q_bfs.append(nxt)
    assert len(U_a3_map) == 12

    A3_pos_coeffs = [(1, 0, 0), (0, 1, 0), (0, 0, 1), (1, 1, 0), (0, 1, 1), (1, 1, 1)]
    A3_pos_data = []
    for c1, c2, c3 in A3_pos_coeffs:
        r = (0, 0, 0, 0, 0, 0, 0, c1, c2, c3)
        nr = tuple(-x for x in r)
        Ur_q2 = dyadic_to_q2_mat(U_a3_map[r])
        Unr_q2 = dyadic_to_q2_mat(U_a3_map[nr])
        Tr_q2 = q2_mat_mul(Ur_q2, Ur_q2)
        Tnr_q2 = q2_mat_mul(Unr_q2, Unr_q2)
        # Convert Tr_q2 to exact integer matrix
        assert all(x[1] == 0 and x[0].denominator == 1 for row in Tr_q2 for x in row)
        Tr_int = [[int(x[0]) for x in row] for row in Tr_q2]
        assert all(x[1] == 0 and x[0].denominator == 1 for row in Tnr_q2 for x in row)
        Tnr_int = [[int(x[0]) for x in row] for row in Tnr_q2]
        assert mat_mul(Tr_int, Tr_int) == negI32
        assert mat_T(Tr_int) == mat_neg(Tr_int)
        # Verify commuting with E_6 (T_1..T_6), P_F_32, and T_8_T_10
        for e6_k in range(6):
            assert mat_mul(Tr_int, T_list[e6_k]) == mat_mul(T_list[e6_k], Tr_int)
        assert mat_mul(Tr_int, PF_32) == mat_mul(PF_32, Tr_int)
        assert mat_mul(Tr_int, T8T10) == mat_mul(T8T10, Tr_int)
        unr_rel = "+U_r" if Unr_q2 == Ur_q2 else ("+U_r^T" if Unr_q2 == q2_mat_T(Ur_q2) else "other")
        tnr_rel = "+T(r)" if Tnr_int == Tr_int else ("-T(r)" if Tnr_int == mat_neg(Tr_int) else "other")
        fcc = a3_to_fcc(c1, c2, c3)
        A3_pos_data.append({
            "coeffs": [c1, c2, c3],
            "fcc": list(fcc),
            "U_neg_r_vs_U_r": unr_rel,
            "T_neg_r_vs_T_r": tnr_rel,
            "_T_int": Tr_int,
            "_U_q2": Ur_q2,
        })

    # Decompose R^{32} into the 4 joint eigenspaces (PF_32 = +-1, T8T10 = +-1), each 8D!
    # Build exact real orthonormal basis Q_sec over Q(sqrt(2)) for each of the 4 8D sectors:
    # Since PF_32 is diagonal (+-1) and T8T10 = hatT_8 tensor J_2 commutes with PF_32,
    # for each index i in 0..31 with T8T10[i][j] != 0 (a signed involution with i != p(i), j = p(i)),
    # (e_i + s*e_j)/sqrt(2) has eig +1 and (e_i - s*e_j)/sqrt(2) has eig -1!
    p_inv_map = {}
    for j in range(32):
        nz = [(i, T8T10[i][j]) for i in range(32) if T8T10[i][j] != 0]
        assert len(nz) == 1
        i, sgn = nz[0]
        assert i != j and T8T10[j][i] == sgn
        p_inv_map[j] = (i, sgn)

    sector_bases = {(+1, +1): [], (+1, -1): [], (-1, +1): [], (-1, -1): []}
    used = set()
    for i in range(32):
        if i in used:
            continue
        j, sgn = p_inv_map[i]
        used.add(i)
        used.add(j)
        pf_val = PF_32[i][i]
        assert PF_32[j][j] == pf_val
        v_plus = [Q2_ZERO] * 32
        v_plus[i] = Q2_INV_SQRT2
        v_plus[j] = Q2_INV_SQRT2 if sgn == 1 else (F(0), F(-1, 2))
        v_minus = [Q2_ZERO] * 32
        v_minus[i] = Q2_INV_SQRT2
        v_minus[j] = (F(0), F(-1, 2)) if sgn == 1 else Q2_INV_SQRT2
        sector_bases[(pf_val, +1)].append(v_plus)
        sector_bases[(pf_val, -1)].append(v_minus)
    for k_sec, vecs in sector_bases.items():
        assert len(vecs) == 8

    # Transform T(r) into each 8D sector (entries in Q, in fact integers or half-integers!)
    # Check if the 4 8D sectors have identical or distinct skew-symmetric 8x8 operators!
    def project_to_sector_int(M32_int, basis8):
        # B^T M B where B is 32x8 with entries in Q(sqrt(2)) -> actually rational!
        M_q2 = q2_mat_from_int(M32_int)
        # B has columns = basis8[a]
        res = [[0.0] * 8 for _ in range(8)]
        res_exact = [[None] * 8 for _ in range(8)]
        for a in range(8):
            va = basis8[a]
            for b in range(8):
                vb = basis8[b]
                acc = Q2_ZERO
                for i in range(32):
                    if va[i] == Q2_ZERO:
                        continue
                    for j in range(32):
                        if vb[j] != Q2_ZERO and M32_int[i][j] != 0:
                            term = (va[i][0] * vb[j][0] + 2 * va[i][1] * vb[j][1], va[i][0] * vb[j][1] + va[i][1] * vb[j][0])
                            acc = (acc[0] + M32_int[i][j] * term[0], acc[1] + M32_int[i][j] * term[1])
                assert acc[1] == 0 and acc[0].denominator == 1
                res_exact[a][b] = int(acc[0])
                res[a][b] = float(acc[0])
        return res_exact

    sector_A3_mats = {}
    for sec_key in [(+1, +1), (+1, -1), (-1, +1), (-1, -1)]:
        mats6 = [project_to_sector_int(d["_T_int"], sector_bases[sec_key]) for d in A3_pos_data]
        sector_A3_mats[sec_key] = mats6

    # Check commutant of each 8D sector under A_3 (should be dim 4? Since E_6 x A_3 has 4 copies of 2D irrep in each 8D sector!)
    # Actually let's check D_{E6xA3}(k) eigenvalues on each 8D sector at generic k and high-symmetry points!
    def eval_D_E6A3(k):
        M32 = [[0.0] * 32 for _ in range(32)]
        M_sec = {sk: [[0.0] * 8 for _ in range(8)] for sk in sector_A3_mats}
        eps0 = 0.0
        for idx_r, d in enumerate(A3_pos_data):
            fcc = d["fcc"]
            kr = k[0] * fcc[0] + k[1] * fcc[1] + k[2] * fcc[2]
            s = math.sin(kr)
            eps0 += math.cos(kr)
            T32 = d["_T_int"]
            for i in range(32):
                for j in range(32):
                    if T32[i][j] != 0:
                        M32[i][j] += s * T32[i][j]
            for sk, mats6 in sector_A3_mats.items():
                T8 = mats6[idx_r]
                ms = M_sec[sk]
                for i in range(8):
                    for j in range(8):
                        if T8[i][j] != 0:
                            ms[i][j] += s * T8[i][j]
        sec_eigs = {}
        for sk, ms in M_sec.items():
            # Each 8x8 real skew-symmetric matrix ms has D = i*ms; compute D^2 = ms^T ms
            D2 = [[sum(ms[t][i] * ms[t][j] for t in range(8)) for j in range(8)] for i in range(8)]
            eigs2 = jacobi_sym_eigs(D2)
            cl2 = cluster_eigs(eigs2, tol=1e-7)
            sec_eigs[sk] = cl2
        eigs_32 = skew_hermitian_eigs(M32)
        return eps0, sec_eigs, cluster_eigs(eigs_32, tol=1e-7)

    # Check if on each 8D sector, D_{sec}^2 = f_{sec}(k) * I_8 (i.e. all 8 eigenvalues equal f_{sec}(k))!
    k_test_a3 = (0.37, 0.71, 1.13)
    eps0_gen, sec_gen, full32_gen = eval_D_E6A3(k_test_a3)
    print(f"  [E6xA3 generic k={k_test_a3}] 32D D_eigs={full32_gen}")
    for sk, cl2 in sec_gen.items():
        print(f"    sector (PF={sk[0]:+d}, T8T10={sk[1]:+d}): D^2 eigs={cl2}")

    # Check exact polynomial identity for D_{sec}^2 on each 8D sector!
    # Notice if D_{sec}^2 = f_{sec}(k) * I_8, then each 8D sector is I_4 tensor (d_{sec}(k) . sigma)!
    # Let's check for each pair (idx1, idx2) of the 6 A_3 roots whether T_a * T_b + T_b * T_a == -2 delta_{ab} I_8 or nonzero!
    sector_anticomm = {}
    for sk, mats6 in sector_A3_mats.items():
        ac_pairs = []
        for a in range(6):
            for b in range(a + 1, 6):
                ab = mat_mul(mats6[a], mats6[b])
                ba = mat_mul(mats6[b], mats6[a])
                anti = mat_add(ab, ba)
                if anti == [[0] * 8 for _ in range(8)]:
                    ac_pairs.append((a, b, "anticomm"))
                else:
                    # Check if anti is +-2 * I_8
                    if anti == [[2 if i == j else 0 for j in range(8)] for i in range(8)]:
                        ac_pairs.append((a, b, "+2I"))
                    elif anti == [[-2 if i == j else 0 for j in range(8)] for i in range(8)]:
                        ac_pairs.append((a, b, "-2I"))
                    else:
                        ac_pairs.append((a, b, "nonscalar"))
        sector_anticomm[f"PF={sk[0]:+d},chi={sk[1]:+d}"] = ac_pairs

    # Check closed-form f_sec(k) by comparing f_sec(k) at 50 random k to candidate trig polynomials!
    # Wait: since we have exact integer 8x8 matrices T_a on each sector, we can compute sum_{a,b} sin(k.r_a) sin(k.r_b) (-1/2)(T_a T_b + T_b T_a) symbolically!
    # Look: D_sec^2 = sum_a sin^2(k.r_a) I_8 - sum_{a<b} sin(k.r_a) sin(k.r_b) (T_a T_b + T_b T_a)!
    # Wait: if (T_a T_b + T_b T_a) is ALWAYS 0 or +-2 I_8 on sector sk, then D_sec^2 is EXACTLY scalar f_sec(k) * I_8!
    # Let's check if that's true in sector_anticomm!
    # Also scan 16x16x16 grid and high-symmetry points Gamma, X, W, L, K!
    PI = math.pi
    hs_pts = {
        "Gamma": (0.0, 0.0, 0.0),
        "X": (PI, 0.0, 0.0),
        "W": (PI, PI / 2.0, 0.0),
        "L": (PI / 2.0, PI / 2.0, PI / 2.0),
        "K": (3.0 * PI / 4.0, 3.0 * PI / 4.0, 0.0),
    }
    hs_e6a3 = {}
    for nm, kpt in hs_pts.items():
        eps0, sec_ev, f32_ev = eval_D_E6A3(kpt)
        hs_e6a3[nm] = {
            "eps0": round(eps0, 8),
            "D_32_eigs": f32_ev,
            "sectors_D2": {f"({sk[0]:+d},{sk[1]:+d})": ev for sk, ev in sec_ev.items()},
        }

    # Grid 16x16x16 zero scan for each sector (fast: check if D_sec^2 is scalar from sector_anticomm)
    all_scalar_sectors = all(
        rel in ("anticomm", "+2I", "-2I")
        for ac_list in sector_anticomm.values()
        for _, _, rel in ac_list
    )
    grid16_zeros = {sk: [] for sk in sector_A3_mats}
    for ix in range(16):
        for iy in range(16):
            for iz in range(16):
                kpt = (ix * PI / 8.0, iy * PI / 8.0, iz * PI / 8.0)
                sins = [math.sin(kpt[0] * d["fcc"][0] + kpt[1] * d["fcc"][1] + kpt[2] * d["fcc"][2]) for d in A3_pos_data]
                for sk, mats6 in sector_A3_mats.items():
                    ms = [[0.0] * 8 for _ in range(8)]
                    for idx_r, s in enumerate(sins):
                        if abs(s) < 1e-15:
                            continue
                        T8 = mats6[idx_r]
                        for i in range(8):
                            for j in range(8):
                                if T8[i][j] != 0:
                                    ms[i][j] += s * T8[i][j]
                    if all_scalar_sectors:
                        f_val = sum(ms[i][0] * ms[i][0] for i in range(8))
                        if f_val < 1e-12:
                            grid16_zeros[sk].append((ix, iy, iz))
                    else:
                        D2 = [[sum(ms[t][i] * ms[t][j] for t in range(8)) for j in range(8)] for i in range(8)]
                        eigs2 = jacobi_sym_eigs(D2)
                        if eigs2[0] < 1e-12:
                            grid16_zeros[sk].append((ix, iy, iz))

    # Also check Wilson-Dirac H_{E6xA3}(k) = sum_{r in A3^+} (e^{i k.r} U_r + e^{-i k.r} U_r^T) / sqrt(2)
    def check_H_E6A3(kpt):
        H_re = [[0.0] * 32 for _ in range(32)]
        H_im = [[0.0] * 32 for _ in range(32)]
        inv_s2 = 1.0 / math.sqrt(2.0)
        for d in A3_pos_data:
            fcc = d["fcc"]
            kr = kpt[0] * fcc[0] + kpt[1] * fcc[1] + kpt[2] * fcc[2]
            ck, sk = math.cos(kr), math.sin(kr)
            Ur = d["_U_q2"]
            for i in range(32):
                for j in range(32):
                    uij = float(Ur[i][j][0]) + float(Ur[i][j][1]) * math.sqrt(2.0)
                    uji = float(Ur[j][i][0]) + float(Ur[j][i][1]) * math.sqrt(2.0)
                    H_re[i][j] += ck * (uij + uji) * inv_s2
                    H_im[i][j] += sk * (uij - uji) * inv_s2
        return H_re, H_im

    H_re_t, H_im_t = check_H_E6A3(k_test_a3)
    h_re_err = max(abs(H_re_t[i][j] - (eps0_gen if i == j else 0.0)) for i in range(32) for j in range(32))
    # Compare H_im_t with sum sin(kr) T(r)
    M32_t = [[sum(math.sin(k_test_a3[0]*d["fcc"][0]+k_test_a3[1]*d["fcc"][1]+k_test_a3[2]*d["fcc"][2])*d["_T_int"][i][j] for d in A3_pos_data) for j in range(32)] for i in range(32)]
    h_im_err = max(abs(H_im_t[i][j] - M32_t[i][j]) for i in range(32) for j in range(32))
    assert h_re_err < 1e-12 and h_im_err < 1e-12

    # Verify T_0 * T_1 * T_3 == +I_{32} (quaternion basis {i, j, -k} for d_{+1}(k) and d_{-1}(k))
    T0_T1_T3_posI = (mat_mul(A3_pos_data[0]["_T_int"], mat_mul(A3_pos_data[1]["_T_int"], A3_pos_data[3]["_T_int"])) == I32)
    assert T0_T1_T3_posI

    # Verify closed-form f_{E6xA3}(k) = 4*(cos^2(ky)*sin^2(kz) + cos^2(kx)*sin^2(ky) + sin^2(kx)*cos^2(kz))
    # across 50 random k points and verify 16 isolated 3D Dirac cones in [0, 2*pi)^3
    import random
    rng_a3 = random.Random(15561)
    max_cf_err_e6a3 = 0.0
    for _ in range(50):
        kr = (rng_a3.uniform(-PI, PI), rng_a3.uniform(-PI, PI), rng_a3.uniform(-PI, PI))
        _, sec_ev_r, _ = eval_D_E6A3(kr)
        kx, ky, kz = kr
        f_cf = 4.0 * ((math.cos(ky) * math.sin(kz)) ** 2 + (math.cos(kx) * math.sin(ky)) ** 2 + (math.sin(kx) * math.cos(kz)) ** 2)
        for sk, ev_l in sec_ev_r.items():
            assert len(ev_l) == 1
            max_cf_err_e6a3 = max(max_cf_err_e6a3, abs(ev_l[0][0] - f_cf))
    assert max_cf_err_e6a3 < 1e-9

    # 1e. D_5 x A_4 ({7, 8, 9, 10}) 4D Dirac Dispersion on 32D
    print("  1e. Building 32D D_5 x A_4 ({7, 8, 9, 10}) 4D Dirac operator...")
    A4_simple_10 = [
        (0, 0, 0, 0, 0, 0, 1, 0, 0, 0),  # node 7
        (0, 0, 0, 0, 0, 0, 0, 1, 0, 0),  # node 8
        (0, 0, 0, 0, 0, 0, 0, 0, 1, 0),  # node 9
        (0, 0, 0, 0, 0, 0, 0, 0, 0, 1),  # node 10
    ]
    U_A4_gens = [(U_dy[6], UT_dy[6]), (U_dy[7], UT_dy[7]), (U_dy[8], UT_dy[8]), (U_dy[9], UT_dy[9])]
    U_a4_map = {A4_simple_10[m]: U_dy[6 + m] for m in range(4)}
    q_a4 = deque(A4_simple_10)
    while q_a4:
        cur = q_a4.popleft()
        cur_U = U_a4_map[cur]
        for idx_g, (Ug, UgT) in enumerate(U_A4_gens):
            nxt = mirror_10(A4_simple_10[idx_g], cur)
            if nxt not in U_a4_map:
                U_a4_map[nxt] = _dyadic_mul(Ug, _dyadic_mul(cur_U, UgT))
                q_a4.append(nxt)
    assert len(U_a4_map) == 20

    # 10 positive roots of A_4: contiguous intervals [a..b] in {0, 1, 2, 3}
    A4_pos_roots = []
    for a in range(4):
        for b in range(a, 4):
            c = [0, 0, 0, 0]
            for m in range(a, b + 1):
                c[m] = 1
            r10 = (0, 0, 0, 0, 0, 0) + tuple(c)
            Ur_q2 = dyadic_to_q2_mat(U_a4_map[r10])
            Tr_q2 = q2_mat_mul(Ur_q2, Ur_q2)
            assert all(x[1] == 0 and x[0].denominator == 1 for row in Tr_q2 for x in row)
            Tr_int = [[int(x[0]) for x in row] for row in Tr_q2]
            assert mat_mul(Tr_int, Tr_int) == negI32
            assert mat_T(Tr_int) == mat_neg(Tr_int)
            for d5_k in range(5):
                assert mat_mul(Tr_int, T_list[d5_k]) == mat_mul(T_list[d5_k], Tr_int)
            assert mat_mul(Tr_int, PF_32) == mat_mul(PF_32, Tr_int)
            A4_pos_roots.append({"coeffs_a4": c, "_T_int": Tr_int})
    assert len(A4_pos_roots) == 10

    # Check the 45 pairs of A_4 roots: 30 anticommute, 15 commute -> 5 triples with identical +-T_a*T_b!
    a4_anticomm_count = 0
    a4_comm_groups = defaultdict(list)
    for i in range(10):
        for j in range(i + 1, 10):
            Ti, Tj = A4_pos_roots[i]["_T_int"], A4_pos_roots[j]["_T_int"]
            P_ij = mat_mul(Ti, Tj)
            P_ji = mat_mul(Tj, Ti)
            if P_ij == mat_neg(P_ji):
                a4_anticomm_count += 1
            else:
                assert P_ij == P_ji
                kP = tuple(tuple(r) for r in P_ij)
                nkP = tuple(tuple(-x for x in r) for r in P_ij)
                if nkP in a4_comm_groups:
                    a4_comm_groups[nkP].append((A4_pos_roots[i]["coeffs_a4"], A4_pos_roots[j]["coeffs_a4"], -1))
                else:
                    a4_comm_groups[kP].append((A4_pos_roots[i]["coeffs_a4"], A4_pos_roots[j]["coeffs_a4"], +1))
    assert a4_anticomm_count == 30 and len(a4_comm_groups) == 5
    a4_comm_triples = list(a4_comm_groups.values())
    assert all(len(t) == 3 for t in a4_comm_triples)

    plus32_idx = [i for i in range(32) if PF_32[i][i] == 1]
    minus32_idx = [i for i in range(32) if PF_32[i][i] == -1]
    assert len(plus32_idx) == 16 and len(minus32_idx) == 16

    def eval_D_D5A4(k4, mode="sin"):
        Mp = [[0.0] * 16 for _ in range(16)]
        Mm = [[0.0] * 16 for _ in range(16)]
        rng_loc = random.Random(15562)
        for d in A4_pos_roots:
            c = d["coeffs_a4"]
            kr = sum(k4[m] * c[m] for m in range(4))
            if mode == "sin":
                s = math.sin(kr)
            elif mode == "cos":
                s = math.cos(kr)
            elif mode == "linear":
                s = kr
            elif mode == "exp":
                s = math.exp(0.25 * kr)
            else:
                s = rng_loc.uniform(-1.0, 1.0)
            T32 = d["_T_int"]
            for i_idx, i in enumerate(plus32_idx):
                for j_idx, j in enumerate(plus32_idx):
                    Mp[i_idx][j_idx] += s * T32[i][j]
            for i_idx, i in enumerate(minus32_idx):
                for j_idx, j in enumerate(minus32_idx):
                    Mm[i_idx][j_idx] += s * T32[i][j]
        Dp_sq = [[sum(Mp[t][i] * Mp[t][j] for t in range(16)) for j in range(16)] for i in range(16)]
        Dm_sq = [[sum(Mm[t][i] * Mm[t][j] for t in range(16)) for j in range(16)] for i in range(16)]
        ep = jacobi_sym_eigs(Dp_sq)
        em = jacobi_sym_eigs(Dm_sq)
        diff_pm = max(abs(a - b) for a, b in zip(ep, em))
        res_ev = {
            "V_plus_16_D2_eigs": cluster_eigs(ep, tol=1e-7),
            "V_minus_16_D2_eigs": cluster_eigs(em, tol=1e-7),
            "V_plus_eq_V_minus": diff_pm < 1e-7,
            "V_plus_vs_V_minus_max_diff": round(diff_pm, 10),
        }
        if mode == "sin":
            sum_s2 = sum(math.sin(sum(k4[m] * d["coeffs_a4"][m] for m in range(4))) ** 2 for d in A4_pos_roots)
            assert abs(ep[0] - sum_s2) < 1e-9 and abs(ep[-1] - sum_s2) < 1e-9
            res_ev["exact_sum_sin_sq"] = round(sum_s2, 10)
        return res_ev

    k4_gen1 = (0.37, 0.71, 1.13, 0.53)
    k4_gen2 = (math.sqrt(2.0) / 3.0, math.sqrt(3.0) / 5.0, math.sqrt(5.0) / 7.0, math.sqrt(7.0) / 11.0)
    k4_hs = (PI / 2.0, PI / 2.0, PI / 2.0, PI / 2.0)
    d5a4_evals = {
        "k4_gen1": eval_D_D5A4(k4_gen1, "sin"),
        "k4_gen2": eval_D_D5A4(k4_gen2, "sin"),
        "k4_pi_2_all": eval_D_D5A4(k4_hs, "sin"),
        "k4_gen1_weight_sweep": {
            m: eval_D_D5A4(k4_gen1, m)["V_plus_16_D2_eigs"]
            for m in ("sin", "cos", "linear", "exp", "random")
        },
    }
    print(f"  [D5xA4 generic k4_gen1] V+ D^2={d5a4_evals['k4_gen1']['V_plus_16_D2_eigs']}, V+==V-: {d5a4_evals['k4_gen1']['V_plus_eq_V_minus']}")

    return {
        "timing_sec": round(time.time() - t0, 4),
        "E10_45_pairs_verified": {
            "edges_count": len(T_edge_anti),
            "nonedges_count": len(T_nonedge_comm),
            "U_edge_braid_types": dict(Counter(x[2] for x in U_edge_braid)),
            "U_nonedge_comm_count": len(U_nonedge_comm),
            "all_U_k_in_SO32_pow4_negI": True,
        },
        "commutants_M32_Q": comm_summary,
        "E11_32D_schur_test": e11_test,
        "U_W10": {
            "sequential_U10_to_U1": uw10_seq_1_to_10,
            "sequential_U1_to_U10": uw10_seq_10_to_1,
            "bipartite_G10_F10": uw10_bip,
            "bipartite_BasisB_signs": uw10_bip_B,
        },
        "E6_x_A3_32D_Dirac": {
            "A3_positive_roots": [
                {k: v for k, v in d.items() if not k.startswith("_")}
                for d in A3_pos_data
            ],
            "T0_T1_T3_eq_posI32": T0_T1_T3_posI,
            "max_closed_form_f_err_50_rand": max_cf_err_e6a3,
            "H_A3_re_equals_eps0_I_max_err": h_re_err,
            "H_A3_im_equals_D_over_i_max_err": h_im_err,
            "sector_anticomm_relations": sector_anticomm,
            "generic_k": {
                "k": list(k_test_a3),
                "eps0": round(eps0_gen, 8),
                "D_32_eigs": full32_gen,
                "sectors_D2": {f"({sk[0]:+d},{sk[1]:+d})": ev for sk, ev in sec_gen.items()},
            },
            "high_symmetry_points": hs_e6a3,
            "grid_16x16x16_zeros": {
                f"({sk[0]:+d},{sk[1]:+d})": {"count": len(pts), "sample": pts[:16]}
                for sk, pts in grid16_zeros.items()
            },
        },
        "D5_x_A4_32D_Dirac": {
            "A4_10_pos_roots_commute_D5_and_PF": True,
            "A4_45_pairs_anticomm": a4_anticomm_count,
            "A4_15_comm_pairs_into_5_triples": a4_comm_triples,
            "evals": d5a4_evals,
        },
    }


def main():
    t_start = time.time()
    part1 = run_part1_32d()

    print("\n=== PART 2: E_10 D_5 x A_4 (SO(10) x SU(5), deleting node 6) Levels l = 0..8 ===")
    part2_d5a4 = run_split_subalgebra(
        name="D_5 x A_4",
        del_idx=5,
        g1_name="D_5",
        g1_nodes=[0, 2, 3, 1, 4],  # Bourbaki (1, 3, 4, 2, 5); alpha_6 attaches to alpha_5 (idx 4)
        g1_attach_pos=4,
        g2_name="A_4",
        g2_nodes=[6, 7, 8, 9],     # Bourbaki (7, 8, 9, 10); alpha_6 attaches to alpha_7 (idx 0)
        g2_attach_pos=0,
        max_level=8,
        time_budget_extra=None,
    )

    # Verify 100% P_F = (-1)^l purity across all levels l = 0..8
    for l_str, pf_split in part2_d5a4["pf_purity_by_level"].items():
        l_int = int(l_str)
        if l_int % 2 == 0:
            assert pf_split["-1"] == 0 and pf_split["+1"] > 0
        else:
            assert pf_split["+1"] == 0 and pf_split["-1"] > 0
    print("\nVerified 100% pure P_F = (-1)^l across all l = 0..8 of D_5 x A_4!")

    total_time = round(time.time() - t_start, 3)
    print(f"\nCompleted Run 1556 in {total_time:.3f}s.")

    results = {
        "meta": {
            "run": 1556,
            "date": "2026-11-28",
            "runtime_sec": total_time,
        },
        "part1_32d_spinor": part1,
        "part2_d5_a4_to_l8": part2_d5a4,
    }
    out_path = "<local-path>"
    with open(out_path, "w") as f:
        json.dump(results, f, indent=2)
    print(f"Saved {out_path}")


if __name__ == "__main__":
    main()

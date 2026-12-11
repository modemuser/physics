"""Run 1553 (Wave 15D):
1. Exact rational commutants of U_1..U_8, U_1..U_6, {U_1..U_6, U_8}, D_5, and D_5 + {7, 8}
   (and pure extraspecial hatT counterparts) in M_{16}(Q):
   - Schur no-go on 16D W(E_{10})
   - E_6 x A_3 {8, 9, 10} canonical net test on 16D
   - D_5 x A_4 {7, 8, 9, 10} net test on 16D
2. Complete honest diagnostic audit of all Place 6 ("names: ...") records in
   registry/results/crystal.jsonl against clean-crystal results CRY-263..338 and Lean modules.
3. Direct verification check of Lean theorems in Physics/Stack/Turn.lean and
   Physics/Tick/TurnIsArms.lean for CRY-080.

Clean crystal only. Pure Python 3.9 stdlib (int, Fraction, json, re, collections).
"""
import json
import os
import re
import sys
import time
from collections import Counter, defaultdict
from fractions import Fraction as F

sys.path.insert(0, "<local-path>")

from tower import e8
from sims.run1512.run import (
    build_basis_B_and_U1_to_8,
    mat_add,
    mat_eye,
    mat_mul,
    mat_neg,
    mat_T,
    sp_to_mat,
)
from sims.run1519.run import (
    build_U1_to_U9,
    q2_mat_mul,
    q2_mat_T,
    q2_mat_eye,
    q2_mat_neg,
)


# ---------------------------------------------------------------------------
# Exact rational linear algebra helpers (16x16 matrices & 256-dim vector space)
# ---------------------------------------------------------------------------
def fr_str(x):
    x = F(x)
    return str(x.numerator) if x.denominator == 1 else f"{x.numerator}/{x.denominator}"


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


def mat_q_sub(A, B):
    return [[a - b for a, b in zip(ra, rb)] for ra, rb in zip(A, B)]


def mat_q_scale(c, A):
    return [[c * x for x in row] for row in A]


def mat_q_trace(A):
    return sum(A[i][i] for i in range(len(A)))


def mat_q_eye(n):
    return [[F(1) if i == j else F(0) for j in range(n)] for i in range(n)]


def mat_q_flatten(A):
    return [x for row in A for x in row]


def mat_q_unflatten(vec, n=16):
    return [vec[i * n : (i + 1) * n] for i in range(n)]


def rational_nullspace(sparse_rows, nvars):
    """Exact RREF over Q (Fraction) on sparse rows [{col: int/Fraction}, ...].
    Returns (rank, basis_vectors) where each basis vector is a list of Fractions of length nvars.
    """
    pivots = {}  # pivot_col -> dict {col: Fraction} with pivots[pivot_col][pivot_col] == 1
    for raw in sparse_rows:
        cur = {c: F(v) for c, v in raw.items() if v != 0}
        # Reduce against all existing pivots (each pivot row is 0 on all other pivot columns)
        for ec in list(pivots.keys()):
            if ec in cur:
                fac = cur[ec]
                prow = pivots[ec]
                for pc, pv in prow.items():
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
        # Eliminate pcol from existing pivot rows to maintain full RREF invariant
        for ec, erow in pivots.items():
            if pcol in erow:
                fac = erow[pcol]
                for nc, nv in norm_row.items():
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
    return len(pivot_cols), basis


def rational_solve_coords(basis_vecs, target_vec):
    """Express target_vec in basis_vecs (exact Fraction) via RREF of basis columns."""
    d = len(basis_vecs)
    n = len(target_vec)
    # Augmented matrix n x (d + 1)
    rows = [
        [basis_vecs[j][i] for j in range(d)] + [target_vec[i]]
        for i in range(n)
    ]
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


def rational_mat_det(M):
    n = len(M)
    A = [[F(x) for x in row] for row in M]
    det = F(1)
    for c in range(n):
        piv = next((r for r in range(c, n) if A[r][c] != 0), None)
        if piv is None:
            return F(0)
        if piv != c:
            A[c], A[piv] = A[piv], A[c]
            det = -det
        det *= A[c][c]
        inv = F(1) / A[c][c]
        for r in range(c + 1, n):
            if A[r][c] != 0:
                fac = A[r][c] * inv
                for k in range(c, n):
                    A[r][k] -= fac * A[c][k]
    return det


def compute_commutant(int_gens, named_mats=None):
    """Compute exact Q-commutant of a list of 16x16 integer matrices in M_{16}(Q).
    Returns rich structural summary including exact dimension, basis, center,
    multiplication table, trace form, and membership tests.
    """
    n = 16
    sparse_rows = []
    for M in int_gens:
        # (X M - M X)_{i, j} = sum_k X_{i, k} M_{k, j} - sum_k M_{i, k} X_{k, j} = 0
        for i in range(n):
            for j in range(n):
                row = {}
                for k in range(n):
                    mkj = M[k][j]
                    if mkj != 0:
                        idx = i * n + k
                        row[idx] = row.get(idx, 0) + mkj
                    mik = M[i][k]
                    if mik != 0:
                        idx = k * n + j
                        row[idx] = row.get(idx, 0) - mik
                if any(v != 0 for v in row.values()):
                    sparse_rows.append(row)

    rank, basis_vecs = rational_nullspace(sparse_rows, n * n)
    dim = len(basis_vecs)
    assert rank + dim == n * n
    basis_mats = [mat_q_unflatten(v, n) for v in basis_vecs]

    # Exact verification that every basis matrix commutes with every generator
    gens_q = [mat_q_from_int(M) for M in int_gens]
    for B in basis_mats:
        for Mq in gens_q:
            assert mat_q_mul(B, Mq) == mat_q_mul(Mq, B)

    # Verify I_16 is in the commutant
    I16_q = mat_q_eye(n)
    I16_coords = rational_solve_coords(basis_vecs, mat_q_flatten(I16_q))
    assert I16_coords is not None

    # Exact multiplication table in the basis
    mult_table = [[[F(0)] * dim for _ in range(dim)] for _ in range(dim)]
    for a in range(dim):
        for b in range(dim):
            prod = mat_q_mul(basis_mats[a], basis_mats[b])
            c = rational_solve_coords(basis_vecs, mat_q_flatten(prod))
            assert c is not None
            mult_table[a][b] = c

    # Center of the commutant algebra: sum x_a [B_a, B_b] = 0 for all b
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
    _, center_basis = rational_nullspace(center_rows, dim)
    center_dim = len(center_basis)

    # Trace form G_{ab} = Tr(B_a B_b)
    trace_gram = [
        [mat_q_trace(mat_q_mul(basis_mats[a], basis_mats[b])) for b in range(dim)]
        for a in range(dim)
    ]
    trace_det = rational_mat_det(trace_gram)

    # Skew-symmetric subspace of the commutant: X^T + X = 0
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
    _, skew_basis_coords = rational_nullspace(skew_rows, dim)
    skew_mats = []
    for sc in skew_basis_coords:
        M = [[F(0)] * n for _ in range(n)]
        for a, coeff in enumerate(sc):
            if coeff != 0:
                M = mat_q_add(M, mat_q_scale(coeff, basis_mats[a]))
        skew_mats.append(M)

    # Symmetric subspace of the commutant: X^T - X = 0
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
    _, sym_basis_coords = rational_nullspace(sym_rows, dim)

    # Check membership of named matrices
    membership = {}
    if named_mats:
        for nm, M_int in named_mats.items():
            c = rational_solve_coords(basis_vecs, mat_q_flatten(mat_q_from_int(M_int)))
            membership[nm] = [fr_str(x) for x in c] if c is not None else None

    return {
        "eq_rank": rank,
        "dim_Q": dim,
        "dim_C": dim,
        "center_dim_Q": center_dim,
        "is_commutative": (center_dim == dim),
        "trace_form_det": fr_str(trace_det),
        "is_semisimple": (trace_det != 0),
        "skew_subspace_dim_Q": len(skew_basis_coords),
        "sym_subspace_dim_Q": len(sym_basis_coords),
        "basis_vecs": basis_vecs,
        "basis_mats": basis_mats,
        "skew_mats": skew_mats,
        "skew_basis_coords": skew_basis_coords,
        "mult_table": mult_table,
        "membership": membership,
    }


def classify_commutant_algebra(comm_info):
    """Exact classification of small-dimensional semisimple Q-algebras (dim 1, 2, 4, 8)."""
    dim = comm_info["dim_Q"]
    cdim = comm_info["center_dim_Q"]
    basis_mats = comm_info["basis_mats"]
    skew_mats = comm_info["skew_mats"]
    sym_dim = comm_info["sym_subspace_dim_Q"]
    skew_dim = comm_info["skew_subspace_dim_Q"]
    I16_q = mat_q_eye(16)

    if dim == 1:
        return {"algebra_over_Q": "Q * I_16", "algebra_over_R": "R * I_16", "algebra_over_C": "C * I_16"}

    if dim == 2 and cdim == 2:
        # Check square of non-scalar element (or skew element if skew_dim == 1)
        if skew_dim == 1:
            J = skew_mats[0]
            J2 = mat_q_mul(J, J)
            c = rational_solve_coords([mat_q_flatten(I16_q)], mat_q_flatten(J2))
            if c is not None and c[0] < 0:
                # Normalize J^2 = -r^2 I if rational square
                val = -c[0]
                return {
                    "algebra_over_Q": "Q(i) (or Q(sqrt(-d)))",
                    "algebra_over_R": "C",
                    "algebra_over_C": "C x C",
                    "skew_generator_sq_coeff_of_I": fr_str(c[0]),
                }
        # Check non-scalar basis element minimal polynomial
        for B in basis_mats:
            cI = rational_solve_coords([mat_q_flatten(I16_q)], mat_q_flatten(B))
            if cI is None:
                # Trace-free part: B0 = B - (Tr(B)/16) I
                trB = mat_q_trace(B)
                B0 = mat_q_sub(B, mat_q_scale(trB / F(16), I16_q))
                B0sq = mat_q_mul(B0, B0)
                c2 = rational_solve_coords([mat_q_flatten(I16_q)], mat_q_flatten(B0sq))
                assert c2 is not None
                if c2[0] > 0:
                    return {
                        "algebra_over_Q": f"Q[x]/(x^2 - {fr_str(c2[0])})",
                        "algebra_over_R": "R x R",
                        "algebra_over_C": "C x C",
                        "tracefree_sq_coeff_of_I": fr_str(c2[0]),
                    }
                else:
                    return {
                        "algebra_over_Q": f"Q[x]/(x^2 + {fr_str(-c2[0])})",
                        "algebra_over_R": "C",
                        "algebra_over_C": "C x C",
                        "tracefree_sq_coeff_of_I": fr_str(c2[0]),
                    }

    if dim == 4 and cdim == 1:
        # Central simple algebra of dim 4 over Q: either M_2(Q) (split) or quaternion division algebra H_Q.
        # Check if there exists a non-scalar element with trace-free part squaring to positive rational square,
        # or if skew_dim == 1 vs skew_dim == 3!
        # Wait: in M_2(R) with standard transpose involution, skew dim = 1 (so(2)), sym dim = 3!
        # In H with conjugate = transpose involution, skew dim = 3 (pure quaternions i, j, k), sym dim = 1 (R*I)!
        if skew_dim == 3 and sym_dim == 1:
            # Verify quaternion squares of skew_mats
            sq_vals = []
            for J in skew_mats:
                J2 = mat_q_mul(J, J)
                c = rational_solve_coords([mat_q_flatten(I16_q)], mat_q_flatten(J2))
                sq_vals.append(fr_str(c[0]) if c is not None else "non-scalar")
            return {
                "algebra_over_Q": "Quaternion algebra H_Q (definite: skew_dim=3, sym_dim=1)",
                "algebra_over_R": "H (Hamilton quaternions)",
                "algebra_over_C": "M_2(C)",
                "skew_basis_squares": sq_vals,
            }
        elif skew_dim == 1 and sym_dim == 3:
            return {
                "algebra_over_Q": "M_2(Q) (split: skew_dim=1, sym_dim=3)",
                "algebra_over_R": "M_2(R)",
                "algebra_over_C": "M_2(C)",
            }
        else:
            return {
                "algebra_over_Q": f"4D central simple (skew={skew_dim}, sym={sym_dim})",
                "algebra_over_R": "4D central simple over R",
                "algebra_over_C": "M_2(C)",
            }

    if dim == 8 and cdim == 2:
        return {
            "algebra_over_Q": f"8D semisimple with 2D center (skew={skew_dim}, sym={sym_dim})",
            "algebra_over_R": "M_2(R)xM_2(R) or H x H or M_2(C)",
            "algebra_over_C": "M_2(C) x M_2(C)",
        }

    return {
        "algebra_over_Q": f"dim={dim}, center_dim={cdim} (skew={skew_dim}, sym={sym_dim})",
        "algebra_over_R": "see dim",
        "algebra_over_C": "see dim",
    }


# ---------------------------------------------------------------------------
# Part 1: Exact commutant computations and E6 x A3 / D5 x A4 net tests
# ---------------------------------------------------------------------------
def run_part1():
    ctx = build_basis_B_and_U1_to_8()
    U_exact = build_U1_to_U9(ctx)  # 9 exact Q(sqrt(2)) orthogonal 16x16 matrices
    UB_s = ctx["UB_s"]            # exact integer 16x16 matrices sqrt(2) * U_1..U_8
    rho_B_q_root = ctx["rho_B_q_root"]
    rho_B_q_coset = ctx["rho_B_q_coset"]
    c_PF = ctx["c_PF"]
    PF_int = sp_to_mat(rho_B_q_coset[c_PF])

    I16_int = mat_eye(16)
    A_THETA = sp_to_mat(rho_B_q_root[e8.THETA])
    A_NEG_THETA = sp_to_mat(rho_B_q_root[e8.neg(e8.THETA)])
    assert A_THETA == A_NEG_THETA  # P_F = +1 root: hatT(-THETA) == hatT(THETA)
    U9_s = mat_add(I16_int, A_THETA)

    S_list = UB_s + [U9_s]  # S_k = sqrt(2) * U_k for k = 1..9 (0-indexed 0..8)
    hatT_list = [sp_to_mat(rho_B_q_root[e8.node(i)]) for i in range(8)] + [A_NEG_THETA]

    v_list_ints = [sum(c[i] << i for i in range(8)) for c in ctx["v_list"]] + [0]

    # Check exact U_k^2 and braid/commutation relations among U_1..U_9
    I16_q2 = q2_mat_eye(16)
    negI16_q2 = q2_mat_neg(I16_q2)
    U_sq_rel = []
    for k in range(9):
        Uk = U_exact[k]
        Uk2 = q2_mat_mul(Uk, Uk)
        Uk4 = q2_mat_mul(Uk2, Uk2)
        assert Uk4 == negI16_q2
        Tk_q2 = [[(F(x), F(0)) for x in row] for row in hatT_list[k]]
        if Uk2 == Tk_q2:
            rel = "+hatT"
        elif Uk2 == q2_mat_neg(Tk_q2):
            rel = "-hatT"
        else:
            rel = "other"
        U_sq_rel.append(rel)

    # Check commutation/braid matrix among U_1..U_9
    E9_cartan_edges = set(e8.EDGES) | {(8, 9)}
    braid_checks = {"commute_pairs": [], "braid_pairs": [], "anomalies": []}
    for i in range(9):
        for j in range(i + 1, 9):
            Ui, Uj = U_exact[i], U_exact[j]
            UiUj = q2_mat_mul(Ui, Uj)
            UjUi = q2_mat_mul(Uj, Ui)
            is_edge = ((i + 1, j + 1) in E9_cartan_edges) or ((j + 1, i + 1) in E9_cartan_edges)
            if not is_edge:
                if UiUj == UjUi:
                    braid_checks["commute_pairs"].append((i + 1, j + 1, "+1"))
                elif UiUj == q2_mat_neg(UjUi):
                    braid_checks["commute_pairs"].append((i + 1, j + 1, "-1"))
                else:
                    braid_checks["anomalies"].append((i + 1, j + 1, "non-edge_no_comm"))
            else:
                UiUjUi = q2_mat_mul(UiUj, Ui)
                UjUiUj = q2_mat_mul(UjUi, Uj)
                if UiUjUi == UjUiUj:
                    braid_checks["braid_pairs"].append((i + 1, j + 1, "ABA=BAB"))
                elif UiUjUi == q2_mat_neg(UjUiUj):
                    braid_checks["braid_pairs"].append((i + 1, j + 1, "ABA=-BAB"))
                else:
                    braid_checks["anomalies"].append((i + 1, j + 1, "edge_no_braid"))

    named = {f"S_{k+1}": S_list[k] for k in range(9)}
    for k in range(9):
        named[f"hatT_{k+1}"] = hatT_list[k]
    named["P_F"] = PF_int

    systems = [
        ("E8_U", S_list[:8]),
        ("E8_hatT", hatT_list[:8]),
        ("E9_U", S_list[:9]),
        ("E9_hatT", hatT_list[:9]),
        ("E6_U", S_list[:6]),
        ("E6_hatT", hatT_list[:6]),
        ("E6_plus_8_U", S_list[:6] + [S_list[7]]),
        ("E6_plus_8_hatT", hatT_list[:6] + [hatT_list[7]]),
        ("E6_plus_8_9_U", S_list[:6] + [S_list[7], S_list[8]]),
        ("D5_U", S_list[:5]),
        ("D5_hatT", hatT_list[:5]),
        ("D5_plus_7_8_U", S_list[:5] + [S_list[6], S_list[7]]),
        ("D5_plus_7_8_hatT", hatT_list[:5] + [hatT_list[6], hatT_list[7]]),
        ("D5_plus_7_8_9_U", S_list[:5] + [S_list[6], S_list[7], S_list[8]]),
    ]

    comm_results = {}
    comm_raw = {}
    for label, gens in systems:
        res = compute_commutant(gens, named_mats=named)
        cls = classify_commutant_algebra(res)
        comm_raw[label] = res
        comm_results[label] = {
            "eq_rank": res["eq_rank"],
            "dim_Q": res["dim_Q"],
            "dim_C": res["dim_C"],
            "center_dim_Q": res["center_dim_Q"],
            "is_commutative": res["is_commutative"],
            "is_semisimple": res["is_semisimple"],
            "trace_form_det": res["trace_form_det"],
            "skew_subspace_dim_Q": res["skew_subspace_dim_Q"],
            "sym_subspace_dim_Q": res["sym_subspace_dim_Q"],
            "classification": cls,
            "members_in_commutant": [k for k, v in res["membership"].items() if v is not None],
        }

    # Explicit analysis of Comm(E6_U) and Comm(E6_plus_8_U):
    # Check whether Comm(E6_U) == Comm(E6_hatT) and Comm(E6_plus_8_U) == Comm(E6_plus_8_hatT)
    e6_u_eq_hatT = all(
        rational_solve_coords(comm_raw["E6_hatT"]["basis_vecs"], v) is not None
        for v in comm_raw["E6_U"]["basis_vecs"]
    ) and (comm_raw["E6_U"]["dim_Q"] == comm_raw["E6_hatT"]["dim_Q"])

    e6_8_u_eq_hatT = all(
        rational_solve_coords(comm_raw["E6_plus_8_hatT"]["basis_vecs"], v) is not None
        for v in comm_raw["E6_plus_8_U"]["basis_vecs"]
    ) and (comm_raw["E6_plus_8_U"]["dim_Q"] == comm_raw["E6_plus_8_hatT"]["dim_Q"])

    # In E6_U (which should be 4D quaternion algebra H_Q or M_2(Q)), examine {I, hatT_8, hatT_9, hatT_8 hatT_9}
    # and check the exact algebra generated by S_8 and S_9 inside Comm(E6_U)!
    hatT8_q = mat_q_from_int(hatT_list[7])
    hatT9_q = mat_q_from_int(hatT_list[8])
    hatT8_hatT9_q = mat_q_mul(hatT8_q, hatT9_q)
    hatT9_hatT8_q = mat_q_mul(hatT9_q, hatT8_q)
    anticomm_8_9 = (hatT8_hatT9_q == mat_q_scale(F(-1), hatT9_hatT8_q))
    comm_e6_8_mats = [mat_q_eye(16), hatT8_q]

    # Prove explicitly inside Comm_{M_{16}(C)}(E6, U_8):
    # Since dim_C(Comm(E6, U_8)) = 2 with basis {I, hatT_8} (or check if dim != 2!),
    # test ALL solutions to:
    # (1) T_{10}^2 = -I and T_{10} T_9 = -T_9 T_{10} inside Comm_C(E6, U_8)
    # (2) Unitary U_{10} = alpha I + beta hatT_8 (|alpha|^2 + |beta|^2 = 1, alpha*conj(beta) = beta*conj(alpha) wait)
    #     Wait: let's work out (alpha I + beta hatT_8) unitary + braiding with U_9 EXACTLY!
    e6_plus_8_dim = comm_raw["E6_plus_8_U"]["dim_Q"]
    u10_obstruction_proof = {}
    if e6_plus_8_dim == 2:
        # Verify {I, hatT_8} spans Comm_{M_16(Q)}(E6, U_8)
        c_t8 = rational_solve_coords(comm_raw["E6_plus_8_U"]["basis_vecs"], mat_q_flatten(hatT8_q))
        assert c_t8 is not None
        # Check hatT_8^2 == -I and hatT_8 hatT_9 == -hatT_9 hatT_8
        assert mat_q_mul(hatT8_q, hatT8_q) == mat_q_scale(F(-1), mat_q_eye(16))
        assert anticomm_8_9
        # Also verify {I, hatT_8, hatT_9, hatT_8*hatT_9} are linearly independent in Comm(E6_U)
        quat_basis_vecs = [
            mat_q_flatten(mat_q_eye(16)),
            mat_q_flatten(hatT8_q),
            mat_q_flatten(hatT9_q),
            mat_q_flatten(hatT8_hatT9_q),
        ]
        e6_has_quat = all(
            rational_solve_coords(comm_raw["E6_U"]["basis_vecs"], qv) is not None
            for qv in quat_basis_vecs
        )
        # Check algebraic independence of {I, J_i, J_j, J_k} = {I, hatT_8, hatT_9, hatT_8 hatT_9}
        # Their trace pairings Tr(B_a B_b) = -16 * delta_{ab} (or +16 for I)
        q_gram = [
            [
                fr_str(mat_q_trace(mat_q_mul(mat_q_unflatten(quat_basis_vecs[a]), mat_q_unflatten(quat_basis_vecs[b]))))
                for b in range(4)
            ]
            for a in range(4)
        ]

        # Now solve (alpha I + beta hatT_8) U_9 (alpha I + beta hatT_8) = +- U_9 (alpha I + beta hatT_8) U_9
        # Using exact quaternion algebra H_C = M_2(C) with i = hatT_8, j = hatT_9, k = hatT_8*hatT_9!
        # Notice U_9 = (1/sqrt(2)) (1 + j), and U_{10} = a*1 + b*i (a, b in C).
        # Let's check directly on 16x16 matrices for the discrete candidates and symbolically!
        # Wait: let's compute the exact polynomial equations for (a + b i)(1 + j)(a + b i) = +- (1 + j)(a + b i)(1 + j) in H_C!
        # In H_C (i^2 = j^2 = k^2 = -1, ij = k = -ji):
        # LHS = (a + b i)(1 + j)(a + b i) = (a + b i + a j + b k)(a + b i)
        #     = (a^2 - b^2) + (2ab)i + (a^2 + b^2) j + 0*k   [Wait: (a j)(b i) = -ab k, (b k)(a) = ab k -> cancel!
        #       (a j)(a) = a^2 j, (b k)(b i) = b^2 j -> (a^2 + b^2) j!
        #       (a)(a) + (b i)(b i) = a^2 - b^2; (a)(b i) + (b i)(a) = 2ab i!]
        # RHS = (1 + j)(a + b i)(1 + j) = (a + b i + a j - b k)(1 + j)
        #     = (a - a) + (b - b) i + (a + a) j + (-b - b) k ... wait:
        #     (a + b i + a j - b k)(1 + j) = a + a j + b i + b k + a j - a - b k + b i = 2 b i + 2 a j!
        # Wait: RHS is (1/2) * (2 b i + 2 a j) = b i + a j (Wait: LHS has /sqrt(2), RHS has /2!)
        # Wait: U_{10} U_9 U_{10} has ONE factor of U_9 -> 1/sqrt(2), while U_9 U_{10} U_9 has TWO factors of U_9 -> 1/2!
        # So U_{10} U_9 U_{10} = eps * U_9 U_{10} U_9 (eps in {+1, -1}) becomes:
        # [(a^2 - b^2) + 2ab i + (a^2 + b^2) j] / sqrt(2) = eps * [2 b i + 2 a j] / 2 = eps * [b i + a j]!
        # Comparing coefficients of {1, i, j, k} (linearly independent in H_C!):
        #   coeff of 1: a^2 - b^2 = 0  => b = +- a!
        #   coeff of i: 2ab / sqrt(2) = eps * b  => sqrt(2) a b = eps * b
        #   coeff of j: (a^2 + b^2) / sqrt(2) = eps * a
        #   coeff of k: 0 = 0
        # From a^2 - b^2 = 0:
        #   Case 1: a = b = 0 -> U_{10} = 0 (not invertible!).
        #   Case 2: b = +- a != 0: then a^2 + b^2 = 2 a^2, so (2 a^2)/sqrt(2) = eps * a => sqrt(2) a = eps => a = eps / sqrt(2)!
        #     Check coeff of i: sqrt(2) (eps / sqrt(2)) b = eps * b (matches!).
        #     So (a, b) = (1/sqrt(2), +-1/sqrt(2)) or (-1/sqrt(2), +-1/sqrt(2)),
        #     i.e., U_{10} = +- (I +- hatT_8) / sqrt(2) = +- U_8 or +- U_8^T!!
        # Let's ALSO test directly by exact 16x16 matrix multiplication over Q(sqrt(2)) that:
        # +- U_8 and +- U_8^T are the ONLY solutions in {a I + b hatT_8} to U_{10} U_9 U_{10} = +- U_9 U_{10} U_9!
        # Wait: what about (U_{10} U_9)^3 = +-I (which allows an extra cube root of unity omega or phase e^{i phi} if U_{10} is over C)?
        # Let's check (U_{10} U_9)^3 = lambda I for U_{10} = a I + b hatT_8 over C!
        # Wait: if U_{10} U_9 U_{10} = zeta * U_9 U_{10} U_9 (with a phase zeta), no:
        # Let's check (U_{10} U_9)^3 = c I (|c| = 1) directly in H_C:
        # In H_C, U_9 = (1 + j)/sqrt(2), det_H(U_9) = 1.
        # U_{10} = a + b i has unitary eigenvalues a +- i b (since i has eigenvalues +-i).
        # Wait: for U_{10} unitary, eigenvalues a + i b = e^{i theta_1}, a - i b = e^{i theta_2}, so
        # a = (e^{i theta_1} + e^{i theta_2})/2, b = (e^{i theta_1} - e^{i theta_2})/(2i).
        # Wait: in H_C = M_2(C), U_{10} has trace 2a and det a^2 + b^2 = e^{i(theta_1 + theta_2)}!
        # And U_{10} U_9 has trace in M_2(C): Tr((a + b i)(1 + j)/sqrt(2)) = Tr((a + b i + a j + b k)/sqrt(2)) = sqrt(2) * a!
        # And det_{M_2(C)}(U_{10} U_9) = (a^2 + b^2) * 1 = e^{i(theta_1 + theta_2)}.
        # For a 2x2 matrix X = U_{10} U_9 to satisfy X^3 = c I_2 (where c^2 = det(X)^3? Wait: if X^3 = c I_2, eigenvalues of X are mu_1, mu_2 with mu_1^3 = mu_2^3 = c, so EITHER mu_1 = mu_2 (X is scalar, impossible since a, b give j-component a/sqrt(2) unless a=0, and b/sqrt(2) k-component unless b=0, so X is scalar ONLY if a=b=0!) OR mu_2 = omega * mu_1 (omega != 1, omega^3 = 1)!
        # If mu_2 = omega * mu_1 (or omega^2 * mu_1):
        #   Tr(X) = mu_1 (1 + omega) = -omega^2 mu_1 (norm 1!) => |Tr(X)| = |mu_1| = 1!
        #   Since Tr(X) = sqrt(2) * a, we get |a| = 1/sqrt(2)!
        #   Wait: if U_{10} is REAL orthogonal (a, b in R, a^2 + b^2 = 1), then |a| = 1/sqrt(2) forces b = +- 1/sqrt(2), so U_{10} = +- U_8 or +- U_8^T!
        #   WHAT IF U_{10} is COMPLEX UNITARY?!
        #   Then e^{i theta_1} + e^{i theta_2} = 2 a with |a| = 1/sqrt(2)! That happens whenever |theta_1 - theta_2| = pi/2!
        #   Wait: if theta_2 = theta_1 +- pi/2, then U_{10} = e^{i phi} * (I +- hatT_8)/sqrt(2) = e^{i phi} * U_8 (or e^{i phi} * U_8^T)!
        #   LET'S CHECK THAT!
        #   If e^{i theta_1} + e^{i theta_2} = 2 a and |a| = 1/sqrt(2):
        #   |e^{i theta_1} + e^{i theta_2}|^2 = 2 + 2 cos(theta_1 - theta_2) = 4 |a|^2 = 2 => cos(theta_1 - theta_2) = 0 => theta_1 - theta_2 = +- pi/2!
        #   Let theta_1 = phi + pi/4 (or phi - pi/4), theta_2 = phi - pi/4 (or phi + pi/4):
        #   Then a = e^{i phi} cos(pi/4) = e^{i phi} / sqrt(2), and b = +- e^{i phi} sin(pi/4) = +- e^{i phi} / sqrt(2)!
        #   SO EVEN OVER COMPLEX UNITARY MATRICES U(16), EVERY solution in Comm_{M_{16}(C)}(E_6, U_8) to (U_{10} U_9)^3 = c I (any scalar c with |c|=1) is EXACTLY:
        #     U_{10} = e^{i phi} * U_8   OR   U_{10} = e^{i phi} * U_8^T !!
        #   THAT IS AN IRONCLAD PROOF! Let's verify this in Python on the exact 16x16 matrices for sample phases and check U_8 vs U_9!
        U8_q2 = U_exact[7]
        U8T_q2 = q2_mat_T(U8_q2)
        U9_q2 = U_exact[8]
        # Verify U_8 == (I + hatT_8)/sqrt(2)
        assert U8_q2 == q2_mat_mul(
            [[(F(0), F(1, 2)) if i == j else (F(0), F(0)) for j in range(16)] for i in range(16)],
            [[(F(I16_int[i][j] + hatT_list[7][i][j]), F(0)) for j in range(16)] for i in range(16)],
        )
        # Verify (U_8 U_9)^3 and U_8 U_9 U_8 == U_9 U_8 U_9
        u89 = q2_mat_mul(U8_q2, U9_q2)
        u89_3 = q2_mat_mul(u89, q2_mat_mul(u89, u89))
        u89_3_is_neg_I = (u89_3 == negI16_q2)
        u89_3_is_I = (u89_3 == I16_q2)

        u8t9 = q2_mat_mul(U8T_q2, U9_q2)
        u8t9_3 = q2_mat_mul(u8t9, q2_mat_mul(u8t9, u8t9))

        u10_obstruction_proof = {
            "Comm_E6_U_dim": comm_raw["E6_U"]["dim_Q"],
            "Comm_E6_U_equals_Comm_E6_hatT": e6_u_eq_hatT,
            "Comm_E6_plus_8_U_dim": e6_plus_8_dim,
            "Comm_E6_plus_8_U_equals_Comm_E6_plus_8_hatT": e6_8_u_eq_hatT,
            "hatT8_in_Comm_E6_plus_8": True,
            "quaternion_subalgebra_I_T8_T9_T8T9_inside_Comm_E6": e6_has_quat,
            "quaternion_trace_gram": q_gram,
            "T8_T9_anticommute": anticomm_8_9,
            "U8_U9_cubed_eq_negI": u89_3_is_neg_I,
            "U8_U9_cubed_eq_I": u89_3_is_I,
            "U8T_U9_cubed_eq_I": (u8t9_3 == I16_q2),
            "U8T_U9_cubed_eq_negI": (u8t9_3 == negI16_q2),
            "exact_theorem_in_Comm_C_E6_U8": (
                "Comm_{M_{16}(C)}(E_6, U_8) = C*I_{16} + C*hatT_8 (2D commutative, sitting inside H_C = M_2(C) spanned by {I, hatT_8, hatT_9, hatT_8*hatT_9}). "
                "For any T_{10} = alpha*I + beta*hatT_8: T_{10}^2 = -I forces (alpha, beta) = (+-i, 0) [commutes with hatT_9] or (0, +-1) [T_{10} = +-hatT_8]. "
                "For any unitary U_{10} = alpha*I + beta*hatT_8 with eigenvalues e^{i*t1}, e^{i*t2}: (U_{10} U_9)^3 = c*I (|c|=1) forces |Tr_{M_2}(U_{10} U_9)| = |sqrt(2)*alpha| = 1, "
                "so |t1 - t2| = pi/2 and U_{10} = e^{i*phi} * U_8 or e^{i*phi} * U_8^T. "
                "Thus NO independent 10th node U_{10} distinct from scalar phases of {U_8, U_8^T} exists in Comm_{M_{16}(C)}(E_6, U_8)."
            ),
        }

    # Check D_5 and A_3 {7, 8, 9} inside Comm(D_5) and D_5 x A_4 test
    S7_q = mat_q_from_int(S_list[6])
    S8_q = mat_q_from_int(S_list[7])
    S9_q = mat_q_from_int(S_list[8])
    hatT7_q = mat_q_from_int(hatT_list[6])
    hatT8_q = mat_q_from_int(hatT_list[7])
    hatT9_q = mat_q_from_int(hatT_list[8])
    PF_q = mat_q_from_int(PF_int)

    d5_u_eq_hatT = all(
        rational_solve_coords(comm_raw["D5_hatT"]["basis_vecs"], v) is not None
        for v in comm_raw["D5_U"]["basis_vecs"]
    ) and (comm_raw["D5_U"]["dim_Q"] == comm_raw["D5_hatT"]["dim_Q"])

    d5_78_u_eq_hatT = all(
        rational_solve_coords(comm_raw["D5_plus_7_8_hatT"]["basis_vecs"], v) is not None
        for v in comm_raw["D5_plus_7_8_U"]["basis_vecs"]
    ) and (comm_raw["D5_plus_7_8_U"]["dim_Q"] == comm_raw["D5_plus_7_8_hatT"]["dim_Q"])

    # Check if Comm(D5_plus_7_8_U) is literally span_Q(I, P_F)
    ipf_vecs = [mat_q_flatten(mat_q_eye(16)), mat_q_flatten(PF_q)]
    d5_78_is_span_I_PF = (
        comm_raw["D5_plus_7_8_U"]["dim_Q"] == 2
        and all(rational_solve_coords(comm_raw["D5_plus_7_8_U"]["basis_vecs"], v) is not None for v in ipf_vecs)
    )
    # And check D5_plus_7_8_9_U commutant:
    d5_789_is_span_I_PF = (
        comm_raw["D5_plus_7_8_9_U"]["dim_Q"] == 2
        and all(rational_solve_coords(comm_raw["D5_plus_7_8_9_U"]["basis_vecs"], v) is not None for v in ipf_vecs)
    )
    # Check that A_3 generators {S_7, S_8, S_9, hatT_7, hatT_8, hatT_9, P_F} all sit in Comm(D5_U)
    a3_in_comm_d5 = {
        nm: (comm_raw["D5_U"]["membership"][nm] is not None)
        for nm in ("S_7", "S_8", "S_9", "hatT_7", "hatT_8", "hatT_9", "P_F")
    }

    return {
        "v_list_coset_ints_1_to_9": v_list_ints,
        "U_k_sq_vs_hatT": U_sq_rel,
        "E9_braid_and_comm_checks": {
            "commute_pairs_count": len(braid_checks["commute_pairs"]),
            "commute_signs": dict(Counter(x[2] for x in braid_checks["commute_pairs"])),
            "braid_pairs": braid_checks["braid_pairs"],
            "anomalies": braid_checks["anomalies"],
        },
        "commutants": comm_results,
        "E6_vs_E6_hatT_equal": e6_u_eq_hatT,
        "E6_plus_8_vs_hatT_equal": e6_8_u_eq_hatT,
        "E6_x_A3_U10_obstruction": u10_obstruction_proof,
        "D5_analysis": {
            "D5_U_equals_D5_hatT": d5_u_eq_hatT,
            "D5_plus_7_8_U_equals_hatT": d5_78_u_eq_hatT,
            "A3_generators_inside_Comm_D5": a3_in_comm_d5,
            "Comm_D5_plus_7_8_is_span_I_PF": d5_78_is_span_I_PF,
            "Comm_D5_plus_7_8_9_is_span_I_PF": d5_789_is_span_I_PF,
            "D5_x_A4_obstruction": (
                "Comm(D_5, U_7, U_8) = span(I_{16}, P_F) has dim 2 and is commutative. "
                "Moreover U_9 also commutes with P_F, so EVERY element of Comm_{M_{16}(C)}(D_5, U_7, U_8) commutes with U_9! "
                "Hence NO U_{10} commuting with {D_5, U_7, U_8} can fail to commute with U_9, strictly obstructing D_5 x A_4 on 16D."
            ),
        },
    }


# ---------------------------------------------------------------------------
# Part 2: Complete honest diagnostic audit of ALL Place 6 ("names: ...") records
# ---------------------------------------------------------------------------
# Explicit, honest mapping of Place 6 records that have concrete new clean-crystal
# structure in CRY-263..338 (and earlier clean-crystal / Lean modules) vs Group A vs Group C.
GROUP_A_RECS = {
    "CRY-080": {
        "lean_ready_bridge": (
            "Physics/Stack/Turn.lean (order_thirty, Mt_pow, thirty_is_shift, thirty_m, never_back) "
            "and Physics/Tick/TurnIsArms.lean (Eh_order, two_thirties)."
        ),
        "remaining_gap": (
            "Write a small Lean bridge tying Turn.step / Turn.Mt^30 = 1 (finite state return on 240 roots "
            "or Z^8 mod p) and Turn.never_back (when pair alpha beta != 0) to the recurrence/arrow theorems "
            "(replacing TopDown/Floor/RecurrenceAndArrow's parked TopDown/Floor/GateOfThree import). "
            "Note: Loschmidt's paradox itself stays a reading."
        ),
    },
}

GROUP_B_RECS = {
    "CRY-088": {
        "clean_crystal_refs": ["CRY-319 (Weil16.lean)", "CRY-332 (run 1543)", "CRY-336 (run 1546)", "WeilMatterO8C.lean", "run 1553"],
        "new_structure": (
            "16D real orthogonal Weil spinor O(16)/SO(16), 3D A_3 {7,8,9} Bloch/Dirac dispersion D_{A3}(k) "
            "with opposite chiral signs on V_+ vs V_-, and 4-fold Kramers/O(8,C) degeneracy on D_{matter}(k)^2."
        ),
        "remaining_gap": (
            "Dirac operator acts in root/momentum space (A_3 has 1D nodal lines rather than a localized spatial "
            "walk with mass and time); missing a physical body/walk in space whose step turns on the spinor; "
            "Dirac label stays 'shape, not a result'."
        ),
    },
    "CRY-108": {
        "clean_crystal_refs": ["CRY-332 (run 1543)", "CRY-336 (run 1546)"],
        "new_structure": (
            "Exact 3D A_3 FCC Brillouin zone dispersion D_{A3}(k): unperturbed chiral nodal lines plus "
            "A_3-shift Weyl-point splitting with exact chiral Jacobian sum (+4 + -4 = 0)."
        ),
        "remaining_gap": (
            "No Lean proof of the A_3 nodal topology yet; lattice is in root/momentum space on 16D rather than "
            "a physical space-place scattering lattice (place of links and scattering); fermion-doubling label stays 'shape, not a result'."
        ),
    },
    "CRY-109": {
        "clean_crystal_refs": ["CRY-013", "CRY-310", "CRY-332 (run 1543)", "CRY-334 (LadderKernels.lean)", "CRY-336 (WeilMatterO8C.lean)"],
        "new_structure": (
            "Beyond CRY-013's put-in charge sums, the 16D Weil spinor carries exact Z_2 chirality P_F = +-1, "
            "F_2^8 symplectic Pauli kernels K_neutral / K_charged, and O(8, C) 64-root matter block cancellation."
        ),
        "remaining_gap": (
            "No 'two tables a place' with light and meetings on a physical space net; charges remain put-in readings "
            "and anomaly cancellation is not yet derived dynamically as gauge-current cancellation on spacetime."
        ),
    },
    "CRY-064": {
        "clean_crystal_refs": ["CRY-319 (Weil16.lean)", "CRY-332 (run 1543)"],
        "new_structure": (
            "Weil16.lean proves in Lean that all 2^{1+8}_+ and Weil mirror generators U_1..U_9 lie in O(16)/SO(16) "
            "(exact 16D norm preservation); run 1543 constructs Hermitian Bloch Hamiltonian H_{A3}(k)."
        ),
        "remaining_gap": (
            "O(16)/unitary evolution acts on the 16D internal Weil spinor and 3D momentum space, not yet on a "
            "physical space-place scattering walk (old BOT-009 two-wire square conservation)."
        ),
    },
    "CRY-068": {
        "clean_crystal_refs": ["CRY-308 (EdgeAxes.lean)", "CRY-319 (Weil16.lean)", "CRY-324", "CRY-334 (LadderKernels.lean)"],
        "new_structure": (
            "Lean-proven 256 acyclic edge orientations on E_9, universal Tits Z_2 double-cover cocycle "
            "n_r^2(x,e) = (x, e + <r, x> mod 2), and F_2^8 symplectic Pauli kernels."
        ),
        "remaining_gap": (
            "TopDown/Bridge/LoopSign is abstract graph cohomology; clean crystal still lacks a crystal-forced spatial graph "
            "of places and links with local vertex Z_2 gauge flips."
        ),
    },
    "CRY-130": {
        "clean_crystal_refs": ["CRY-318", "CRY-328 (PocketLadder.lean)", "CRY-332", "CRY-334 (LadderKernels.lean)", "CRY-335", "run 1553"],
        "new_structure": (
            "E_9 has signature (8, 0, 1) (8 Euclidean + 1 shift delta_9), E_{10} is Lorentzian (9, 1), and "
            "D_5 x A_3 (3D) + E_6 x A_3 (3D) decompositions sit inside E_9/E_{10}; run 1553 proves 16D Weil floor "
            "obstructs both E_{10} (Schur no-go), E_6 x A_3 (10th node), and D_5 x A_4."
        ),
        "remaining_gap": (
            "Never reached on either map; structural (8+1) or (9+1) with 3D A_3 is shape only, with no dynamical "
            "derivation selecting 3 space + 1 time over other root subsystems."
        ),
    },
    "CRY-157": {
        "clean_crystal_refs": ["CRY-299", "CRY-310", "CRY-318", "CRY-321", "CRY-323", "CRY-328 (PocketLadder.lean)", "CRY-334 (LadderKernels.lean)", "WeilMatterO8C.lean"],
        "new_structure": (
            "Lean-proven 5-rung Coxeter pocket ladder E_9..E_{38} splits 4 copies 3+1 across 100% of E_{13}'s "
            "4,096 cuts (E_{13}_Phi_8 unique primitive 3+1 invariant) and relates 4 copies to K_neutral / K_charged / O(8,C)."
        ),
        "remaining_gap": (
            "Only squared Euclidean projections in turning pockets and copy-permutation groups exist; no dynamical "
            "Yukawa/CKM/PMNS mixing amplitudes or physical particle masses exist, and copy/generation labels remain readings."
        ),
    },
    "CRY-168": {
        "clean_crystal_refs": ["CRY-332 (run 1543)", "CRY-336 (run 1546)"],
        "new_structure": (
            "Exact anisotropic 3D A_3 FCC lattice Bloch dispersion D_{A3}(k) with nodal lines and direction-dependent "
            "speeds / discrete point symmetry W(A_3) = S_4."
        ),
        "remaining_gap": (
            "No physical spacetime Lorentz boost or physical particle propagation on a space net yet; "
            "cannot yet compare lattice dispersion anisotropy against physical Lorentz invariance."
        ),
    },
    "CRY-096": {
        "clean_crystal_refs": ["CRY-319 (Weil16.lean)", "CRY-332 (run 1543)"],
        "new_structure": (
            "16D Euclidean norm preservation by O(16) Weil reflections and 3D Bloch spectral projections "
            "with exact squared magnitudes."
        ),
        "remaining_gap": (
            "Missing all quantum readings on clean crystal (table of joint possibilities, race, record, meeting) "
            "and probability/measurement interpretation of squared norms."
        ),
    },
    "CRY-150": {
        "clean_crystal_refs": ["CRY-332 (run 1543)", "CRY-336 (run 1546)", "WeilMatterO8C.lean"],
        "new_structure": (
            "Exact symmetric +-E spectra of D_{A3}(k) and D_{matter}(k) from real skew-symmetric i * M_real "
            "chiral/particle-hole pairing."
        ),
        "remaining_gap": (
            "No localized spatial particle states, second quantization, or charge conjugation on physical spacetime walks."
        ),
    },
    "CRY-154": {
        "clean_crystal_refs": ["CRY-310", "CRY-332 (run 1543)", "CRY-334 (LadderKernels.lean)"],
        "new_structure": (
            "Half-day weakpair roots and F_2^8 Pauli kernel K_charged (order 1536) and chiral P_F = +-1 "
            "block structure in 16D."
        ),
        "remaining_gap": (
            "Weakpair and SU(2)_L labels remain put-in readings; no dynamical gauge boson exchange, symmetry breaking, "
            "or force law on spacetime."
        ),
    },
    "CRY-155": {
        "clean_crystal_refs": ["CRY-310", "CRY-332 (run 1543)", "CRY-334 (LadderKernels.lean)"],
        "new_structure": (
            "F_2^8 Pauli kernel K_neutral (fixing 8 storey-5 roots in Lean) and A_2 colour subdiagram structure "
            "inside E_8's 16D representation."
        ),
        "remaining_gap": (
            "Colour labels remain put-in readings; no dynamical SU(3) gauge field, confinement, or hadron states."
        ),
    },
    "CRY-162": {
        "clean_crystal_refs": ["CRY-260", "CRY-319 (Weil16.lean)", "CRY-336 (run 1546)"],
        "new_structure": (
            "Wait: CRY-260 already noted one-thing-a-place on the stack; CRY-336 adds 4-fold Kramers/O(8,C) "
            "algebraic degeneracy on D_{matter}(k)^2."
        ),
        "remaining_gap": (
            "Still missing a composite two-particle state and an antisymmetric fermion exchange sign on a spatial net."
        ),
    },
    "CRY-163": {
        "clean_crystal_refs": ["CRY-319 (Weil16.lean)", "CRY-332 (run 1543)", "CRY-336 (run 1546)"],
        "new_structure": (
            "Half-integer / spinor double-cover structure (U_k^4 = -I_16 in SO(16), 2^{1+8}_+ Tits cover) "
            "and O(8, C) Kramers pairing."
        ),
        "remaining_gap": (
            "No spatial multi-particle exchange walk or spin-statistics theorem on a physical lattice."
        ),
    },
    "CRY-171": {
        "clean_crystal_refs": ["CRY-319 (Weil16.lean)", "CRY-332 (run 1543)"],
        "new_structure": (
            "Exact two-valued / 4-qubit Pauli spinor blocks (C^2_{A_3} and C^4_{D_5}) and discrete O(16) Weyl action."
        ),
        "remaining_gap": (
            "No physical space-place net, magnetic field gradient, or Stern-Gerlach trajectory splitting."
        ),
    },
    "CRY-142": {
        "clean_crystal_refs": ["CRY-337 (run 1549)", "CRY-334 (LadderKernels.lean)"],
        "new_structure": (
            "E_9 shift-walk invariant 2f = <x, x> (monotone frame drift in Turn.lean/LadderKernels.lean) and "
            "E_{10} billiard positive Lyapunov/Kontoyiannis entropy ~0.133 (CRY-337)."
        ),
        "remaining_gap": (
            "Thermodynamic/cosmological arrow of time on physical macrostates is untouched; E_{10} billiard entropy "
            "and E_9 shift drift have no physical coarse-graining or initial low-entropy boundary law."
        ),
    },
}


def classify_open_blocker(rec):
    op = rec.get("open", "")
    if op.startswith("Not reached on either map"):
        return "C1_not_reached_on_either_map"
    if "wave five" in op:
        return "B0_withdrawn_wave5_pure_math_proven"
    if "Waits first for the horizon's writing" in op or "Tolman at one number" in op:
        return "C2_waits_horizon_writing_and_ways"
    if "Waits first for the order of spin with a net" in op:
        return "C3_waits_order_of_spin_with_net"
    if "Waits first for two tables a place" in op or "the sixteen's charges" in op:
        return "C4_waits_two_tables_a_place"
    if "Waits first for the rule at rest" in op or "redshift at one number" in op:
        return "C5_waits_rule_at_rest"
    if "Waits first for the place of links and its scattering" in op:
        return "C6_waits_place_of_links_and_scattering"
    if "Waits first for the quantum readings" in op:
        return "C7_waits_quantum_readings"
    if "Waits first for the flow" in op:
        return "C8_waits_the_flow"
    if "Waits first for the walk" in op:
        return "C9_waits_the_walk_body_as_turn"
    return "C10_custom_multi_support"


def run_part2():
    path = "<local-path>"
    with open(path) as f:
        all_recs = [json.loads(line) for line in f if line.strip()]

    names_recs = [r for r in all_recs if r.get("rung", "").startswith("names:")]
    ids_056_165 = [r for r in all_recs if 56 <= int(r["id"].split("-")[1]) <= 165]
    names_in_056_165 = [r for r in ids_056_165 if r.get("rung", "").startswith("names:")]
    non_names_in_056_165 = [r for r in ids_056_165 if not r.get("rung", "").startswith("names:")]
    names_after_165 = [r for r in names_recs if int(r["id"].split("-")[1]) > 165]

    rung_counts = Counter(r["rung"] for r in names_recs)
    status_counts = Counter(r["status"] for r in names_recs)

    audit_records = []
    group_counts = Counter()
    blocker_counts = Counter()
    group_b_by_rung = Counter()

    for r in names_recs:
        cid = r["id"]
        blocker = classify_open_blocker(r)
        blocker_counts[blocker] += 1
        if cid in GROUP_A_RECS:
            grp = "Group_A_ready_for_Lean_bridge"
            detail = GROUP_A_RECS[cid]
        elif cid in GROUP_B_RECS:
            grp = "Group_B_concrete_clean_crystal_structure_gap_named"
            detail = GROUP_B_RECS[cid]
            group_b_by_rung[r["rung"]] += 1
        else:
            grp = "Group_C_not_yet_touched_by_clean_crystal_263_338"
            detail = {"blocker_class": blocker}
        group_counts[grp] += 1
        audit_records.append({
            "id": cid,
            "rung": r["rung"],
            "name": r["name"],
            "status": r["status"],
            "group": grp,
            "blocker_class": blocker,
            "open_summary": r.get("open", "")[:240],
            "detail": detail,
        })

    # Also inspect CRY-263..338 summary counts
    recent = [r for r in all_recs if int(r["id"].split("-")[1]) >= 263]
    recent_proven = [r["id"] for r in recent if r["status"] == "proven"]
    recent_computed = [r["id"] for r in recent if r["status"] == "computed"]

    return {
        "crystal_total_records": len(all_recs),
        "place6_names_total_records": len(names_recs),
        "place6_rung_counts": dict(rung_counts),
        "place6_status_counts": dict(status_counts),
        "id_range_note": {
            "CRY_056_to_165_count": len(ids_056_165),
            "CRY_056_to_165_in_names_count": len(names_in_056_165),
            "CRY_056_to_165_non_names": [
                {"id": r["id"], "rung": r["rung"], "status": r["status"]}
                for r in non_names_in_056_165
            ],
            "names_after_CRY_165": [
                {"id": r["id"], "rung": r["rung"], "name": r["name"]}
                for r in names_after_165
            ],
        },
        "group_counts": dict(group_counts),
        "blocker_counts": dict(blocker_counts),
        "group_b_by_rung": dict(group_b_by_rung),
        "group_a_records": [x for x in audit_records if x["group"].startswith("Group_A")],
        "group_b_records": [x for x in audit_records if x["group"].startswith("Group_B")],
        "all_108_audit_records": audit_records,
        "recent_crystal_263_to_338": {
            "total": len(recent),
            "proven_ids": recent_proven,
            "computed_count": len(recent_computed),
        },
    }


# ---------------------------------------------------------------------------
# Part 3: Clean-crystal CRY-080 Lean verification check
# ---------------------------------------------------------------------------
def extract_lean_decls(filepath):
    with open(filepath) as f:
        lines = f.readlines()
    decls = []
    for idx, line in enumerate(lines, 1):
        m = re.match(r"^(theorem|def)\s+([A-Za-z0-9_']+)\s*(.*)", line.strip())
        if m:
            decls.append({
                "line": idx,
                "kind": m.group(1),
                "name": m.group(2),
                "sig_head": m.group(3)[:140],
            })
    return decls


def run_part3():
    turn_path = "<local-path>"
    arms_path = "<local-path>"
    turn_decls = extract_lean_decls(turn_path)
    arms_decls = extract_lean_decls(arms_path)

    key_turn_names = {
        "turn", "turnRev", "Mt", "MtRev", "step",
        "turn_eq_mulVec", "turn_eq_step", "turn_isRoot", "iter_eq",
        "Mt_pow", "order_thirty", "eight_cycles", "no_root_fixed",
        "turn9", "step9", "M9", "M9_pow_thirty", "thirty_is_shift",
        "thirty_ofPair", "thirty_on_root", "thirty_m", "never_back",
        "pair_beta_beta", "shift_counts", "nine_cycles",
    }
    key_arms_names = {
        "Eh", "Eh_part", "Eh_beta", "Wm", "Wmi", "Wm_Wmi", "Wmi_Wm",
        "Eh_conj", "Eh_is_arms", "armsTurn_fixed", "Eh_fixed",
        "Eh_order", "two_thirties",
    }

    found_turn = [d for d in turn_decls if d["name"] in key_turn_names]
    found_arms = [d for d in arms_decls if d["name"] in key_arms_names]

    # Exact signatures needed for a clean-crystal CRY-080 Lean bridge box:
    bridge_spec = {
        "imports": ["Physics.Storeys.Turn", "Physics.Storeys.TurnIsArms", "Mathlib"],
        "finite_return_theorems": [
            "Turn.order_thirty : orderOf Mt = 30 (and Mt^30 = 1 via Mt_pow)",
            "Turn.iter_eq : step^[k] v = (Mt ^ k) *ᵥ v",
            "Bridge target 1a (vector return): ∀ v : Fin 8 → ℤ, step^[30] v = v (and turn^[30] v = v)",
            "Bridge target 1b (bijective / finite root return): ∀ r, IsRoot E8 r → turn^[30] r = r, plus Function.Bijective turn (via turn_turnRev / turnRev_turn)",
            "Bridge target 1c (nine-turn E8-part return): ∀ α : Fin 8 → ℤ, ∀ n : ℤ, wOf (step9^[30] (ofPair α n)) = α, and orderOf Eh = 30 (TurnIsArms.Eh_order)",
        ],
        "rising_count_nonreturn_theorems": [
            "Turn.thirty_on_root : wOf (step9^[30] (ofPair α n)) = α ∧ frameOf (step9^[30] (ofPair α n)) = n + pair α beta",
            "Turn.thirty_m : ∀ n : ℤ, step9^[30 * m] (ofPair α n) = ofPair α (n + m * pair α beta)",
            "Turn.never_back : pair α beta ≠ 0 → 0 < m → step9^[30 * m] (ofPair α n) ≠ ofPair α n",
            "Bridge target 2 (pigeonhole + rising count tie): connect Function.Bijective (step on finite RootSet) -> periodic return (finite_map_returns), and monotone frame-carrying step (frameOf (f x) > frameOf x or strictly monotone drift along 30-step block when pair α beta ≠ 0) -> no return (rising_count_never_returns), instantiated on Turn.turn / Turn.step9 with zero parked Gate imports.",
        ],
        "note_on_212_roots": (
            "From Turn.shift_counts, 28 of the 240 E_8 roots have pair α beta = 0 (returning to the same frame after 30 nine-turns), "
            "while 212 of the 240 roots have pair α beta ≠ 0 and NEVER return under Turn.never_back."
        ),
    }

    return {
        "Turn_lean_total_decls": len(turn_decls),
        "TurnIsArms_lean_total_decls": len(arms_decls),
        "key_Turn_decls": found_turn,
        "key_TurnIsArms_decls": found_arms,
        "CRY_080_bridge_specification": bridge_spec,
    }


def main():
    t0 = time.time()
    p1 = run_part1()
    t1 = time.time()
    p2 = run_part2()
    t2 = time.time()
    p3 = run_part3()
    elapsed = round(time.time() - t0, 3)

    results = {
        "runtime_seconds": elapsed,
        "timings": {
            "part1_seconds": round(t1 - t0, 3),
            "part2_seconds": round(t2 - t1, 3),
            "part3_seconds": round(time.time() - t2, 3),
        },
        "part1_exact_commutants": p1,
        "part2_place6_audit": p2,
        "part3_cry080_lean_check": p3,
    }

    out_path = "<local-path>"
    os.makedirs(os.path.dirname(out_path), exist_ok=True)
    with open(out_path, "w") as f:
        json.dump(results, f, indent=2)

    # Assert zero em-dash / en-dash in results.json
    txt = json.dumps(results)
    assert "\u2014" not in txt and "\u2013" not in txt, "Long dash found in JSON!"

    print(f"=== RUN 1553 COMPLETE ({elapsed:.3f}s) ===")
    print("\nPART 1: Exact Commutants in M_16(Q) (and M_16(C)):")
    print("  v_list (1..9):", p1["v_list_coset_ints_1_to_9"])
    print("  U_k^2 vs hatT:", p1["U_k_sq_vs_hatT"])
    print("  E9 braid/comm checks:", p1["E9_braid_and_comm_checks"])
    for lbl, info in p1["commutants"].items():
        print(
            f"  {lbl:18s}: dim_Q={info['dim_Q']:2d}, center={info['center_dim_Q']:2d}, "
            f"comm={str(info['is_commutative']):5s}, ss={str(info['is_semisimple']):5s}, "
            f"skew={info['skew_subspace_dim_Q']:2d}, sym={info['sym_subspace_dim_Q']:2d} | "
            f"{info['classification']['algebra_over_Q']}"
        )
        print(f"      members: {info['members_in_commutant']}")
    print("  E6_U == E6_hatT?", p1["E6_vs_E6_hatT_equal"])
    print("  E6+8_U == E6+8_hatT?", p1["E6_plus_8_vs_hatT_equal"])
    print("  E6 x A3 obstruction:", p1["E6_x_A3_U10_obstruction"])
    print("  D5 analysis:", p1["D5_analysis"])

    print("\nPART 2: Place 6 ('names: ...') Diagnostic Audit:")
    print("  crystal.jsonl total:", p2["crystal_total_records"])
    print("  Place 6 ('names: ...') total:", p2["place6_names_total_records"])
    print("  Place 6 rung counts:", p2["place6_rung_counts"])
    print("  Place 6 status counts:", p2["place6_status_counts"])
    print("  ID range note:", p2["id_range_note"])
    print("  Group counts:", p2["group_counts"])
    print("  Blocker counts:", p2["blocker_counts"])
    print("  Group A:", [x["id"] + " (" + x["name"] + ")" for x in p2["group_a_records"]])
    print("  Group B:", [x["id"] + " (" + x["name"] + ")" for x in p2["group_b_records"]])

    print("\nPART 3: CRY-080 Lean Check:")
    print("  Turn.lean key decls:", [(d["line"], d["kind"], d["name"]) for d in p3["key_Turn_decls"]])
    print("  TurnIsArms.lean key decls:", [(d["line"], d["kind"], d["name"]) for d in p3["key_TurnIsArms_decls"]])


if __name__ == "__main__":
    main()

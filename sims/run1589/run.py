"""Run 1589 (Wave 25D / Phase 2E, Pre-Registered Trial #17):
Clean-Crystal Spin-2 Bond-Metric Bijection (A_3 & Q(E_8)), Local Spin-2 (+, x)
Bond-Metric Waves, 16D DwellFlip Quadrupolar Shear Response, and Odd-Bond
Directional Link-Flow / Frame Dragging on 3D A_3.

100% PURE CLEAN CRYSTAL ONLY: tower/ + clean-crystal sims/run1512 + pure Python 3.9 stdlib.
ZERO old-map imports or references. ZERO comparisons with measured physical constants.
ZERO long dashes (no U+2014, no U+2013) anywhere.
"""
import cmath
import json
import math
import operator
import os
import random
import sys
import time
from collections import deque
from fractions import Fraction as F
from operator import add, mul, sub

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
# Exact Fraction Linear Algebra Helpers (Part 17a)
# ---------------------------------------------------------------------------
def det_frac(M):
    """Exact determinant over Q."""
    n = len(M)
    A = [[F(x) for x in row] for row in M]
    d = F(1)
    for c in range(n):
        p = next((r for r in range(c, n) if A[r][c] != 0), None)
        if p is None:
            return F(0)
        if p != c:
            A[c], A[p] = A[p], A[c]
            d = -d
        piv = A[c][c]
        d *= piv
        for r in range(c + 1, n):
            fac = A[r][c] / piv
            if fac != 0:
                for k in range(c, n):
                    A[r][k] -= fac * A[c][k]
    return d


def rref_frac(M):
    """Exact Reduced Row Echelon Form over Q. Returns (R, pivot_cols)."""
    m = len(M)
    n = len(M[0]) if m else 0
    A = [[F(x) for x in row] for row in M]
    pivots = []
    r = 0
    for c in range(n):
        p = next((i for i in range(r, m) if A[i][c] != 0), None)
        if p is None:
            continue
        if p != r:
            A[r], A[p] = A[p], A[r]
        piv = A[r][c]
        if piv != 1:
            A[r] = [v / piv for v in A[r]]
        for i in range(m):
            if i != r and A[i][c] != 0:
                fac = A[i][c]
                A[i] = [A[i][j] - fac * A[r][j] for j in range(n)]
        pivots.append(c)
        r += 1
        if r == m:
            break
    return A, pivots


def solve_linear_frac(A, b):
    """Solve A x = b exactly over Q (assumes unique or returns one exact solution)."""
    m = len(A)
    n = len(A[0])
    aug = [[F(A[i][j]) for j in range(n)] + [F(b[i])] for i in range(m)]
    R, pivs = rref_frac(aug)
    for i in range(len(pivs), m):
        if R[i][n] != 0:
            raise ValueError("Inconsistent linear system")
    x = [F(0)] * n
    for row_idx, col_idx in enumerate(pivs):
        if col_idx < n:
            x[col_idx] = R[row_idx][n]
    return x


def mat_mul_int(A, B):
    n = len(A)
    m = len(B[0])
    p = len(B)
    BT = [[B[k][j] for k in range(p)] for j in range(m)]
    return [[sum(a * b for a, b in zip(ra, cb)) for cb in BT] for ra in A]


def mat_add_int(A, B):
    return [[a + b for a, b in zip(ra, rb)] for ra, rb in zip(A, B)]


def mat_sub_int(A, B):
    return [[a - b for a, b in zip(ra, rb)] for ra, rb in zip(A, B)]


def max_abs_int(M):
    return max(abs(x) for row in M for x in row)


# ---------------------------------------------------------------------------
# General Floating-Point / 16D Clifford / Fit Helpers (Parts 17b & 17c)
# ---------------------------------------------------------------------------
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
            v = abs(P[i][j] - (1.0 if i == j else 0.0))
            if v > err:
                err = v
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


# ---------------------------------------------------------------------------
# PART 17a: Exact Bond-to-Metric Tensor Bijection on A_3 & Q(E_8)
# ---------------------------------------------------------------------------
A3_POS_ROOTS = [
    (1, 1, 0),
    (1, -1, 0),
    (1, 0, 1),
    (1, 0, -1),
    (0, 1, 1),
    (0, 1, -1),
]


def sym_voigt_pairs(d):
    """Canonical ordering: d diagonal entries (i, i), then d(d-1)/2 off-diagonal (i < j)."""
    return [(i, i) for i in range(d)] + [(i, j) for i in range(d) for j in range(i + 1, d)]


def outer_voigt(v, pairs):
    return [v[i] * v[j] for i, j in pairs]


def run_part_17a():
    print("\n=== PART (17a): Exact Bond-to-Metric Tensor Bijection on A_3 & Q(E_8) ===")
    t0 = time.time()

    # 1. Verify blind(5) in E_8 has 12 roots of A_3 (6 undirected pairs) with pair_8 == 2
    blind5 = e8.blind(5)
    assert len(blind5) == 12
    # Check inner-product Gram matrix of blind(5) matches A_3
    blind5_pos = []
    seen_b = set()
    for r in blind5:
        if r not in seen_b:
            blind5_pos.append(r)
            seen_b.add(r)
            seen_b.add(e8.neg(r))
    assert len(blind5_pos) == 6
    # Verify exact Frobenius Gram matrix of E_8's blind(5) positive roots matches A_3_POS_ROOTS up to isomorphism
    gram_e8_b5 = sorted(
        sorted((e8.pair(a, b) ** 2) for b in blind5_pos)
        for a in blind5_pos
    )
    gram_a3_std = sorted(
        sorted((sum(x * y for x, y in zip(a, b)) ** 2) for b in A3_POS_ROOTS)
        for a in A3_POS_ROOTS
    )
    assert gram_e8_b5 == gram_a3_std

    # 2. A_3 6x6 outer products r_e r_e^T in exact Fraction arithmetic
    pairs3 = sym_voigt_pairs(3)  # (0,0), (1,1), (2,2), (0,1), (0,2), (1,2)
    cols_a3 = [outer_voigt([F(c) for c in r], pairs3) for r in A3_POS_ROOTS]
    B_a3 = [[cols_a3[e][row] for e in range(6)] for row in range(6)]
    det_B_a3 = det_frac(B_a3)
    _, pivs_a3 = rref_frac(B_a3)
    rank_a3 = len(pivs_a3)

    # Exact 6x6 Frobenius Gram matrix G_{ef} = Tr((r_e r_e^T)(r_f r_f^T)) = (r_e . r_f)^2
    G_a3 = [
        [sum(A3_POS_ROOTS[e][k] * A3_POS_ROOTS[f][k] for k in range(3)) ** 2 for f in range(6)]
        for e in range(6)
    ]
    det_G_a3 = det_frac(G_a3)
    # Exact spectrum verification via integer minimal polynomial (G - 8 I)(G - 4 I)(G - 2 I) == 0
    I6 = [[1 if i == j else 0 for j in range(6)] for i in range(6)]
    Gm8 = mat_sub_int(G_a3, [[8 * I6[i][j] for j in range(6)] for i in range(6)])
    Gm4 = mat_sub_int(G_a3, [[4 * I6[i][j] for j in range(6)] for i in range(6)])
    Gm2 = mat_sub_int(G_a3, [[2 * I6[i][j] for j in range(6)] for i in range(6)])
    minpoly_a3_err = max_abs_int(mat_mul_int(Gm8, mat_mul_int(Gm4, Gm2)))
    # Multiplicity check from Tr(I), Tr(G), Tr(G^2)
    tr1_a3 = sum(G_a3[i][i] for i in range(6))
    G_a3_sq = mat_mul_int(G_a3, G_a3)
    tr2_a3 = sum(G_a3_sq[i][i] for i in range(6))
    # Solve m8 + m4 + m2 = 6, 8 m8 + 4 m4 + 2 m2 = tr1, 64 m8 + 16 m4 + 4 m2 = tr2
    mults_a3 = solve_linear_frac([[1, 1, 1], [8, 4, 2], [64, 16, 4]], [6, tr1_a3, tr2_a3])
    spec_a3 = {8: int(mults_a3[0]), 4: int(mults_a3[1]), 2: int(mults_a3[2])}

    # Exact bond weights for I_3, h_+, h_x
    targets_a3 = {
        "I_3": [F(1), F(1), F(1), F(0), F(0), F(0)],
        "h_plus": [F(1), F(-1), F(0), F(0), F(0), F(0)],
        "h_cross": [F(0), F(0), F(0), F(1), F(0), F(0)],
    }
    weights_a3 = {}
    for name, rhs in targets_a3.items():
        w = solve_linear_frac(B_a3, rhs)
        # Reconstruct 3x3 matrix exactly and verify zero residual
        recon = [[F(0)] * 3 for _ in range(3)]
        for e, we in enumerate(w):
            re = A3_POS_ROOTS[e]
            for i in range(3):
                for j in range(3):
                    recon[i][j] += we * re[i] * re[j]
        target_mat = [[F(0)] * 3 for _ in range(3)]
        for idx_p, (i, j) in enumerate(pairs3):
            target_mat[i][j] = target_mat[j][i] = rhs[idx_p]
        max_res = max(abs(recon[i][j] - target_mat[i][j]) for i in range(3) for j in range(3))
        assert max_res == 0
        weights_a3[name] = [str(x) for x in w]

    # 3. 8D Q(E_8): 120 positive roots -> Sym^2(R^8) (36D)
    pos_e8_wires = []
    seen_e8 = set()
    for r in e8.ROOTS:
        if r not in seen_e8:
            w = wires.to_wires(r)
            assert sum(c * c for c in w) == F(2)
            pos_e8_wires.append(w)
            seen_e8.add(r)
            seen_e8.add(e8.neg(r))
    assert len(pos_e8_wires) == 120

    pairs8 = sym_voigt_pairs(8)  # 36 pairs
    assert len(pairs8) == 36
    cols_e8 = [outer_voigt(w, pairs8) for w in pos_e8_wires]
    B_e8 = [[cols_e8[e][row] for e in range(120)] for row in range(36)]
    _, pivs_e8 = rref_frac(B_e8)
    rank_e8 = len(pivs_e8)
    nullity_e8 = 120 - rank_e8

    # Exact 120x120 integer Gram matrix G_e8[e][f] = (r_e . r_f)^2 in {0, 1, 4}
    G_e8 = [[0] * 120 for _ in range(120)]
    for e in range(120):
        we = pos_e8_wires[e]
        G_e8[e][e] = 4
        for f in range(e + 1, 120):
            dp = sum(a * b for a, b in zip(we, pos_e8_wires[f]))
            assert dp.denominator == 1
            val = int(dp) ** 2
            G_e8[e][f] = G_e8[f][e] = val

    # Verify exact integer minimal polynomial G (G - 12 I) (G - 60 I) == 0
    G_e8_2 = mat_mul_int(G_e8, G_e8)
    G_e8_3 = mat_mul_int(G_e8, G_e8_2)
    minpoly_e8_err = 0
    for i in range(120):
        for j in range(120):
            v = G_e8_3[i][j] - 72 * G_e8_2[i][j] + 720 * G_e8[i][j]
            if abs(v) > minpoly_e8_err:
                minpoly_e8_err = abs(v)
    tr1_e8 = sum(G_e8[i][i] for i in range(120))
    tr2_e8 = sum(G_e8_2[i][i] for i in range(120))
    # Solve m60 + m12 = rank_e8, 60 m60 + 12 m12 = tr1_e8
    mults_e8 = solve_linear_frac([[1, 1], [60, 12]], [rank_e8, tr1_e8])
    m60, m12 = int(mults_e8[0]), int(mults_e8[1])
    assert 60 * 60 * m60 + 12 * 12 * m12 == tr2_e8
    spec_e8 = {60: m60, 12: m12, 0: 120 - rank_e8}

    # Also build exact 36x36 Frobenius frame matrix T_e8 = sum_e v_F(r_e) v_F(r_e)^T
    # Wait: in Frobenius coordinates (r_i^2 for i<8; sqrt(2)*r_i*r_j for i<j), T_e8 has exact integer entries!
    T_e8 = [[0] * 36 for _ in range(36)]
    for w in pos_e8_wires:
        v_sq = [w[i] * w[j] for i, j in pairs8]
        for a in range(36):
            fa = 1 if a < 8 else 2  # sqrt(2)*sqrt(2) when both off-diag; check cross diag*offdiag!
            for b in range(a, 36):
                # Note cross term diag * offdiag would have sqrt(2) unless sum_e vanishes! Verify!
                if (a < 8) != (b < 8):
                    val = v_sq[a] * v_sq[b]
                    T_e8[a][b] += val  # sums to 0 across E_8!
                else:
                    scale = 1 if (a < 8 and b < 8) else 2
                    val = scale * v_sq[a] * v_sq[b]
                    T_e8[a][b] += val
    for a in range(36):
        for b in range(a + 1, 36):
            if (a < 8) != (b < 8):
                assert T_e8[a][b] == 0
            assert T_e8[a][b].denominator == 1
            T_e8[a][b] = int(T_e8[a][b])
            T_e8[b][a] = T_e8[a][b]
        assert T_e8[a][a].denominator == 1
        T_e8[a][a] = int(T_e8[a][a])
    T_e8_2 = mat_mul_int(T_e8, T_e8)
    minpoly_T36_err = max(
        abs(T_e8_2[i][j] - 72 * T_e8[i][j] + (720 if i == j else 0))
        for i in range(36)
        for j in range(36)
    )
    det_T36 = det_frac(T_e8)
    assert det_T36 == F(60) * (F(12) ** 35)

    # 4. Exact spatial TT nullspace check: k_i h_{ij} = 0 and Tr(h) = 0 in Fraction arithmetic
    def tt_nullspace_dim(d, k_vec):
        pairs = sym_voigt_pairs(d)
        idx_map = {}
        for idx, (i, j) in enumerate(pairs):
            idx_map[(i, j)] = idx
            idx_map[(j, i)] = idx
        rows = []
        # d transverse equations: sum_i k_i h_{i j} = 0 for j = 0..d-1
        for j in range(d):
            row = [F(0)] * len(pairs)
            for i in range(d):
                row[idx_map[(i, j)]] += F(k_vec[i])
            rows.append(row)
        # 1 trace equation: sum_i h_{i i} = 0
        tr_row = [F(1) if a < d else F(0) for a in range(len(pairs))]
        rows.append(tr_row)
        _, pivs = rref_frac(rows)
        return len(pairs), len(pivs), len(pairs) - len(pivs)

    tt_3d_z = tt_nullspace_dim(3, [0, 0, 1])
    tt_3d_gen = tt_nullspace_dim(3, [1, 2, 3])
    tt_8d_e8 = tt_nullspace_dim(8, [0, 0, 0, 0, 0, 0, 0, 1])
    tt_8d_gen = tt_nullspace_dim(8, [1, 2, 3, 4, 5, 6, 7, 8])

    print(f"  A_3: rank={rank_a3}, det(B_A3)={det_B_a3}, det(G_A3)={det_G_a3}, G_spec={spec_a3}, minpoly_err={minpoly_a3_err}")
    print(f"       w(I_3)={weights_a3['I_3']}")
    print(f"       w(h_+)={weights_a3['h_plus']}")
    print(f"       w(h_x)={weights_a3['h_cross']}")
    print(f"  Q(E_8): rank={rank_e8}, nullity={nullity_e8}, G_spec={spec_e8}, minpoly_G120_err={minpoly_e8_err}, minpoly_T36_err={minpoly_T36_err}")
    print(f"  Spatial TT dim (k_i h_ij = 0, Tr h = 0): 3D A_3={tt_3d_gen[2]} (D_st=4: 4*1/2=2), 8D Q(E_8)={tt_8d_gen[2]} (D_st=9: 9*6/2=27 vs D_st=8: 8*5/2=20)")

    return {
        "timing_s": round(time.time() - t0, 3),
        "a3": {
            "positive_roots": [list(r) for r in A3_POS_ROOTS],
            "blind5_count_in_e8": len(blind5),
            "rank": rank_a3,
            "det_B_voigt": int(det_B_a3),
            "det_G_frobenius": int(det_G_a3),
            "gram_spectrum": {str(k): v for k, v in spec_a3.items()},
            "gram_minpoly_err": minpoly_a3_err,
            "exact_bond_weights": weights_a3,
            "tt_space_dim_z": tt_3d_z[2],
            "tt_space_dim_generic": tt_3d_gen[2],
        },
        "qe8": {
            "positive_roots_count": len(pos_e8_wires),
            "sym2_dim": 36,
            "rank": rank_e8,
            "higher_harmonics_nullity": nullity_e8,
            "gram_trace": tr1_e8,
            "gram_spectrum": {str(k): v for k, v in spec_e8.items()},
            "gram_minpoly_err": minpoly_e8_err,
            "frame_T36_minpoly_err": minpoly_T36_err,
            "frame_T36_det_exact_60_times_12_pow_35": (det_T36 == F(60) * (F(12) ** 35)),
            "tt_space_dim_e8": tt_8d_e8[2],
            "tt_space_dim_generic": tt_8d_gen[2],
            "spacetime_8d_formula_d_dm3_over_2": 8 * (8 - 3) // 2,
            "spacetime_3d_formula_d_dm3_over_2": 3 * (3 - 3) // 2,
            "spatial_formula_dp1_dm2_over_2_for_d8": (8 + 1) * (8 - 2) // 2,
        },
    }


# ---------------------------------------------------------------------------
# A_3 FCC Crystal Graph Builder & 16D Algebra Loader
# ---------------------------------------------------------------------------
def build_a3_fcc(Lx, Ly, Lz):
    """Build periodic 3D A_3 (FCC even-sum) crystal graph with z=12 directed root neighbors."""
    roots = []
    for i in range(3):
        for j in range(i + 1, 3):
            for s1 in (-1, 1):
                for s2 in (-1, 1):
                    v = [0, 0, 0]
                    v[i], v[j] = s1, s2
                    roots.append(tuple(v))
    opp = [roots.index(tuple(-c for c in r)) for r in roots]
    pos_idx = [roots.index(r) for r in A3_POS_ROOTS]
    neg_idx = [roots.index(tuple(-c for c in r)) for r in A3_POS_ROOTS]

    sites = []
    idx_map = {}
    for x in range(Lx):
        for y in range(Ly):
            for z in range(Lz):
                if (x + y + z) % 2 == 0:
                    idx_map[(x, y, z)] = len(sites)
                    sites.append((x, y, z))
    N = len(sites)
    nbrs = [[0] * 12 for _ in range(N)]
    for idx, (x, y, z) in enumerate(sites):
        row = nbrs[idx]
        for e_i, (dx, dy, dz) in enumerate(roots):
            row[e_i] = idx_map[((x + dx) % Lx, (y + dy) % Ly, (z + dz) % Lz)]
    return N, roots, opp, pos_idx, neg_idx, sites, idx_map, nbrs


def build_16d_3plus5():
    """Clean-crystal 16D 3+5 PF16-graded Cl(8) spinor operators (from run1512 & run1584)."""
    ctx16 = build_basis_B_and_U1_to_8()
    hatT_16 = [sp_to_mat(ctx16["rho_B_q_root"][e8.node(i)]) for i in range(8)]
    I16 = mat_eye(16)
    PF16 = [[1 if (i == j and i < 8) else (-1 if i == j else 0) for j in range(16)] for i in range(16)]

    def eval_w(wd):
        M = I16
        for k in wd:
            M = mat_mul(M, hatT_16[k])
        return M

    cl3_words = [[0, 3, 4, 5], [0, 3, 1, 5, 7], [0, 3, 4, 6, 5]]
    cl5_words = [[0, 1], [0, 0, 0, 3], [1, 2], [1, 2, 0], [0, 4, 3]]
    cl3 = [eval_w(w) for w in cl3_words]
    cl5 = [eval_w(w) for w in cl5_words]
    M_mass = cl5[0]
    G_dwell = mat_mul(cl5[1], mat_mul(cl5[2], cl5[3]))
    P_par = mat_mul(cl3[0], mat_mul(cl3[1], mat_mul(cl3[2], mat_mul(cl5[0], cl5[4]))))
    return {
        "I16": I16,
        "PF16": PF16,
        "cl3": cl3,
        "cl5": cl5,
        "M_mass": M_mass,
        "G_dwell": G_dwell,
        "P_par": P_par,
    }


def bond_weights_to_h3x3(w):
    """Exact map w (len 6) -> 3x3 symmetric tensor sum_e w_e r_e r_e^T."""
    H = [[0.0, 0.0, 0.0], [0.0, 0.0, 0.0], [0.0, 0.0, 0.0]]
    for e, we in enumerate(w):
        if we == 0.0:
            continue
        rx, ry, rz = A3_POS_ROOTS[e]
        H[0][0] += we * rx * rx
        H[1][1] += we * ry * ry
        H[2][2] += we * rz * rz
        H[0][1] += we * rx * ry
        H[1][0] += we * rx * ry
        H[0][2] += we * rx * rz
        H[2][0] += we * rx * rz
        H[1][2] += we * ry * rz
        H[2][1] += we * ry * rz
    return H


# ---------------------------------------------------------------------------
# PART 17b: Tensor (S1) Spin-2 Waves & 16D DwellFlip Tidal Response
# ---------------------------------------------------------------------------
def run_part_17b():
    print("\n=== PART (17b.1): Strictly Local Spin-2 Bond-Metric Wave Stub (S1) on 3D A_3 ===")
    t0 = time.time()

    # 1. Exact energy conservation for random 6-component tensor field at k in (0.0, 0.25, 0.50)
    L_e = 10
    N_e, roots_e, opp_e, _, _, sites_e, _, nbrs_e = build_a3_fcc(L_e, L_e, L_e)
    G_a3 = [
        [float(sum(A3_POS_ROOTS[e][k] * A3_POS_ROOTS[f][k] for k in range(3)) ** 2) for f in range(6)]
        for e in range(6)
    ]
    rng = random.Random(1589)
    inv12 = 1.0 / 12.0

    energy_checks = {}
    for k_stub in (0.0, 0.25, 0.50):
        omk = 1.0 - k_stub
        w_stub = (k_stub / omk) if k_stub > 0.0 else 0.0
        b = [[[rng.uniform(-1.0, 1.0) for _ in range(6)] for _ in range(12)] for _ in range(N_e)]
        h = [[rng.uniform(-1.0, 1.0) if k_stub > 0.0 else 0.0 for _ in range(6)] for _ in range(N_e)]

        def calc_energies(b_arr, h_arr):
            ew = 0.0
            ef = 0.0
            for x in range(N_e):
                bx = b_arr[x]
                for e in range(12):
                    v = bx[e]
                    ew += inv12 * sum(vi * vi for vi in v)
                    # Frobenius norm^2 = v^T G_a3 v
                    s_f = 0.0
                    for a in range(6):
                        va = v[a]
                        ga = G_a3[a]
                        for c in range(6):
                            s_f += va * ga[c] * v[c]
                    ef += inv12 * s_f
                if w_stub > 0.0:
                    hx = h_arr[x]
                    ew += w_stub * sum(hi * hi for hi in hx)
                    s_fh = 0.0
                    for a in range(6):
                        ha = hx[a]
                        ga = G_a3[a]
                        for c in range(6):
                            s_fh += ha * ga[c] * hx[c]
                    ef += w_stub * s_fh
            return ew, ef

        Ew0, Ef0 = calc_energies(b, h)
        max_ew_err = 0.0
        max_ef_err = 0.0
        for _ in range(16):
            nb = [[[0.0] * 6 for _ in range(12)] for _ in range(N_e)]
            nh = [[0.0] * 6 for _ in range(N_e)]
            for x in range(N_e):
                bx = b[x]
                hx = h[x]
                nx_row = nbrs_e[x]
                rx = [0.0] * 6
                for a in range(6):
                    rx[a] = omk * (sum(bx[e][a] for e in range(12)) * inv12) + k_stub * hx[a]
                for e in range(12):
                    dst = nb[nx_row[e]][opp_e[e]]
                    bxe = bx[e]
                    for a in range(6):
                        dst[a] = 2.0 * rx[a] - bxe[a]
                nhx = nh[x]
                for a in range(6):
                    nhx[a] = 2.0 * rx[a] - hx[a]
            b, h = nb, nh
            ew, ef = calc_energies(b, h)
            max_ew_err = max(max_ew_err, abs(ew - Ew0) / Ew0)
            max_ef_err = max(max_ef_err, abs(ef - Ef0) / Ef0)
        energy_checks[f"k_{k_stub}"] = {
            "max_rel_Ew_err": max_ew_err,
            "max_rel_Efrob_err": max_ef_err,
        }
        print(f"  [Tensor S1 Energy k={k_stub:.2f}] Ew_err={max_ew_err:.2e}, Efrob_err={max_ef_err:.2e}")

    # 2. Strict causal cone check on 3D A_3 (L=24, T=9)
    L_c = 24
    N_c, roots_c, opp_c, _, _, sites_c, idx_c, nbrs_c = build_a3_fcc(L_c, L_c, L_c)
    src_c = idx_c[(0, 0, 0)]
    gdist_c = [-1] * N_c
    gdist_c[src_c] = 0
    dq = deque([src_c])
    while dq:
        u = dq.popleft()
        du = gdist_c[u]
        for v in nbrs_c[u]:
            if gdist_c[v] == -1:
                gdist_c[v] = du + 1
                dq.append(v)

    b_c = [[[0.0] * 6 for _ in range(12)] for _ in range(N_c)]
    h_c = [[0.0] * 6 for _ in range(N_c)]
    # Pure + polarization impulse at origin
    w_plus_vec = [0.0, 0.0, 0.5, 0.5, -0.5, -0.5]
    w_cross_vec = [0.5, -0.5, 0.0, 0.0, 0.0, 0.0]
    h_c[src_c] = w_plus_vec[:]
    k_c = 0.25
    omk_c = 1.0 - k_c
    max_cone_leak = 0.0
    for t in range(1, 10):
        nb = [[[0.0] * 6 for _ in range(12)] for _ in range(N_c)]
        nh = [[0.0] * 6 for _ in range(N_c)]
        r_c = [[0.0] * 6 for _ in range(N_c)]
        for x in range(N_c):
            bx = b_c[x]
            hx = h_c[x]
            rx = r_c[x]
            for a in range(6):
                rx[a] = omk_c * (sum(bx[e][a] for e in range(12)) * inv12) + k_c * hx[a]
            nx_row = nbrs_c[x]
            for e in range(12):
                dst = nb[nx_row[e]][opp_c[e]]
                bxe = bx[e]
                for a in range(6):
                    dst[a] = 2.0 * rx[a] - bxe[a]
            nhx = nh[x]
            for a in range(6):
                nhx[a] = 2.0 * rx[a] - hx[a]
        b_c, h_c = nb, nh
        for x in range(N_c):
            if gdist_c[x] > t:
                leak = max(abs(v) for v in r_c[x]) + max(abs(v) for v in h_c[x]) + max(abs(q) for row in b_c[x] for q in row)
                if leak > max_cone_leak:
                    max_cone_leak = leak
    print(f"  [Tensor S1 Causal Cone t=1..9] max_leak={max_cone_leak:.1e}")

    # 3. Clean TT plane-wave propagation along z on 3D A_3 (6 x 6 x 96 FCC, N = 1,728)
    # Verify Tr(h) == 0, k_i h_ij == 0 (discrete div h == 0), and measure wave speed c_TT at k = 0.0, 0.25, 0.50!
    Lx_w, Ly_w, Lz_w = 6, 6, 96
    N_w, roots_w, opp_w, _, _, sites_w, idx_w, nbrs_w = build_a3_fcc(Lx_w, Ly_w, Lz_w)
    z0_w = Lz_w // 2
    sig_w = 4.0

    def run_tt_wave_z(k_val, w_pol, qz_carrier=0.0, T_run=30):
        omk = 1.0 - k_val
        c_pred = math.sqrt(2.0 * (1.0 - k_val) / 3.0)
        b = [[[0.0] * 6 for _ in range(12)] for _ in range(N_w)]
        h = [[0.0] * 6 for _ in range(N_w)]
        # Symmetric initial pulse at z0_w -> splits cleanly into +z and -z right/left wavepackets!
        # Wait: even cleaner, initialize exact right-moving wave using finite difference!
        # Let's check: with b=h=0 except u(0) = f(z) injected? No, starting b_{x,e} = f(z_x) and h_x = f(z_x)
        # creates r_x(0) = f(z_x) with zero initial velocity, so at t > 10 the +z and -z pulses cleanly separate!
        # We measure the +z branch centroid (z > z0_w) at t = 16 and t = 30 to extract exact v = dz / dt!
        for x, (ix, iy, iz) in enumerate(sites_w):
            dz = iz - z0_w
            env = math.exp(-(dz * dz) / (2.0 * sig_w * sig_w))
            amp = env * math.cos(qz_carrier * dz)
            h[x] = [amp * wa for wa in w_pol]
            b[x] = [[amp * wa for wa in w_pol] for _ in range(12)]

        max_tr_err = 0.0
        max_kz_err = 0.0
        max_div_err = 0.0
        z_plus_t = {}
        r_snap = None
        for t in range(1, T_run + 1):
            nb = [[[0.0] * 6 for _ in range(12)] for _ in range(N_w)]
            nh = [[0.0] * 6 for _ in range(N_w)]
            r_arr = [[0.0] * 6 for _ in range(N_w)]
            for x in range(N_w):
                bx = b[x]
                hx = h[x]
                rx = r_arr[x]
                for a in range(6):
                    rx[a] = omk * (sum(bx[e][a] for e in range(12)) * inv12) + k_val * hx[a]
                nx_row = nbrs_w[x]
                for e in range(12):
                    dst = nb[nx_row[e]][opp_w[e]]
                    bxe = bx[e]
                    for a in range(6):
                        dst[a] = 2.0 * rx[a] - bxe[a]
                nhx = nh[x]
                for a in range(6):
                    nhx[a] = 2.0 * rx[a] - hx[a]
            b, h = nb, nh
            if t in (16, 22, T_run):
                # Check Tr(h) == 0, k_i h_{ij} == 0 (for k // z, h_{2j} == 0), and discrete div(h)_j == 0
                for x in range(N_w):
                    Hmat = bond_weights_to_h3x3(r_arr[x])
                    tr = Hmat[0][0] + Hmat[1][1] + Hmat[2][2]
                    kz_norm = max(abs(Hmat[2][0]), abs(Hmat[2][1]), abs(Hmat[2][2]))
                    max_tr_err = max(max_tr_err, abs(tr))
                    max_kz_err = max(max_kz_err, kz_norm)
                    # Discrete A_3 divergence: (1/8) sum_e (r_e)_i H_{ij}(x + r_e)
                    div_v = [0.0, 0.0, 0.0]
                    for e in range(12):
                        re = roots_w[e]
                        Hy = bond_weights_to_h3x3(r_arr[nbrs_w[x][e]])
                        for j in range(3):
                            div_v[j] += 0.125 * (re[0] * Hy[0][j] + re[1] * Hy[1][j] + re[2] * Hy[2][j])
                    max_div_err = max(max_div_err, max(abs(dv) for dv in div_v))
                # Measure right-going (+z) energy centroid for z > z0_w + 2
                num_z = 0.0
                den_z = 0.0
                for x, (ix, iy, iz) in enumerate(sites_w):
                    dz = iz - z0_w
                    if dz >= 3:
                        # Use Frobenius norm^2 of r_arr[x]
                        Hmat = bond_weights_to_h3x3(r_arr[x])
                        e2 = sum(Hmat[i][j] ** 2 for i in range(3) for j in range(3))
                        num_z += dz * e2
                        den_z += e2
                z_plus_t[t] = num_z / den_z if den_z > 0 else 0.0
            if t == T_run:
                r_snap = r_arr
        c_meas = (z_plus_t[T_run] - z_plus_t[16]) / (T_run - 16)
        rel_err = abs(c_meas - c_pred) / c_pred
        c_prompt_guess = math.sqrt((1.0 - k_val) / (1.0 + k_val)) * INV_SQRT2
        rel_vs_guess = abs(c_meas - c_prompt_guess) / c_prompt_guess
        return {
            "k": k_val,
            "qz_carrier": qz_carrier,
            "c_exact_S1": round(c_pred, 6),
            "c_prompt_guess": round(c_prompt_guess, 6),
            "c_measured": round(c_meas, 6),
            "rel_err_vs_S1": round(rel_err, 6),
            "rel_err_vs_prompt_guess": round(rel_vs_guess, 6),
            "max_tr_err": max_tr_err,
            "max_kz_h_err": max_kz_err,
            "max_discrete_div_err": max_div_err,
            "z_plus_t16": round(z_plus_t[16], 4),
            "z_plus_t30": round(z_plus_t[T_run], 4),
        }

    wave_res = {
        "plus_k000": run_tt_wave_z(0.0, w_plus_vec, 0.0),
        "plus_k025": run_tt_wave_z(0.25, w_plus_vec, 0.0),
        "plus_k050": run_tt_wave_z(0.50, w_plus_vec, 0.0),
        "cross_k025": run_tt_wave_z(0.25, w_cross_vec, 0.0),
        "plus_carrier_k025": run_tt_wave_z(0.25, w_plus_vec, 0.25),
        "cross_carrier_k025": run_tt_wave_z(0.25, w_cross_vec, 0.25),
    }
    for name, rw in wave_res.items():
        print(
            f"  [TT {name:18s}] c_meas={rw['c_measured']:.5f} (S1={rw['c_exact_S1']:.5f}, err={rw['rel_err_vs_S1']:.2%}; "
            f"guess={rw['c_prompt_guess']:.5f}), Tr_err={rw['max_tr_err']:.1e}, div_err={rw['max_discrete_div_err']:.1e}"
        )

    # -----------------------------------------------------------------------
    # PART (17b.2): 16D DwellFlip Tidal Shear Response to + and x Metrics
    # -----------------------------------------------------------------------
    print("\n=== PART (17b.2): 16D DwellFlip Tidal Response to Pure + and x Bond Metrics ===")
    alg16 = build_16d_3plus5()
    cl3 = alg16["cl3"]
    M35 = alg16["M_mass"]
    G35 = alg16["G_dwell"]
    I16 = alg16["I16"]

    # 1. Exact 16x16 Bloch group speed v_g(n_hat) of W_sym = W_0..W_5 W_5..W_0
    # where W_a = D(-th_a) U_0^{(a)} D(+th_a) U_0^{(a)} and cos(th_a) = c_0 * (1 + eps * w_a)
    root_pairs_f = [[(k, r[k] * INV_SQRT2) for k in range(3) if r[k] != 0] for r in A3_POS_ROOTS]
    gam_r = []
    for a in range(6):
        (k1, c1), (k2, c2) = root_pairs_f[a]
        M = [[c1 * cl3[k1][i][j] + c2 * cl3[k2][i][j] for j in range(16)] for i in range(16)]
        gam_r.append(M)

    def bloch_W_sym(kvec, mu_val, c0, eps, w_pol):
        mu_a = mu_val / 6.0
        cm2, sm2 = math.cos(0.5 * mu_a), math.sin(0.5 * mu_a)
        Fh = [[complex(cm2 if i == j else 0.0, -sm2 * M35[i][j]) for j in range(16)] for i in range(16)]
        W_list = []
        for a in range(6):
            ra = A3_POS_ROOTS[a]
            kr = sum(kvec[j] * ra[j] for j in range(3))
            ck, sk = math.cos(kr), math.sin(kr)
            Ga = gam_r[a]
            Sa = [[complex(ck if i == j else 0.0, -sk * Ga[i][j]) for j in range(16)] for i in range(16)]
            U0a = cmat_mul(Fh, cmat_mul(Sa, Fh))
            ca = max(0.05, min(0.9999, c0 * (1.0 + eps * w_pol[a])))
            sa = math.sqrt(1.0 - ca * ca)
            Dp = [[complex((ca if i == j else 0.0) + sa * G35[i][j], 0.0) for j in range(16)] for i in range(16)]
            Dm = [[complex((ca if i == j else 0.0) - sa * G35[i][j], 0.0) for j in range(16)] for i in range(16)]
            Wa = cmat_mul(Dm, cmat_mul(U0a, cmat_mul(Dp, U0a)))
            W_list.append(Wa)
        W = [[complex(1.0 if i == j else 0.0, 0.0) for j in range(16)] for i in range(16)]
        for a in range(6):
            W = cmat_mul(W_list[a], W)
        for a in range(5, -1, -1):
            W = cmat_mul(W_list[a], W)
        return W

    def bloch_vg(dir_vec, mu_val, c0, eps, w_pol, q=0.025):
        # Compute E(q) via Hermitian Hs = (W - W^dag)/(2i) -> sin(E) across ALL 16 spinor modes
        kv = [q * d for d in dir_vec]
        kv2 = [2.0 * q * d for d in dir_vec]
        W1 = bloch_W_sym(kv, mu_val, c0, eps, w_pol)
        W2 = bloch_W_sym(kv2, mu_val, c0, eps, w_pol)
        uerr = max(cmat_unitarity_err(W1), cmat_unitarity_err(W2))
        H1 = [[(W1[i][j] - W1[j][i].conjugate()) / 2j for j in range(16)] for i in range(16)]
        H2 = [[(W2[i][j] - W2[j][i].conjugate()) / 2j for j in range(16)] for i in range(16)]
        evs1 = [math.asin(min(1.0, abs(ev))) for ev in jacobi_herm_eigs(H1)]
        evs2 = [math.asin(min(1.0, abs(ev))) for ev in jacobi_herm_eigs(H2)]
        E1_rms = math.sqrt(sum(e * e for e in evs1) / 16.0)
        E2_rms = math.sqrt(sum(e * e for e in evs2) / 16.0)
        E1_max = max(evs1)
        E2_max = max(evs2)
        return (E2_rms - E1_rms) / q, (E2_max - E1_max) / q, uerr

    c0_b = 0.50
    eps_b = 0.25
    dirs_test = {
        "x": [1.0, 0.0, 0.0],
        "y": [0.0, 1.0, 0.0],
        "d110": [INV_SQRT2, INV_SQRT2, 0.0],
        "d1m10": [INV_SQRT2, -INV_SQRT2, 0.0],
        "z": [0.0, 0.0, 1.0],
    }
    bloch_shear = {}
    max_bloch_uerr = 0.0
    for pol_name, w_pol in (("iso", [0.0] * 6), ("plus", w_plus_vec), ("cross", w_cross_vec)):
        row_v = {}
        row_vmax = {}
        for dname, dvec in dirs_test.items():
            vg_rms, vg_max, uerr = bloch_vg(dvec, 0.0, c0_b, eps_b, w_pol, q=0.025)
            max_bloch_uerr = max(max_bloch_uerr, uerr)
            row_v[dname] = round(vg_rms, 6)
            row_vmax[dname] = round(vg_max, 6)
        row_v["ratio_x_over_y"] = round(row_v["x"] / row_v["y"], 6)
        row_v["ratio_110_over_1m10"] = round(row_v["d110"] / row_v["d1m10"], 6)
        row_v["vmax_branches"] = row_vmax
        bloch_shear[pol_name] = row_v
        print(
            f"  [Bloch 16D {pol_name:5s}] vx={row_v['x']:.5f}, vy={row_v['y']:.5f} (x/y={row_v['ratio_x_over_y']:.5f}) | "
            f"v110={row_v['d110']:.5f}, v1m10={row_v['d1m10']:.5f} (110/1m10={row_v['ratio_110_over_1m10']:.5f})"
        )

    # 2. Full 3D A_3 FCC Lattice 16D DwellFlip Wavepacket Test (BOTH static + AND propagating TT wave!)
    # Use 40 x 40 x 16 FCC box (N = 12,800 sites, half-width = 20, z in [-8,7]) with T = 1 tick of W_sym
    # (c0=0.50 -> v_g ~ 5.64, sig0=2.8 -> k*v ~ 1.1 < pi/2, zero E=pi aliasing!)
    Lx_p, Ly_p, Lz_p = 40, 40, 16
    N_p, roots_p, opp_p, pos_p, neg_p, sites_p, idx_p, nbrs_p = build_a3_fcc(Lx_p, Ly_p, Lz_p)
    hx_p, hy_p, hz_p = Lx_p // 2, Ly_p // 2, Lz_p // 2
    xr_p = [ix - hx_p for ix, _, _ in sites_p]
    yr_p = [iy - hy_p for _, iy, _ in sites_p]
    zr_p = [iz - hz_p for _, _, iz in sites_p]
    pos_nbr_p = [[nbrs_p[x][pos_p[a]] for x in range(N_p)] for a in range(6)]
    neg_nbr_p = [[nbrs_p[x][neg_p[a]] for x in range(N_p)] for a in range(6)]

    pcl3 = [make_perm_op(c)[0] for c in cl3]
    scl3 = [make_perm_op(c)[1] for c in cl3]
    pGdw, sGdw = make_perm_op(G35)
    root_pairs_i = [[(k, r[k]) for k in range(3) if r[k] != 0] for r in A3_POS_ROOTS]

    def Sr_p_active(rb, ib, active, a):
        (k1, sg1), (k2, sg2) = root_pairs_i[a]
        p1, sc1 = pcl3[k1], scl3[k1]
        p2, sc2 = pcl3[k2], scl3[k2]
        pn, nn = pos_nbr_p[a], neg_nbr_p[a]
        nrb = {}
        nib = {}
        f1 = sg1 * INV_SQRT2
        f2 = sg2 * INV_SQRT2
        for x in active:
            rx, ix = rb[x], ib[x]
            xp = pn[x]
            xm = nn[x]
            if xp not in nrb:
                nrb[xp] = [0.0] * 16
                nib[xp] = [0.0] * 16
            if xm not in nrb:
                nrb[xm] = [0.0] * 16
                nib[xm] = [0.0] * 16
            nrp, nip = nrb[xp], nib[xp]
            nrm, nim = nrb[xm], nib[xm]
            for q in range(16):
                hr = f1 * sc1[q] * rx[p1[q]] + f2 * sc2[q] * rx[p2[q]]
                hi = f1 * sc1[q] * ix[p1[q]] + f2 * sc2[q] * ix[p2[q]]
                nrp[q] += 0.5 * (rx[q] + hr)
                nip[q] += 0.5 * (ix[q] + hi)
                nrm[q] += 0.5 * (rx[q] - hr)
                nim[q] += 0.5 * (ix[q] - hi)
        return nrb, nib, list(nrb.keys())

    def apply_D_p_active(rb, ib, active, ca_arr, sign_th):
        for x in active:
            rx, ix = rb[x], ib[x]
            ct = ca_arr[x]
            st = sign_th * math.sqrt(max(0.0, 1.0 - ct * ct))
            rb[x] = [ct * rx[q] + st * sGdw[q] * rx[pGdw[q]] for q in range(16)]
            ib[x] = [ct * ix[q] + st * sGdw[q] * ix[pGdw[q]] for q in range(16)]

    # Build exact 2D Cl(3)-irreducible spinor pair {u_+, cl3[0] u_+} using central Z_cl3 = cl3[0]*cl3[1]*cl3[2]!
    # Since Z_cl3 commutes with all cl3[0..2] and Z_cl3^2 = -I, u_+ = (e_0 + i Z_cl3 e_0)/sqrt(2) and u_- = cl3[0] u_+
    # span an exact 2D irrep of Cl(3), so (|u_+><u_+| + |u_-><u_-|)/2 traces over Cl(3) identically!
    Z_cl3 = mat_mul_int(cl3[0], mat_mul_int(cl3[1], cl3[2]))
    sp_A = [complex(1.0 if q == 0 else 0.0, float(Z_cl3[q][0])) / math.sqrt(2.0) for q in range(16)]
    sp_B = [sum(cl3[0][q][j] * sp_A[j] for j in range(16)) for q in range(16)]
    assert abs(sum(a.conjugate() * b for a, b in zip(sp_A, sp_B))) < 1e-14
    for A_chk in cl3 + [mat_mul_int(cl3[0], cl3[1]), mat_mul_int(cl3[1], cl3[2]), mat_mul_int(cl3[0], cl3[2])]:
        tr_chk = sum(sp_A[i].conjugate() * A_chk[i][j] * sp_A[j] + sp_B[i].conjugate() * A_chk[i][j] * sp_B[j] for i in range(16) for j in range(16))
        assert abs(tr_chk) < 1e-13

    def run_3d_packet_shear(label, w_field_fn, T_ticks=1):
        sig0 = 2.8
        inv_2s2 = 1.0 / (2.0 * sig0 * sig0)
        order_a = list(range(6)) + list(range(5, -1, -1))
        rho_sum = {}
        max_nerr = 0.0
        max_leak = 0.0
        for sp_vec in (sp_A, sp_B):
            rb = {}
            ib = {}
            norm2 = 0.0
            for x in range(N_p):
                dx, dy, dz = xr_p[x], yr_p[x], zr_p[x]
                r2 = dx * dx + dy * dy + dz * dz
                if r2 > 64:
                    continue
                amp = math.exp(-r2 * inv_2s2)
                rb[x] = [amp * sp_vec[q].real for q in range(16)]
                ib[x] = [amp * sp_vec[q].imag for q in range(16)]
                norm2 += amp * amp
            invn = 1.0 / math.sqrt(norm2)
            active = list(rb.keys())
            for x in active:
                rb[x] = [v * invn for v in rb[x]]
                ib[x] = [v * invn for v in ib[x]]

            for t in range(T_ticks):
                w_arr = w_field_fn(t)
                for a in order_a:
                    ca_x = w_arr[a]
                    rb, ib, active = Sr_p_active(rb, ib, active, a)
                    apply_D_p_active(rb, ib, active, ca_x, +1.0)
                    rb, ib, active = Sr_p_active(rb, ib, active, a)
                    apply_D_p_active(rb, ib, active, ca_x, -1.0)
                tot = 0.0
                leak = 0.0
                for x in active:
                    p = sum(v * v for v in rb[x]) + sum(v * v for v in ib[x])
                    tot += p
                    if abs(xr_p[x]) >= hx_p - 1 or abs(yr_p[x]) >= hy_p - 1:
                        leak += p
                max_nerr = max(max_nerr, abs(tot - 1.0))
                max_leak = max(max_leak, leak)
            for x in active:
                p = sum(v * v for v in rb[x]) + sum(v * v for v in ib[x])
                rho_sum[x] = rho_sum.get(x, 0.0) + 0.5 * p

        # Measure variances sigma_x, sigma_y, sigma_{[110]}, sigma_{[1,-1,0]}
        sx2 = sy2 = su2 = sv2 = 0.0
        tot = 0.0
        for x, p in rho_sum.items():
            tot += p
            dx, dy = float(xr_p[x]), float(yr_p[x])
            u = (dx + dy) * INV_SQRT2
            v = (dx - dy) * INV_SQRT2
            sx2 += dx * dx * p
            sy2 += dy * dy * p
            su2 += u * u * p
            sv2 += v * v * p
        sx = math.sqrt(sx2 / tot)
        sy = math.sqrt(sy2 / tot)
        su = math.sqrt(su2 / tot)
        sv = math.sqrt(sv2 / tot)
        return {
            "label": label,
            "max_norm_err": max_nerr,
            "edge_leak": max_leak,
            "sig_x": round(sx, 6),
            "sig_y": round(sy, 6),
            "sig_110": round(su, 6),
            "sig_1m10": round(sv, 6),
            "ratio_x_over_y": round(sx / sy, 6),
            "ratio_110_over_1m10": round(su / sv, 6),
        }

    # Build both static metrics AND dynamically propagating (S1) spin-2 waves on the 40x40x12 box!
    def make_static_w(w_pol):
        ca = [[max(0.05, min(0.9999, c0_b * (1.0 + eps_b * w_pol[a]))) for _ in range(N_p)] for a in range(6)]
        return lambda t: ca

    def make_propagating_w(w_pol):
        k_sw = 0.25
        omk_sw = 1.0 - k_sw
        b_sw = [[[0.0] * 6 for _ in range(12)] for _ in range(N_p)]
        h_sw = [[0.0] * 6 for _ in range(N_p)]
        for x in range(N_p):
            amp = math.cos(2.0 * math.pi * zr_p[x] / float(Lz_p))
            h_sw[x] = [amp * wa for wa in w_pol]
            b_sw[x] = [[amp * wa for wa in w_pol] for _ in range(12)]
        frames = []
        for t in range(2):
            ca_f = [[0.0] * N_p for _ in range(6)]
            nb = [[[0.0] * 6 for _ in range(12)] for _ in range(N_p)]
            nh = [[0.0] * 6 for _ in range(N_p)]
            for x in range(N_p):
                bx = b_sw[x]
                hx = h_sw[x]
                rx = [omk_sw * (sum(bx[e][a] for e in range(12)) * inv12) + k_sw * hx[a] for a in range(6)]
                for a in range(6):
                    ca_f[a][x] = max(0.05, min(0.9999, c0_b * (1.0 + eps_b * rx[a])))
                nx_row = nbrs_p[x]
                for e in range(12):
                    dst = nb[nx_row[e]][opp_p[e]]
                    bxe = bx[e]
                    for a in range(6):
                        dst[a] = 2.0 * rx[a] - bxe[a]
                nhx = nh[x]
                for a in range(6):
                    nhx[a] = 2.0 * rx[a] - hx[a]
            b_sw, h_sw = nb, nh
            frames.append(ca_f)
        return lambda t: frames[t]

    pkt_iso = run_3d_packet_shear("static_iso", make_static_w([0.0] * 6), T_ticks=1)
    pkt_plus = run_3d_packet_shear("static_plus", make_static_w(w_plus_vec), T_ticks=1)
    pkt_cross = run_3d_packet_shear("static_cross", make_static_w(w_cross_vec), T_ticks=1)
    pkt_wave_plus = run_3d_packet_shear("prop_wave_plus", make_propagating_w(w_plus_vec), T_ticks=1)
    pkt_wave_cross = run_3d_packet_shear("prop_wave_cross", make_propagating_w(w_cross_vec), T_ticks=1)

    pkt_all = [pkt_iso, pkt_plus, pkt_cross, pkt_wave_plus, pkt_wave_cross]
    for p in pkt_all:
        print(
            f"  [3D Packet {p['label']:16s}] norm={p['max_norm_err']:.1e}, leak={p['edge_leak']:.1e} | "
            f"sig(x/y)={p['ratio_x_over_y']:.5f}, sig(110/1m10)={p['ratio_110_over_1m10']:.5f}"
        )

    return {
        "timing_s": round(time.time() - t0, 3),
        "tensor_s1_energy_conservation": energy_checks,
        "tensor_s1_causal_cone_leak_t1_to_9": max_cone_leak,
        "tt_plane_waves_along_z": wave_res,
        "dwellflip_bloch_shear_c0_085_eps_020": {
            "max_unitarity_err": max_bloch_uerr,
            "c0": c0_b,
            "eps": eps_b,
            "predicted_ratio": round((4.0 + eps_b) / (4.0 - eps_b), 6),
            "channels": bloch_shear,
        },
        "dwellflip_3d_a3_packet_shear": pkt_all,
    }


# ---------------------------------------------------------------------------
# PART 17c: Strictly Local Directional Link-Flow / Frame Dragging on 3D A_3
# ---------------------------------------------------------------------------
def run_part_17c():
    print("\n=== PART (17c): Odd-Bond Directional Flow / Frame Dragging on 3D A_3 ===")
    t0 = time.time()

    # 1. Verify exact quadratic energy conservation (J=0) & 0.0 causal cone leak for 3-vector (S1) odd-bond flow
    L_chk = 16
    N_chk, roots_chk, opp_chk, _, _, sites_chk, idx_chk, nbrs_chk = build_a3_fcc(L_chk, L_chk, L_chk)
    src_chk = idx_chk[(0, 0, 0)]
    gdist_chk = [-1] * N_chk
    gdist_chk[src_chk] = 0
    dq = deque([src_chk])
    while dq:
        u = dq.popleft()
        du = gdist_chk[u]
        for v in nbrs_chk[u]:
            if gdist_chk[v] == -1:
                gdist_chk[v] = du + 1
                dq.append(v)

    rng = random.Random(15890)
    k_f = 0.15
    omk_f = 1.0 - k_f
    w_f = k_f / omk_f
    inv12 = 1.0 / 12.0

    b_e = [[[rng.uniform(-1.0, 1.0) for _ in range(3)] for _ in range(12)] for _ in range(N_chk)]
    h_e = [[rng.uniform(-1.0, 1.0) for _ in range(3)] for _ in range(N_chk)]

    def flow_energy(b_arr, h_arr):
        eb = sum(sum(v[c] * v[c] for c in range(3)) for row in b_arr for v in row) * inv12
        eh = w_f * sum(hx[c] * hx[c] for hx in h_arr for c in range(3))
        return eb + eh

    E0_f = flow_energy(b_e, h_e)
    max_flow_E_err = 0.0
    for _ in range(12):
        nb = [[[0.0] * 3 for _ in range(12)] for _ in range(N_chk)]
        nh = [[0.0] * 3 for _ in range(N_chk)]
        for x in range(N_chk):
            bx = b_e[x]
            hx = h_e[x]
            nx_row = nbrs_chk[x]
            rx = [omk_f * (sum(bx[e][c] for e in range(12)) * inv12) + k_f * hx[c] for c in range(3)]
            for e in range(12):
                dst = nb[nx_row[e]][opp_chk[e]]
                bxe = bx[e]
                for c in range(3):
                    dst[c] = 2.0 * rx[c] - bxe[c]
            nhx = nh[x]
            for c in range(3):
                nhx[c] = 2.0 * rx[c] - hx[c]
        b_e, h_e = nb, nh
        max_flow_E_err = max(max_flow_E_err, abs(flow_energy(b_e, h_e) - E0_f) / E0_f)

    # Causal cone leak check for odd-bond impulse at origin (t=1..6)
    b_c = [[[0.0] * 3 for _ in range(12)] for _ in range(N_chk)]
    h_c = [[0.0] * 3 for _ in range(N_chk)]
    h_c[src_chk] = [0.0, 1.0, 0.0]
    max_flow_cone_leak = 0.0
    for t in range(1, 7):
        nb = [[[0.0] * 3 for _ in range(12)] for _ in range(N_chk)]
        nh = [[0.0] * 3 for _ in range(N_chk)]
        r_c = [[0.0] * 3 for _ in range(N_chk)]
        for x in range(N_chk):
            bx = b_c[x]
            hx = h_c[x]
            rx = r_c[x]
            for c in range(3):
                rx[c] = omk_f * (sum(bx[e][c] for e in range(12)) * inv12) + k_f * hx[c]
            nx_row = nbrs_chk[x]
            for e in range(12):
                dst = nb[nx_row[e]][opp_chk[e]]
                bxe = bx[e]
                for c in range(3):
                    dst[c] = 2.0 * rx[c] - bxe[c]
            nhx = nh[x]
            for c in range(3):
                nhx[c] = 2.0 * rx[c] - hx[c]
        b_c, h_c = nb, nh
        for x in range(N_chk):
            if gdist_chk[x] > t:
                lk = max(abs(v) for v in r_c[x]) + max(abs(v) for v in h_c[x]) + max(abs(q) for row in b_c[x] for q in row)
                if lk > max_flow_cone_leak:
                    max_flow_cone_leak = lk

    print(f"  [Odd-Bond Flow Energy & Cone] E_err={max_flow_E_err:.2e}, cone_leak(t=1..6)={max_flow_cone_leak:.1e}")

    # 2. Large 3D A_3 lattice (L=48, N_fcc=55,296, half-box=24) with ZERO FFT!
    # Smooth C^1 ramp turn-on over T_ramp=4 ticks, k_f=0.05 (c_flow=0.7958), T_tot=30 ticks (c*T=23.87 < 24),
    # averaged over last 8 ticks (t=22..29) so settled zone reaches r = 0.7958*(22-4) = 14.3!
    k_f = 0.05
    omk_f = 1.0 - k_f
    L3 = 48
    N3, roots3, opp3, _, _, sites3, idx3, nbrs3 = build_a3_fcc(L3, L3, L3)
    T_tot = 30
    T_ramp = 4
    T_avg = 8

    def signed_rel(c):
        return c - L3 if c > L3 // 2 else c

    rel_coords = [(signed_rel(ix), signed_rel(iy), signed_rel(iz)) for ix, iy, iz in sites3]

    def run_scalar_stub_source(src_sites_weights):
        """Evolve a single component of (S1) with smooth ramp source and exact zero-skip; return F_avg."""
        b = [[0.0] * 12 for _ in range(N3)]
        h = [0.0] * N3
        F_acc = [0.0] * N3
        F_avg = [0.0] * N3
        inv_k = 1.0 / k_f
        for t in range(T_tot):
            ramp = 0.5 * (1.0 - math.cos(math.pi * (t + 1) / float(T_ramp))) if t < T_ramp else 1.0
            nb = [[0.0] * 12 for _ in range(N3)]
            nh = [0.0] * N3
            for x in range(N3):
                hx = h[x]
                bx = b[x]
                if hx == 0.0 and not any(bx):
                    continue
                rx = omk_f * (sum(bx) * inv12) + k_f * hx
                F_acc[x] += rx
                two_r = 2.0 * rx
                nx_row = nbrs3[x]
                for e in range(12):
                    nb[nx_row[e]][opp3[e]] = two_r - bx[e]
                nh[x] = two_r - hx
            for s_idx, sw in src_sites_weights:
                nh[s_idx] += inv_k * ramp * sw
            b, h = nb, nh
            if t >= T_tot - T_avg:
                fac = 1.0 / float(T_avg)
                for x in range(N3):
                    if F_acc[x] != 0.0:
                        F_avg[x] += F_acc[x] * fac
        return F_avg

    # (i) Steady moving momentum current J = (1, 0, 0) at origin (0, 0, 0)
    Fx_mono = run_scalar_stub_source([(idx3[(0, 0, 0)], 1.0)])
    # Measure radial shells of F_x(r) and |grad_A3 F_x(r)| = |(1/8) sum_e r_e F_x(x+r_e)|
    shells_pot = {}
    shells_grad = {}
    for x, (rx, ry, rz) in enumerate(rel_coords):
        r = math.sqrt(rx * rx + ry * ry + rz * rz)
        if 4.0 <= r <= 10.5:
            rb = round(r, 4)
            shells_pot.setdefault(rb, []).append(Fx_mono[x])
            gx = gy = gz = 0.0
            nx_row = nbrs3[x]
            for e in range(12):
                re = roots3[e]
                fv = Fx_mono[nx_row[e]]
                gx += re[0] * fv
                gy += re[1] * fv
                gz += re[2] * fv
            gmag = 0.125 * math.sqrt(gx * gx + gy * gy + gz * gz)
            shells_grad.setdefault(rb, []).append(gmag)
    prof_pot = sorted((rb, sum(v) / len(v)) for rb, v in shells_pot.items())
    prof_grad = sorted((rb, sum(v) / len(v)) for rb, v in shells_grad.items())
    p_pot, r2_pot = fit_loglog_slope([p[0] for p in prof_pot], [p[1] for p in prof_pot], negate=True)
    p_grad, r2_grad = fit_loglog_slope([p[0] for p in prof_grad], [p[1] for p in prof_grad], negate=True)
    print(f"  [Moving Current (Zero FFT)] p_pot={p_pot:.4f} (R^2={r2_pot:.5f}) | p_grad={p_grad:.4f} (R^2={r2_grad:.5f})")

    # (ii) Steady circulating 4-site loop in z = 0 plane: {(+-1, +-1, 0)} with J = (-y, x, 0)
    # Exact zero net momentum (sum J = 0), nonzero angular momentum L_z = 8, F_z == 0 identically!
    loop4_sites = [(1, 1, 0), (-1, 1, 0), (-1, -1, 0), (1, -1, 0)]
    src4_x = [(idx3[(sx % L3, sy % L3, sz % L3)], float(-sy)) for sx, sy, sz in loop4_sites]
    src4_y = [(idx3[(sx % L3, sy % L3, sz % L3)], float(+sx)) for sx, sy, sz in loop4_sites]
    assert sum(w for _, w in src4_x) == 0.0 and sum(w for _, w in src4_y) == 0.0

    Fx_loop4 = run_scalar_stub_source(src4_x)
    Fy_loop4 = run_scalar_stub_source(src4_y)

    # Measure equatorial (z = 0) azimuthal flow |F_phi(r)| and local A_3 curl |(curl F)_z(r)|
    # in far-field settled zone r in [5.0, 10.5] (away from loop radius sqrt(2) and well inside r_settled=14.3)
    sh_fphi_eq = {}
    sh_curl_eq = {}
    polar_curl = []
    for x, (rx, ry, rz) in enumerate(rel_coords):
        cz = 0.0
        nx_row = nbrs3[x]
        for e in range(12):
            re = roots3[e]
            nx = nx_row[e]
            cz += re[0] * Fy_loop4[nx] - re[1] * Fx_loop4[nx]
        cz *= 0.125
        if rz == 0:
            r = math.sqrt(rx * rx + ry * ry)
            if 5.0 <= r <= 10.5:
                rb = round(r, 4)
                fphi = (-ry * Fx_loop4[x] + rx * Fy_loop4[x]) / r
                sh_fphi_eq.setdefault(rb, []).append(fphi)
                sh_curl_eq.setdefault(rb, []).append(abs(cz))
        if rx == 0 and ry == 0 and 4 <= rz <= 10:
            polar_curl.append((float(rz), abs(cz)))

    prof_fphi = sorted((rb, sum(v) / len(v)) for rb, v in sh_fphi_eq.items())
    prof_curl_eq = sorted((rb, sum(v) / len(v)) for rb, v in sh_curl_eq.items())
    p_drag4, r2_drag4 = fit_loglog_slope([p[0] for p in prof_fphi], [p[1] for p in prof_fphi], negate=True)
    p_curl4_eq, r2_curl4_eq = fit_loglog_slope([p[0] for p in prof_curl_eq], [p[1] for p in prof_curl_eq], negate=True)
    p_curl4_pol, r2_curl4_pol = fit_loglog_slope([p[0] for p in polar_curl], [p[1] for p in polar_curl], negate=True)
    print(
        f"  [Spinning 4-Site Loop (Zero FFT)] p_drag(F_phi)={p_drag4:.4f} (R^2={r2_drag4:.5f}) | "
        f"p_curl_eq={p_curl4_eq:.4f} (R^2={r2_curl4_eq:.5f}) | p_curl_polar={p_curl4_pol:.4f} (R^2={r2_curl4_pol:.5f})"
    )

    # (iii) Also verify 6-site closed A_3 edge-plaquette hexagon in (1,1,1) plane (exact div_edge J == 0!)
    hex6 = [(1, -1, 0), (1, 0, -1), (0, 1, -1), (-1, 1, 0), (-1, 0, 1), (0, -1, 1)]
    src6_x, src6_y, src6_z = [], [], []
    for m in range(6):
        vp = hex6[(m + 1) % 6]
        vm = hex6[(m - 1) % 6]
        jx = 0.5 * (vp[0] - vm[0])
        jy = 0.5 * (vp[1] - vm[1])
        jz = 0.5 * (vp[2] - vm[2])
        sx, sy, sz = hex6[m]
        si = idx3[(sx % L3, sy % L3, sz % L3)]
        src6_x.append((si, jx))
        src6_y.append((si, jy))
        src6_z.append((si, jz))
    assert sum(w for _, w in src6_x) == 0.0 and sum(w for _, w in src6_y) == 0.0 and sum(w for _, w in src6_z) == 0.0
    Fx_h6 = run_scalar_stub_source(src6_x)
    Fy_h6 = run_scalar_stub_source(src6_y)
    Fz_h6 = run_scalar_stub_source(src6_z)

    inv_sqrt3 = 1.0 / math.sqrt(3.0)
    sh_fphi_h6 = {}
    sh_curl_h6 = {}
    for x, (rx, ry, rz) in enumerate(rel_coords):
        if rx + ry + rz == 0:
            r = math.sqrt(rx * rx + ry * ry + rz * rz)
            if 5.0 <= r <= 10.5:
                rb = round(r, 4)
                ux = (rz - ry) * inv_sqrt3 / r
                uy = (rx - rz) * inv_sqrt3 / r
                uz = (ry - rx) * inv_sqrt3 / r
                fphi = ux * Fx_h6[x] + uy * Fy_h6[x] + uz * Fz_h6[x]
                sh_fphi_h6.setdefault(rb, []).append(fphi)
                cx = cy = cz = 0.0
                nx_row = nbrs3[x]
                for e in range(12):
                    re = roots3[e]
                    nx = nx_row[e]
                    cx += re[1] * Fz_h6[nx] - re[2] * Fy_h6[nx]
                    cy += re[2] * Fx_h6[nx] - re[0] * Fz_h6[nx]
                    cz += re[0] * Fy_h6[nx] - re[1] * Fx_h6[nx]
                c_n = 0.125 * inv_sqrt3 * (cx + cy + cz)
                sh_curl_h6.setdefault(rb, []).append(abs(c_n))
    prof_h6_phi = sorted((rb, sum(v) / len(v)) for rb, v in sh_fphi_h6.items())
    prof_h6_curl = sorted((rb, sum(v) / len(v)) for rb, v in sh_curl_h6.items())
    p_drag6, r2_drag6 = fit_loglog_slope([p[0] for p in prof_h6_phi], [p[1] for p in prof_h6_phi], negate=True)
    p_curl6, r2_curl6 = fit_loglog_slope([p[0] for p in prof_h6_curl], [p[1] for p in prof_h6_curl], negate=True)
    print(f"  [Spinning 6-Site Hex (div J==0)] p_drag(F_phi)={p_drag6:.4f} (R^2={r2_drag6:.5f}) | p_curl={p_curl6:.4f} (R^2={r2_curl6:.5f})")

    # 3. Clean-crystal 16D DwellFlip test packet placed near the spinning 4-site loop!
    print("\n=== PART (17c.3): 16D DwellFlip Test Packet Frame Dragging Near Spinning Loop ===")
    alg16 = build_16d_3plus5()
    cl3 = alg16["cl3"]
    M35 = alg16["M_mass"]
    G35 = alg16["G_dwell"]
    P35 = alg16["P_par"]
    pcl3 = [make_perm_op(c)[0] for c in cl3]
    scl3 = [make_perm_op(c)[1] for c in cl3]
    pM35, sM35 = make_perm_op(M35)
    pGdw, sGdw = make_perm_op(G35)
    pP35, sP35 = make_perm_op(P35)

    Lx_t, Ly_t, Lz_t = 40, 40, 40
    N_t, roots_t, opp_t, pos_t, neg_t, sites_t, idx_t, nbrs_t = build_a3_fcc(Lx_t, Ly_t, Lz_t)
    hx_t, hy_t, hz_t = Lx_t // 2, Ly_t // 2, Lz_t // 2
    xr_t = [ix - hx_t for ix, _, _ in sites_t]
    yr_t = [iy - hy_t for _, iy, _ in sites_t]
    zr_t = [iz - hz_t for _, _, iz in sites_t]
    pos_nbr_t = [[nbrs_t[x][pos_t[a]] for x in range(N_t)] for a in range(6)]
    neg_nbr_t = [[nbrs_t[x][neg_t[a]] for x in range(N_t)] for a in range(6)]
    root_pairs_i = [[(k, r[k]) for k in range(3) if r[k] != 0] for r in A3_POS_ROOTS]

    # Build 4-spinor Cl(3)-unpolarized +E rest ensemble of W_split = D(-th0) U_0 D(+th0) U_0:
    # u0 (+E, i*cl3[0]*cl3[1]=+1), u1 = cl3[1]*cl3[2]*u0 (flips spin), u2 = PF16*u0, u3 = PF16*u1 (flips cl3 parity).
    PF16_t = alg16["PF16"]
    mu_t = 0.45
    th0_t = 0.25
    ct0_t, st0_t = math.cos(th0_t), math.sin(th0_t)
    cm2_t, sm2_t = math.cos(0.5 * mu_t), math.sin(0.5 * mu_t)
    cm_t, sm_t = math.cos(mu_t), math.sin(mu_t)
    U0_rest = [[complex(cm_t if i == j else 0.0, -sm_t * M35[i][j]) for j in range(16)] for i in range(16)]
    Dp_t = [[complex((ct0_t if i == j else 0.0) + st0_t * G35[i][j], 0.0) for j in range(16)] for i in range(16)]
    Dm_t = [[complex((ct0_t if i == j else 0.0) - st0_t * G35[i][j], 0.0) for j in range(16)] for i in range(16)]
    Wsp_t = cmat_mul(Dm_t, cmat_mul(U0_rest, cmat_mul(Dp_t, U0_rest)))
    E_split_rest = 2.0 * math.asin(ct0_t * math.sin(mu_t))
    lam_rest = cmath.exp(-1j * E_split_rest)
    Proj_sp = [[Wsp_t[i][j] - (lam_rest.conjugate() if i == j else 0j) for j in range(16)] for i in range(16)]
    S01_t = mat_mul_int(cl3[0], cl3[1])
    S12_t = mat_mul_int(cl3[1], cl3[2])
    S20_t = mat_mul_int(cl3[2], cl3[0])
    v_raw = [Proj_sp[r][0] for r in range(16)]
    u0 = [0.5 * (v_raw[q] + 1j * sum(S01_t[q][j] * v_raw[j] for j in range(16))) for q in range(16)]
    nu0 = math.sqrt(sum(abs(z) ** 2 for z in u0))
    u0 = [z / nu0 for z in u0]
    u1 = [sum(S12_t[q][j] * u0[j] for j in range(16)) for q in range(16)]
    u2 = [sum(PF16_t[q][j] * u0[j] for j in range(16)) for q in range(16)]
    u3 = [sum(PF16_t[q][j] * u1[j] for j in range(16)) for q in range(16)]
    sp_rest_basis = [u0, u1, u2, u3]
    for v_chk in sp_rest_basis:
        wv = [sum(Wsp_t[i][j] * v_chk[j] for j in range(16)) for i in range(16)]
        assert math.sqrt(sum(abs(wv[i] - lam_rest * v_chk[i]) ** 2 for i in range(16))) < 1e-10
    for A_chk in cl3 + [S01_t, S12_t, S20_t]:
        tr_v = sum(s[i].conjugate() * A_chk[i][j] * s[j] for s in sp_rest_basis for i in range(16) for j in range(16))
        assert abs(tr_v) < 1e-13

    # Pre-bind C-speed permutation/map helpers across all 4 spinors identically
    g_cl0 = operator.itemgetter(*pcl3[0])
    g_cl1 = operator.itemgetter(*pcl3[1])
    c_cl0 = scl3[0]
    c_cl1 = scl3[1]
    g_M = operator.itemgetter(*pM35)
    cm2_v = [cm2_t] * 16
    sm2_sM = [sm2_t * v for v in sM35]
    g_G = operator.itemgetter(*pGdw)
    ct0_v = [ct0_t] * 16
    stp_sG = [st0_t * v for v in sGdw]
    stm_sG = [-st0_t * v for v in sGdw]
    sr_ops_t = []
    for a in range(6):
        (k1, sg1), (k2, sg2) = root_pairs_i[a]
        g1 = operator.itemgetter(*pcl3[k1])
        h1 = [0.5 * sg1 * INV_SQRT2 * v for v in scl3[k1]]
        g2 = operator.itemgetter(*pcl3[k2])
        h2 = [0.5 * sg2 * INV_SQRT2 * v for v in scl3[k2]]
        sr_ops_t.append((g1, h1, g2, h2, pos_nbr_t[a], neg_nbr_t[a]))
    half16 = [0.5] * 16
    zeros16 = (0.0,) * 16

    def step_sr4_t(R, I, a):
        g1, h1, g2, h2, pn, nn = sr_ops_t[a]
        nR = {}
        nI = {}
        for x, rs in R.items():
            is_ = I[x]
            xp = pn[x]
            xm = nn[x]
            if xp not in nR:
                nR[xp] = [zeros16, zeros16, zeros16, zeros16]
                nI[xp] = [zeros16, zeros16, zeros16, zeros16]
            if xm not in nR:
                nR[xm] = [zeros16, zeros16, zeros16, zeros16]
                nI[xm] = [zeros16, zeros16, zeros16, zeros16]
            nrp, nip = nR[xp], nI[xp]
            nrm, nim = nR[xm], nI[xm]
            for s in range(4):
                rx, ix = rs[s], is_[s]
                hr = tuple(map(add, map(mul, h1, g1(rx)), map(mul, h2, g2(rx))))
                hi = tuple(map(add, map(mul, h1, g1(ix)), map(mul, h2, g2(ix))))
                hrx = tuple(map(mul, half16, rx))
                hix = tuple(map(mul, half16, ix))
                nrp[s] = tuple(map(add, nrp[s], map(add, hrx, hr)))
                nip[s] = tuple(map(add, nip[s], map(add, hix, hi)))
                nrm[s] = tuple(map(add, nrm[s], map(sub, hrx, hr)))
                nim[s] = tuple(map(add, nim[s], map(sub, hix, hi)))
        return nR, nI

    sig_d = 1.2
    inv_2s2 = 1.0 / (2.0 * sig_d * sig_d)
    ball_t = []
    for x in range(N_t):
        r2 = xr_t[x] ** 2 + yr_t[x] ** 2 + zr_t[x] ** 2
        if r2 <= 14:
            ball_t.append((x, math.exp(-r2 * inv_2s2)))
    invn_ball = 1.0 / math.sqrt(sum(a * a for _, a in ball_t))
    ball_t = [(x, a * invn_ball) for x, a in ball_t]

    trig_cache = {}
    beta_drag = 0.4

    def run_drag_packet(center_rel, j_sign, T_drag=1, kx0=0.0, ky0=0.0):
        """Place 4-spinor Cl(3)-unpolarized test packet at center_rel relative to spinning loop."""
        cx0, cy0, cz0 = center_rel
        key = (center_rel, j_sign)
        if j_sign != 0 and key not in trig_cache:
            trig_cache[key] = {}
        tc = trig_cache.get(key)

        def get_k(x):
            v = tc.get(x)
            if v is None:
                gi = idx3[((cx0 + xr_t[x]) % L3, (cy0 + yr_t[x]) % L3, (cz0 + zr_t[x]) % L3)]
                ax = 0.5 * j_sign * beta_drag * Fx_loop4[gi]
                ay = 0.5 * j_sign * beta_drag * Fy_loop4[gi]
                c0v, s0v = math.cos(ax), math.sin(ax)
                c1v, s1v = math.cos(ay), math.sin(ay)
                v = ([c0v] * 16, [s0v * q for q in c_cl0], [c1v] * 16, [s1v * q for q in c_cl1])
                tc[x] = v
            return v

        R = {}
        I = {}
        for x, amp in ball_t:
            ph = cmath.exp(1j * (kx0 * xr_t[x] + ky0 * yr_t[x])) * amp
            R[x] = [tuple((ph * sp[q]).real for q in range(16)) for sp in sp_rest_basis]
            I[x] = [tuple((ph * sp[q]).imag for q in range(16)) for sp in sp_rest_basis]

        def app_M():
            for x, rs in R.items():
                is_ = I[x]
                R[x] = [tuple(map(add, map(mul, cm2_v, rs[s]), map(mul, sm2_sM, g_M(is_[s])))) for s in range(4)]
                I[x] = [tuple(map(sub, map(mul, cm2_v, is_[s]), map(mul, sm2_sM, g_M(rs[s])))) for s in range(4)]

        def app_K():
            if j_sign == 0:
                return
            for x, rs in R.items():
                c0v, s0v, c1v, s1v = get_k(x)
                is_ = I[x]
                for s in range(4):
                    rx, ix = rs[s], is_[s]
                    tr = tuple(map(add, map(mul, c1v, rx), map(mul, s1v, g_cl1(ix))))
                    ti = tuple(map(sub, map(mul, c1v, ix), map(mul, s1v, g_cl1(rx))))
                    rs[s] = tuple(map(add, map(mul, c0v, tr), map(mul, s0v, g_cl0(ti))))
                    is_[s] = tuple(map(sub, map(mul, c0v, ti), map(mul, s0v, g_cl0(tr))))

        def app_D(sgn):
            sv = stp_sG if sgn > 0 else stm_sG
            for x, rs in R.items():
                is_ = I[x]
                R[x] = [tuple(map(add, map(mul, ct0_v, rs[s]), map(mul, sv, g_G(rs[s])))) for s in range(4)]
                I[x] = [tuple(map(add, map(mul, ct0_v, is_[s]), map(mul, sv, g_G(is_[s])))) for s in range(4)]

        max_nerr = 0.0
        max_leak = 0.0
        for _ in range(T_drag):
            app_M()
            app_K()
            for a in range(6):
                R, I = step_sr4_t(R, I, a)
            app_K()
            app_M()
            app_D(+1.0)
            app_M()
            app_K()
            for a in range(6):
                R, I = step_sr4_t(R, I, a)
            app_K()
            app_M()
            app_D(-1.0)
            for s in range(4):
                tot_s = 0.0
                leak_s = 0.0
                for x, rs in R.items():
                    is_ = I[x]
                    ps = sum(v * v for v in rs[s]) + sum(v * v for v in is_[s])
                    tot_s += ps
                    if abs(xr_t[x]) >= hx_t - 1 or abs(yr_t[x]) >= hy_t - 1 or abs(zr_t[x]) >= hz_t - 1:
                        leak_s += ps
                max_nerr = max(max_nerr, abs(tot_s - 1.0))
                max_leak = max(max_leak, leak_s)

        mx = my = mz = tot = 0.0
        for x, rs in R.items():
            is_ = I[x]
            p = 0.25 * (sum(v * v for r in rs for v in r) + sum(v * v for r in is_ for v in r))
            tot += p
            mx += xr_t[x] * p
            my += yr_t[x] * p
            mz += zr_t[x] * p
        return {
            "center": list(center_rel),
            "j_sign": j_sign,
            "T_drag": T_drag,
            "kx0": kx0,
            "ky0": ky0,
            "norm_err": max_nerr,
            "edge_leak": max_leak,
            "dx": mx / tot,
            "dy": my / tot,
            "dz": mz / tot,
        }

    # Stationary linear-response cases (T_drag=1, 0.0 leak) + Moving gravitomagnetic v x B cases (T_drag=2)
    drag_stat_0 = run_drag_packet((8, 0, 0), 0, T_drag=1)
    drag_stat_p8 = run_drag_packet((8, 0, 0), +1, T_drag=1)
    drag_stat_m8 = run_drag_packet((8, 0, 0), -1, T_drag=1)
    drag_stat_p10 = run_drag_packet((10, 0, 0), +1, T_drag=1)
    drag_stat_m10 = run_drag_packet((10, 0, 0), -1, T_drag=1)
    drag_stat_rotp = run_drag_packet((0, 8, 0), +1, T_drag=1)
    drag_stat_rotm = run_drag_packet((0, 8, 0), -1, T_drag=1)

    drag_mov_0 = run_drag_packet((8, 0, 0), 0, T_drag=2, kx0=-0.25)
    drag_mov_p8 = run_drag_packet((8, 0, 0), +1, T_drag=2, kx0=-0.25)
    drag_mov_m8 = run_drag_packet((8, 0, 0), -1, T_drag=2, kx0=-0.25)
    drag_mov_rot0 = run_drag_packet((0, 8, 0), 0, T_drag=2, ky0=-0.25)
    drag_mov_rotp = run_drag_packet((0, 8, 0), +1, T_drag=2, ky0=-0.25)

    drag_cases = [
        drag_stat_0, drag_stat_p8, drag_stat_m8, drag_stat_p10, drag_stat_m10,
        drag_stat_rotp, drag_stat_rotm,
        drag_mov_0, drag_mov_p8, drag_mov_m8, drag_mov_rot0, drag_mov_rotp,
    ]
    for dc in drag_cases:
        print(
            f"  [Drag T={dc['T_drag']} pos={str(dc['center']):10s} J={dc['j_sign']:+d} k=({dc['kx0']:+.2f},{dc['ky0']:+.2f})] "
            f"norm={dc['norm_err']:.1e} leak={dc['edge_leak']:.1e} | dx={dc['dx']:+.6e}, dy={dc['dy']:+.6e}, dz={dc['dz']:+.2e}"
        )

    return {
        "timing_s": round(time.time() - t0, 3),
        "flow_energy_err_J0": max_flow_E_err,
        "flow_causal_cone_leak_t1_to_6": max_flow_cone_leak,
        "moving_current_zero_fft": {
            "profile_pot": [[round(r, 4), round(u, 8)] for r, u in prof_pot][:12],
            "p_pot": round(p_pot, 6),
            "r2_pot": round(r2_pot, 6),
            "p_grad": round(p_grad, 6),
            "r2_grad": round(r2_grad, 6),
        },
        "spinning_loop4_z0_zero_fft": {
            "sites": [list(s) for s in loop4_sites],
            "net_momentum_J": [0.0, 0.0, 0.0],
            "angular_momentum_Lz": 8.0,
            "profile_fphi_eq": [[round(r, 4), round(u, 8)] for r, u in prof_fphi][:12],
            "profile_curl_eq": [[round(r, 4), round(u, 8)] for r, u in prof_curl_eq][:12],
            "p_drag_fphi": round(p_drag4, 6),
            "r2_drag": round(r2_drag4, 6),
            "p_curl_eq": round(p_curl4_eq, 6),
            "r2_curl_eq": round(r2_curl4_eq, 6),
            "p_curl_polar": round(p_curl4_pol, 6),
            "r2_curl_polar": round(r2_curl4_pol, 6),
        },
        "spinning_hex6_111_divJ0_zero_fft": {
            "sites": [list(s) for s in hex6],
            "p_drag_fphi": round(p_drag6, 6),
            "r2_drag": round(r2_drag6, 6),
            "p_curl": round(p_curl6, 6),
            "r2_curl": round(r2_curl6, 6),
        },
        "dwellflip_packet_frame_dragging": {
            "mu": mu_t,
            "th0": th0_t,
            "beta_drag": beta_drag,
            "T_stat": 1,
            "T_mov": 2,
            "cases": [
                {
                    "center": dc["center"],
                    "j_sign": dc["j_sign"],
                    "T_drag": dc["T_drag"],
                    "kx0": dc["kx0"],
                    "ky0": dc["ky0"],
                    "norm_err": dc["norm_err"],
                    "edge_leak": dc["edge_leak"],
                    "dx": round(dc["dx"], 10),
                    "dy": round(dc["dy"], 10),
                    "dz": round(dc["dz"], 10),
                }
                for dc in drag_cases
            ],
            "stationary_r8_delta_dy_p": round(drag_stat_p8["dy"] - drag_stat_0["dy"], 10),
            "stationary_r8_delta_dy_m": round(drag_stat_m8["dy"] - drag_stat_0["dy"], 10),
            "stationary_r10_delta_dy_p": round(drag_stat_p10["dy"] - drag_stat_0["dy"], 10),
            "stationary_r10_delta_dy_m": round(drag_stat_m10["dy"] - drag_stat_0["dy"], 10),
            "stationary_rot080_delta_dx_p": round(drag_stat_rotp["dx"] - drag_stat_0["dx"], 10),
            "stationary_rot080_delta_dx_m": round(drag_stat_rotm["dx"] - drag_stat_0["dx"], 10),
            "moving_kx_m025_r8_delta_dy_p": round(drag_mov_p8["dy"] - drag_mov_0["dy"], 10),
            "moving_kx_m025_r8_delta_dy_m": round(drag_mov_m8["dy"] - drag_mov_0["dy"], 10),
            "moving_ky_m025_rot_080_delta_dx_p": round(drag_mov_rotp["dx"] - drag_mov_rot0["dx"], 10),
        },
    }


def main():
    t_start = time.time()
    print("=== Run 1589: Wave 25D / Phase 2E / Pre-Registered Trial #17 ===")
    print(OPEN_DEBT_1)

    res_17a = run_part_17a()
    res_17b = run_part_17b()
    res_17c = run_part_17c()

    total_s = round(time.time() - t_start, 3)
    out = {
        "trial": 17,
        "wave": "25D",
        "phase": "2E",
        "open_debt_1": OPEN_DEBT_1,
        "shape_not_a_result_warning": (
            "All physics labels (metric, spin-2, gravitational wave, polarization, "
            "frame dragging, gravitomagnetic, shear, dipole, quadrupole) describe "
            "structural shapes, not derived physics results. ZERO measured-value comparisons."
        ),
        "total_runtime_s": total_s,
        "part_17a": res_17a,
        "part_17b": res_17b,
        "part_17c": res_17c,
    }
    out_path = os.path.join(os.path.dirname(os.path.abspath(__file__)), "results.json")
    with open(out_path, "w") as f:
        json.dump(out, f, indent=2)
    print(f"\n[DONE] Saved {out_path} in {total_s:.3f}s")


if __name__ == "__main__":
    main()

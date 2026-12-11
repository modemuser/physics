"""Run 1543 (Wave 13B):
1. 16D Weil-twisted Bloch / Dirac dispersion on 3D A_3 (12 roots) and E_8 (240 roots),
   plus exact U_r reflection operators and hatT(-r) vs hatT(r) across all 240 roots.
2. Complete group anatomy of <J(o)> (24,576), neutral (1,536), and charged (1,536) subgroups
   (center, commutator, derived series, split vs non-split over K), plus actions of
   K_neutral and K_charged on the 16 Tensor-Basis states and the 240 E_8 roots.

Clean crystal only: tower/ and sims/run1512, run1519, run1523, run1526, run1538.
Pure Python 3.9 stdlib only (int, Fraction, math, Q(sqrt(2)), dyadic Z[sqrt(2)], Q(sqrt(2), i)).
"""
import itertools
import json
import math
import os
import random
import sys
import time
from collections import Counter, defaultdict, deque
from fractions import Fraction as F

sys.path.insert(0, "<local-path>")

from tower import charges, e8, standard_model
from sims.run1512.run import (
    Q2_INV_SQRT2,
    Q2_ONE,
    Q2_ZERO,
    _dyadic_from_q2,
    _dyadic_mul,
    build_basis_B_and_U1_to_8,
    charpoly_int,
    mat_eye,
    mat_mul,
    mat_neg,
    mat_T,
    pair_mod2,
    q2_add,
    q2_is_zero,
    q2_mat_eye,
    q2_mat_from_int,
    q2_mat_mul,
    q2_mat_neg,
    q2_mat_T,
    q2_mat_trace,
    q2_mul,
    q2_str,
    q2_sub,
    q2_to_float,
    sp_inv,
    sp_mul,
    sp_to_mat,
)
from sims.run1519.run import (
    QC_I,
    QC_ONE,
    QC_ZERO,
    build_U1_to_U9,
    build_tensor_basis_D5_x_A3,
    dyadic_pow,
    dyadic_to_q2_mat,
    eval_U_word_dyadic,
    extract_tensor_factor,
    qc_add,
    qc_is_zero,
    qc_mat_from_int,
    qc_mat_from_q2,
    qc_mul,
    qc_str,
    qc_sub,
    topo_orders_for_orient,
)
from sims.run1523.run import qc_mat_mul
from sims.run1526.run import (
    coset_to_int,
    f2_mat_apply_int,
    f2_mat_eye,
    f2_mat_mul,
    int_to_coset,
    pauli_expand_qc,
)


def fr(x):
    x = F(x)
    return int(x) if x.denominator == 1 else f"{x.numerator}/{x.denominator}"


def mat_key(M):
    return tuple(tuple(row) for row in M)


def q2_key(M_q2):
    return tuple(x for row in M_q2 for x in row)


def jacobi_sym_eigs(A_in, tol=1e-12, max_rotations=10000):
    """Pure-Python Jacobi eigenvalue algorithm for real symmetric matrix A_in."""
    n = len(A_in)
    A = [[float(A_in[i][j]) for j in range(n)] for i in range(n)]
    for _ in range(max_rotations):
        max_val = 0.0
        p, q = 0, 1
        for i in range(n):
            row = A[i]
            for j in range(i + 1, n):
                v = abs(row[j])
                if v > max_val:
                    max_val = v
                    p, q = i, j
        if max_val < tol:
            break
        app = A[p][p]
        aqq = A[q][q]
        apq = A[p][q]
        if abs(apq) < 1e-16:
            continue
        tau = (aqq - app) / (2.0 * apq)
        t = (1.0 / (tau + math.sqrt(1.0 + tau * tau))) if tau >= 0 else (-1.0 / (-tau + math.sqrt(1.0 + tau * tau)))
        c = 1.0 / math.sqrt(1.0 + t * t)
        s = t * c
        A[p][p] = app - t * apq
        A[q][q] = aqq + t * apq
        A[p][q] = 0.0
        A[q][p] = 0.0
        for r in range(n):
            if r != p and r != q:
                arp = A[r][p]
                arq = A[r][q]
                A[r][p] = A[p][r] = c * arp - s * arq
                A[r][q] = A[q][r] = s * arp + c * arq
    # Assert convergence
    rem_off = max((abs(A[i][j]) for i in range(n) for j in range(i + 1, n)), default=0.0)
    assert rem_off < 1e-9, f"Jacobi did not converge: rem_off={rem_off}"
    return sorted(A[i][i] for i in range(n))


def cluster_eigs(vals, tol=1e-7):
    vals = sorted(vals)
    clusters = []
    for v in vals:
        if not clusters or abs(v - clusters[-1][0]) > tol:
            clusters.append([v, 1])
        else:
            cnt = clusters[-1][1]
            clusters[-1][0] = (clusters[-1][0] * cnt + v) / (cnt + 1)
            clusters[-1][1] = cnt + 1
    return [(round(c[0], 10), c[1]) for c in clusters]


def skew_hermitian_eigs(M_real_skew):
    """For Hermitian D = i * M (where M is real skew-symmetric n x n),
    eigenvalues come in exact +- pairs +-sqrt(lam) where lam >= 0 are eigenvalues of D^2 = M^T M.
    Also verify against the 2n x 2n real symmetric embedding [[0, -M], [M, 0]].
    """
    n = len(M_real_skew)
    D_sq = [[sum(M_real_skew[t][i] * M_real_skew[t][j] for t in range(n)) for j in range(n)] for i in range(n)]
    eigs_sq = jacobi_sym_eigs(D_sq)
    eigs_from_sq = sorted([-math.sqrt(max(0.0, v)) for v in eigs_sq] + [math.sqrt(max(0.0, v)) for v in eigs_sq])
    # Wait: D is n x n, while D^2 has n eigenvalues, each corresponding to a +-pair?
    # NO! Because M is real skew-symmetric (even n), eigenvalues of M come in +-i*mu pairs,
    # so eigenvalues of D^2 = -M^2 come in EQUAL PAIRS (mu^2, mu^2)!
    # Taking one -mu and one +mu from each pair of D^2 eigenvalues gives the n eigenvalues of D!
    assert all(abs(eigs_sq[2 * k] - eigs_sq[2 * k + 1]) < 1e-6 for k in range(n // 2))
    eigs_D = sorted(
        [-math.sqrt(max(0.0, eigs_sq[2 * k])) for k in range(n // 2)]
        + [math.sqrt(max(0.0, eigs_sq[2 * k])) for k in range(n // 2)]
    )
    S = [[0.0] * (2 * n) for _ in range(2 * n)]
    for i in range(n):
        for j in range(n):
            v = float(M_real_skew[i][j])
            S[i][n + j] = -v
            S[n + i][j] = v
    eigs2 = jacobi_sym_eigs(S, max_rotations=30000)
    half_eigs = [0.5 * (eigs2[2 * k] + eigs2[2 * k + 1]) for k in range(n)]
    assert max(abs(a - b) for a, b in zip(eigs_D, half_eigs)) < 1e-7
    return eigs_D


def f2_span_ints(gens):
    span = {0}
    for g in gens:
        span |= {x ^ g for x in span}
    return span


def f2_basis_rref(vec_ints):
    pivots = []
    for v in sorted(set(vec_ints)):
        cur = v
        for b, prow in pivots:
            if (cur >> b) & 1:
                cur ^= prow
        if cur:
            b = (cur & -cur).bit_length() - 1
            new_pivots = []
            for pb, prow in pivots:
                if (prow >> b) & 1:
                    new_pivots.append((pb, prow ^ cur))
                else:
                    new_pivots.append((pb, prow))
            new_pivots.append((b, cur))
            new_pivots.sort(key=lambda t: t[0])
            pivots = new_pivots
    return [prow for _, prow in pivots]


def f2_perp(vec_ints):
    basis = f2_basis_rref(vec_ints)
    basis_c = [int_to_coset(x) for x in basis]
    out = set()
    for x in range(256):
        cx = int_to_coset(x)
        if all(pair_mod2(cx, cb) == 0 for cb in basis_c):
            out.add(x)
    return out


# ===========================================================================
# PART 1: 16D Weil-twisted Bloch / Dirac dispersion on A_3 and E_8
# ===========================================================================
def run_part1(ctx, U_exact, P, PH, plus_idx, minus_idx, pauli_of_coset, coset_mats_q2, mul_eta):
    rho_B_q_root = ctx["rho_B_q_root"]
    rho_B_q_coset = ctx["rho_B_q_coset"]
    v_list = ctx["v_list"]
    c_PF = ctx["c_PF"]
    c_PF_int = coset_to_int(c_PF)

    def to_tb(M_q2):
        return qc_mat_mul(PH, qc_mat_mul(qc_mat_from_q2(M_q2), P))

    def to_tb_int(M_int):
        return to_tb(q2_mat_from_int(M_int))

    # 1a. Check hatT(r) across all 240 roots of E_8: skew-symmetry, square=-I, hatT(-r) vs hatT(r)
    hatT_int = {r: sp_to_mat(rho_B_q_root[r]) for r in e8.ROOTS}
    I16_int = mat_eye(16)
    negI16_int = mat_neg(I16_int)
    hatT_neg_signs = Counter()
    hatT_neg_by_PF = Counter()
    for r in e8.ROOTS:
        M = hatT_int[r]
        assert mat_T(M) == mat_neg(M)  # real skew-symmetric
        assert mat_mul(M, M) == negI16_int  # square = -I
        M_neg = hatT_int[e8.neg(r)]
        pf_tag = "PF=+1" if r[5] % 2 == 0 else "PF=-1"
        if M_neg == mat_neg(M):
            hatT_neg_signs["hatT(-r) == -hatT(r)"] += 1
            hatT_neg_by_PF[(pf_tag, "-hatT(r)")] += 1
        elif M_neg == M:
            hatT_neg_signs["hatT(-r) == +hatT(r)"] += 1
            hatT_neg_by_PF[(pf_tag, "+hatT(r)")] += 1
        else:
            hatT_neg_signs["other"] += 1

    # Check v_1..v_9 in U_j = rho(v_j) (I + hatT(r_j)) / sqrt(2)
    v_1_to_9 = [coset_to_int(v) for v in v_list] + [0]  # v_9 == 0 verified in run 1519

    # 1b. Canonical 3D A_3 subsystem span(alpha_7, alpha_8, -THETA)
    b1 = e8.node(6)        # alpha_7
    b2 = e8.node(7)        # alpha_8
    b3 = e8.neg(e8.THETA)  # -THETA
    A3_simple = [b1, b2, b3]
    A3_cartan = [[int(e8.pair(x, y)) for y in A3_simple] for x in A3_simple]
    assert A3_cartan == [[2, -1, 0], [-1, 2, -1], [0, -1, 2]]
    # Verify orthogonal to D_5 (alpha_1..alpha_5)
    for b in A3_simple:
        for i in range(5):
            assert e8.pair(b, e8.node(i)) == 0

    # Positive roots of A_3 in {b1, b2, b3} basis:
    A3_pos_coeffs = [
        (1, 0, 0),
        (0, 1, 0),
        (0, 0, 1),
        (1, 1, 0),
        (0, 1, 1),
        (1, 1, 1),
    ]
    # Isometric FCC vectors in R^3:
    # b1 -> (0, 1, -1), b2 -> (1, -1, 0), b3 -> (0, 1, 1)
    def a3_to_fcc(c1, c2, c3):
        return (c2, c1 - c2 + c3, -c1 + c3)

    A3_pos_roots = []
    for c1, c2, c3 in A3_pos_coeffs:
        r = tuple(c1 * b1[k] + c2 * b2[k] + c3 * b3[k] for k in range(8))
        assert e8.is_root(r)
        fcc = a3_to_fcc(c1, c2, c3)
        assert sum(x * x for x in fcc) == 2
        A3_pos_roots.append({"coeffs_b": (c1, c2, c3), "root": r, "fcc": fcc})
    # Verify isometric dot products
    for x in A3_pos_roots:
        for y in A3_pos_roots:
            dot_fcc = sum(a * b for a, b in zip(x["fcc"], y["fcc"]))
            assert dot_fcc == e8.pair(x["root"], y["root"])

    A3_all_12_roots = [d["root"] for d in A3_pos_roots] + [e8.neg(d["root"]) for d in A3_pos_roots]
    assert len(set(A3_all_12_roots)) == 12

    # Build U_r for the 12 roots of A_3 by conjugating U_7, U_8, U_9 (and U_9^T for -THETA)
    U7, U8, U9 = U_exact[6], U_exact[7], U_exact[8]
    U7_dy = _dyadic_from_q2(U7)
    U8_dy = _dyadic_from_q2(U8)
    U9_dy = _dyadic_from_q2(U9)
    U9T_dy = _dyadic_from_q2(q2_mat_T(U9))
    U7T_dy = _dyadic_from_q2(q2_mat_T(U7))
    U8T_dy = _dyadic_from_q2(q2_mat_T(U8))

    # Map each A_3 root to a word conjugating a simple root of A_3 (via s_7, s_8, s_9)
    # Note s_9 = s_THETA = s_{-THETA} in W(E_8).
    S_A3_e8 = [
        e8.mat_of(lambda v: e8.mirror_root(b1, v)),
        e8.mat_of(lambda v: e8.mirror_root(b2, v)),
        e8.mat_of(lambda v: e8.mirror_root(b3, v)),
    ]
    U_A3_gens = [(U7_dy, U7T_dy), (U8_dy, U8T_dy), (U9T_dy, U9_dy)]  # U_9^T for -THETA since v_9=0 and U_9=(I+T_THETA)/sqrt(2)
    # Check U_9 vs (I + hatT(-THETA))/sqrt(2)
    def make_U_from_hatT(r):
        Mr = hatT_int[r]
        S = [[Q2_ONE if i == j else Q2_ZERO for j in range(16)] for i in range(16)]
        for i in range(16):
            for j in range(16):
                S[i][j] = q2_mul(Q2_INV_SQRT2, q2_add(S[i][j], (F(Mr[i][j]), F(0))))
        return S

    U_from_hatT_checks = {
        "U7_eq_I_plus_T7_over_s2": (U7 == make_U_from_hatT(b1)),
        "U7_eq_I_minus_T7_over_s2": (U7 == q2_mat_T(make_U_from_hatT(b1))),
        "U8_eq_I_plus_T8_over_s2": (U8 == make_U_from_hatT(b2)),
        "U8_eq_I_minus_T8_over_s2": (U8 == q2_mat_T(make_U_from_hatT(b2))),
        "U9_eq_I_plus_Ttheta_over_s2": (U9 == make_U_from_hatT(e8.THETA)),
        "U9_eq_I_plus_Tnegtheta_over_s2": (U9 == make_U_from_hatT(b3)),
        "U9T_eq_I_plus_Tnegtheta_over_s2": (q2_mat_T(U9) == make_U_from_hatT(b3)),
        "v_1_to_9_coset_ints": v_1_to_9,
    }

    # BFS over the 12 roots of A_3 starting from (b1, U7), (b2, U8), (b3, U9T)
    U_r_map = {b1: U7_dy, b2: U8_dy, b3: U9T_dy}
    q_a3 = deque([b1, b2, b3])
    while q_a3:
        cur_r = q_a3.popleft()
        cur_U = U_r_map[cur_r]
        for idx_g, (Ug, UgT) in enumerate(U_A3_gens):
            nxt_r = e8.mirror_root(A3_simple[idx_g], cur_r)
            if nxt_r not in U_r_map:
                # Conjugate cur_U by Ug: Ug * cur_U * Ug^T
                U_r_map[nxt_r] = _dyadic_mul(Ug, _dyadic_mul(cur_U, UgT))
                q_a3.append(nxt_r)
    assert len(U_r_map) == 12

    # Check properties of U_r and compare U_{-r} vs +-U_r, +-U_r^T, and (I +- hatT(r))/sqrt(2)
    I16_dy = _dyadic_from_q2(q2_mat_eye(16))
    negI16_dy = _dyadic_from_q2(q2_mat_neg(q2_mat_eye(16)))
    U_r_summary = []
    for d in A3_pos_roots:
        r = d["root"]
        nr = e8.neg(r)
        Ur = dyadic_to_q2_mat(U_r_map[r])
        Unr = dyadic_to_q2_mat(U_r_map[nr])
        UrT = q2_mat_T(Ur)
        Ur2 = q2_mat_mul(Ur, Ur)
        Ur4 = q2_mat_mul(Ur2, Ur2)
        assert Ur4 == q2_mat_neg(q2_mat_eye(16))
        # Check relation of Ur^2 to hatT(r)
        Tr_q2 = q2_mat_from_int(hatT_int[r])
        u2_vs_T = "+hatT(r)" if Ur2 == Tr_q2 else ("-hatT(r)" if Ur2 == q2_mat_neg(Tr_q2) else "other")
        # Check Unr vs +-Ur, +-Ur^T
        if Unr == Ur:
            unr_rel = "+U_r"
        elif Unr == q2_mat_neg(Ur):
            unr_rel = "-U_r"
        elif Unr == UrT:
            unr_rel = "+U_r^T"
        elif Unr == q2_mat_neg(UrT):
            unr_rel = "-U_r^T"
        else:
            unr_rel = "other"
        # Check Ur vs (I + hatT(r))/sqrt(2) and (I - hatT(r))/sqrt(2)
        cand_plus = make_U_from_hatT(r)
        cand_minus = q2_mat_T(cand_plus)
        if Ur == cand_plus:
            ur_form = "+(I+hatT(r))/sqrt(2)"
        elif Ur == q2_mat_neg(cand_plus):
            ur_form = "-(I+hatT(r))/sqrt(2)"
        elif Ur == cand_minus:
            ur_form = "+(I-hatT(r))/sqrt(2)"
        elif Ur == q2_mat_neg(cand_minus):
            ur_form = "-(I-hatT(r))/sqrt(2)"
        else:
            ur_form = "coset_twisted"
        U_r_summary.append({
            "coeffs_b": list(d["coeffs_b"]),
            "fcc": list(d["fcc"]),
            "root": list(r),
            "hatT_neg_r_vs_hatT_r": "-hatT(r)" if hatT_int[nr] == mat_neg(hatT_int[r]) else "+hatT(r)",
            "U_r_sq": u2_vs_T,
            "U_r_pow4": "-I" if Ur4 == q2_mat_neg(q2_mat_eye(16)) else "other",
            "U_neg_r_vs_U_r": unr_rel,
            "U_r_formula": ur_form,
        })

    # Enumerate full subgroup <U_7, U_8, U_9> in G_E8
    A3_group_set = {I16_dy}
    q_grp = deque([I16_dy])
    a3_gens_dy = [U7_dy, U8_dy, U9_dy, U7T_dy, U8T_dy, U9T_dy]
    while q_grp:
        cur = q_grp.popleft()
        for g in a3_gens_dy:
            nxt = _dyadic_mul(g, cur)
            if nxt not in A3_group_set:
                A3_group_set.add(nxt)
                q_grp.append(nxt)

    # Express hatT(r) for the 6 positive A_3 roots in Tensor Basis (P_F x D_5 x A_3)
    # Check whether each hatT(r) splits as diag(I_4 x M_+, I_4 x M_-) and extract exact 2x2 Pauli!
    A3_pauli_info = []
    # Map 2x2 Pauli matrices in Q(sqrt(2), i)
    pauli2 = {
        "I": [[QC_ONE, QC_ZERO], [QC_ZERO, QC_ONE]],
        "X": [[QC_ZERO, QC_ONE], [QC_ONE, QC_ZERO]],
        "Y": [[QC_ZERO, (F(0), F(0), F(-1), F(0))], [QC_I, QC_ZERO]],
        "Z": [[QC_ONE, QC_ZERO], [QC_ZERO, (F(-1), F(0), F(0), F(0))]],
    }

    def id_2x2_pauli_of_iM(M2):
        # Return (lbl, sgn) such that i * M2 == sgn * sigma_{lbl}
        iM2 = [[qc_mul(QC_I, x) for x in row] for row in M2]
        for lbl, P2 in pauli2.items():
            if iM2 == P2:
                return lbl, 1
            if iM2 == [[qc_sub(QC_ZERO, x) for x in row] for row in P2]:
                return lbl, -1
        return "other", 0

    for d in A3_pos_roots:
        r = d["root"]
        T_tb = to_tb_int(hatT_int[r])
        pp = [row[:8] for row in T_tb[:8]]
        pm = [row[8:] for row in T_tb[:8]]
        mp = [row[:8] for row in T_tb[8:]]
        mm = [row[8:] for row in T_tb[8:]]
        assert all(qc_is_zero(x) for row in pm for x in row)
        assert all(qc_is_zero(x) for row in mp for x in row)
        _, Bp = extract_tensor_factor(pp, 4, 2)
        _, Bm = extract_tensor_factor(mm, 4, 2)
        assert Bp is not None and Bm is not None
        lbl_p, sgn_p = id_2x2_pauli_of_iM(Bp)
        lbl_m, sgn_m = id_2x2_pauli_of_iM(Bm)
        assert lbl_p == lbl_m and lbl_p in ("X", "Y", "Z")
        # Also get 4q Pauli string in 2^{1+8}_+ via pauli_expand_qc
        c_int = coset_to_int(tuple(x % 2 for x in r))
        p4_lbl, p4_coef_str, _ = pauli_of_coset[c_int]
        A3_pauli_info.append({
            "coeffs_b": list(d["coeffs_b"]),
            "fcc": list(d["fcc"]),
            "root": list(r),
            "coset_pauli_4q": p4_lbl,
            "i_hatT_on_Vplus": f"{'+' if sgn_p == 1 else '-'}{lbl_p}",
            "i_hatT_on_Vminus": f"{'+' if sgn_m == 1 else '-'}{lbl_m}",
            "Vplus_eq_Vminus": (Bp == Bm),
            "_fcc": d["fcc"],
            "_lbl": lbl_p,
            "_sgn_p": sgn_p,
            "_sgn_m": sgn_m,
            "_hatT": hatT_int[r],
        })

    # Closed-form dispersion functions f_+(k) and f_-(k) on 3D FCC BZ k = (kx, ky, kz)
    # D_+^(2)(k) = sum_p d_{+,p}(k) sigma_p, D_-^(2)(k) = sum_p d_{-,p}(k) sigma_p
    def eval_D_A3_pm(k):
        dx_p = dy_p = dz_p = 0.0
        dx_m = dy_m = dz_m = 0.0
        eps0 = 0.0
        for item in A3_pauli_info:
            r_fcc = item["_fcc"]
            kr = k[0] * r_fcc[0] + k[1] * r_fcc[1] + k[2] * r_fcc[2]
            s = math.sin(kr)
            eps0 += math.cos(kr)
            sp = item["_sgn_p"] * s
            sm = item["_sgn_m"] * s
            lbl = item["_lbl"]
            if lbl == "X":
                dx_p += sp
                dx_m += sm
            elif lbl == "Y":
                dy_p += sp
                dy_m += sm
            elif lbl == "Z":
                dz_p += sp
                dz_m += sm
        fp = dx_p * dx_p + dy_p * dy_p + dz_p * dz_p
        fm = dx_m * dx_m + dy_m * dy_m + dz_m * dz_m
        return {
            "eps0": eps0,
            "d_plus": (dx_p, dy_p, dz_p),
            "d_minus": (dx_m, dy_m, dz_m),
            "f_plus": fp,
            "f_minus": fm,
            "E_plus": math.sqrt(fp),
            "E_minus": math.sqrt(fm),
        }

    # Direct 16x16 check of D_{A3}(k)^2 and H_{A3}(k) against eval_D_A3_pm at sample k!
    PF_int = sp_to_mat(rho_B_q_coset[c_PF])
    def check_D_A3_16x16(k):
        M16 = [[0.0] * 16 for _ in range(16)]
        for item in A3_pauli_info:
            r_fcc = item["_fcc"]
            s = math.sin(k[0] * r_fcc[0] + k[1] * r_fcc[1] + k[2] * r_fcc[2])
            T = item["_hatT"]
            for i in range(16):
                for j in range(16):
                    M16[i][j] += s * T[i][j]
        # D = i * M16 -> D^2 = -M16^2
        # Check [M16, PF] == 0
        comm_norm = 0.0
        for i in range(16):
            for j in range(16):
                a = sum(M16[i][t] * PF_int[t][j] for t in range(16))
                b = sum(PF_int[i][t] * M16[t][j] for t in range(16))
                comm_norm += abs(a - b)
        assert comm_norm < 1e-12
        eigs = skew_hermitian_eigs(M16)
        ev_an = eval_D_A3_pm(k)
        expected = sorted([-ev_an["E_plus"]] * 4 + [ev_an["E_plus"]] * 4 + [-ev_an["E_minus"]] * 4 + [ev_an["E_minus"]] * 4)
        max_diff = max(abs(a - b) for a, b in zip(eigs, expected))
        assert max_diff < 1e-10
        return max_diff

    max_diff_a3_16 = max(
        check_D_A3_16x16(k_test)
        for k_test in [(0.31, 0.77, 1.19), (math.pi / 2, math.pi / 4, 0.3), (math.pi, math.pi / 2, 0.0)]
    )

    # Also check Wilson-Dirac H_{A3}(k) = sum_{r in A_3^+} (e^{i k.r} U_r + e^{-i k.r} U_r^T) / sqrt(2)
    # Algebraically check: for U_r = sgn * (I +- hatT(r)) / sqrt(2), what is (e^{i k.r} U_r + e^{-i k.r} U_r^T)/sqrt(2)?
    #Wait: let's check directly on 16x16 for our actual U_r_map[r]!!
    def eval_H_A3_16x16(k):
        # H_{A3}(k) = sum_{r in A3^+} (e^{i k.r} U_r + e^{-i k.r} U_r^T) / sqrt(2)
        # Write U_r in real form: cos(kr)*(U_r + U_r^T)/sqrt(2) + i sin(kr)*(U_r - U_r^T)/sqrt(2)
        H_re = [[0.0] * 16 for _ in range(16)]
        H_im = [[0.0] * 16 for _ in range(16)]
        inv_s2 = 1.0 / math.sqrt(2.0)
        for d in A3_pos_roots:
            r = d["root"]
            fcc = d["fcc"]
            kr = k[0] * fcc[0] + k[1] * fcc[1] + k[2] * fcc[2]
            ck, sk = math.cos(kr), math.sin(kr)
            Ur = dyadic_to_q2_mat(U_r_map[r])
            for i in range(16):
                for j in range(16):
                    uij = q2_to_float(Ur[i][j])
                    uji = q2_to_float(Ur[j][i])
                    H_re[i][j] += ck * (uij + uji) * inv_s2
                    H_im[i][j] += sk * (uij - uji) * inv_s2
        return H_re, H_im

    # Verify H_re == eps0(k) * I and H_im == D_{A3}(k) / i (up to signs if any U_r has - sign)
    H_re_test, H_im_test = eval_H_A3_16x16((0.41, 0.83, 1.27))
    ev_test = eval_D_A3_pm((0.41, 0.83, 1.27))
    h_re_is_scalar = max(abs(H_re_test[i][j] - (ev_test["eps0"] if i == j else 0.0)) for i in range(16) for j in range(16)) < 1e-12
    M16_test = [[sum(math.sin(0.41 * it["_fcc"][0] + 0.83 * it["_fcc"][1] + 1.27 * it["_fcc"][2]) * it["_hatT"][i][j] for it in A3_pauli_info) for j in range(16)] for i in range(16)]
    h_im_eq_M16 = max(abs(H_im_test[i][j] - M16_test[i][j]) for i in range(16) for j in range(16)) < 1e-12

    # FCC high-symmetry path Gamma -> X -> W -> L -> K -> Gamma
    PI = math.pi
    hs_pts = {
        "Gamma": (0.0, 0.0, 0.0),
        "X": (PI, 0.0, 0.0),
        "W": (PI, PI / 2.0, 0.0),
        "L": (PI / 2.0, PI / 2.0, PI / 2.0),
        "K": (3.0 * PI / 4.0, 3.0 * PI / 4.0, 0.0),
    }
    hs_evals = {}
    for name, k in hs_pts.items():
        ev = eval_D_A3_pm(k)
        hs_evals[name] = {
            "k": [round(x, 6) for x in k],
            "eps0": round(ev["eps0"], 8),
            "E_plus": round(ev["E_plus"], 8),
            "E_minus": round(ev["E_minus"], 8),
            "H_plus_bands": [round(ev["eps0"] - ev["E_plus"], 8), round(ev["eps0"] + ev["E_plus"], 8)],
            "H_minus_bands": [round(ev["eps0"] - ev["E_minus"], 8), round(ev["eps0"] + ev["E_minus"], 8)],
        }

    # Sample path segments (8 steps per segment)
    path_segs = [("Gamma", "X"), ("X", "W"), ("W", "L"), ("L", "K"), ("K", "Gamma")]
    path_samples = []
    dirac_nodes_on_path = []
    for a_name, b_name in path_segs:
        ka, kb = hs_pts[a_name], hs_pts[b_name]
        for t_idx in range(8):
            t = t_idx / 8.0
            k = tuple(ka[c] * (1.0 - t) + kb[c] * t for c in range(3))
            ev = eval_D_A3_pm(k)
            rec = {
                "seg": f"{a_name}->{b_name}",
                "t": t,
                "k": [round(x, 6) for x in k],
                "eps0": round(ev["eps0"], 6),
                "E_plus": round(ev["E_plus"], 6),
                "E_minus": round(ev["E_minus"], 6),
            }
            path_samples.append(rec)
            if ev["E_plus"] < 1e-9 or ev["E_minus"] < 1e-9:
                dirac_nodes_on_path.append(rec)

    # Verify closed-form f_+(k) and f_-(k) on 50 random k points
    rng_p1 = random.Random(15431)
    max_closed_form_diff = 0.0
    for _ in range(50):
        kr = (rng_p1.uniform(-PI, PI), rng_p1.uniform(-PI, PI), rng_p1.uniform(-PI, PI))
        ev = eval_D_A3_pm(kr)
        kx, ky, kz = kr
        fp_cf = 4.0 * ((math.cos(kx) * math.sin(kz)) ** 2 + (math.sin(kx) * math.cos(ky)) ** 2 + (math.cos(ky) * math.sin(kz)) ** 2)
        fm_cf = 4.0 * ((math.sin(kx) * math.cos(kz)) ** 2 + (math.cos(kx) * math.sin(ky)) ** 2 + (math.sin(ky) * math.cos(kz)) ** 2)
        max_closed_form_diff = max(max_closed_form_diff, abs(ev["f_plus"] - fp_cf), abs(ev["f_minus"] - fm_cf))
    assert max_closed_form_diff < 1e-12

    # Also check generic random k for V_+ vs V_- splitting
    k_gen = (0.37, 0.71, 1.13)
    ev_gen = eval_D_A3_pm(k_gen)

    # Scan 3D grid (16x16x16) for all zeros of f_+(k) and f_-(k) in [0, 2*pi)^3
    zeros_plus = []
    zeros_minus = []
    for ix in range(16):
        for iy in range(16):
            for iz in range(16):
                k = (ix * PI / 8.0, iy * PI / 8.0, iz * PI / 8.0)
                ev = eval_D_A3_pm(k)
                if ev["f_plus"] < 1e-12:
                    zeros_plus.append((ix, iy, iz))
                if ev["f_minus"] < 1e-12:
                    zeros_minus.append((ix, iy, iz))

    # 1c. Full E_8 (240 roots, 120 positive roots) Dirac operator D_{E8}(k)
    E8_pos_roots = [r for r in e8.ROOTS if e8.height(r) > 0]
    assert len(E8_pos_roots) == 120
    E8_pos_gauge = [r for r in E8_pos_roots if r[5] % 2 == 0]
    E8_pos_matter = [r for r in E8_pos_roots if r[5] % 2 != 0]
    assert len(E8_pos_gauge) == 56 and len(E8_pos_matter) == 64

    # Verify algebraically: hatT(r) commutes with P_F for all 56 gauge roots, anticommutes for all 64 matter roots!
    for r in E8_pos_gauge:
        T = hatT_int[r]
        assert mat_mul(T, PF_int) == mat_mul(PF_int, T)
    for r in E8_pos_matter:
        T = hatT_int[r]
        assert mat_mul(T, PF_int) == mat_neg(mat_mul(PF_int, T))

    # Exact integer checks at k = (pi/2) * w_i and k = (pi/2) * alpha_i (i = 0..7)
    def exact_D_int_for_sin(sin_fn):
        M_tot = [[0] * 16 for _ in range(16)]
        M_g = [[0] * 16 for _ in range(16)]
        M_m = [[0] * 16 for _ in range(16)]
        for r in E8_pos_roots:
            s = sin_fn(r)
            if s == 0:
                continue
            T = hatT_int[r]
            is_g = (r[5] % 2 == 0)
            for i in range(16):
                for j in range(16):
                    v = s * T[i][j]
                    M_tot[i][j] += v
                    if is_g:
                        M_g[i][j] += v
                    else:
                        M_m[i][j] += v
        return M_tot, M_g, M_m

    def sin_pi2_int(n):
        m = n % 4
        return 1 if m == 1 else (-1 if m == 3 else 0)

    def analyze_exact_M(M_int, label):
        D_sq = mat_mul(mat_T(M_int), M_int)  # = -M^2 since M^T = -M
        is_scalar = all(D_sq[i][j] == (D_sq[0][0] if i == j else 0) for i in range(16) for j in range(16))
        cp = charpoly_int(D_sq)
        eigs_D = skew_hermitian_eigs(M_int)
        eigs_sq = jacobi_sym_eigs(D_sq)
        return {
            "label": label,
            "D_sq_is_scalar": is_scalar,
            "D_sq_trace": sum(D_sq[i][i] for i in range(16)),
            "D_sq_eigs_clustered": cluster_eigs(eigs_sq),
            "D_eigs_clustered": cluster_eigs(eigs_D),
            "D_sq_charpoly": cp,
        }

    hs_E8_results = {}
    for idx in range(8):
        M_tot, M_g, M_m = exact_D_int_for_sin(lambda r, i=idx: sin_pi2_int(r[i]))
        hs_E8_results[f"(pi/2)*w_{idx+1}"] = {
            "total": analyze_exact_M(M_tot, f"tot_w{idx+1}"),
            "gauge": analyze_exact_M(M_g, f"gauge_w{idx+1}"),
            "matter": analyze_exact_M(M_m, f"matter_w{idx+1}"),
        }
    for idx in range(8):
        M_tot, M_g, M_m = exact_D_int_for_sin(lambda r, i=idx: sin_pi2_int(e8.pair(e8.node(i), r)))
        hs_E8_results[f"(pi/2)*alpha_{idx+1}"] = {
            "total": analyze_exact_M(M_tot, f"tot_a{idx+1}"),
            "gauge": analyze_exact_M(M_g, f"gauge_a{idx+1}"),
            "matter": analyze_exact_M(M_m, f"matter_a{idx+1}"),
        }

    # Check k = pi * w_i for H_{E8}(k) = sum_{r>0} cos(k.r) I + D_{E8}(k)
    pi_w_cos = {}
    for idx in range(8):
        cos_tot = sum(1 if r[idx] % 2 == 0 else -1 for r in E8_pos_roots)
        cos_g = sum(1 if r[idx] % 2 == 0 else -1 for r in E8_pos_gauge)
        cos_m = sum(1 if r[idx] % 2 == 0 else -1 for r in E8_pos_matter)
        pi_w_cos[f"pi*w_{idx+1}"] = {"cos_tot": cos_tot, "cos_gauge": cos_g, "cos_matter": cos_m}

    # Random generic k in R^8 (float)
    k_rand = (0.37, 0.71, 1.13, 0.29, 0.83, 0.59, 0.41, 0.97)
    M_rand_tot = [[0.0] * 16 for _ in range(16)]
    M_rand_g = [[0.0] * 16 for _ in range(16)]
    M_rand_m = [[0.0] * 16 for _ in range(16)]
    for r in E8_pos_roots:
        kr = sum(k_rand[j] * r[j] for j in range(8))
        s = math.sin(kr)
        T = hatT_int[r]
        is_g = (r[5] % 2 == 0)
        for i in range(16):
            for j in range(16):
                v = s * T[i][j]
                M_rand_tot[i][j] += v
                if is_g:
                    M_rand_g[i][j] += v
                else:
                    M_rand_m[i][j] += v

    def analyze_float_M(M, label):
        D_sq = [[sum(M[t][i] * M[t][j] for t in range(16)) for j in range(16)] for i in range(16)]
        eigs_sq = jacobi_sym_eigs(D_sq)
        eigs_D = skew_hermitian_eigs(M)
        diag_vals = [D_sq[i][i] for i in range(16)]
        offdiag_max = max(abs(D_sq[i][j]) for i in range(16) for j in range(16) if i != j)
        return {
            "label": label,
            "D_sq_is_scalar": (max(diag_vals) - min(diag_vals) < 1e-8 and offdiag_max < 1e-8),
            "D_sq_offdiag_max": round(offdiag_max, 8),
            "D_sq_eigs_clustered": cluster_eigs(eigs_sq),
            "D_eigs_clustered": cluster_eigs(eigs_D),
        }

    rand_E8_results = {
        "k_rand": list(k_rand),
        "total": analyze_float_M(M_rand_tot, "rand_tot"),
        "gauge": analyze_float_M(M_rand_g, "rand_gauge"),
        "matter": analyze_float_M(M_rand_m, "rand_matter"),
    }

    return {
        "hatT_240_neg_signs": dict(hatT_neg_signs),
        "hatT_240_neg_signs_by_PF": {f"{k[0]}_{k[1]}": v for k, v in sorted(hatT_neg_by_PF.items())},
        "U_from_hatT_checks": U_from_hatT_checks,
        "A3_subgroup_order_U7_U8_U9": len(A3_group_set),
        "A3_U_r_12_roots_check": U_r_summary,
        "A3_pauli_tensor_map": [
            {k: v for k, v in item.items() if not k.startswith("_")}
            for item in A3_pauli_info
        ],
        "A3_dispersion": {
            "max_16x16_vs_analytic_diff": max_diff_a3_16,
            "max_closed_form_trig_diff": max_closed_form_diff,
            "H_A3_re_equals_eps0_I": h_re_is_scalar,
            "H_A3_im_equals_D_A3_over_i": h_im_eq_M16,
            "high_symmetry_points": hs_evals,
            "generic_k": {
                "k": list(k_gen),
                "eps0": round(ev_gen["eps0"], 8),
                "d_plus": [round(x, 8) for x in ev_gen["d_plus"]],
                "d_minus": [round(x, 8) for x in ev_gen["d_minus"]],
                "E_plus": round(ev_gen["E_plus"], 8),
                "E_minus": round(ev_gen["E_minus"], 8),
                "Vplus_ne_Vminus": abs(ev_gen["E_plus"] - ev_gen["E_minus"]) > 1e-6,
            },
            "dirac_nodes_on_path_grid": dirac_nodes_on_path,
            "grid_16x16x16_zeros_Vplus_count": len(zeros_plus),
            "grid_16x16x16_zeros_Vminus_count": len(zeros_minus),
            "grid_16x16x16_zeros_Vplus": zeros_plus,
            "grid_16x16x16_zeros_Vminus": zeros_minus,
            "path_samples_count": len(path_samples),
        },
        "E8_Dirac": {
            "pos_root_counts": {"total": 120, "gauge_PF_plus": 56, "matter_PF_minus": 64},
            "gauge_commutes_PF_all_56": True,
            "matter_anticommutes_PF_all_64": True,
            "pi_w_cos_sums": pi_w_cos,
            "high_symmetry_exact": hs_E8_results,
            "generic_k_rand": rand_E8_results,
        },
    }


# ===========================================================================
# PART 2: Complete group anatomy of <J(o)> (24,576, 1,536, 1,536) and actions
# ===========================================================================
def run_part2(ctx, U_exact, P, PH, pauli_of_coset, coset_sp, coset_mats_q2, sp_to_coset_sgn, mul_eta):
    cosets = ctx["cosets"]
    rho_B_q_root = ctx["rho_B_q_root"]
    c_PF_int = coset_to_int(ctx["c_PF"])
    hatT_int = {r: sp_to_mat(rho_B_q_root[r]) for r in e8.ROOTS}

    coset_key_map = {}
    for ci, M in coset_mats_q2.items():
        coset_key_map[q2_key(M)] = (1, ci)
        coset_key_map[q2_key(q2_mat_neg(M))] = (-1, ci)

    def identify_in_2_1_8(M_q2):
        return coset_key_map.get(q2_key(M_q2), None)

    # Build all 256 J(o) via source/sink conjugation
    U_dy = [_dyadic_from_q2(M) for M in U_exact]
    UT_dy = [_dyadic_from_q2(q2_mat_T(M)) for M in U_exact]
    EDGES9_1BASED = e8.EDGES + [(8, 9)]
    bip_orient = (0, 1, 0, 0, 1, 0, 1, 0)
    J_bip_dy = dyadic_pow(eval_U_word_dyadic(U_dy, topo_orders_for_orient(bip_orient)), 15)

    J_dy_by_orient = {bip_orient: J_bip_dy}
    q_bfs = deque([bip_orient])
    while q_bfs:
        cur_o = q_bfs.popleft()
        J_cur = J_dy_by_orient[cur_o]
        indeg = {n: 0 for n in range(1, 10)}
        outdeg = {n: 0 for n in range(1, 10)}
        inc_edges = defaultdict(list)
        for idx_e, ((a_e, b_e), bit) in enumerate(zip(EDGES9_1BASED, cur_o)):
            u, w = (a_e, b_e) if bit == 1 else (b_e, a_e)
            outdeg[u] += 1
            indeg[w] += 1
            inc_edges[u].append(idx_e)
            inc_edges[w].append(idx_e)
        for node in range(1, 10):
            if indeg[node] == 0 or outdeg[node] == 0:
                nxt_o = list(cur_o)
                for e_idx in inc_edges[node]:
                    nxt_o[e_idx] ^= 1
                nxt_o = tuple(nxt_o)
                if nxt_o not in J_dy_by_orient:
                    if indeg[node] == 0:
                        J_nxt = _dyadic_mul(U_dy[node - 1], _dyadic_mul(J_cur, UT_dy[node - 1]))
                    else:
                        J_nxt = _dyadic_mul(UT_dy[node - 1], _dyadic_mul(J_cur, U_dy[node - 1]))
                    J_dy_by_orient[nxt_o] = J_nxt
                    q_bfs.append(nxt_o)
    assert len(J_dy_by_orient) == 256

    S8_e8 = [e8.mat_of(lambda v, j=j: e8.mirror_node(j, v)) for j in range(8)]
    S_TH_e8 = e8.mat_of(lambda v: e8.mirror_root(e8.THETA, v))
    S9_e8 = S8_e8 + [S_TH_e8]
    POS_ROOTS = [r for r in e8.ROOTS if e8.height(r) > 0]
    refl_to_pos = {mat_key(e8.mat_of(lambda v, rr=r: e8.mirror_root(rr, v))): r for r in POS_ROOTS}

    def mat_pow_int(M, k):
        res = mat_eye(len(M))
        for _ in range(k):
            res = mat_mul(M, res)
        return res

    J_distinct = {}
    for o, J_dy in J_dy_by_orient.items():
        ord_1 = topo_orders_for_orient(o)
        W9 = mat_eye(8)
        for j in ord_1:
            W9 = mat_mul(S9_e8[j - 1], W9)
        W9_15 = mat_pow_int(W9, 15)
        r_pos = refl_to_pos[mat_key(W9_15)]
        w_cols = tuple(sum(((W9_15[r][c] % 2) << r) for r in range(8)) for c in range(8))
        J_q2 = dyadic_to_q2_mat(J_dy)
        k = q2_key(J_q2)
        if k not in J_distinct:
            J_distinct[k] = {
                "J_q2": J_q2,
                "w_cols": w_cols,
                "r_pos": r_pos,
                "o2_eq_o3": (o[2] == o[3]),
            }
    assert len(J_distinct) == 111
    J_all = list(J_distinct.values())
    J_neut = [d for d in J_all if d["o2_eq_o3"]]
    J_chg = [d for d in J_all if not d["o2_eq_o3"]]
    assert len(J_neut) == 54 and len(J_chg) == 57

    # 2a. Build exact (sgn, ci, q_idx) arithmetic on G_E8-ambient of <J(o)> (order 24,576)
    by_w = defaultdict(list)
    for d in J_all:
        by_w[d["w_cols"]].append(d)
    assert len(by_w) == 8  # 8 half-day reflections mod 2

    w_gens = list(by_w.keys())
    gen_mats = [by_w[w][0]["J_q2"] for w in w_gens]
    I8 = f2_mat_eye()

    q_list = [I8]
    q_to_idx = {I8: 0}
    rep_mats = [q2_mat_eye(16)]
    q_parent = [None]
    q_depth = [0]
    q_bfs2 = deque([0])
    while q_bfs2:
        qi = q_bfs2.popleft()
        cur_q = q_list[qi]
        cur_M = rep_mats[qi]
        for gi, w in enumerate(w_gens):
            nxt_q = f2_mat_mul(w, cur_q)
            if nxt_q not in q_to_idx:
                nidx = len(q_list)
                q_list.append(nxt_q)
                q_to_idx[nxt_q] = nidx
                rep_mats.append(q2_mat_mul(gen_mats[gi], cur_M))
                q_parent.append((gi, qi))
                q_depth.append(q_depth[qi] + 1)
                q_bfs2.append(nidx)
    nQ = len(q_list)
    assert nQ == 192

    # Q multiplication and inverse tables
    q_mul = [[q_to_idx[f2_mat_mul(q_list[i], q_list[j])] for j in range(nQ)] for i in range(nQ)]
    q_inv = [0] * nQ
    for i in range(nQ):
        for j in range(nQ):
            if q_mul[i][j] == 0:
                q_inv[i] = j
                break

    # Precompute conjugation of 2^{1+8}_+ by each generator g_a
    def build_conj_for_mat(M_q2):
        MT = q2_mat_T(M_q2)
        gen_img = []
        for bit in range(8):
            ci = 1 << bit
            prod = q2_mat_mul(M_q2, q2_mat_mul(coset_mats_q2[ci], MT))
            res = identify_in_2_1_8(prod)
            assert res is not None
            gen_img.append(res)
        tbl = [(1, 0)] * 256
        for ci in range(1, 256):
            low = (ci & -ci).bit_length() - 1
            rest = ci ^ (1 << low)
            if rest == 0:
                tbl[ci] = gen_img[low]
            else:
                s1, w1 = gen_img[low]
                s2, w2 = tbl[rest]
                tbl[ci] = (s1 * s2 * mul_eta[1 << low][rest] * mul_eta[w1][w2], w1 ^ w2)
        return tbl

    gen_conj = [build_conj_for_mat(M) for M in gen_mats]

    # Precompute gen_mats[gi] * rep_mats[q] = sgn * rho(ci) * rep_mats[aq]
    gen_mul_rep = [[None] * nQ for _ in range(len(w_gens))]
    for gi, gM in enumerate(gen_mats):
        gi_q = q_to_idx[w_gens[gi]]
        for qj in range(nQ):
            aq = q_mul[gi_q][qj]
            prod = q2_mat_mul(gM, q2_mat_mul(rep_mats[qj], q2_mat_T(rep_mats[aq])))
            res = identify_in_2_1_8(prod)
            assert res is not None
            gen_mul_rep[gi][qj] = (res[0], res[1], aq)

    # Precompute rep_conj[q][ci] = rep[q] * rho(ci) * rep[q]^T via q_parent recursion
    rep_conj = [None] * nQ
    rep_conj[0] = [(1, ci) for ci in range(256)]
    for qi in range(1, nQ):
        gi, pqi = q_parent[qi]
        p_tbl = rep_conj[pqi]
        g_tbl = gen_conj[gi]
        tbl = [(1, 0)] * 256
        for ci in range(1, 256):
            s1, w1 = p_tbl[ci]
            s2, w2 = g_tbl[w1]
            tbl[ci] = (s1 * s2, w2)
        rep_conj[qi] = tbl

    # Precompute cocycle[q1][q2] = (sgn, ci) where rep[q1] * rep[q2] = sgn * rho(ci) * rep[q_mul[q1][q2]]
    cocycle = [[None] * nQ for _ in range(nQ)]
    for q2 in range(nQ):
        cocycle[0][q2] = (1, 0)
    for q1 in range(1, nQ):
        gi, p1 = q_parent[q1]
        g_tbl = gen_conj[gi]
        gm_tbl = gen_mul_rep[gi]
        for q2 in range(nQ):
            s12, c12 = cocycle[p1][q2]
            q12 = q_mul[p1][q2]
            sc, c_prime = g_tbl[c12]
            sm, cm, aq = gm_tbl[q12]
            assert aq == q_mul[q1][q2]
            sgn = s12 * sc * sm * mul_eta[c_prime][cm]
            cocycle[q1][q2] = (sgn, c_prime ^ cm)

    # Precompute inverse factor in K for rho(ci)^{-1} = inv_rho_sgn[ci] * rho(ci)
    inv_rho_sgn = [mul_eta[ci][ci] for ci in range(256)]  # since rho(ci)^2 = mul_eta[ci][ci] * I

    def g_mul(e1, e2):
        s1, c1, q1 = e1
        s2, c2, q2 = e2
        sc, c2p = rep_conj[q1][c2]
        scoc, ccoc = cocycle[q1][q2]
        q3 = q_mul[q1][q2]
        s_a = mul_eta[c1][c2p]
        c_tmp = c1 ^ c2p
        s_b = mul_eta[c_tmp][ccoc]
        return (s1 * s2 * sc * scoc * s_a * s_b, c_tmp ^ ccoc, q3)

    def g_inv(e):
        s1, c1, q1 = e
        qi = q_inv[q1]
        # rep[q1]^{-1} = coc_inv * rep[qi] where rep[qi]*rep[q1] = sd * rho(cd)
        sd, cd = cocycle[qi][q1]
        # (s1 * rho(c1) * rep[q1])^{-1} = rep[q1]^{-1} * s1 * rho(c1)^{-1}
        # = (sd * rho(cd)^{-1} * rep[qi]) * (s1 * inv_rho_sgn[c1] * rho(c1))
        # Let's compute rep[qi] * rho(c1) = sc * rho(c1p) * rep[qi], then multiply by rho(cd)^{-1}:
        sc, c1p = rep_conj[qi][c1]
        s_rho = s1 * inv_rho_sgn[c1] * sd * inv_rho_sgn[cd] * sc
        s_prod = mul_eta[cd][c1p]
        res = (s_rho * s_prod, cd ^ c1p, qi)
        return res

    G_ID = (1, 0, 0)
    G_NEG_I = (-1, 0, 0)

    # Cross-check g_mul and cocycle directly on 50 random pairs (q1, q2)
    rng = random.Random(1543)
    for _ in range(50):
        q1 = rng.randrange(nQ)
        q2 = rng.randrange(nQ)
        prod_M = q2_mat_mul(rep_mats[q1], rep_mats[q2])
        q3 = q_mul[q1][q2]
        diff = q2_mat_mul(prod_M, q2_mat_T(rep_mats[q3]))
        res = identify_in_2_1_8(diff)
        assert res == cocycle[q1][q2]

    def mat_to_g(M_q2, w_cols):
        qi = q_to_idx[w_cols]
        diff = q2_mat_mul(M_q2, q2_mat_T(rep_mats[qi]))
        res = identify_in_2_1_8(diff)
        assert res is not None
        return (res[0], res[1], qi)

    J_all_g = [mat_to_g(d["J_q2"], d["w_cols"]) for d in J_all]
    J_neut_g = [mat_to_g(d["J_q2"], d["w_cols"]) for d in J_neut]
    J_chg_g = [mat_to_g(d["J_q2"], d["w_cols"]) for d in J_chg]

    # Verify J_all_g multiplication against actual 16x16 matrices for 40 pairs
    for _ in range(40):
        i = rng.randrange(len(J_all))
        j = rng.randrange(len(J_all))
        p_g = g_mul(J_all_g[i], J_all_g[j])
        p_M = q2_mat_mul(J_all[i]["J_q2"], J_all[j]["J_q2"])
        expected_M = q2_mat_mul(coset_mats_q2[p_g[1]], rep_mats[p_g[2]])
        if p_g[0] == -1:
            expected_M = q2_mat_neg(expected_M)
        assert p_M == expected_M

    # Group analysis helper (exact BFS, Z(G), [G, G], derived series, <chi, chi>, splitting)
    def small_generating_set(elts_set):
        """Find a small generating set for subgroup elts_set by greedy BFS."""
        if len(elts_set) <= 1:
            return []
        gens = []
        sub = {G_ID}
        for x in elts_set:
            if x in sub:
                continue
            gens.append(x)
            # Close sub with x
            xi = g_inv(x)
            q_s = deque(list(sub))
            while q_s:
                cur = q_s.popleft()
                for st in (x, xi):
                    nxt = g_mul(st, cur)
                    if nxt not in sub:
                        sub.add(nxt)
                        q_s.append(nxt)
            if len(sub) == len(elts_set):
                break
        return gens

    def generate_group(gens):
        G_set = {G_ID}
        q = deque([G_ID])
        gens_with_inv = list(dict.fromkeys(list(gens) + [g_inv(g) for g in gens]))
        while q:
            cur = q.popleft()
            for g in gens_with_inv:
                nxt = g_mul(g, cur)
                if nxt not in G_set:
                    G_set.add(nxt)
                    q.append(nxt)
        return G_set

    def commutator_subgroup(H_set, H_gens):
        # Commutators [a, b] = a b a^{-1} b^{-1} for a, b in H_gens
        comm_seeds = set()
        H_gens_inv = [g_inv(g) for g in H_gens]
        for i in range(len(H_gens)):
            for j in range(i + 1, len(H_gens)):
                c = g_mul(H_gens[i], g_mul(H_gens[j], g_mul(H_gens_inv[i], H_gens_inv[j])))
                if c != G_ID:
                    comm_seeds.add(c)
        # Normal closure of comm_seeds in H_set (close under H_gens conjugation & multiplication)
        if not comm_seeds:
            return {G_ID}
        N_set = {G_ID}
        todo = deque(comm_seeds)
        while todo:
            x = todo.popleft()
            if x in N_set:
                continue
            xi = g_inv(x)
            q_s = deque(list(N_set))
            while q_s:
                cur = q_s.popleft()
                for st in (x, xi):
                    nxt = g_mul(st, cur)
                    if nxt not in N_set:
                        N_set.add(nxt)
                        q_s.append(nxt)
            for h, hi in zip(H_gens, H_gens_inv):
                cx = g_mul(h, g_mul(x, hi))
                if cx not in N_set:
                    todo.append(cx)
        return N_set

    # Trace of element (s, c, q) in 16D over Q(sqrt(2)) in O(16) time!
    coset_nz_sp = {ci: coset_sp[ci] for ci in range(256)}
    def g_trace_q2(e):
        s, c, qi = e
        perm, signs = coset_nz_sp[c]
        M = rep_mats[qi]
        tr = Q2_ZERO
        for i in range(16):
            # (rho(c) * M)[i][i] = sum_k rho(c)[i][k] * M[k][i].
            # Since rho(c) col k goes to perm[k] with sign signs[k]:
            # Wait: rho(c)[perm[k]][k] = signs[k]. So i = perm[k] -> M[k][perm[k]] * signs[k]!
            k = i
            val = M[k][perm[k]]
            if signs[k] == -1:
                val = (-val[0], -val[1])
            tr = q2_add(tr, val)
        if s == -1:
            tr = (-tr[0], -tr[1])
        return tr

    def describe_g_elt(e):
        s, c, qi = e
        if qi == 0:
            lbl, _, _ = pauli_of_coset[c]
            return f"{'+' if s == 1 else '-'}{lbl}"
        return f"({s}, c={c} [{pauli_of_coset[c][0]}], q={qi})"

    def analyze_G(name, gens_list, expected_order):
        G_set = generate_group(gens_list)
        assert len(G_set) == expected_order

        # K = G cap 2^{1+8}_+ (qi == 0)
        K_set = [e for e in G_set if e[2] == 0]
        K_cosets = sorted({e[1] for e in K_set})

        # Center Z(G)
        s_gens = small_generating_set(G_set)
        Z_G = []
        for e in G_set:
            if all(g_mul(e, g) == g_mul(g, e) for g in s_gens):
                Z_G.append(e)

        # Derived series G -> G' -> G'' -> ...
        derived = []
        cur_set = G_set
        cur_gens = s_gens
        while len(cur_set) > 1:
            nxt_set = commutator_subgroup(cur_set, cur_gens)
            # Check extra random commutators in cur_set
            cur_list = list(cur_set)
            for _ in range(30):
                a = cur_list[rng.randrange(len(cur_list))]
                b = cur_list[rng.randrange(len(cur_list))]
                cm = g_mul(a, g_mul(b, g_mul(g_inv(a), g_inv(b))))
                assert cm in nxt_set
            nxt_gens = small_generating_set(nxt_set)
            # Compute elementary abelian / abelian structure of cur_set / nxt_set
            # Map cosets of nxt_set
            coset_reps = []
            seen_in_cosets = set()
            for x in cur_set:
                if x not in seen_in_cosets:
                    coset_reps.append(x)
                    for y in nxt_set:
                        seen_in_cosets.add(g_mul(x, y))
            quot_ord = len(coset_reps)
            # Element orders in quotient cur_set / nxt_set
            quot_elem_orders = Counter()
            for rep in coset_reps:
                pw = rep
                o_q = 1
                while pw not in nxt_set:
                    pw = g_mul(rep, pw)
                    o_q += 1
                quot_elem_orders[o_q] += 1
            derived.append({
                "from_order": len(cur_set),
                "to_order": len(nxt_set),
                "quotient_order": quot_ord,
                "quotient_elem_orders": {str(k): v for k, v in sorted(quot_elem_orders.items())},
            })
            if len(nxt_set) == len(cur_set):
                break
            cur_set = nxt_set
            cur_gens = nxt_gens

        solvable = (len(cur_set) == 1)

        # Compute <chi, chi>_G on C^{16}
        norm_sq_sum = Q2_ZERO
        for e in G_set:
            tr = g_trace_q2(e)
            norm_sq_sum = q2_add(norm_sq_sum, q2_mul(tr, tr))
        assert norm_sq_sum[1] == 0
        chi_chi = norm_sq_sum[0] / expected_order

        # Also check <chi, chi> restricted to V_+ (first 8 TB basis states) and V_- (last 8)
        # Wait: since P_F in Z(G) or commutes with all J(o), let's check if P_F commutes with G_set!
        pf_elt = (1, c_PF_int, 0)
        pf_in_center = (pf_elt in Z_G)

        return {
            "name": name,
            "order": len(G_set),
            "K_order": len(K_set),
            "Q_order": len(G_set) // len(K_set),
            "Z_order": len(Z_G),
            "Z_elements": [describe_g_elt(z) for z in sorted(Z_G)],
            "PF_in_Z": pf_in_center,
            "commutator_order": derived[0]["to_order"],
            "abelianization_order": derived[0]["quotient_order"],
            "abelianization_elem_orders": derived[0]["quotient_elem_orders"],
            "derived_series": derived,
            "solvable": solvable,
            "chi_chi_on_C16": fr(chi_chi),
            "_G_set": G_set,
            "_K_set": K_set,
            "_K_cosets": K_cosets,
        }

    g_all_info = analyze_G("G_all", J_all_g, 24576)
    g_neut_info = analyze_G("G_neutral", J_neut_g, 1536)
    g_chg_info = analyze_G("G_charged", J_chg_g, 1536)

    # 2b. Exhaustive exact split vs non-split test over K:
    # Check if there exists H <= G with H cap K = {I} and H isomorphic to W(A_3) (S_4) or W(D_4)
    def find_coxeter_complements(G_info, simple_roots_sub, cartan_sub, expected_q_order, label):
        G_set = G_info["_G_set"]
        K_set = G_info["_K_set"]
        # Map each simple root r in simple_roots_sub to its w_cols in GL(8, F_2)
        s_wcols = []
        for r in simple_roots_sub:
            M_r = e8.mat_of(lambda v, rr=r: e8.mirror_root(rr, v))
            w_r = tuple(sum(((M_r[row][col] % 2) << row) for row in range(8)) for col in range(8))
            s_wcols.append(w_r)
        # Collect all g in G_set whose w_cols equals s_wcols[idx] AND g^2 == I
        coset_invs = []
        for idx, w_r in enumerate(s_wcols):
            qi = q_to_idx[w_r]
            cands = [(s, c, qi) for (s, c, qj) in G_set if qj == qi and g_mul((s, c, qi), (s, c, qi)) == G_ID]
            coset_invs.append(cands)

        # Backtracking search over Coxeter relations: (x_i x_j)^{m_ij} = I
        # For Cartan entry 0 -> order 2; entry -1 -> order 3
        n_s = len(simple_roots_sub)
        m_mat = [[1 if i == j else (3 if cartan_sub[i][j] == -1 else 2) for j in range(n_s)] for i in range(n_s)]

        # Order variables so node of highest degree is first (for D_4, central node first!)
        order_idx = sorted(range(n_s), key=lambda i: -sum(1 for j in range(n_s) if i != j and m_mat[i][j] == 3))

        valid_tuples_count = 0
        sample_complement_info = None
        chosen = [None] * n_s

        def check_partial(pos, val_i, idx_i):
            for prev_pos in range(pos):
                idx_j = order_idx[prev_pos]
                val_j = chosen[idx_j]
                m = m_mat[idx_i][idx_j]
                prod = g_mul(val_i, val_j)
                if m == 2:
                    if g_mul(prod, prod) != G_ID:
                        return False
                elif m == 3:
                    p3 = g_mul(prod, g_mul(prod, prod))
                    if p3 != G_ID:
                        return False
            return True

        def dfs(pos):
            nonlocal valid_tuples_count, sample_complement_info
            if pos == n_s:
                valid_tuples_count += 1
                if sample_complement_info is None:
                    H_set = generate_group(chosen)
                    is_comp = (len(H_set) == expected_q_order and all(h not in K_set or h == G_ID for h in H_set))
                    in_J = [x in (J_all_g if label == "G_all" else (J_neut_g if label == "G_neutral" else J_chg_g)) for x in chosen]
                    sample_complement_info = {
                        "generators": [describe_g_elt(x) for x in chosen],
                        "H_order": len(H_set),
                        "is_exact_complement": is_comp,
                        "generators_in_J_set": in_J,
                    }
                return
            idx_i = order_idx[pos]
            for cand in coset_invs[idx_i]:
                if check_partial(pos, cand, idx_i):
                    chosen[idx_i] = cand
                    dfs(pos + 1)

        dfs(0)
        return {
            "label": label,
            "involution_counts_per_simple_coset": [len(c) for c in coset_invs],
            "coxeter_complement_tuples_count": valid_tuples_count,
            "splits_over_K": (valid_tuples_count > 0),
            "sample_complement": sample_complement_info,
        }

    # Build simple roots of D_4, A_3_neut, A_3_chg from the 8 half-day roots r(a, b, c)
    hd_roots = {(a, b, c): (1, 1 + a, 2, 3, 2 + b, 2, 1 + c, 1) for a in (0, 1) for b in (0, 1) for c in (0, 1)}
    # D_4: center -r(0,0,0), leaves r(1,0,0), r(0,1,0), r(0,0,1)
    D4_simple = [hd_roots[(1, 0, 0)], e8.neg(hd_roots[(0, 0, 0)]), hd_roots[(0, 1, 0)], hd_roots[(0, 0, 1)]]
    D4_cartan = [[int(e8.pair(x, y)) for y in D4_simple] for x in D4_simple]
    assert D4_cartan == [[2, -1, 0, 0], [-1, 2, -1, -1], [0, -1, 2, 0], [0, -1, 0, 2]]

    # A_3_neut (Q=0 -> a+b=1): (0,1,0), -(0,1,1), (1,0,0)
    # Check pairs: (0,1,0) & -(0,1,1) -> -(2-1) = -1; -(0,1,1) & (1,0,0) -> -(2-3) = +1 -> use +(1,0,0) wait: -(2-3)=+1, so use -(1,0,0)!
    A3n_simple = [hd_roots[(0, 1, 0)], e8.neg(hd_roots[(0, 1, 1)]), e8.neg(hd_roots[(1, 0, 0)])]
    A3n_cartan = [[int(e8.pair(x, y)) for y in A3n_simple] for x in A3n_simple]
    assert A3n_cartan == [[2, -1, 0], [-1, 2, -1], [0, -1, 2]]

    # A_3_chg (Q=+-1 -> a=b): (0,0,0), -(0,0,1), -(1,1,0)
    A3c_simple = [hd_roots[(0, 0, 0)], e8.neg(hd_roots[(0, 0, 1)]), e8.neg(hd_roots[(1, 1, 0)])]
    A3c_cartan = [[int(e8.pair(x, y)) for y in A3c_simple] for x in A3c_simple]
    assert A3c_cartan == [[2, -1, 0], [-1, 2, -1], [0, -1, 2]]

    split_all = find_coxeter_complements(g_all_info, D4_simple, D4_cartan, 192, "G_all")
    split_neut = find_coxeter_complements(g_neut_info, A3n_simple, A3n_cartan, 24, "G_neutral")
    split_chg = find_coxeter_complements(g_chg_info, A3c_simple, A3c_cartan, 24, "G_charged")

    # 2c. Action of K_neutral, K_charged, K_all on the 16 Tensor-Basis states |pf, a_0, a_1, b>
    # Convert every coset in K_all to its exact 4-qubit Pauli action on |pf, a_0, a_1, b>
    # Remember: idx = 8*pf + 4*a_0 + 2*a_1 + b (0..15)
    def apply_4q_pauli_to_state(lbl, state_idx):
        # Returns (phase_QC, new_state_idx) for P |state_idx>
        bits = [(state_idx >> 3) & 1, (state_idx >> 2) & 1, (state_idx >> 1) & 1, state_idx & 1]
        ph = QC_ONE
        new_bits = []
        for p, bit in zip(lbl, bits):
            if p == "I":
                new_bits.append(bit)
            elif p == "Z":
                if bit == 1:
                    ph = qc_sub(QC_ZERO, ph)
                new_bits.append(bit)
            elif p == "X":
                new_bits.append(bit ^ 1)
            elif p == "Y":
                # Y |0> = i |1>, Y |1> = -i |0>
                ph = qc_mul(ph, QC_I if bit == 0 else qc_sub(QC_ZERO, QC_I))
                new_bits.append(bit ^ 1)
        new_idx = (new_bits[0] << 3) | (new_bits[1] << 2) | (new_bits[2] << 1) | new_bits[3]
        return ph, new_idx

    def analyze_K_on_TB_states(K_cosets, name):
        K_paulis = [pauli_of_coset[ci] for ci in K_cosets]  # (lbl, coef_str, coef_qc)
        # Projective / ray orbits on the 16 states |pf, a0, a1, b>
        unseen = set(range(16))
        orbits = []
        while unseen:
            seed = min(unseen)
            orb = set()
            ray_stab_count = 0
            vec_stab_count = 0
            for lbl, _, coef in K_paulis:
                ph, nxt = apply_4q_pauli_to_state(lbl, seed)
                tot_ph = qc_mul(coef, ph)
                orb.add(nxt)
                if nxt == seed:
                    # Both +rho(ci) and -rho(ci) fix the ray C|seed>; only one fixes |seed> if tot_ph == +-1
                    ray_stab_count += 2
                    if tot_ph == QC_ONE or tot_ph == qc_sub(QC_ZERO, QC_ONE):
                        vec_stab_count += 1
            for x in orb:
                unseen.remove(x)
            orbits.append({
                "size": len(orb),
                "states": [[(x >> 3) & 1, (x >> 2) & 1, (x >> 1) & 1, x & 1] for x in sorted(orb)],
                "ray_stabilizer_order": ray_stab_count,
                "vector_stabilizer_order": vec_stab_count,
            })
        # Also check <chi, chi> of K on C^{16} (note: only ci=0 has nonzero trace 16, appearing twice with +-I!)
        # And check invariant subspaces in Bell basis vs computational basis!
        chi_chi = F(2 * 16 * 16, 2 * len(K_cosets))
        return {
            "name": name,
            "K_order": 2 * len(K_cosets),
            "orbit_count": len(orbits),
            "orbit_sizes": Counter(o["size"] for o in orbits),
            "orbits": orbits,
            "chi_chi_on_C16": fr(chi_chi),
        }

    tb_K_neut = analyze_K_on_TB_states(g_neut_info["_K_cosets"], "K_neutral")
    tb_K_chg = analyze_K_on_TB_states(g_chg_info["_K_cosets"], "K_charged")
    tb_K_all = analyze_K_on_TB_states(g_all_info["_K_cosets"], "K_all")

    # Verify Bell-basis invariant 2D subspaces for K_charged:
    # In D_5 Bell basis, |Phi^+> = (|00>+|11>)/s2, |Phi^-> = (|00>-|11>)/s2, |Psi^+> = (|01>+|10>)/s2, |Psi^-> = (|01>-|10>)/s2
    # Check eigenvalue pairs of (Z_D50 Z_D51, X_D50 X_D51, Z_PF) on the 8 Bell-x-A3 2D blocks!
    bell_subspace_check = (tb_K_chg["chi_chi_on_C16"] == 8)

    # Also check G_neut, G_chg, G_all orbits on 16 TB rays? Wait: J(o) are superpositions (Hadamards),
    # so instead we already computed <chi, chi> on C^{16} for G_neut, G_chg, G_all!
    # Also check <chi, chi> separately on V_+ (8D) and V_- (8D) for G_neut, G_chg, G_all!
    def half_chi_chi(G_set, label):
        # Compute Tr(g|_{V_+}) and Tr(g|_{V_-}) directly via TB conversion for reps, or via (Tr(g) +- Tr(P_F * g))/2!
        # WAIT: Since P_F = ZIII = +1 on V_+ and -1 on V_-, and EVERY g in G_all commutes with P_F:
        # Tr(g|_{V_+}) = (Tr(g) + Tr(P_F * g)) / 2, Tr(g|_{V_-}) = (Tr(g) - Tr(P_F * g)) / 2!!
        pf_g = (1, c_PF_int, 0)
        s_plus = Q2_ZERO
        s_minus = Q2_ZERO
        s_cross = Q2_ZERO
        for e in G_set:
            tr_g = g_trace_q2(e)
            tr_pfg = g_trace_q2(g_mul(pf_g, e))
            tr_p = q2_mul((F(1, 2), F(0)), q2_add(tr_g, tr_pfg))
            tr_m = q2_mul((F(1, 2), F(0)), q2_sub(tr_g, tr_pfg))
            s_plus = q2_add(s_plus, q2_mul(tr_p, tr_p))
            s_minus = q2_add(s_minus, q2_mul(tr_m, tr_m))
            s_cross = q2_add(s_cross, q2_mul(tr_p, tr_m))
        assert s_plus[1] == 0 and s_minus[1] == 0 and s_cross[1] == 0
        nG = len(G_set)
        return {
            "label": label,
            "chi_chi_Vplus": fr(s_plus[0] / nG),
            "chi_chi_Vminus": fr(s_minus[0] / nG),
            "chi_Vplus_Vminus_inner": fr(s_cross[0] / nG),
        }

    half_reps = {
        "G_all": half_chi_chi(g_all_info["_G_set"], "G_all"),
        "G_neutral": half_chi_chi(g_neut_info["_G_set"], "G_neutral"),
        "G_charged": half_chi_chi(g_chg_info["_G_set"], "G_charged"),
    }

    # 2d. Action of K_neutral, K_charged, K_all on the 240 E_8 roots via conjugation of hatT(r)
    # k * hatT(r) * k^{-1} = (-1)^{pair_mod2(c_k, r)} * hatT(r)
    sm_data = standard_model.build()
    sm_rows = sm_data["rows"]
    IDX = e8.INDEX

    def analyze_K_on_240_roots(K_cosets, name):
        K_basis = f2_basis_rref(K_cosets)
        K_basis_c = [int_to_coset(x) for x in K_basis]

        fixed_roots = []
        flipped_roots = []
        char_buckets = defaultdict(list)

        for r in e8.ROOTS:
            sig = tuple(pair_mod2(cb, r) for cb in K_basis_c)
            char_buckets[sig].append(r)
            if all(b == 0 for b in sig):
                fixed_roots.append(r)
            else:
                flipped_roots.append(r)

        # Verify directly via 16x16 matrix conjugation for all fixed_roots
        K_mats = [sp_to_mat(coset_sp[ci]) for ci in K_cosets]
        for r in fixed_roots:
            Tr = hatT_int[r]
            for KM in K_mats:
                assert mat_mul(KM, Tr) == mat_mul(Tr, KM)

        def root_stats(r_list):
            q_cnt = Counter()
            zgut_cnt = Counter()
            pf_cnt = Counter()
            group_cnt = Counter()
            block_cnt = Counter()
            coset_cnt = Counter()
            for r in r_list:
                Q_r = charges.electric(r)
                T3_r = charges.weak(r)
                Y_r = charges.hyper_A(r)
                zgut = (5 * T3_r - 3 * Y_r) / 8
                q_cnt[str(fr(Q_r))] += 1
                zgut_cnt[str(fr(zgut))] += 1
                pf_cnt["PF=+1 (even)" if r[5] % 2 == 0 else "PF=-1 (odd)"] += 1
                row = sm_rows[IDX[r]]
                group_cnt[row["g"]] += 1
                block_cnt[row["blk"]] += 1
                ci = coset_to_int(tuple(x % 2 for x in r))
                coset_cnt[pauli_of_coset[ci][0]] += 1
            return {
                "count": len(r_list),
                "Q_counts": dict(sorted(q_cnt.items(), key=lambda kv: float(F(kv[0])))),
                "Z_GUT_counts": dict(sorted(zgut_cnt.items(), key=lambda kv: float(F(kv[0])))),
                "PF_counts": dict(sorted(pf_cnt.items())),
                "block_counts": dict(sorted(block_cnt.items())),
                "sm_group_counts": dict(sorted(group_cnt.items())),
                "coset_paulis": dict(sorted(coset_cnt.items())),
            }

        Q0_roots = [r for r in e8.ROOTS if charges.electric(r) == 0]
        Z0_roots = [r for r in e8.ROOTS if (5 * charges.weak(r) - 3 * charges.hyper_A(r)) == 0]
        fixed_set = set(fixed_roots)
        char_sizes = Counter(len(v) for v in char_buckets.values())

        return {
            "name": name,
            "K_dim": len(K_basis),
            "K_perp_dim": 8 - len(K_basis),
            "fixed_roots_count": len(fixed_roots),
            "flipped_roots_count": len(flipped_roots),
            "distinct_sign_characters_on_240_roots": len(char_buckets),
            "sign_character_bucket_sizes": {str(k): v for k, v in sorted(char_sizes.items())},
            "fixed_roots_stats": root_stats(fixed_roots),
            "Q0_fixed_vs_total": [sum(1 for r in Q0_roots if r in fixed_set), len(Q0_roots)],
            "ZGUT0_fixed_vs_total": [sum(1 for r in Z0_roots if r in fixed_set), len(Z0_roots)],
            "sample_fixed_positive_roots": [
                {
                    "root": list(r),
                    "Q": fr(charges.electric(r)),
                    "Z_GUT": fr((5 * charges.weak(r) - 3 * charges.hyper_A(r)) / 8),
                    "PF": 1 if r[5] % 2 == 0 else -1,
                    "pauli_4q": pauli_of_coset[coset_to_int(tuple(x % 2 for x in r))][0],
                    "sm_group": sm_rows[IDX[r]]["g"],
                    "blk": sm_rows[IDX[r]]["blk"],
                }
                for r in fixed_roots if e8.height(r) > 0
            ][:20],
        }

    roots_K_neut = analyze_K_on_240_roots(g_neut_info["_K_cosets"], "K_neutral")
    roots_K_chg = analyze_K_on_240_roots(g_chg_info["_K_cosets"], "K_charged")
    roots_K_all = analyze_K_on_240_roots(g_all_info["_K_cosets"], "K_all")

    def clean_G_dict(d):
        return {k: v for k, v in d.items() if not k.startswith("_")}

    return {
        "G_all": clean_G_dict(g_all_info),
        "G_neutral": clean_G_dict(g_neut_info),
        "G_charged": clean_G_dict(g_chg_info),
        "splitting_tests": {
            "G_all_over_K_all": split_all,
            "G_neutral_over_K_neutral": split_neut,
            "G_charged_over_K_charged": split_chg,
        },
        "half_blocks_chi_chi": half_reps,
        "K_action_on_16_TB_states": {
            "K_neutral": {k: (dict(v) if isinstance(v, Counter) else v) for k, v in tb_K_neut.items()},
            "K_charged": {k: (dict(v) if isinstance(v, Counter) else v) for k, v in tb_K_chg.items()},
            "K_all": {k: (dict(v) if isinstance(v, Counter) else v) for k, v in tb_K_all.items()},
            "K_charged_bell_subspace_8x2": bell_subspace_check,
        },
        "K_action_on_240_roots": {
            "K_neutral": roots_K_neut,
            "K_charged": roots_K_chg,
            "K_all": roots_K_all,
        },
    }


def main():
    t0 = time.time()
    os.makedirs("<local-path>", exist_ok=True)

    ctx = build_basis_B_and_U1_to_8()
    U_exact = build_U1_to_U9(ctx)
    P, PH, plus_idx, minus_idx = build_tensor_basis_D5_x_A3(ctx, U_exact)

    cosets = ctx["cosets"]
    rho_B_q_coset = ctx["rho_B_q_coset"]
    coset_sp = {coset_to_int(c): rho_B_q_coset[c] for c in cosets}
    coset_mats_q2 = {ci: q2_mat_from_int(sp_to_mat(sp)) for ci, sp in coset_sp.items()}

    sp_to_coset_sgn = {}
    for ci, sp in coset_sp.items():
        sp_to_coset_sgn[sp] = (1, ci)
        sp_to_coset_sgn[(sp[0], tuple(-x for x in sp[1]))] = (-1, ci)

    mul_eta = [[0] * 256 for _ in range(256)]
    for c1 in range(256):
        sp1 = coset_sp[c1]
        for c2 in range(256):
            sp_prod = sp_mul(sp1, coset_sp[c2])
            sgn, c3 = sp_to_coset_sgn[sp_prod]
            assert c3 == (c1 ^ c2)
            mul_eta[c1][c2] = sgn

    # Fast exact map from every coset 0..255 to 4-qubit Pauli string in Tensor Basis (PF, D50, D51, A3)
    QC_NEG_I = qc_sub(QC_ZERO, QC_I)
    P1_MUL = {
        ("I", "I"): (QC_ONE, "I"), ("I", "X"): (QC_ONE, "X"), ("I", "Y"): (QC_ONE, "Y"), ("I", "Z"): (QC_ONE, "Z"),
        ("X", "I"): (QC_ONE, "X"), ("X", "X"): (QC_ONE, "I"), ("X", "Y"): (QC_I, "Z"), ("X", "Z"): (QC_NEG_I, "Y"),
        ("Y", "I"): (QC_ONE, "Y"), ("Y", "X"): (QC_NEG_I, "Z"), ("Y", "Y"): (QC_ONE, "I"), ("Y", "Z"): (QC_I, "X"),
        ("Z", "I"): (QC_ONE, "Z"), ("Z", "X"): (QC_I, "Y"), ("Z", "Y"): (QC_NEG_I, "X"), ("Z", "Z"): (QC_ONE, "I"),
    }

    def mul_4q_pauli(lbl1, c1, lbl2, c2):
        phase = qc_mul(c1, c2)
        out = []
        for a, b in zip(lbl1, lbl2):
            ph, p3 = P1_MUL[(a, b)]
            phase = qc_mul(phase, ph)
            out.append(p3)
        return "".join(out), phase

    def to_tb(M_q2):
        return qc_mat_mul(PH, qc_mat_mul(qc_mat_from_q2(M_q2), P))

    pauli_of_coset = {0: ("IIII", "1", QC_ONE)}
    for bit in range(8):
        ci = 1 << bit
        p4 = pauli_expand_qc(to_tb(coset_mats_q2[ci]), 4)
        assert len(p4) == 1
        lbl, coef = next(iter(p4.items()))
        pauli_of_coset[ci] = (lbl, qc_str(coef), coef)
    for ci in range(1, 256):
        if ci not in pauli_of_coset:
            low = (ci & -ci).bit_length() - 1
            rest = ci ^ (1 << low)
            lbl1, _, c1 = pauli_of_coset[1 << low]
            lbl2, _, c2 = pauli_of_coset[rest]
            lbl3, c3 = mul_4q_pauli(lbl1, c1, lbl2, c2)
            if mul_eta[1 << low][rest] == -1:
                c3 = qc_sub(QC_ZERO, c3)
            pauli_of_coset[ci] = (lbl3, qc_str(c3), c3)

    print(f"[t={time.time()-t0:.2f}s] Setup complete", flush=True)

    p1_res = run_part1(ctx, U_exact, P, PH, plus_idx, minus_idx, pauli_of_coset, coset_mats_q2, mul_eta)
    print(f"[t={time.time()-t0:.2f}s] Part 1 complete", flush=True)

    p2_res = run_part2(ctx, U_exact, P, PH, pauli_of_coset, coset_sp, coset_mats_q2, sp_to_coset_sgn, mul_eta)
    elapsed = round(time.time() - t0, 3)

    results = {
        "runtime_seconds": elapsed,
        "part1_weil_dirac_dispersion": p1_res,
        "part2_j_group_anatomy": p2_res,
    }
    out_path = "<local-path>"
    with open(out_path, "w") as f:
        json.dump(results, f, indent=2)

    print(f"\n=== RUN 1543 COMPLETE ({elapsed:.3f}s) ===")
    print("PART 1: hatT(-r) vs hatT(r) across 240 roots:", p1_res["hatT_240_neg_signs"])
    print("  hatT(-r) vs hatT(r) by PF:", p1_res["hatT_240_neg_signs_by_PF"])
    print("  U_from_hatT_checks:", p1_res["U_from_hatT_checks"])
    print("  <U_7, U_8, U_9> order:", p1_res["A3_subgroup_order_U7_U8_U9"])
    print("  A_3 6 positive roots U_r and Pauli map:")
    for u_item, p_item in zip(p1_res["A3_U_r_12_roots_check"], p1_res["A3_pauli_tensor_map"]):
        print(f"    fcc={u_item['fcc']} U_r_sq={u_item['U_r_sq']} U_-r={u_item['U_neg_r_vs_U_r']} "
              f"pauli4q={p_item['coset_pauli_4q']} V+={p_item['i_hatT_on_Vplus']} V-={p_item['i_hatT_on_Vminus']}")
    print("  A_3 high-symmetry points:")
    for nm, hv in p1_res["A3_dispersion"]["high_symmetry_points"].items():
        print(f"    {nm:5s}: eps0={hv['eps0']:9.5f}  E+={hv['E_plus']:8.5f}  E-={hv['E_minus']:8.5f}")
    print("  A_3 generic k:", p1_res["A3_dispersion"]["generic_k"])
    print("  A_3 16x16x16 grid zeros: V+ count=", p1_res["A3_dispersion"]["grid_16x16x16_zeros_Vplus_count"],
          "V- count=", p1_res["A3_dispersion"]["grid_16x16x16_zeros_Vminus_count"])

    print("  E_8 Dirac random k_rand:")
    for tag in ("total", "gauge", "matter"):
        rr = p1_res["E8_Dirac"]["generic_k_rand"][tag]
        print(f"    {tag:6s}: D^2 scalar={rr['D_sq_is_scalar']} D^2_eigs={rr['D_sq_eigs_clustered']}")
    print("  E_8 Dirac (pi/2)*w_6:")
    for tag in ("total", "gauge", "matter"):
        rr = p1_res["E8_Dirac"]["high_symmetry_exact"]["(pi/2)*w_6"][tag]
        print(f"    {tag:6s}: D^2 scalar={rr['D_sq_is_scalar']} D^2_eigs={rr['D_sq_eigs_clustered']} D_eigs={rr['D_eigs_clustered']}")

    print("\nPART 2: <J(o)> group anatomy:")
    for key in ("G_all", "G_neutral", "G_charged"):
        gi = p2_res[key]
        print(f"  {gi['name']}: order={gi['order']} (K={gi['K_order']}, Q={gi['Q_order']}), "
              f"|Z|={gi['Z_order']} Z={gi['Z_elements']}, |[G,G]|={gi['commutator_order']}, "
              f"|G/[G,G]|={gi['abelianization_order']} ({gi['abelianization_elem_orders']}), "
              f"solvable={gi['solvable']}, <chi,chi>={gi['chi_chi_on_C16']}")
        print(f"    derived series: {[(d['from_order'], d['quotient_order'], d['quotient_elem_orders']) for d in gi['derived_series']]}")
    print("  Splitting tests:")
    for sk, sv in p2_res["splitting_tests"].items():
        print(f"    {sk}: splits={sv['splits_over_K']}, count={sv['coxeter_complement_tuples_count']}, sample={sv['sample_complement']}")
    print("  Half-block <chi, chi>:", p2_res["half_blocks_chi_chi"])
    print("  K actions on 16 TB states:")
    for kk, kv in p2_res["K_action_on_16_TB_states"].items():
        if isinstance(kv, dict):
            print(f"    {kk}: orbits={kv['orbit_count']} sizes={kv['orbit_sizes']} <chi,chi>={kv['chi_chi_on_C16']}")
    print("  K actions on 240 roots:")
    for kk, kv in p2_res["K_action_on_240_roots"].items():
        print(f"    {kk}: fixed={kv['fixed_roots_count']} flipped={kv['flipped_roots_count']} "
              f"Q0_fixed={kv['Q0_fixed_vs_total']} ZGUT0_fixed={kv['ZGUT0_fixed_vs_total']} "
              f"fixed_PF={kv['fixed_roots_stats']['PF_counts']} fixed_Q={kv['fixed_roots_stats']['Q_counts']}")


if __name__ == "__main__":
    main()

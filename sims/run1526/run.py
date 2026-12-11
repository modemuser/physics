"""Run 1526: Weil Clifford group <U_1..U_9> in SO(16), half-day involution J = U_W9^{15},
Pauli-frame evolution, and M_9 Basis B block symmetry.

Clean crystal only (tower/ and runs 1506, 1510, 1512, 1519, 1523).
Pure Python 3.9 stdlib only (int, Fraction, Q(sqrt(2)), dyadic Z[sqrt(2)], Q(sqrt(2), i)).
"""
import itertools
import json
import os
import sys
import time
from collections import Counter, defaultdict, deque
from fractions import Fraction as F

sys.path.insert(0, "<local-path>")

from tower import e8, wires
from sims.run1506.run import C10, apply_word, invert_word, xlf_to_vec10, vec10_to_xlf
from sims.run1512.run import (
    Q2_INV_SQRT2,
    Q2_ONE,
    Q2_ZERO,
    _dyadic_from_q2,
    _dyadic_mul,
    build_basis_B_and_U1_to_8,
    charpoly_int,
    charpoly_q2,
    f2_rank,
    f2_span,
    factor_cyclotomic,
    mat_add,
    mat_eye,
    mat_mul,
    mat_neg,
    mat_T,
    pair_mod2,
    q2,
    q2_add,
    q2_is_zero,
    q2_mat_det,
    q2_mat_eye,
    q2_mat_from_int,
    q2_mat_mul,
    q2_mat_neg,
    q2_mat_scale,
    q2_mat_T,
    q2_mat_trace,
    q2_neg,
    q2_str,
    q2_sub,
    q_e8,
    sp_inv,
    sp_is_eye,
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
    op_schmidt_analysis,
    permute_tensor_factors_2_4_2_to_4_4,
    qc_add,
    qc_conj,
    qc_div,
    qc_from_int,
    qc_from_q2,
    qc_is_zero,
    qc_mat_conj_T,
    qc_mat_eye,
    qc_mat_from_int,
    qc_mat_from_q2,
    qc_mat_trace,
    qc_neg,
    qc_rank,
    qc_str,
    qc_sub,
    topo_orders_for_orient,
)
from sims.run1523.run import fast_state_entanglement, q2_mat_add, qc_mat_mul, qc_mul


# ---------------------------------------------------------------------------
# Helpers for F_2^8 matrices & deterministic Schreier-Sims for O^+(8, 2)
# ---------------------------------------------------------------------------
def f2_mat_cols_from_fn(fn):
    """Build 8x8 F_2 matrix as 8 column integers (0..255) from map on e_0..e_7."""
    cols = []
    for j in range(8):
        v = [1 if i == j else 0 for i in range(8)]
        w = fn(v)
        col_int = 0
        for i in range(8):
            if w[i] % 2:
                col_int |= (1 << i)
        cols.append(col_int)
    return tuple(cols)


def f2_mat_eye():
    return tuple(1 << i for i in range(8))


def f2_mat_apply_int(cols, x_int):
    y = 0
    for j in range(8):
        if (x_int >> j) & 1:
            y ^= cols[j]
    return y


def f2_mat_mul(A_cols, B_cols):
    return tuple(f2_mat_apply_int(A_cols, b) for b in B_cols)


def f2_mat_inv(A_cols):
    """Exact inverse of an 8x8 F_2 matrix (given as 8 column ints)."""
    # Build rows aug = [A | I]
    rows = []
    for r in range(8):
        a_row = 0
        for c in range(8):
            if (A_cols[c] >> r) & 1:
                a_row |= (1 << c)
        rows.append((a_row, 1 << r))
    # Gauss-Jordan
    for col in range(8):
        piv = next(r for r in range(col, 8) if (rows[r][0] >> col) & 1)
        rows[col], rows[piv] = rows[piv], rows[col]
        pa, pb = rows[col]
        for r in range(8):
            if r != col and ((rows[r][0] >> col) & 1):
                ra, rb = rows[r]
                rows[r] = (ra ^ pa, rb ^ pb)
    # Inverse columns: row r of A^{-1} is rows[r][1]
    inv_cols = []
    for c in range(8):
        col_int = 0
        for r in range(8):
            if (rows[r][1] >> c) & 1:
                col_int |= (1 << r)
        inv_cols.append(col_int)
    return tuple(inv_cols)


def f2_mat_to_rows(cols):
    return [[(cols[c] >> r) & 1 for c in range(8)] for r in range(8)]


def schreier_sims_gl8_f2(gens_cols):
    """Deterministic Schreier-Sims for a subgroup of GL(8, F_2) represented by 8-bit column tuples."""
    base = [1 << i for i in range(8)]
    I8 = f2_mat_eye()

    # Maintain at each level k: generators S[k], orbit dict T[k]: point -> transversal g (mapping base[k] -> point)
    # Build iteratively with Sims' sifting
    S = [list(gens_cols) for _ in range(8)]
    T = [{} for _ in range(8)]

    T_inv = [{} for _ in range(8)]

    def build_orbit(k):
        orb = {base[k]: I8}
        orb_inv = {base[k]: I8}
        q = deque([base[k]])
        gens_k = S[k] + [f2_mat_inv(g) for g in S[k]]
        while q:
            pt = q.popleft()
            g_pt = orb[pt]
            for g in gens_k:
                nxt = f2_mat_apply_int(g, pt)
                if nxt not in orb:
                    m = f2_mat_mul(g, g_pt)
                    orb[nxt] = m
                    orb_inv[nxt] = f2_mat_inv(m)
                    q.append(nxt)
        T[k] = orb
        T_inv[k] = orb_inv

    def sift(g):
        cur = g
        for k in range(8):
            pt = f2_mat_apply_int(cur, base[k])
            if pt not in T[k]:
                return k, cur
            cur = f2_mat_mul(T_inv[k][pt], cur)
        return 8, cur

    # Start with level 0..7 initial orbits, then process Schreier generators bottom-up
    for k in range(8):
        if k > 0:
            S[k] = [g for g in S[k] if all(f2_mat_apply_int(g, base[j]) == base[j] for j in range(k))]
        S[k] = list(dict.fromkeys(g for g in S[k] if g != I8))
        build_orbit(k)

    # Bottom-up Schreier-Sims completion
    k = 7
    while k >= 0:
        added = False
        pts = list(T[k].keys())
        gens_k = list(S[k])
        for pt in pts:
            u = T[k][pt]
            for s in gens_k:
                su = f2_mat_mul(s, u)
                img = f2_mat_apply_int(su, base[k])
                sch = f2_mat_mul(T_inv[k][img], su)
                if sch != I8:
                    lvl, rem = sift(sch)
                    if rem != I8:
                        for j in range(k + 1, lvl + 1):
                            if rem not in S[j]:
                                S[j].append(rem)
                                build_orbit(j)
                        if lvl <= k:
                            if rem not in S[lvl]:
                                S[lvl].append(rem)
                                build_orbit(lvl)
                        added = True
                        k = lvl
                        break
            if added:
                break
        if not added:
            k -= 1

    order = 1
    orbit_sizes = []
    for k in range(8):
        orbit_sizes.append(len(T[k]))
        order *= len(T[k])
    return order, orbit_sizes, sift


def schreier_sims_check_member(sift_fn, g_cols):
    _, rem = sift_fn(g_cols)
    return rem == f2_mat_eye()


# ---------------------------------------------------------------------------
# Pauli / Clifford helpers
# ---------------------------------------------------------------------------
def build_pauli_1q():
    I2 = qc_mat_eye(2)
    X2 = [[QC_ZERO, QC_ONE], [QC_ONE, QC_ZERO]]
    Y2 = [[QC_ZERO, qc_neg(QC_I)], [QC_I, QC_ZERO]]
    Z2 = [[QC_ONE, QC_ZERO], [QC_ZERO, qc_neg(QC_ONE)]]
    return {"I": I2, "X": X2, "Y": Y2, "Z": Z2}


def kron_qc(A, B):
    rA, cA = len(A), len(A[0])
    rB, cB = len(B), len(B[0])
    out = [[QC_ZERO] * (cA * cB) for _ in range(rA * rB)]
    for i1 in range(rA):
        for j1 in range(cA):
            a = A[i1][j1]
            if qc_is_zero(a):
                continue
            for i2 in range(rB):
                for j2 in range(cB):
                    out[i1 * rB + i2][j1 * cB + j2] = qc_mul(a, B[i2][j2])
    return out


_PAULI_SPARSE_CACHE = {}


def _get_pauli_sparse(n_qubits):
    if n_qubits not in _PAULI_SPARSE_CACHE:
        p1 = build_pauli_1q()
        dim = 1 << n_qubits
        entries = []
        for lbls in itertools.product(("I", "X", "Y", "Z"), repeat=n_qubits):
            P_mat = p1[lbls[0]]
            for lbl in lbls[1:]:
                P_mat = kron_qc(P_mat, p1[lbl])
            nz = []
            for j in range(dim):
                for i in range(dim):
                    if not qc_is_zero(P_mat[j][i]):
                        nz.append((i, j, P_mat[j][i]))
            entries.append(("".join(lbls), tuple(nz)))
        _PAULI_SPARSE_CACHE[n_qubits] = tuple(entries)
    return _PAULI_SPARSE_CACHE[n_qubits]


def pauli_expand_qc(M, n_qubits):
    """Expand a 2^n x 2^n matrix M over Q(sqrt(2), i) in the n-qubit Pauli basis."""
    dim = 1 << n_qubits
    inv_dim = (F(1, dim), F(0), F(0), F(0))
    terms = {}
    for lbl, nz in _get_pauli_sparse(n_qubits):
        tr = QC_ZERO
        for i, j, pji in nz:
            mij = M[i][j]
            if not qc_is_zero(mij):
                tr = qc_add(tr, qc_mul(mij, pji))
        coeff = qc_mul(inv_dim, tr)
        if not qc_is_zero(coeff):
            terms[lbl] = coeff
    return terms


def coset_to_int(c):
    val = 0
    for i in range(8):
        if c[i]:
            val |= (1 << i)
    return val


def int_to_coset(x):
    return tuple((x >> i) & 1 for i in range(8))


def main():
    t0 = time.time()
    os.makedirs("<local-path>", exist_ok=True)

    # Build Basis B, U_1..U_9, and Tensor Basis (|+> (+) |->) tensor C^4_{D_5} tensor C^2_{A_3}
    ctx = build_basis_B_and_U1_to_8()
    U_exact = build_U1_to_U9(ctx)
    P, PH, plus_idx, minus_idx = build_tensor_basis_D5_x_A3(ctx, U_exact)

    cosets = ctx["cosets"]
    rho_B_q_coset = ctx["rho_B_q_coset"]
    rho_B_q_root = ctx["rho_B_q_root"]
    c_PF = ctx["c_PF"]
    c_UP1 = ctx["c_UP1"]
    L_q = ctx["L_q"]
    M_q = ctx["M_q"]

    # Map coset -> Basis B matrix (Q2 and dyadic)
    coset_mats_int = {c: sp_to_mat(rho_B_q_coset[c]) for c in cosets}
    coset_mats_q2 = {c: q2_mat_from_int(M) for c, M in coset_mats_int.items()}
    coset_key_map = {}
    for c in cosets:
        M = coset_mats_q2[c]
        k_pos = tuple(x for row in M for x in row)
        M_neg = q2_mat_neg(M)
        k_neg = tuple(x for row in M_neg for x in row)
        coset_key_map[k_pos] = (1, c)
        coset_key_map[k_neg] = (-1, c)

    def identify_in_2_1_8(M_q2):
        k = tuple(x for row in M_q2 for x in row)
        return coset_key_map.get(k, None)

    def to_tb(M_q2):
        return qc_mat_mul(PH, qc_mat_mul(qc_mat_from_q2(M_q2), P))

    U_dy = [_dyadic_from_q2(M) for M in U_exact]
    bip_orient = (0, 1, 0, 0, 1, 0, 1, 0)
    hub_orient = (0, 0, 1, 1, 1, 1, 1, 1)
    ord_bip = topo_orders_for_orient(bip_orient)
    ord_hub = topo_orders_for_orient(hub_orient)

    UF9_dy = eval_U_word_dyadic(U_dy, (3, 2, 5, 7, 9))
    UG9_dy = eval_U_word_dyadic(U_dy, (1, 4, 6, 8))
    UF9 = dyadic_to_q2_mat(UF9_dy)
    UG9 = dyadic_to_q2_mat(UG9_dy)
    UW9_bip_dy = eval_U_word_dyadic(U_dy, ord_bip)
    UW9_hub_dy = eval_U_word_dyadic(U_dy, ord_hub)
    UW9_bip = dyadic_to_q2_mat(UW9_bip_dy)
    UW9_hub = dyadic_to_q2_mat(UW9_hub_dy)

    J_dy = dyadic_pow(UW9_bip_dy, 15)
    J_hub_dy = dyadic_pow(UW9_hub_dy, 15)
    J = dyadic_to_q2_mat(J_dy)
    J_hub = dyadic_to_q2_mat(J_hub_dy)
    J_tb = to_tb(J)
    J_hub_tb = to_tb(J_hub)

    print(f"[t={time.time()-t0:.2f}s] Built U_1..U_9, J, and J_hub", flush=True)

    # =======================================================================
    # PART 1: Anatomy of half-day involution J = U_W9(bip)^{15} and J_hub
    # =======================================================================
    I16_q2 = q2_mat_eye(16)
    assert q2_mat_mul(J, J) == I16_q2
    assert q2_mat_T(J) == J
    assert q2_mat_det(J) == Q2_ONE
    assert q2_mat_trace(J) == Q2_ZERO

    assert q2_mat_mul(J_hub, J_hub) == I16_q2
    assert q2_mat_T(J_hub) == J_hub
    assert q2_mat_det(J_hub) == Q2_ONE
    assert q2_mat_trace(J_hub) == Q2_ZERO

    J_in_2_1_8 = identify_in_2_1_8(J)
    J_hub_in_2_1_8 = identify_in_2_1_8(J_hub)
    assert J_in_2_1_8 is None and J_hub_in_2_1_8 is None

    # Compute exact conjugation action on 2^{1+8}_+ / {+-I} = F_2^8
    def conj_action_on_f2_8(M_q2):
        M_inv = q2_mat_T(M_q2)
        simple_imgs = []
        simple_signs = []
        for i in range(8):
            c_i = tuple(1 if k == i else 0 for k in range(8))
            conj_i = q2_mat_mul(M_q2, q2_mat_mul(coset_mats_q2[c_i], M_inv))
            res = identify_in_2_1_8(conj_i)
            assert res is not None, f"Operator does not normalize 2^(1+8)_+ on e_{i}"
            sgn, c_out = res
            simple_signs.append(sgn)
            simple_imgs.append(coset_to_int(c_out))
        cols = tuple(simple_imgs)
        # Verify on ALL 256 cosets!
        for c in cosets:
            conj_c = q2_mat_mul(M_q2, q2_mat_mul(coset_mats_q2[c], M_inv))
            res = identify_in_2_1_8(conj_c)
            assert res is not None
            assert res[1] == int_to_coset(f2_mat_apply_int(cols, coset_to_int(c)))
        return cols, simple_signs

    w_J_cols, w_J_signs = conj_action_on_f2_8(J)
    w_J_hub_cols, w_J_hub_signs = conj_action_on_f2_8(J_hub)
    assert f2_mat_mul(w_J_cols, w_J_cols) == f2_mat_eye()
    assert f2_mat_mul(w_J_hub_cols, w_J_hub_cols) == f2_mat_eye()
    assert w_J_cols != f2_mat_eye() and w_J_hub_cols != f2_mat_eye()

    # Classical W_9^{15} on E8, E8 mod 2, and (x, L, f)
    S8_e8 = [e8.mat_of(lambda v, j=j: e8.mirror_node(j, v)) for j in range(8)]
    S_TH_e8 = e8.mat_of(lambda v: e8.mirror_root(e8.THETA, v))
    S9_e8 = S8_e8 + [S_TH_e8]

    def e8_mat_of_order(order_1based):
        M = mat_eye(8)
        for j in order_1based:
            M = mat_mul(S9_e8[j - 1], M)
        return M

    W9_bip_E8 = e8_mat_of_order(ord_bip)
    W9_hub_E8 = e8_mat_of_order(ord_hub)

    def mat_pow_int(M, k):
        res = mat_eye(len(M))
        for _ in range(k):
            res = mat_mul(res, M)
        return res

    W9_bip_E8_15 = mat_pow_int(W9_bip_E8, 15)
    W9_hub_E8_15 = mat_pow_int(W9_hub_E8, 15)
    assert mat_pow_int(W9_bip_E8_15, 2) == mat_eye(8)
    assert mat_pow_int(W9_hub_E8_15, 2) == mat_eye(8)

    # Verify W9_bip_E8_15 mod 2 == w_J, and W9_hub_E8_15 mod 2 == w_J_hub!
    W9_bip_E8_15_mod2 = tuple(sum(((W9_bip_E8_15[i][j] % 2) << i) for i in range(8)) for j in range(8))
    W9_hub_E8_15_mod2 = tuple(sum(((W9_hub_E8_15[i][j] % 2) << i) for i in range(8)) for j in range(8))
    assert W9_bip_E8_15_mod2 == w_J_cols
    assert W9_hub_E8_15_mod2 == w_J_hub_cols

    # Analyze W9_bip_E8_15 in W(E8): charpoly, fixed/-1 dims, roots in -1 eigenspace!
    def analyze_e8_involution(M_e8):
        cp = charpoly_int(M_e8)
        # Count +1 and -1 eigenspaces
        # (M - I) v = 0, (M + I) v = 0 -> trace = (+1)*d_+ + (-1)*d_-
        tr = sum(M_e8[i][i] for i in range(8))
        d_plus = (8 + tr) // 2
        d_minus = (8 - tr) // 2
        # Check which E8 roots r have M_e8(r) = -r and which have M_e8(r) = +r
        neg_roots = [r for r in e8.ROOTS if tuple(sum(M_e8[i][k] * r[k] for k in range(8)) for i in range(8)) == e8.neg(r)]
        pos_roots = [r for r in e8.ROOTS if tuple(sum(M_e8[i][k] * r[k] for k in range(8)) for i in range(8)) == r]
        # Can we express M_e8 as product of orthogonal root reflections (or -I * product)?
        # Find mutually orthogonal roots in neg_roots
        orth_neg = []
        for r in neg_roots:
            if e8.neg(r) in orth_neg:
                continue
            if all(e8.pair(r, x) == 0 for x in orth_neg):
                orth_neg.append(r)
        orth_pos = []
        for r in pos_roots:
            if e8.neg(r) in orth_pos:
                continue
            if all(e8.pair(r, x) == 0 for x in orth_pos):
                orth_pos.append(r)
        # Check if prod_{r in orth_neg} s_r == M_e8
        prod_neg = mat_eye(8)
        for r in orth_neg:
            prod_neg = mat_mul(e8.mat_of(lambda v, rr=r: e8.mirror_root(rr, v)), prod_neg)
        prod_pos_neg = mat_neg(mat_eye(8))
        for r in orth_pos:
            prod_pos_neg = mat_mul(e8.mat_of(lambda v, rr=r: e8.mirror_root(rr, v)), prod_pos_neg)
        return {
            "matrix": M_e8,
            "trace": tr,
            "dim_plus1": d_plus,
            "dim_minus1": d_minus,
            "charpoly": cp,
            "negated_roots_count": len(neg_roots),
            "fixed_roots_count": len(pos_roots),
            "orth_neg_roots": [list(r) for r in orth_neg],
            "matches_prod_of_orth_neg_reflections": (prod_neg == M_e8),
            "orth_pos_roots": [list(r) for r in orth_pos],
            "matches_neg_prod_of_orth_pos_reflections": (prod_pos_neg == M_e8),
        }

    e8_inv_bip = analyze_e8_involution(W9_bip_E8_15)
    e8_inv_hub = analyze_e8_involution(W9_hub_E8_15)

    # Exact affine action of W_9^{15} on (x, L, f) via C10 (nodes 0..8)
    def affine_xlf_action(order_1based, steps):
        word_step = [(j - 1, 1) for j in order_1based]
        word_k = word_step * steps
        # Compute affine image of (x=0, L=0, f=0), (x=0, L=1, f=0), (x=0, L=0, f=1), and x = node(i)
        v_origin, _ = apply_word(C10, word_k, xlf_to_vec10((0,) * 8, 0, 0), 1)
        assert v_origin == (0,) * 10  # linear on vec10!
        # Compute L=1, f=0 and L=0, f=1
        v_L1, _ = apply_word(C10, word_k, xlf_to_vec10((0,) * 8, 1, 0), 1)
        v_f1, _ = apply_word(C10, word_k, xlf_to_vec10((0,) * 8, 0, 1), 1)
        xlf_L1 = vec10_to_xlf(v_L1)
        xlf_f1 = vec10_to_xlf(v_f1)
        # Check on x = node(i) at L=0, f=0:
        x_imgs = []
        for i in range(8):
            vi, _ = apply_word(C10, word_k, xlf_to_vec10(e8.node(i), 0, 0), 1)
            xi, Li, fi = vec10_to_xlf(vi)
            assert Li == 0
            x_imgs.append({"node": i + 1, "x_img": list(xi), "f_shift": fi})
        return {
            "L1_f0_to_xlf": {"x": list(xlf_L1[0]), "L": xlf_L1[1], "f": xlf_L1[2]},
            "L0_f1_to_xlf": {"x": list(xlf_f1[0]), "L": xlf_f1[1], "f": xlf_f1[2]},
            "x_basis_images_at_L0_f0": x_imgs,
        }

    xlf_bip_15 = affine_xlf_action(ord_bip, 15)
    xlf_bip_30 = affine_xlf_action(ord_bip, 30)
    xlf_hub_15 = affine_xlf_action(ord_hub, 15)
    xlf_hub_30 = affine_xlf_action(ord_hub, 30)

    # Tensor-basis decomposition of J and J_hub
    # Recall TB index: idx = 8*pf + 2*a + b = 8*pf + 4*a0 + 2*a1 + b (4 qubits: q0=PF, q1=D5_0, q2=D5_1, q3=A3)
    def analyze_involution_tb(M_tb, name):
        op_ranks = {
            "PFD5_vs_A3": op_schmidt_analysis(M_tb, 8, 2, f"{name} (PF,D5)|A3")["op_schmidt_rank"],
            "D5_vs_PFA3": op_schmidt_analysis(permute_tensor_factors_2_4_2_to_4_4(M_tb), 4, 4, f"{name} D5|(PF,A3)")["op_schmidt_rank"],
            "PF_vs_D5A3": op_schmidt_analysis(M_tb, 2, 8, f"{name} PF|(D5,A3)")["op_schmidt_rank"],
        }
        # Extract 8x8 blocks V_+ and V_-
        Vpp = [row[:8] for row in M_tb[:8]]
        Vpm = [row[8:] for row in M_tb[:8]]
        Vmp = [row[:8] for row in M_tb[8:]]
        Vmm = [row[8:] for row in M_tb[8:]]
        preserves_PF = all(qc_is_zero(x) for r in Vpm for x in r) and all(qc_is_zero(x) for r in Vmp for x in r)
        # Decompose M_tb in 4-qubit Pauli basis: (q0=PF, q1=D5_0, q2=D5_1, q3=A3)
        pauli_4q = {k: qc_str(v) for k, v in pauli_expand_qc(M_tb, 4).items()}
        # Also decompose Vpp (and Vmm) in 3-qubit Pauli basis (D5_0, D5_1, A3):
        pauli_Vpp = {k: qc_str(v) for k, v in pauli_expand_qc(Vpp, 3).items()} if preserves_PF else None
        pauli_Vmm = {k: qc_str(v) for k, v in pauli_expand_qc(Vmm, 3).items()} if preserves_PF else None

        # Explicit Schmidt / controlled-Pauli decomposition across D5 | A3 on Vpp (and Vmm if different):
        # Write M8 = sum_{P in {I,X,Y,Z}} A_P tensor P_{A3}
        p1 = build_pauli_1q()
        def factor_8x8_D5_A3(M8):
            A_by_P = {}
            half = (F(1, 2), F(0), F(0), F(0))
            for p_name, P_mat in p1.items():
                A_mat = [[QC_ZERO] * 4 for _ in range(4)]
                for a1 in range(4):
                    for a2 in range(4):
                        tr = QC_ZERO
                        for b1 in range(2):
                            for b2 in range(2):
                                tr = qc_add(tr, qc_mul(M8[2 * a1 + b1][2 * a2 + b2], P_mat[b2][b1]))
                        A_mat[a1][a2] = qc_mul(half, tr)
                if any(not qc_is_zero(x) for row in A_mat for x in row):
                    A_by_P[p_name] = [[qc_str(x) for x in row] for row in A_mat]
            return A_by_P

        # Explicit action on all 16 TB product states |pf, a0, a1, b>
        prod_images = []
        for j in range(16):
            col = [M_tb[i][j] for i in range(16)]
            # Factor col as (pf_vec) tensor (d5_vec) tensor (a3_vec) if product state!
            nz = [(i, qc_str(col[i])) for i in range(16) if not qc_is_zero(col[i])]
            s_pfd5_a3 = fast_state_entanglement(col, 8, 2)["rank"]
            s_pf_d5a3 = fast_state_entanglement(col, 2, 8)["rank"]
            prod_images.append({
                "in_idx": j,
                "in_pf_a_b": [j >> 3, (j >> 1) & 3, j & 1],
                "rank_PFD5_A3": s_pfd5_a3,
                "rank_PF_D5A3": s_pf_d5a3,
                "nonzero_terms": [{"out_pf_a_b": [i >> 3, (i >> 1) & 3, i & 1], "amp": amp} for i, amp in nz],
            })

        return {
            "op_ranks": op_ranks,
            "preserves_PF": preserves_PF,
            "Vplus_eq_Vminus": (Vpp == Vmm),
            "Vplus_eq_neg_Vminus": (Vpp == [[qc_neg(x) for x in r] for r in Vmm]),
            "pauli_4q_PF_D50_D51_A3": pauli_4q,
            "pauli_3q_Vplus": pauli_Vpp,
            "pauli_3q_Vminus": pauli_Vmm,
            "D5_x_A3_expansion_Vplus": factor_8x8_D5_A3(Vpp) if preserves_PF else None,
            "D5_x_A3_expansion_Vminus": factor_8x8_D5_A3(Vmm) if preserves_PF else None,
            "all_16_product_state_images": prod_images,
        }

    J_tb_info = analyze_involution_tb(J_tb, "J_bip")
    J_hub_tb_info = analyze_involution_tb(J_hub_tb, "J_hub")

    print(f"[t={time.time()-t0:.2f}s] Finished Part 1 (J & J_hub anatomy)", flush=True)

    # =======================================================================
    # PART 2: Exact finite groups G_E8 = <U_1..U_8> and G_E9 = <U_1..U_9>
    # =======================================================================
    # 2a. Check U_9 vs U_7 and U_7^{-1} on V_+ and V_-!
    U7_tb = to_tb(U_exact[6])
    U9_tb = to_tb(U_exact[8])
    def get_blocks_8(M_tb):
        return [row[:8] for row in M_tb[:8]], [row[8:] for row in M_tb[8:]]

    U7_pp, U7_mm = get_blocks_8(U7_tb)
    U9_pp, U9_mm = get_blocks_8(U9_tb)
    U7_pp_inv = qc_mat_conj_T(U7_pp)
    U7_mm_inv = qc_mat_conj_T(U7_mm)
    neg = lambda M: [[qc_neg(x) for x in r] for r in M]

    u9_vs_u7 = {
        "Vplus_U9_eq_U7": (U9_pp == U7_pp),
        "Vplus_U9_eq_neg_U7": (U9_pp == neg(U7_pp)),
        "Vplus_U9_eq_U7_inv": (U9_pp == U7_pp_inv),
        "Vplus_U9_eq_neg_U7_inv": (U9_pp == neg(U7_pp_inv)),
        "Vminus_U9_eq_U7": (U9_mm == U7_mm),
        "Vminus_U9_eq_neg_U7": (U9_mm == neg(U7_mm)),
        "Vminus_U9_eq_U7_inv": (U9_mm == U7_mm_inv),
        "Vminus_U9_eq_neg_U7_inv": (U9_mm == neg(U7_mm_inv)),
    }

    # 2b. Verify <U_1^2, ..., U_8^2> generates ALL 512 elements of 2^{1+8}_+!
    U_sq_sp = []
    for j in range(8):
        Uj_sq = q2_mat_mul(U_exact[j], U_exact[j])
        res = identify_in_2_1_8(Uj_sq)
        assert res is not None
        sgn, c_j = res
        p_sp, s_sp = rho_B_q_coset[c_j]
        U_sq_sp.append((p_sp, tuple(sgn * x for x in s_sp)))

    I16_sp = (tuple(range(16)), (1,) * 16)
    seen_2_1_8 = {I16_sp}
    q_218 = deque([I16_sp])
    while q_218:
        cur = q_218.popleft()
        for g in U_sq_sp:
            nxt = sp_mul(g, cur)
            if nxt not in seen_2_1_8:
                seen_2_1_8.add(nxt)
                q_218.append(nxt)
    assert len(seen_2_1_8) == 512

    # 2c. Verify commutant of 2^{1+8}_+ in M_16(Q(sqrt(2))) is 1-dimensional (Schur's lemma check)
    # Build simple coset matrices e_0..e_7 as 16x16 integer matrices and check commutant dim
    from sims.run1512.run import commutant_dim_and_basis_q2
    gen_2_1_8_q2 = [coset_mats_q2[tuple(1 if k == i else 0 for k in range(8))] for i in range(8)]
    comm_dim_218, _ = commutant_dim_and_basis_q2(gen_2_1_8_q2)
    assert comm_dim_218 == 1

    # 2d. Compute exact F_2^8 action of U_1..U_9 and run Schreier-Sims for <s_1..s_8> and <s_1..s_9>
    U_f2_cols = []
    for j in range(9):
        cols_j, _ = conj_action_on_f2_8(U_exact[j])
        # Verify matches s_j mod 2 (or s_THETA mod 2 for j=8)
        S_e8_j = S9_e8[j]
        S_e8_j_mod2 = tuple(sum(((S_e8_j[r][c] % 2) << r) for r in range(8)) for c in range(8))
        assert cols_j == S_e8_j_mod2
        U_f2_cols.append(cols_j)

    order_E8_mod2, orb_E8_mod2, sift_E8 = schreier_sims_gl8_f2(U_f2_cols[:8])
    assert schreier_sims_check_member(sift_E8, U_f2_cols[8])
    order_E9_mod2, orb_E9_mod2 = order_E8_mod2, orb_E8_mod2
    assert order_E8_mod2 == 348364800

    # 2e. Direct membership test of U_9 in G_E8 via U_THETA = U_w * U_1 * U_w^{-1}
    # BFS on e8.ROOTS to find shortest word w in {0..7} sending e8.node(0) -> e8.THETA
    p_root = {e8.node(0): []}
    q_r = deque([e8.node(0)])
    while q_r:
        cur = q_r.popleft()
        if cur == e8.THETA:
            break
        for j in range(8):
            nxt = e8.mirror_node(j, cur)
            if nxt not in p_root:
                p_root[nxt] = p_root[cur] + [j]
                q_r.append(nxt)
    w_to_theta = p_root[e8.THETA]  # evaluation order: apply w_to_theta[0] first, ..., w_to_theta[-1] last

    U_w_dy = _dyadic_from_q2(I16_q2)
    for j in w_to_theta:
        U_w_dy = _dyadic_mul(U_dy[j], U_w_dy)
    U_w = dyadic_to_q2_mat(U_w_dy)
    U_THETA = q2_mat_mul(U_w, q2_mat_mul(U_exact[0], q2_mat_T(U_w)))

    # Verify U_THETA induces s_THETA on F_2^8
    cols_UTH, _ = conj_action_on_f2_8(U_THETA)
    assert cols_UTH == U_f2_cols[8]

    # Compute exact ratio R = U_9 * U_THETA^{-1}
    R_mat = q2_mat_mul(U_exact[8], q2_mat_T(U_THETA))
    cols_R, signs_R = conj_action_on_f2_8(R_mat)
    assert cols_R == f2_mat_eye()

    R_in_2_1_8 = identify_in_2_1_8(R_mat)
    assert R_in_2_1_8 is not None
    R_sign, R_coset = R_in_2_1_8

    # Check if R_coset is c_PF, c_THETA, or something else!
    # Also find the explicit product of U_j^2 generating R!
    # Express R_coset as sum of simple roots mod 2 -> explicit word in U_j^2!
    G_E8_order = 512 * order_E8_mod2
    G_E9_order = 512 * order_E9_mod2

    print(f"[t={time.time()-t0:.2f}s] Finished Part 2: |O+(8,2)|={order_E8_mod2}, R={R_sign:+d}*g_q({R_coset}), |G_E8|=|G_E9|={G_E8_order}", flush=True)

    # =======================================================================
    # PART 3: Pauli-frame evolution under U_W9(bip)^k and M_9 block structure
    # =======================================================================
    # Identify all 16 Basis B diagonal cosets (span(L_q)) and all 16 TB diagonal cosets
    I16_int = mat_eye(16)
    basisB_diag_cosets = set()
    tb_diag_cosets = set()
    for c in cosets:
        M_b = coset_mats_int[c]
        if all(M_b[i][j] == 0 for i in range(16) for j in range(16) if i != j):
            basisB_diag_cosets.add(c)
        M_tb = to_tb(coset_mats_q2[c])
        if all(qc_is_zero(M_tb[i][j]) for i in range(16) for j in range(16) if i != j):
            tb_diag_cosets.add(c)
    assert len(basisB_diag_cosets) == 16 and len(tb_diag_cosets) == 16

    # Verify basisB_diag_cosets == span(L_q)
    assert basisB_diag_cosets == set(f2_span(L_q))

    # Track the 4 Basis A parities + 4 Basis B L_q parities under O(k) = U_W9(bip)^k * O * U_W9(bip)^{-k}
    tracked_cosets = {
        "P_F": c_PF,
        "UP1": c_UP1,
        "weak_a2": tuple(1 if i == 1 else 0 for i in range(8)),
        "a7": tuple(1 if i == 6 else 0 for i in range(8)),
        "Lq_0_PF": L_q[0],
        "Lq_1_UP1": L_q[1],
        "Lq_2": L_q[2],
        "Lq_3": L_q[3],
    }

    def q2_mat_conj_sp(U, sp):
        """Compute U * M_sp * U^T where M_sp |e_j> = signs[j] |e_{perm[j]}>."""
        perm, signs = sp
        # First A = U * M_sp: A[i][j] = signs[j] * U[i][perm[j]]
        A = [[U[i][perm[j]] if signs[j] == 1 else q2_neg(U[i][perm[j]]) for j in range(16)] for i in range(16)]
        return q2_mat_mul(A, q2_mat_T(U))

    def q2_sp_commutes(sp, M_q2):
        """Return +1 if M_sp * M_q2 == M_q2 * M_sp, -1 if anticommutes, 0 otherwise."""
        perm, signs = sp
        # (M_sp * M_q2)[perm[i]][j] = signs[i] * M_q2[i][j]
        # (M_q2 * M_sp)[r][j] = signs[j] * M_q2[r][perm[j]]
        comm = True
        anti = True
        for i in range(16):
            pi = perm[i]
            si = signs[i]
            for j in range(16):
                lhs = M_q2[i][j] if si == 1 else q2_neg(M_q2[i][j])
                pj = perm[j]
                sj = signs[j]
                rhs = M_q2[pi][pj] if sj == 1 else q2_neg(M_q2[pi][pj])
                if lhs != rhs:
                    comm = False
                if lhs != q2_neg(rhs):
                    anti = False
                if not comm and not anti:
                    return 0
        return 1 if comm else (-1 if anti else 0)

    # Precompute powers UW9_bip^k for k = 0..30
    UW9_pows = [I16_q2]
    for k in range(1, 31):
        UW9_pows.append(dyadic_to_q2_mat(dyadic_pow(UW9_bip_dy, k)))

    d5_span_set = set(f2_span([e8.node(i) for i in range(5)]))
    a3_span_set = set(f2_span([e8.node(6), e8.node(7), e8.THETA]))

    coset_traj = []
    for k in range(31):
        Uk = UW9_pows[k]
        row_k = {"k": k}
        for name, c0 in tracked_cosets.items():
            Ok = q2_mat_conj_sp(Uk, rho_B_q_coset[c0])
            res = identify_in_2_1_8(Ok)
            assert res is not None
            sgn, ck = res
            row_k[name] = {
                "sign": sgn,
                "coset": list(ck),
                "commutes_PF": (pair_mod2(ck, c_PF) == 0),
                "diag_BasisB": (ck in basisB_diag_cosets),
                "diag_TB": (ck in tb_diag_cosets),
                "returned_coset": (ck == c0),
                "returned_exact": (ck == c0 and sgn == 1),
            }
        coset_traj.append(row_k)

    # Track all 240 root operators hat{T}_r under U_W9(bip)^k (k = 0..30)
    root_mats_q2 = {r: q2_mat_from_int(sp_to_mat(rho_B_q_root[r])) for r in e8.ROOTS}
    root_by_tuple = {r: idx for idx, r in enumerate(e8.ROOTS)}

    # Build exact 1-step signed map on all 240 roots r -> (sign_1, W9_bip_E8(r))
    step1_root_img = []
    step1_root_sgn = []
    for r in e8.ROOTS:
        sr = tuple(sum(W9_bip_E8[i][j] * r[j] for j in range(8)) for i in range(8))
        sr_idx = root_by_tuple[sr]
        lhs = q2_mat_conj_sp(UW9_bip, rho_B_q_root[r])
        M_sr = root_mats_q2[sr]
        if lhs == M_sr:
            sgn = 1
        elif lhs == q2_mat_neg(M_sr):
            sgn = -1
        else:
            raise AssertionError("U_W9(bip) did not map hat{T}_r to +- hat{T}_{W9(r)}")
        step1_root_img.append(sr_idx)
        step1_root_sgn.append(sgn)

    # Iterate k = 0..30 on all 240 roots
    root_traj_summary = []
    cur_idx = list(range(240))
    cur_sgn = [1] * 240
    for k in range(31):
        if k > 0:
            nxt_idx = [step1_root_img[cur_idx[i]] for i in range(240)]
            nxt_sgn = [cur_sgn[i] * step1_root_sgn[cur_idx[i]] for i in range(240)]
            cur_idx, cur_sgn = nxt_idx, nxt_sgn
        comm_pf = 0
        in_d5 = 0
        in_a3 = 0
        fixed_root = 0
        fixed_signed = 0
        negated_root = 0
        coset_fixed = 0
        for i in range(240):
            r0 = e8.ROOTS[i]
            rk = e8.ROOTS[cur_idx[i]]
            c0 = tuple(x % 2 for x in r0)
            ck = tuple(x % 2 for x in rk)
            if pair_mod2(ck, c_PF) == 0:
                comm_pf += 1
            if ck in d5_span_set:
                in_d5 += 1
            if ck in a3_span_set:
                in_a3 += 1
            if cur_idx[i] == i:
                fixed_root += 1
                if cur_sgn[i] == 1:
                    fixed_signed += 1
            if rk == e8.neg(r0):
                negated_root += 1
            if ck == c0:
                coset_fixed += 1
        root_traj_summary.append({
            "k": k,
            "commutes_PF": comm_pf,
            "coset_in_D5": in_d5,
            "coset_in_A3": in_a3,
            "fixed_root": fixed_root,
            "fixed_root_plus1": fixed_signed,
            "negated_root": negated_root,
            "coset_fixed": coset_fixed,
        })

    # Track the 16 Pauli operators of C^4_{D5} (I tensor P_D5 tensor I) and 4 of C^2_{A3} (I tensor I tensor P_A3),
    # plus the 8 single-qubit Pauli generators (Z_PF, X_PF, Z_D0, X_D0, Z_D1, X_D1, Z_A3, X_A3) in TB!
    p1 = build_pauli_1q()
    def make_4q_pauli(l0, l1, l2, l3):
        return kron_qc(kron_qc(p1[l0], p1[l1]), kron_qc(p1[l2], p1[l3]))

    def classify_tb_pauli(M_tb):
        terms = pauli_expand_qc(M_tb, 4)
        comm_pf = all(lbl[0] in ("I", "Z") for lbl in terms)
        is_single = (len(terms) == 1)
        single_str = None
        if is_single:
            lbl, c = next(iter(terms.items()))
            single_str = f"({qc_str(c)})*{lbl}"
        all_diag = all(all(ch in ("I", "Z") for ch in lbl) for lbl in terms)
        pure_d5 = all(lbl[0] == "I" and lbl[3] == "I" for lbl in terms)
        pure_a3 = all(lbl[0] == "I" and lbl[1] == "I" and lbl[2] == "I" for lbl in terms)
        return {
            "comm_PF": comm_pf,
            "is_diagonal_TB": all_diag,
            "pure_D5": pure_d5,
            "pure_A3": pure_a3,
            "is_single_4q_pauli": is_single,
            "single_term": single_str,
            "num_pauli_terms": len(terms),
        }

    # Check all 15 non-identity D5 Paulis and 3 non-identity A3 Paulis across k=0..30!
    d5_paulis = [
        (f"I_{p1n}_{p2n}_I", make_4q_pauli("I", p1n, p2n, "I"))
        for p1n in ("I", "X", "Y", "Z") for p2n in ("I", "X", "Y", "Z")
        if not (p1n == "I" and p2n == "I")
    ]
    a3_paulis = [
        (f"I_I_I_{p3n}", make_4q_pauli("I", "I", "I", p3n))
        for p3n in ("X", "Y", "Z")
    ]
    gen_8_paulis = [
        ("Z_PF (ZIII)", make_4q_pauli("Z", "I", "I", "I")),
        ("X_PF (XIII)", make_4q_pauli("X", "I", "I", "I")),
        ("Z_D0 (IZII)", make_4q_pauli("I", "Z", "I", "I")),
        ("X_D0 (IXII)", make_4q_pauli("I", "X", "I", "I")),
        ("Z_D1 (IIZI)", make_4q_pauli("I", "I", "Z", "I")),
        ("X_D1 (IIXI)", make_4q_pauli("I", "I", "X", "I")),
        ("Z_A3 (IIIZ)", make_4q_pauli("I", "I", "I", "Z")),
        ("X_A3 (IIIX)", make_4q_pauli("I", "I", "I", "X")),
    ]

    def tb_op_to_coset(M_tb):
        M_B = qc_mat_mul(P, qc_mat_mul(M_tb, PH))
        # Find nonzero entry in col 0 to determine scalar sc in {1, -1, i, -i}
        r0 = next(r for r in range(16) if not qc_is_zero(M_B[r][0]))
        val0 = M_B[r0][0]
        # Scale by val0^{-1} so entry is +1 -> matches +-coset_mats_q2[c]
        inv_v = qc_div(QC_ONE, val0)
        M_scaled = [[(qc_mul(inv_v, x)[0], qc_mul(inv_v, x)[1]) for x in row] for row in M_B]
        res = identify_in_2_1_8(M_scaled)
        assert res is not None
        return res[1]

    d5_c0 = [tb_op_to_coset(M0) for _, M0 in d5_paulis]
    a3_c0 = [tb_op_to_coset(M0) for _, M0 in a3_paulis]

    w_bip_cols, _ = conj_action_on_f2_8(UW9_bip)
    def fast_sp_to_tb(sp):
        perm, signs = sp
        # PH * M_sp * P: (M_sp * P)[perm[j]][col] = signs[j] * P[j][col]
        MP = [[QC_ZERO] * 16 for _ in range(16)]
        for j in range(16):
            pj = perm[j]
            sj = signs[j]
            row_p = P[j]
            MP[pj] = row_p if sj == 1 else [qc_neg(x) for x in row_p]
        return qc_mat_mul(PH, MP)

    coset_tb_class_cache = {}
    def get_coset_tb_class(c):
        if c not in coset_tb_class_cache:
            coset_tb_class_cache[c] = classify_tb_pauli(fast_sp_to_tb(rho_B_q_coset[c]))
        return coset_tb_class_cache[c]

    pauli_traj = []
    cur_d5 = [coset_to_int(c) for c in d5_c0]
    cur_a3 = [coset_to_int(c) for c in a3_c0]
    for k in range(31):
        if k > 0:
            cur_d5 = [f2_mat_apply_int(w_bip_cols, x) for x in cur_d5]
            cur_a3 = [f2_mat_apply_int(w_bip_cols, x) for x in cur_a3]
        d5_stay_d5 = 0
        d5_comm_pf = 0
        d5_diag = 0
        for x in cur_d5:
            info = get_coset_tb_class(int_to_coset(x))
            if info["pure_D5"]:
                d5_stay_d5 += 1
            if info["comm_PF"]:
                d5_comm_pf += 1
            if info["is_diagonal_TB"]:
                d5_diag += 1
        a3_stay_a3 = 0
        a3_comm_pf = 0
        a3_diag = 0
        for x in cur_a3:
            info = get_coset_tb_class(int_to_coset(x))
            if info["pure_A3"]:
                a3_stay_a3 += 1
            if info["comm_PF"]:
                a3_comm_pf += 1
            if info["is_diagonal_TB"]:
                a3_diag += 1
        pauli_traj.append({
            "k": k,
            "D5_pure_D5": d5_stay_d5,
            "D5_comm_PF": d5_comm_pf,
            "D5_diag_TB": d5_diag,
            "A3_pure_A3": a3_stay_a3,
            "A3_comm_PF": a3_comm_pf,
            "A3_diag_TB": a3_diag,
        })

    def clifford_tableau(U_tb):
        UH = qc_mat_conj_T(U_tb)
        tab = {}
        for lbl, M0 in gen_8_paulis:
            Mk = qc_mat_mul(U_tb, qc_mat_mul(M0, UH))
            terms = {k: qc_str(v) for k, v in pauli_expand_qc(Mk, 4).items()}
            tab[lbl] = terms
        return tab

    J_tableau = clifford_tableau(J_tb)
    J_hub_tableau = clifford_tableau(J_hub_tb)

    print(f"[t={time.time()-t0:.2f}s] Finished Part 3a (Pauli-frame trajectories & J tableaux)", flush=True)

    # 3b. M_9 Basis B block decomposition & symmetry analysis
    M_UF9_sym = q2_mat_add(UF9, q2_mat_T(UF9))
    M_UG9_sym = q2_mat_add(UG9, q2_mat_T(UG9))
    M9 = q2_mat_add(M_UF9_sym, M_UG9_sym)

    # Find all c in F_2^8 such that g_q(c) commutes or anticommutes with M9, M_UF9_sym, M_UG9_sym
    def find_coset_symmetries(M_q2):
        comm = []
        anticomm = []
        for c in cosets:
            res = q2_sp_commutes(rho_B_q_coset[c], M_q2)
            if res == 1:
                comm.append(c)
            elif res == -1:
                anticomm.append(c)
        return comm, anticomm

    comm_M9, anticomm_M9 = find_coset_symmetries(M9)
    comm_UF9sym, _ = find_coset_symmetries(M_UF9_sym)
    comm_UG9sym, _ = find_coset_symmetries(M_UG9_sym)

    # Precompute L_q, M_q coordinates for all 256 cosets
    lm_map = {}
    for mask in range(256):
        v = [0] * 8
        for b in range(4):
            if (mask >> b) & 1:
                for k in range(8):
                    v[k] ^= L_q[b][k]
            if (mask >> (4 + b)) & 1:
                for k in range(8):
                    v[k] ^= M_q[b][k]
        lm_map[tuple(v)] = (
            [b for b in range(4) if (mask >> b) & 1],
            [b for b in range(4) if (mask >> (4 + b)) & 1],
        )

    # Describe how each commuting coset acts on Basis B indices 0..15 (recall L_q, M_q!)
    def describe_coset_B(c):
        M = coset_mats_int[c]
        perm = []
        signs = []
        for j in range(16):
            nz = [(i, M[i][j]) for i in range(16) if M[i][j] != 0]
            assert len(nz) == 1
            perm.append(nz[0][0])
            signs.append(nz[0][1])
        xor_vals = {j ^ perm[j] for j in range(16)}
        xor_mask = next(iter(xor_vals)) if len(xor_vals) == 1 else None
        l_bits, m_bits = lm_map[c]
        return {
            "coset": list(c),
            "L_bits": l_bits,
            "M_bits": m_bits,
            "q": q_e8(c),
            "xor_mask": xor_mask,
            "xor_bits": f"{xor_mask:04b}" if xor_mask is not None else None,
            "signs": signs,
            "is_diagonal": (xor_mask == 0),
        }

    comm_M9_info = [describe_coset_B(c) for c in comm_M9]
    anticomm_M9_info = [describe_coset_B(c) for c in anticomm_M9]

    # Print explicit blocks of M9, M_UF9_sym, M_UG9_sym on the 6 blocks!
    blocks_6 = [[0, 14], [2, 12], [4, 10], [6, 8], [1, 7, 9, 15], [3, 5, 11, 13]]
    def extract_blocks_str(M_q2, with_charpoly=False):
        out = []
        for blk in blocks_6:
            sub_q2 = [[M_q2[i][j] for j in blk] for i in blk]
            sub = [[q2_str(x) for x in row] for row in sub_q2]
            entry = {"indices": blk, "submatrix": sub}
            if with_charpoly:
                entry["charpoly_Qsqrt2"] = [q2_str(c) for c in charpoly_q2(sub_q2)]
            out.append(entry)
        return out

    # Also check ALL nonzero entries of M_UF9_sym and M_UG9_sym in Basis B (do they stay inside the 6 blocks?)
    uf9_sym_adj = {i: [j for j in range(16) if not q2_is_zero(M_UF9_sym[i][j])] for i in range(16)}
    ug9_sym_adj = {i: [j for j in range(16) if not q2_is_zero(M_UG9_sym[i][j])] for i in range(16)}

    # Find Basis B binary labels t in F_2^4 for each block: L_q eigenvalue tuple (+1/-1 -> 0/1)!
    # Recall states[idx] = ((idx>>3)&1, (idx>>2)&1, (idx>>1)&1, idx&1) where state[a] = 0 if L_q[a]=+1 else 1!
    block_labels = []
    for blk in blocks_6:
        block_labels.append({
            "indices": blk,
            "bits_s0s1s2s3": [f"{i:04b}" for i in blk],
            "last_bit_s3": sorted({i & 1 for i in blk}),
        })

    m9_blocks_str = extract_blocks_str(M9, with_charpoly=True)
    uf9_sym_blocks_str = extract_blocks_str(M_UF9_sym)
    ug9_sym_blocks_str = extract_blocks_str(M_UG9_sym)

    # Check if M_UF9_sym and M_UG9_sym separately respect the 6 blocks
    uf9_respects_6 = all(all(j in blk for j in uf9_sym_adj[i]) for blk in blocks_6 for i in blk)
    ug9_respects_6 = all(all(j in blk for j in ug9_sym_adj[i]) for blk in blocks_6 for i in blk)

    elapsed = round(time.time() - t0, 3)

    results = {
        "meta": {
            "run": 1526,
            "date": "2026-11-28",
            "elapsed_sec": elapsed,
            "python_version": sys.version.split()[0],
        },
        "part1_halfday_involution_J": {
            "J_bip_BasisB": [[q2_str(x) for x in row] for row in J],
            "J_bip_TensorBasis": [[qc_str(x) for x in row] for row in J_tb],
            "J_hub_BasisB": [[q2_str(x) for x in row] for row in J_hub],
            "J_hub_TensorBasis": [[qc_str(x) for x in row] for row in J_hub_tb],
            "J_bip_in_2_1_8": J_in_2_1_8 is not None,
            "J_hub_in_2_1_8": J_hub_in_2_1_8 is not None,
            "w_J_bip_F2_8_rows": f2_mat_to_rows(w_J_cols),
            "w_J_bip_simple_signs": w_J_signs,
            "w_J_hub_F2_8_rows": f2_mat_to_rows(w_J_hub_cols),
            "w_J_hub_simple_signs": w_J_hub_signs,
            "W9_bip_E8_pow15": e8_inv_bip,
            "W9_hub_E8_pow15": e8_inv_hub,
            "W9_bip_pow15_matches_w_J_mod2": (W9_bip_E8_15_mod2 == w_J_cols),
            "W9_hub_pow15_matches_w_J_hub_mod2": (W9_hub_E8_15_mod2 == w_J_hub_cols),
            "affine_xlf_W9_bip_15": xlf_bip_15,
            "affine_xlf_W9_bip_30": xlf_bip_30,
            "affine_xlf_W9_hub_15": xlf_hub_15,
            "affine_xlf_W9_hub_30": xlf_hub_30,
            "J_bip_tensor_decomposition": J_tb_info,
            "J_hub_tensor_decomposition": J_hub_tb_info,
        },
        "part2_weil_clifford_groups": {
            "U9_vs_U7_on_Vplus_Vminus": u9_vs_u7,
            "subgroup_U1sq_to_U8sq_order": len(seen_2_1_8),
            "commutant_dim_2_1_8_in_16D_Qsqrt2": comm_dim_218,
            "induced_F2_8_order_E8": order_E8_mod2,
            "induced_F2_8_orbits_E8": orb_E8_mod2,
            "induced_F2_8_order_E9": order_E9_mod2,
            "induced_F2_8_orbits_E9": orb_E9_mod2,
            "weyl_word_alpha1_to_THETA_eval_order": [j + 1 for j in w_to_theta],
            "ratio_R_eq_U9_UTHE_inv": {
                "sign": R_sign,
                "coset": list(R_coset),
                "coset_is_c_PF": (R_coset == c_PF),
                "coset_is_zero": (R_coset == (0,) * 8),
                "coset_is_c_THETA": (R_coset == tuple(x % 2 for x in e8.THETA)),
                "coset_q": q_e8(R_coset),
                "R_in_2_1_8": True,
                "U9_in_G_E8": True,
            },
            "G_E8_exact_order": G_E8_order,
            "G_E9_exact_order": G_E9_order,
            "G_E9_equals_G_E8": (G_E8_order == G_E9_order),
        },
        "part3_pauli_frame_and_M9_blocks": {
            "basisB_diag_cosets_L_q": [list(c) for c in L_q],
            "M_q_cosets": [list(c) for c in M_q],
            "TB_diag_cosets_count": len(tb_diag_cosets),
            "coset_trajectories_k0_to_30": coset_traj,
            "root_240_trajectories_k0_to_30": root_traj_summary,
            "pauli_D5_A3_trajectories_k0_to_30": pauli_traj,
            "J_bip_Clifford_tableau_4q": J_tableau,
            "J_hub_Clifford_tableau_4q": J_hub_tableau,
            "M9_block_symmetry": {
                "commuting_cosets_M9": comm_M9_info,
                "anticommuting_cosets_M9": anticomm_M9_info,
                "commuting_cosets_UF9_plus_UF9T": [describe_coset_B(c) for c in comm_UF9sym],
                "commuting_cosets_UG9_plus_UG9T": [describe_coset_B(c) for c in comm_UG9sym],
                "UF9_sym_respects_6_blocks": uf9_respects_6,
                "UG9_sym_respects_6_blocks": ug9_respects_6,
                "block_labels": block_labels,
                "M9_blocks": m9_blocks_str,
                "UF9_sym_blocks": uf9_sym_blocks_str,
                "UG9_sym_blocks": ug9_sym_blocks_str,
            },
        },
    }

    out_path = "<local-path>"
    with open(out_path, "w") as f:
        json.dump(results, f, indent=2)

    # Print clean summary to stdout for direct inspection
    print(f"\nRun 1526 completed in {elapsed}s")
    print("=== PART 1: Half-day involution J & J_hub ===")
    print("  J_bip in 2^{1+8}_+?:", results["part1_halfday_involution_J"]["J_bip_in_2_1_8"])
    print("  J_hub in 2^{1+8}_+?:", results["part1_halfday_involution_J"]["J_hub_in_2_1_8"])
    print("  W9_bip^15 on E8: tr=", e8_inv_bip["trace"], "dims=", (e8_inv_bip["dim_plus1"], e8_inv_bip["dim_minus1"]),
          "orth_neg=", len(e8_inv_bip["orth_neg_roots"]), "matches_prod_neg=", e8_inv_bip["matches_prod_of_orth_neg_reflections"],
          "matches_neg_prod_pos=", e8_inv_bip["matches_neg_prod_of_orth_pos_reflections"])
    print("  W9_bip^15 mod 2 == w_J?:", results["part1_halfday_involution_J"]["W9_bip_pow15_matches_w_J_mod2"])
    print("  W9_hub^15 on E8: tr=", e8_inv_hub["trace"], "dims=", (e8_inv_hub["dim_plus1"], e8_inv_hub["dim_minus1"]),
          "orth_neg=", len(e8_inv_hub["orth_neg_roots"]), "matches_prod_neg=", e8_inv_hub["matches_prod_of_orth_neg_reflections"],
          "matches_neg_prod_pos=", e8_inv_hub["matches_neg_prod_of_orth_pos_reflections"])
    print("  W9_hub^15 mod 2 == w_J_hub?:", results["part1_halfday_involution_J"]["W9_hub_pow15_matches_w_J_hub_mod2"])
    print("  affine W9_bip^15 L1->xlf:", xlf_bip_15["L1_f0_to_xlf"], "| L0,f1->xlf:", xlf_bip_15["L0_f1_to_xlf"])
    print("  affine W9_bip^30 L1->xlf:", xlf_bip_30["L1_f0_to_xlf"], "| L0,f1->xlf:", xlf_bip_30["L0_f1_to_xlf"])
    print("  J_bip TB op_ranks:", J_tb_info["op_ranks"], "preserves_PF:", J_tb_info["preserves_PF"],
          "V+==V-:", J_tb_info["Vplus_eq_Vminus"], "V+==-V-:", J_tb_info["Vplus_eq_neg_Vminus"])
    print("  J_bip 4q Pauli:", J_tb_info["pauli_4q_PF_D50_D51_A3"])
    print("  J_bip D5xA3 (V+):", J_tb_info["D5_x_A3_expansion_Vplus"])
    print("  J_hub TB op_ranks:", J_hub_tb_info["op_ranks"], "preserves_PF:", J_hub_tb_info["preserves_PF"],
          "V+==V-:", J_hub_tb_info["Vplus_eq_Vminus"], "V+==-V-:", J_hub_tb_info["Vplus_eq_neg_Vminus"])
    print("  J_hub 4q Pauli:", J_hub_tb_info["pauli_4q_PF_D50_D51_A3"])

    print("\n=== PART 2: Weil Clifford Groups G_E8 and G_E9 ===")
    print("  U9 vs U7 on V+/V-:", u9_vs_u7)
    print("  <U_1^2..U_8^2> order:", len(seen_2_1_8), "| commutant_dim(2^{1+8}_+):", comm_dim_218)
    print("  Schreier-Sims <s_1..s_8 mod 2> order:", order_E8_mod2, "orbits:", orb_E8_mod2)
    print("  Schreier-Sims <s_1..s_9 mod 2> order:", order_E9_mod2, "orbits:", orb_E9_mod2)
    print("  Ratio R = U_9 * U_THETA^{-1}:", results["part2_weil_clifford_groups"]["ratio_R_eq_U9_UTHE_inv"])
    print("  |G_E8| =", G_E8_order, "| |G_E9| =", G_E9_order)

    print("\n=== PART 3: Pauli-frame evolution & M_9 blocks ===")
    print("  P_F diag_BasisB steps:", [r["k"] for r in coset_traj if r["P_F"]["diag_BasisB"]])
    print("  P_F diag_TB steps:", [r["k"] for r in coset_traj if r["P_F"]["diag_TB"]])
    print("  P_F returned_exact steps:", [r["k"] for r in coset_traj if r["P_F"]["returned_exact"]])
    print("  J_bip 4q tableau:", J_tableau)
    print("  J_hub 4q tableau:", J_hub_tableau)
    print("  commuting cosets M9:", comm_M9_info)
    print("  anticommuting cosets M9:", anticomm_M9_info)
    print("  commuting cosets UF9_sym:", [describe_coset_B(c) for c in comm_UF9sym])
    print("  commuting cosets UG9_sym:", [describe_coset_B(c) for c in comm_UG9sym])
    print("  UF9_sym respects 6 blocks:", uf9_respects_6, "| UG9_sym respects 6 blocks:", ug9_respects_6)


if __name__ == "__main__":
    main()

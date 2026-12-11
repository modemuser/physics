"""Run 1538:
1. Complete 256-cut census of U_W9(o)^k (k = 0..30) intermediate chirality revivals
   (<psi_k | P_F | psi_k> != 0) and S = 0 computational-basis revivals across all 5 bipartitions,
   exact bit laws on orient (o_0..o_7), and direct 16x16 matrix verification.
2. Exact F_2 subspace anatomy of the 6-dim (128-elt) and 5-dim (64-elt) kernels
   K_all, K_neutral, K_charged of <J(o)> in 2^{1+8}_+ (closing CRY-322's open gaps).

Clean crystal only: tower/ and sims/run1512, run1519, run1523, run1526.
Pure Python 3.9 stdlib only (int, Fraction, Q(sqrt(2)), dyadic Z[sqrt(2)], Q(sqrt(2), i)).
"""
import itertools
import json
import math
import os
import sys
import time
from collections import Counter, defaultdict, deque
from fractions import Fraction as F

sys.path.insert(0, "<local-path>")

from tower import charges, e8
from sims.run1512.run import (
    Q2_ONE,
    Q2_ZERO,
    _dyadic_from_q2,
    _dyadic_mul,
    build_basis_B_and_U1_to_8,
    mat_eye,
    mat_mul,
    pair_mod2,
    q2_add,
    q2_mat_eye,
    q2_mat_from_int,
    q2_mat_mul,
    q2_mat_neg,
    q2_mat_T,
    q2_str,
    q2_sub,
    q2_to_float,
    sp_inv,
    sp_mul,
    sp_to_mat,
)
from sims.run1519.run import (
    QC_ONE,
    QC_ZERO,
    build_U1_to_U9,
    build_tensor_basis_D5_x_A3,
    dyadic_pow,
    dyadic_to_q2_mat,
    eval_U_word_dyadic,
    permute_vec_2_4_2_to_4_4,
    qc_add,
    qc_conj,
    qc_is_zero,
    qc_mat_conj_T,
    qc_mat_eye,
    qc_mat_from_q2,
    qc_mat_trace,
    qc_mul,
    qc_str,
    qc_sub,
    qc_to_q2,
    topo_orders_for_orient,
)
from sims.run1523.run import fast_state_entanglement, qc_mat_mul
from sims.run1526.run import (
    coset_to_int,
    f2_mat_apply_int,
    f2_mat_eye,
    f2_mat_mul,
    int_to_coset,
    pauli_expand_qc,
    schreier_sims_gl8_f2,
)


def fr(x):
    x = F(x)
    return int(x) if x.denominator == 1 else f"{x.numerator}/{x.denominator}"


def mat_key(M):
    return tuple(tuple(row) for row in M)


def q2_key(M_q2):
    return tuple(x for row in M_q2 for x in row)


def q_e8(v):
    s = sum(v[i] * v[i] for i in range(8))
    for i, j in e8.EDGES:
        s -= v[i - 1] * v[j - 1]
    return s % 2


def f2_span_ints(gens):
    span = {0}
    for g in gens:
        span |= {x ^ g for x in span}
    return span


def f2_basis_rref(vec_ints):
    """Exact RREF F_2 basis (highest/lowest bit order: pivot on lowest set bit 0..7)
    for a collection of 8-bit ints, plus dimension."""
    pivots = []  # (bit_pos, row_int)
    for v in sorted(set(vec_ints)):
        cur = v
        for b, prow in pivots:
            if (cur >> b) & 1:
                cur ^= prow
        if cur:
            # lowest set bit
            b = (cur & -cur).bit_length() - 1
            # eliminate this bit from existing pivots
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
    """Orthogonal complement in F_2^8 under pair_8 mod 2."""
    basis = f2_basis_rref(vec_ints)
    basis_c = [int_to_coset(x) for x in basis]
    out = set()
    for x in range(256):
        cx = int_to_coset(x)
        if all(pair_mod2(cx, cb) == 0 for cb in basis_c):
            out.add(x)
    return out


def format_coset_combo(c_int):
    c = int_to_coset(c_int)
    terms = [f"a{i+1}" for i in range(8) if c[i]]
    return " + ".join(terms) if terms else "0"


def main():
    t0 = time.time()
    os.makedirs("<local-path>", exist_ok=True)

    # =======================================================================
    # SETUP: Basis B, U_1..U_9, Tensor Basis, 2^{1+8}_+ <-> 4-qubit Paulis
    # =======================================================================
    ctx = build_basis_B_and_U1_to_8()
    U_exact = build_U1_to_U9(ctx)
    P, PH, _, _ = build_tensor_basis_D5_x_A3(ctx, U_exact)

    cosets = ctx["cosets"]
    rho_B_q_coset = ctx["rho_B_q_coset"]
    c_PF = ctx["c_PF"]
    c_PF_int = coset_to_int(c_PF)

    coset_sp = {coset_to_int(c): rho_B_q_coset[c] for c in cosets}
    coset_mats_q2 = {ci: q2_mat_from_int(sp_to_mat(sp)) for ci, sp in coset_sp.items()}

    coset_key_map = {}
    sp_to_coset_sgn = {}
    for ci, sp in coset_sp.items():
        M = coset_mats_q2[ci]
        coset_key_map[q2_key(M)] = (1, ci)
        coset_key_map[q2_key(q2_mat_neg(M))] = (-1, ci)
        sp_to_coset_sgn[sp] = (1, ci)
        sp_to_coset_sgn[(sp[0], tuple(-x for x in sp[1]))] = (-1, ci)

    def identify_in_2_1_8(M_q2):
        return coset_key_map.get(q2_key(M_q2), None)

    def to_tb(M_q2):
        return qc_mat_mul(PH, qc_mat_mul(qc_mat_from_q2(M_q2), P))

    # 2^{1+8}_+ multiplication table: mul_table[c1][c2] = (eta, c1 ^ c2)
    mul_eta = [[0] * 256 for _ in range(256)]
    for c1 in range(256):
        sp1 = coset_sp[c1]
        for c2 in range(256):
            sp_prod = sp_mul(sp1, coset_sp[c2])
            sgn, c3 = sp_to_coset_sgn[sp_prod]
            assert c3 == (c1 ^ c2)
            mul_eta[c1][c2] = sgn

    # Fast exact map from every coset c_int (0..255) to 4-qubit Pauli string in Tensor Basis (PF, D50, D51, A3)
    # Expand the 8 basis cosets via pauli_expand_qc, then propagate via exact 2^{1+8}_+ product law!
    QC_I = (F(0), F(0), F(1), F(0))
    QC_NEG_ONE = qc_sub(QC_ZERO, QC_ONE)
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

    pauli_of_coset = {0: ("IIII", "1", QC_ONE)}
    for bit in range(8):
        ci = 1 << bit
        M_tb = to_tb(coset_mats_q2[ci])
        p4 = pauli_expand_qc(M_tb, 4)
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
            # rho(1<<low) * rho(rest) = eta * rho(ci), so rho(ci) = eta * rho(1<<low) * rho(rest)
            if mul_eta[1 << low][rest] == -1:
                c3 = qc_sub(QC_ZERO, c3)
            pauli_of_coset[ci] = (lbl3, qc_str(c3), c3)

    # Cross-check 16 cosets (including c_PF and all 4 diagonal generators) directly via pauli_expand_qc
    coset_of_pauli = {}
    diag_cosets = set()
    for ci in range(256):
        lbl, _, coef = pauli_of_coset[ci]
        coset_of_pauli[lbl] = (ci, coef)
        if all(ch in ("I", "Z") for ch in lbl):
            diag_cosets.add(ci)
    for chk_ci in [c_PF_int] + [coset_of_pauli[lbl][0] for lbl in ("ZIII", "IZII", "IIZI", "IIIZ")] + list(range(0, 256, 23)):
        p4 = pauli_expand_qc(to_tb(coset_mats_q2[chk_ci]), 4)
        assert len(p4) == 1
        lbl, coef = next(iter(p4.items()))
        assert pauli_of_coset[chk_ci][0] == lbl and pauli_of_coset[chk_ci][2] == coef

    assert len(diag_cosets) == 16
    assert pauli_of_coset[c_PF_int][0] == "ZIII"
    assert pauli_of_coset[c_PF_int][2] == QC_ONE

    # Conjugation tables of U_1..U_9 and U_1^T..U_9^T on 2^{1+8}_+
    # conj_U_fwd[j][ci] = (sgn, w_ci) where U_j * rho(ci) * U_j^T = sgn * rho(w_ci)
    # conj_U_bwd[j][ci] = (sgn, w_ci) where U_j^T * rho(ci) * U_j = sgn * rho(w_ci)
    def build_conj_table(M_q2):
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
                eta_in = mul_eta[1 << low][rest]
                eta_out = mul_eta[w1][w2]
                tbl[ci] = (s1 * s2 * eta_in * eta_out, w1 ^ w2)
        return tbl

    conj_U_fwd = [build_conj_table(M) for M in U_exact]
    conj_U_bwd = [build_conj_table(q2_mat_T(M)) for M in U_exact]

    # Verify conj_U_fwd[0] and conj_U_fwd[8] on a non-basis coset directly
    for j_chk in (0, 8):
        test_ci = c_PF_int ^ 1
        prod = q2_mat_mul(U_exact[j_chk], q2_mat_mul(coset_mats_q2[test_ci], q2_mat_T(U_exact[j_chk])))
        assert identify_in_2_1_8(prod) == conj_U_fwd[j_chk][test_ci]

    print(f"[t={time.time()-t0:.2f}s] Setup complete (256 cosets mapped to 4q Paulis and U_1..U_9 conj tables)", flush=True)

    # =======================================================================
    # PART 1: All-256-Cut Census of U_W9(o)^k (k = 0..30) Chirality & S = 0
    # =======================================================================
    U_dy = [_dyadic_from_q2(M) for M in U_exact]
    UT_dy = [_dyadic_from_q2(q2_mat_T(M)) for M in U_exact]
    EDGES9_1BASED = e8.EDGES + [(8, 9)]

    # Build all 256 U_W9(o) and J(o) in dyadic Z[sqrt(2)] plus r_pos(o) in E8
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

    # Basis of diagonal Tensor-Basis Paulis D_Z = <Z_PF, Z_D50, Z_D51, Z_A3>
    z_gens = [
        coset_of_pauli["ZIII"][0],
        coset_of_pauli["IZII"][0],
        coset_of_pauli["IIZI"][0],
        coset_of_pauli["IIIZ"][0],
    ]
    assert all(
        coset_of_pauli[lbl][1] in (QC_ONE, QC_NEG_ONE, QC_I, QC_NEG_I)
        for lbl in ("ZIII", "IZII", "IIZI", "IIIZ")
    )

    # Precompute Pauli support mask (bits 0..3 for qubits PF, D50, D51, A3) for all 256 cosets
    # Bit 3 = PF (q=0), Bit 2 = D50 (q=1), Bit 1 = D51 (q=2), Bit 0 = A3 (q=3)
    pauli_supp_mask = [0] * 256
    pauli_is_diag = [False] * 256
    for ci in range(256):
        lbl = pauli_of_coset[ci][0]
        m = 0
        for q_idx, ch in enumerate(lbl):
            if ch != "I":
                m |= (1 << (3 - q_idx))
        pauli_supp_mask[ci] = m
        pauli_is_diag[ci] = (ci in diag_cosets)

    def stabilizer_entropies_from_z_imgs(z_img_ints):
        """Given 4 commuting coset ints (images of Z_0, Z_1, Z_2, Z_3),
        compute exact S / ln 2 on (PF|rest, PFD5|A3, D5|PFA3, D50|rest, D51|rest)
        via textbook stabilizer entropy formula S_A = |A| - log_2 |S_A|.
        """
        grp = f2_span_ints(z_img_ints)
        cnt_pf = sum(1 for x in grp if (pauli_supp_mask[x] & ~8) == 0)
        cnt_a3 = sum(1 for x in grp if (pauli_supp_mask[x] & ~1) == 0)
        cnt_d5 = sum(1 for x in grp if (pauli_supp_mask[x] & ~6) == 0)
        cnt_d50 = sum(1 for x in grp if (pauli_supp_mask[x] & ~4) == 0)
        cnt_d51 = sum(1 for x in grp if (pauli_supp_mask[x] & ~2) == 0)
        # Note: grp contains identity (1 element)
        s_pf = 1 - (cnt_pf.bit_length() - 1)
        s_a3 = 1 - (cnt_a3.bit_length() - 1)
        s_d5 = 2 - (cnt_d5.bit_length() - 1)
        s_d50 = 1 - (cnt_d50.bit_length() - 1)
        s_d51 = 1 - (cnt_d51.bit_length() - 1)
        return (s_pf, s_a3, s_d5, s_d50, s_d51)

    # Also build exact 16x16 entropy & <P_F> checker in Tensor Basis for direct verification
    LN2 = math.log(2.0)

    def exact_16x16_check(M_dy):
        M_q2 = dyadic_to_q2_mat(M_dy)
        M_tb = to_tb(M_q2)
        s_pf_set = set()
        s_a3_set = set()
        s_d5_set = set()
        s_d50_set = set()
        s_d51_set = set()
        pf_vals = []
        for idx in range(16):
            col = [M_tb[r][idx] for r in range(16)]
            # <P_F>
            w_p = Q2_ZERO
            w_m = Q2_ZERO
            for r in range(8):
                w_p = q2_add(w_p, qc_to_q2(qc_mul(qc_conj(col[r]), col[r])))
            for r in range(8, 16):
                w_m = q2_add(w_m, qc_to_q2(qc_mul(qc_conj(col[r]), col[r])))
            pf_vals.append(q2_sub(w_p, w_m))

            # 2x8 checks
            for bit_shift, s_set in ((3, s_pf_set), (0, s_a3_set), (2, s_d50_set), (1, s_d51_set)):
                Psi = [[], []]
                for x in range(16):
                    Psi[(x >> bit_shift) & 1].append(col[x])
                R = qc_mat_mul(Psi, qc_mat_conj_T(Psi))
                det = qc_to_q2(qc_sub(qc_mul(R[0][0], R[1][1]), qc_mul(R[0][1], R[1][0])))
                if det == Q2_ZERO:
                    s_set.add(0)
                elif det == (F(1, 4), F(0)):
                    s_set.add(1)
                else:
                    s_set.add(-1)  # unexpected non-stabilizer

            # 4x4 D5 check
            col_p = permute_vec_2_4_2_to_4_4(col)
            Psi4 = [[col_p[4 * a + c] for c in range(4)] for a in range(4)]
            R4 = qc_mat_mul(Psi4, qc_mat_conj_T(Psi4))
            tr2 = qc_to_q2(qc_mat_trace(qc_mat_mul(R4, R4)))
            if tr2 == Q2_ONE:
                s_d5_set.add(0)
            elif tr2 == (F(1, 2), F(0)):
                s_d5_set.add(1)
            elif tr2 == (F(1, 4), F(0)):
                s_d5_set.add(2)
            else:
                s_d5_set.add(-1)

        assert all(len(st) == 1 for st in (s_pf_set, s_a3_set, s_d5_set, s_d50_set, s_d51_set))
        ent_tuple = (
            next(iter(s_pf_set)),
            next(iter(s_a3_set)),
            next(iter(s_d5_set)),
            next(iter(s_d50_set)),
            next(iter(s_d51_set)),
        )
        return ent_tuple, pf_vals

    # Sweep all 256 orientations
    all_cuts_data = []
    traj_signatures = defaultdict(list)
    k_revival_cuts = defaultdict(list)
    s0_revival_cuts = defaultdict(list)

    partial_pf_count = 0
    pair_15_mismatch_count = 0
    pf_exp_15_mismatch_count = 0
    flip_counts_when_not_pm_PF = Counter()
    m0_zero_count = 0

    # Also store U_W9_dy and J_dy for Part 1 verification & Part 2
    U_W9_dy_by_orient = {}
    J_dy_by_orient = {}
    r_pos_by_orient = {}

    for orient in itertools.product((0, 1), repeat=8):
        ord_1 = topo_orders_for_orient(orient)
        UW9_dy = eval_U_word_dyadic(U_dy, ord_1)
        U_W9_dy_by_orient[orient] = UW9_dy

        # Classical r_pos(o)
        W9 = mat_eye(8)
        for j in ord_1:
            W9 = mat_mul(S9_e8[j - 1], W9)
        W9_15 = mat_pow_int(W9, 15)
        r_pos = refl_to_pos[mat_key(W9_15)]
        r_pos_by_orient[orient] = r_pos
        a = r_pos[1] - 1
        b = r_pos[4] - 2
        c = r_pos[6] - 1
        o2_eq_o3 = (orient[2] == orient[3])
        Q_r = -1 + a + b

        # Build conjugation maps for U_W9(o) (forward) and U_W9(o)^T (backward) on 2^{1+8}_+
        def compose_word_conj_fwd(ci):
            sgn = 1
            cur = ci
            for j in ord_1:
                s_step, cur = conj_U_fwd[j - 1][cur]
                sgn *= s_step
            return (sgn, cur)

        def compose_word_conj_bwd(ci):
            sgn = 1
            cur = ci
            for j in reversed(ord_1):
                s_step, cur = conj_U_bwd[j - 1][cur]
                sgn *= s_step
            return (sgn, cur)

        # Precompute fwd/bwd on the 8 generators? Actually composing on 5 cosets (c_PF and z_gens) is tiny,
        # OR precompute 256-entry lookup table for this orient (just 256 calls? Actually iterating k=0..30 on 5 elements directly is 30*5=150 calls!).
        # Let's build the 8-basis image for fwd and bwd so step k -> k+1 is O(1) via mul_eta!
        def make_fast_step(fn):
            gens = [fn(1 << bit) for bit in range(8)]
            tbl = [(1, 0)] * 256
            for ci in range(1, 256):
                low = (ci & -ci).bit_length() - 1
                rest = ci ^ (1 << low)
                if rest == 0:
                    tbl[ci] = gens[low]
                else:
                    s1, w1 = gens[low]
                    s2, w2 = tbl[rest]
                    tbl[ci] = (s1 * s2 * mul_eta[1 << low][rest] * mul_eta[w1][w2], w1 ^ w2)
            return tbl

        fwd_tbl = make_fast_step(compose_word_conj_fwd)
        bwd_tbl = make_fast_step(compose_word_conj_bwd)

        # Cross-check fwd_tbl[c_PF_int] and bwd_tbl[c_PF_int] against exact dyadic U_W9_dy on first 16 cuts + bip/hub
        # Actually checking c_PF on ALL 256 cuts is fast? Let's check on 32 cuts or all 256 via U_W9_dy!
        # Wait: checking U^T P_F U in dyadic for 256 cuts is 256*2 mults = 0.5s; let's check at k=15 later!

        cur_pf_sgn, cur_pf_ci = (1, c_PF_int)
        cur_z_imgs = list(z_gens)

        interm_pf_revivals = []
        interm_s0_revivals = []
        step_summary = []

        for k in range(31):
            if k > 0:
                s_step, cur_pf_ci = bwd_tbl[cur_pf_ci]
                cur_pf_sgn *= s_step
                cur_z_imgs = [fwd_tbl[zc][1] for zc in cur_z_imgs]

            is_pf_diag = pauli_is_diag[cur_pf_ci]
            pf_lbl, _, pf_coef = pauli_of_coset[cur_pf_ci]
            ent = stabilizer_entropies_from_z_imgs(cur_z_imgs)

            if is_pf_diag:
                # Compute exact <psi_k | P_F | psi_k> formula across 16 computational states
                assert pf_coef in (QC_ONE, qc_sub(QC_ZERO, QC_ONE))
                tot_sgn = cur_pf_sgn * (1 if pf_coef == QC_ONE else -1)
                m = [1 if pf_lbl[q] == "Z" else 0 for q in range(4)]
                if m[0] == 0:
                    m0_zero_count += 1
                # Compare with (-1)^{pf} across 16 states idx = 8*pf + 4*a0 + 2*a1 + b
                flips_vplus = 0
                flips_vminus = 0
                for idx in range(16):
                    pf_bit = (idx >> 3) & 1
                    a0_bit = (idx >> 2) & 1
                    a1_bit = (idx >> 1) & 1
                    b_bit = idx & 1
                    dot = (m[0] * pf_bit + m[1] * a0_bit + m[2] * a1_bit + m[3] * b_bit) & 1
                    exp_val = tot_sgn * (1 if dot == 0 else -1)
                    orig_val = 1 if pf_bit == 0 else -1
                    if exp_val != orig_val:
                        if pf_bit == 0:
                            flips_vplus += 1
                        else:
                            flips_vminus += 1
                if pf_lbl != "ZIII":
                    flip_counts_when_not_pm_PF[(flips_vplus, flips_vminus)] += 1
                pf_str = ("+" if tot_sgn == 1 else "-") + pf_lbl
            else:
                pf_str = "0"

            step_summary.append((k, pf_str, ent))

            if k not in (0, 15, 30):
                if is_pf_diag:
                    interm_pf_revivals.append({
                        "k": k,
                        "P_F_k": pf_str,
                        "S_bits": list(ent),
                    })
                    k_revival_cuts[k].append((orient, pf_str, ent))
                if ent == (0, 0, 0, 0, 0):
                    interm_s0_revivals.append({
                        "k": k,
                        "P_F_k": pf_str,
                    })
                    s0_revival_cuts[k].append((orient, pf_str))

        # Verify k=0 and k=30 return to +ZIII and S=(0,0,0,0,0)
        assert step_summary[0][1] == "+ZIII" and step_summary[0][2] == (0, 0, 0, 0, 0)
        assert step_summary[30][1] == "+ZIII" and step_summary[30][2] == (0, 0, 0, 0, 0)

        # Verify k=15 has +ZIII or -ZIII and S=(0,0,0,0,0) for Q=0 vs (0,1,1,1,1) for Q=+-1
        if step_summary[15][1] != "+ZIII":
            pf_exp_15_mismatch_count += 1
        if o2_eq_o3:
            assert step_summary[15][2] == (0, 0, 0, 0, 0)
        else:
            assert step_summary[15][2] == (0, 1, 1, 1, 1)

        # Check (k, k+15) pairing of <P_F>
        for k in range(1, 15):
            if step_summary[k][1] != step_summary[k + 15][1]:
                pair_15_mismatch_count += 1

        sig = (
            tuple((x["k"], x["P_F_k"], tuple(x["S_bits"])) for x in interm_pf_revivals),
            tuple((x["k"], x["P_F_k"]) for x in interm_s0_revivals),
        )
        traj_signatures[sig].append(orient)

        all_cuts_data.append({
            "orient": list(orient),
            "abc": [a, b, c],
            "o2_eq_o3": o2_eq_o3,
            "Q_r": Q_r,
            "Y_r": "-1/2" if b == 0 else "+1/2",
            "k15_PF": step_summary[15][1],
            "k15_S": list(step_summary[15][2]),
            "interm_pf_revivals": interm_pf_revivals,
            "interm_s0_revivals": interm_s0_revivals,
            "steps": step_summary,
        })

    print(
        f"[t={time.time()-t0:.2f}s] Part 1 stabilizer sweep complete (256 x 31): "
        f"k_revival_keys={sorted(k_revival_cuts.keys())}, s0_revival_keys={sorted(s0_revival_cuts.keys())}, "
        f"pair15_mismatches={pair_15_mismatch_count}, k15_PF_mismatches={pf_exp_15_mismatch_count}",
        flush=True,
    )

    # Direct 16x16 matrix verification!
    # 1. Verify fwd_tbl on all 8 basis cosets against exact dyadic U_W9(o) for ALL 256 cuts!
    coset_sp_bits = [coset_sp[1 << bit] for bit in range(8)]
    coset_dy_basis = [_dyadic_from_q2(coset_mats_q2[1 << bit]) for bit in range(8)]
    verified_256_conj = 0
    for o in sorted(U_W9_dy_by_orient.keys()):
        UW9_dy = U_W9_dy_by_orient[o]
        s_u, A_u, B_u = UW9_dy
        UW9T_dy = (s_u, [list(col) for col in zip(*A_u)], [list(col) for col in zip(*B_u)])
        # Recompute fwd_tbl on the 8 basis cosets directly in 16x16 dyadic
        ord_1 = topo_orders_for_orient(o)
        for bit in range(8):
            prod_dy = _dyadic_mul(UW9_dy, _dyadic_mul(coset_dy_basis[bit], UW9T_dy))
            res = identify_in_2_1_8(dyadic_to_q2_mat(prod_dy))
            assert res is not None
            # Compare with compose_word_conj_fwd
            sgn_e, cur_e = 1, (1 << bit)
            for j in ord_1:
                s_step, cur_e = conj_U_fwd[j - 1][cur_e]
                sgn_e *= s_step
            assert res == (sgn_e, cur_e), f"Conj mismatch at {o}, bit={bit}"
        verified_256_conj += 1
    print(f"[t={time.time()-t0:.2f}s] Verified 2^{{1+8}}_+ conjugation against 16x16 dyadic U_W9(o) on all {verified_256_conj} cuts x 8 basis cosets!", flush=True)

    # 2. Direct 16x16 Tensor-Basis exact_16x16_check on:
    #    - all 31 steps of Run 1535's 4 canonical quadrant cuts, AND
    #    - 1 representative cut from every trajectory family on all its revival steps + k=15!
    bip_orient = (0, 1, 0, 0, 1, 0, 1, 0)
    verify_targets = set()
    run1535_quads = [
        bip_orient,
        (0, 0, 0, 0, 0, 0, 0, 1),
        (0, 0, 0, 1, 0, 0, 0, 0),
        (0, 0, 0, 1, 0, 0, 0, 1),
    ]
    for o in run1535_quads:
        for k in range(31):
            verify_targets.add((o, k))

    for sig, orients in traj_signatures.items():
        pf_rev_list, s0_rev_list = sig
        o_rep = sorted(orients)[0]
        verify_targets.add((o_rep, 15))
        for k, _, _ in pf_rev_list:
            verify_targets.add((o_rep, k))
        for k, _ in s0_rev_list:
            verify_targets.add((o_rep, k))

    # Also verify EVERY (o, k) with k in k_revival_cuts directly in 16x16 dyadic Basis B for (U^k)^T P_F (U^k)!
    pf_dy_B = _dyadic_from_q2(coset_mats_q2[c_PF_int])
    pf_rev_by_o = defaultdict(set)
    for k, lst in k_revival_cuts.items():
        for o, _, _ in lst:
            pf_rev_by_o[o].add(k)

    cut_lookup = {tuple(d["orient"]): d for d in all_cuts_data}
    I16_dy = _dyadic_from_q2(q2_mat_eye(16))
    verified_pf_rev_dyadic = 0
    for o, k_set in sorted(pf_rev_by_o.items()):
        max_k = max(k_set)
        UW9_dy = U_W9_dy_by_orient[o]
        cur_dy = I16_dy
        steps_o = cut_lookup[o]["steps"]
        for k in range(max_k + 1):
            if k > 0:
                cur_dy = _dyadic_mul(cur_dy, UW9_dy)
            if k in k_set:
                s_c, A_c, B_c = cur_dy
                curT_dy = (s_c, [list(col) for col in zip(*A_c)], [list(col) for col in zip(*B_c)])
                pf_k_dy = _dyadic_mul(curT_dy, _dyadic_mul(pf_dy_B, cur_dy))
                res = identify_in_2_1_8(dyadic_to_q2_mat(pf_k_dy))
                assert res is not None
                sgn_k, ci_k = res
                lbl_k, _, coef_k = pauli_of_coset[ci_k]
                tot_sgn_k = sgn_k * (1 if coef_k == QC_ONE else -1)
                pf_str_dy = ("+" if tot_sgn_k == 1 else "-") + lbl_k
                assert pf_str_dy == steps_o[k][1], f"PF dyadic mismatch at {o}, k={k}"
                verified_pf_rev_dyadic += 1

    targets_by_orient = defaultdict(set)
    for o, k in verify_targets:
        targets_by_orient[o].add(k)

    verified_matrix_pairs = 0
    for o, k_set in sorted(targets_by_orient.items()):
        max_k = max(k_set)
        UW9_dy = U_W9_dy_by_orient[o]
        cur_dy = I16_dy
        steps_o = cut_lookup[o]["steps"]
        for k in range(max_k + 1):
            if k > 0:
                cur_dy = _dyadic_mul(cur_dy, UW9_dy)
            if k in k_set:
                ent_16, pf_vals_16 = exact_16x16_check(cur_dy)
                _, pf_str_stab, ent_stab = steps_o[k]
                assert ent_16 == ent_stab, f"Entropy mismatch at {o}, k={k}: {ent_16} vs {ent_stab}"
                if pf_str_stab == "0":
                    assert all(v == Q2_ZERO for v in pf_vals_16)
                else:
                    sgn = 1 if pf_str_stab[0] == "+" else -1
                    lbl = pf_str_stab[1:]
                    m = [1 if lbl[q] == "Z" else 0 for q in range(4)]
                    for idx in range(16):
                        dot = (m[0] * ((idx >> 3) & 1) + m[1] * ((idx >> 2) & 1) +
                               m[2] * ((idx >> 1) & 1) + m[3] * (idx & 1)) & 1
                        expected = (F(sgn * (1 if dot == 0 else -1)), F(0))
                        assert pf_vals_16[idx] == expected, f"PF mismatch at {o}, k={k}, idx={idx}"
                verified_matrix_pairs += 1

    print(f"[t={time.time()-t0:.2f}s] Direct 16x16 verification passed: {verified_matrix_pairs} Tensor-Basis (orient, k) pairs & {verified_pf_rev_dyadic} dyadic PF-revival pairs!", flush=True)

    # Analyze exact Boolean law on orient (o_0..o_7) for intermediate revivals & trajectory classes
    # Note EDGES9_1BASED = [(1,3), (3,4), (4,2), (4,5), (5,6), (6,7), (7,8), (8,9)]
    # Indices: o_0:(1,3), o_1:(3,4), o_2:(4,2), o_3:(4,5), o_4:(5,6), o_5:(6,7), o_6:(7,8), o_7:(8,9)
    family_records = []
    for sig, orients in sorted(traj_signatures.items(), key=lambda kv: (-len(kv[1]), kv[0])):
        pf_rev_list, s0_rev_list = sig
        o_sample = orients[0]
        # Check which bits (o_0..o_7) or pair-XORs are constant across this family!
        const_bits = {f"o_{i}": o_sample[i] for i in range(8) if len({o[i] for o in orients}) == 1}
        const_xors = {}
        for i in range(8):
            for j in range(i + 1, 8):
                vals = {o[i] ^ o[j] for o in orients}
                if len(vals) == 1:
                    const_xors[f"o_{i}^o_{j}"] = next(iter(vals))
        q_vals = sorted({-1 + (r_pos_by_orient[o][1] - 1) + (r_pos_by_orient[o][4] - 2) for o in orients})
        o2_eq_o3_vals = sorted({o[2] == o[3] for o in orients})
        # Check k=15 entropy across family
        k15_s_vals = sorted({tuple(cut_lookup[o]["k15_S"]) for o in orients})
        family_records.append({
            "cut_count": len(orients),
            "o2_eq_o3_values": o2_eq_o3_vals,
            "Q_r_values": q_vals,
            "k15_S_values": [list(x) for x in k15_s_vals],
            "interm_pf_revivals": [{"k": k, "P_F_k": pfs, "S_bits": list(sb)} for k, pfs, sb in pf_rev_list],
            "interm_s0_revivals": [{"k": k, "P_F_k": pfs} for k, pfs in s0_rev_list],
            "constant_orient_bits": const_bits,
            "constant_pair_xors": const_xors,
            "sample_orients": [list(o) for o in sorted(orients)[:4]],
            "all_orients": [list(o) for o in sorted(orients)],
        })

    # Per-k summary for k = 1..29
    per_k_revival_summary = {}
    for k in range(1, 30):
        pf_list = k_revival_cuts.get(k, [])
        s0_list = s0_revival_cuts.get(k, [])
        if pf_list or s0_list:
            q0_pf = sum(1 for o, _, _ in pf_list if o[2] == o[3])
            qpm_pf = sum(1 for o, _, _ in pf_list if o[2] != o[3])
            q0_s0 = sum(1 for o, _ in s0_list if o[2] == o[3])
            qpm_s0 = sum(1 for o, _ in s0_list if o[2] != o[3])
            paulis_at_k = Counter(pfs for _, pfs, _ in pf_list)
            s_at_k = Counter(sb for _, _, sb in pf_list)
            s0_paulis_at_k = Counter(pfs for _, pfs in s0_list)
            per_k_revival_summary[str(k)] = {
                "pf_revival_count": len(pf_list),
                "pf_Q0_count": q0_pf,
                "pf_Qpm1_count": qpm_pf,
                "pf_paulis": dict(sorted(paulis_at_k.items())),
                "pf_S_bits": {str(list(sb)): cnt for sb, cnt in sorted(s_at_k.items())},
                "s0_revival_count": len(s0_list),
                "s0_Q0_count": q0_s0,
                "s0_Qpm1_count": qpm_s0,
                "s0_PF_values": dict(sorted(s0_paulis_at_k.items())),
            }

    # =======================================================================
    # PART 2: Exact F_2 Subspace Anatomy of K_all, K_neutral, K_charged
    # =======================================================================
    # Build all 256 J(o) via source/sink conjugation in dyadic Z[sqrt(2)] (fast!)
    ord_bip = topo_orders_for_orient(bip_orient)
    J_bip_dy = dyadic_pow(U_W9_dy_by_orient[bip_orient], 15)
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

    # Collect 111 distinct J(o)
    J_distinct = {}
    for o, J_dy in J_dy_by_orient.items():
        J_q2 = dyadic_to_q2_mat(J_dy)
        k = q2_key(J_q2)
        if k not in J_distinct:
            r_pos = r_pos_by_orient[o]
            W9_15_e8 = e8.mat_of(lambda v, rr=r_pos: e8.mirror_root(rr, v))
            w_cols = tuple(sum(((W9_15_e8[r][c] % 2) << r) for r in range(8)) for c in range(8))
            J_distinct[k] = {
                "J_q2": J_q2,
                "w_cols": w_cols,
                "r_pos": r_pos,
                "o2_eq_o3": (o[2] == o[3]),
                "sample_orient": o,
            }
    assert len(J_distinct) == 111

    J_all = list(J_distinct.values())
    J_neut = [d for d in J_all if d["o2_eq_o3"]]
    J_chg = [d for d in J_all if not d["o2_eq_o3"]]
    assert len(J_neut) == 54 and len(J_chg) == 57

    I16_sp = (tuple(range(16)), (1,) * 16)
    negI16_sp = (tuple(range(16)), (-1,) * 16)

    def extract_kernel_in_2_1_8(J_subset):
        by_w = defaultdict(list)
        for d in J_subset:
            by_w[d["w_cols"]].append(d)
        reps_g0 = {c: lst[0]["J_q2"] for c, lst in by_w.items()}
        w_gens = list(reps_g0.keys())

        I8 = f2_mat_eye()
        Q_trans = {I8: q2_mat_eye(16)}
        q_w = deque([I8])
        while q_w:
            cur_q = q_w.popleft()
            cur_mat = Q_trans[cur_q]
            for w in w_gens:
                nxt_q = f2_mat_mul(w, cur_q)
                if nxt_q not in Q_trans:
                    Q_trans[nxt_q] = q2_mat_mul(reps_g0[w], cur_mat)
                    q_w.append(nxt_q)

        init_k_gens = []
        for w, lst in by_w.items():
            g0_inv = q2_mat_T(reps_g0[w])
            for d in lst[1:]:
                prod = q2_mat_mul(d["J_q2"], g0_inv)
                res = identify_in_2_1_8(prod)
                assert res is not None
                sgn, ci = res
                p_sp, s_sp = coset_sp[ci]
                init_k_gens.append((p_sp, tuple(sgn * x for x in s_sp)))

        for q_elt, rep_q in Q_trans.items():
            for w in w_gens:
                wq = f2_mat_mul(w, q_elt)
                rep_wq_inv = q2_mat_T(Q_trans[wq])
                sch = q2_mat_mul(reps_g0[w], q2_mat_mul(rep_q, rep_wq_inv))
                res = identify_in_2_1_8(sch)
                assert res is not None
                sgn, ci = res
                p_sp, s_sp = coset_sp[ci]
                init_k_gens.append((p_sp, tuple(sgn * x for x in s_sp)))

        def conj_sp_by_g0(M_q2, sp):
            perm, signs = sp
            A = [
                [M_q2[i][perm[j]] if signs[j] == 1 else (-M_q2[i][perm[j]][0], -M_q2[i][perm[j]][1])
                 for j in range(16)]
                for i in range(16)
            ]
            conj = q2_mat_mul(A, q2_mat_T(M_q2))
            res = identify_in_2_1_8(conj)
            assert res is not None
            sgn, ci = res
            p_sp, s_sp = coset_sp[ci]
            return (p_sp, tuple(sgn * x for x in s_sp))

        K_set = {I16_sp}
        todo = deque(set(init_k_gens))
        reps_list = list(reps_g0.values())
        while todo:
            g = todo.popleft()
            if g in K_set:
                continue
            g_inv = sp_inv(g)
            q_sub = deque(list(K_set))
            while q_sub:
                x = q_sub.popleft()
                for step in (g, g_inv):
                    y = sp_mul(step, x)
                    if y not in K_set:
                        K_set.add(y)
                        q_sub.append(y)
            for M_g0 in reps_list:
                cg = conj_sp_by_g0(M_g0, g)
                if cg not in K_set:
                    todo.append(cg)

        K_cosets = {sp_to_coset_sgn[sp][1] for sp in K_set}
        assert len(K_set) == 2 * len(K_cosets)  # -I is in K_set
        assert negI16_sp in K_set
        return K_set, K_cosets, len(Q_trans), by_w

    K_all_set, K_all_cosets, q_ord_all, by_w_all = extract_kernel_in_2_1_8(J_all)
    K_neut_set, K_neut_cosets, q_ord_neut, by_w_neut = extract_kernel_in_2_1_8(J_neut)
    K_chg_set, K_chg_cosets, q_ord_chg, by_w_chg = extract_kernel_in_2_1_8(J_chg)

    assert len(K_all_cosets) == 64 and len(K_all_set) == 128 and q_ord_all == 192
    assert len(K_neut_cosets) == 32 and len(K_neut_set) == 64 and q_ord_neut == 24
    assert len(K_chg_cosets) == 32 and len(K_chg_set) == 64 and q_ord_chg == 24

    # Build reference subspaces in F_2^8 (as sets of 0..255 ints)
    hd_r_ints = []
    hd_r_neut_ints = []
    hd_r_chg_ints = []
    for a in (0, 1):
        for b in (0, 1):
            for c in (0, 1):
                r = (1, 1 + a, 2, 3, 2 + b, 2, 1 + c, 1)
                ri = coset_to_int(tuple(x % 2 for x in r))
                hd_r_ints.append(ri)
                if -1 + a + b == 0:
                    hd_r_neut_ints.append(ri)
                else:
                    hd_r_chg_ints.append(ri)

    D4_span = f2_span_ints(hd_r_ints)
    D4_perp = f2_perp(D4_span)
    A3_neut_span = f2_span_ints(hd_r_neut_ints)
    A3_chg_span = f2_span_ints(hd_r_chg_ints)
    c_PF_perp = f2_perp([c_PF_int])
    D5_span = f2_span_ints([1 << i for i in range(5)])
    A3_16D_span = f2_span_ints([1 << 6, 1 << 7])
    c_THETA_int = coset_to_int(tuple(x % 2 for x in e8.THETA))
    A3_E9_span = f2_span_ints([1 << 6, 1 << 7, c_THETA_int])

    # Roots mod 2 dictionary for naming cosets cleanly
    roots_mod2_map = defaultdict(list)
    for r in e8.ROOTS:
        if e8.height(r) > 0:
            roots_mod2_map[coset_to_int(tuple(x % 2 for x in r))].append(r)

    # Also check linear charge forms mod 2 / integer-cleared dual vectors!
    # In tower/charges.py:
    # q3 = 3*v[1] - 4*v[3] + 3*v[4]  -> mod 2: v[1] + v[4] (Wait: pairing vs ceiling coordinate!)
    # Let's represent linear forms on E8 roots as dual vectors w in Q^8 (pair(w, v) = form(v)),
    # or check pair_mod2 against simple roots!
    # Wait: v[j] for E8 vector v = sum c_i alpha_i is literally c_j!
    # Wait: in tower/e8.py, v is in simple-root coordinates!
    # Let's check: any F_2 functional f: F_2^8 -> F_2 has a unique dual coset u in F_2^8 such that f(c) == pair_mod2(u, c)!
    # Because pair_mod2 is nondegenerate on F_2^8 (det(Cartan) = 1)!
    # Let's solve for the dual coset u of standard linear functionals (v[i], q3 mod 2, 3*Y mod 2, 2*T3 mod 2, 8*Z_GUT mod 2, HML_cleared mod 2)!
    def dual_coset_of_form(fn_mod2):
        # fn_mod2(c_int) in {0, 1}
        targets = [fn_mod2(1 << i) for i in range(8)]
        matches = [
            u for u in range(256)
            if [pair_mod2(int_to_coset(u), int_to_coset(1 << i)) for i in range(8)] == targets
        ]
        assert len(matches) == 1
        return matches[0]

    # Wait: let's check integer-cleared forms on E8 simple-root coordinates v = (v0..v7):
    # v[5] mod 2 -> P_F (c_PF_int)! Verify!
    assert dual_coset_of_form(lambda ci: int_to_coset(ci)[5]) == c_PF_int
    form_duals = {
        "v5_PF": dual_coset_of_form(lambda ci: int_to_coset(ci)[5]),
        "q3_mod2_v1_plus_v4": dual_coset_of_form(lambda ci: (int_to_coset(ci)[1] ^ int_to_coset(ci)[4])),
        "2T3_mod2_v3": dual_coset_of_form(lambda ci: int_to_coset(ci)[3]),
        "6Y_mod2_v3": dual_coset_of_form(lambda ci: int_to_coset(ci)[3]),
        "v1_weak_ceil": dual_coset_of_form(lambda ci: int_to_coset(ci)[1]),
        "v4_hyper_ceil": dual_coset_of_form(lambda ci: int_to_coset(ci)[4]),
        "v6": dual_coset_of_form(lambda ci: int_to_coset(ci)[6]),
        "v7": dual_coset_of_form(lambda ci: int_to_coset(ci)[7]),
    }

    # Also compute exact integer-cleared dual vector of Z_GUT = (5 T3 - 3 Y)/8 = (5 v[1] - 3 v[4])/8
    # Wait: 5*T3 - 3*Y = 5*(v[1] - v[3]/2) - 3*(v[4] - 5*v[3]/6) = 5*v[1] - 3*v[4]!
    # That is ALREADY an integer form 5*v[1] - 3*v[4]!! Its mod 2 reduction is v[1] + v[4] == q3 mod 2!
    # Wait: let's check 8*Z_GUT = 5*v[1] - 3*v[4] in tower/charges.py!
    for v_test in [e8.node(i) for i in range(8)]:
        assert 5 * charges.weak(v_test) - 3 * charges.hyper_A(v_test) == 5 * v_test[1] - 3 * v_test[4]
    # And what about HML = v[5] - (2/3) v[3] -> cleared by 3: 3*v[5] - 2*v[3], mod 2 is v[5] = P_F!

    def describe_coset(ci):
        c = int_to_coset(ci)
        lbl, _, _ = pauli_of_coset[ci]
        rm2 = roots_mod2_map.get(ci, [])
        return {
            "coset": list(c),
            "coset_int": ci,
            "simple_combo": format_coset_combo(ci),
            "pauli_4q": lbl,
            "q_e8": q_e8(c),
            "in_D4": ci in D4_span,
            "in_D4_perp": ci in D4_perp,
            "in_D5": ci in D5_span,
            "in_A3_16D": ci in A3_16D_span,
            "root_mod2_count": len(rm2),
            "sample_root_mod2": list(rm2[0]) if rm2 else None,
        }

    def analyze_kernel(name, K_cosets, w_gens_dict):
        basis_ints = f2_basis_rref(K_cosets)
        perp_cosets = f2_perp(K_cosets)
        perp_basis = f2_basis_rref(perp_cosets)
        assert len(K_cosets) == (1 << len(basis_ints))
        assert len(perp_cosets) == (1 << len(perp_basis))
        assert len(basis_ints) + len(perp_basis) == 8

        # Check directly generated cosets from J(o) * J(o') for pairs with same w_cols
        same_w_ratios = set()
        for w, lst in w_gens_dict.items():
            for d1 in lst:
                g1T = q2_mat_T(d1["J_q2"])
                for d2 in lst:
                    res = identify_in_2_1_8(q2_mat_mul(d2["J_q2"], g1T))
                    assert res is not None
                    same_w_ratios.add(res[1])
        same_w_span = f2_span_ints(same_w_ratios)

        # Check W-fixed subspace in F_2^8 for this group's mod-2 Weyl generators
        w_mats = list(w_gens_dict.keys())
        fixed_sub = {
            x for x in range(256)
            if all(f2_mat_apply_int(wm, x) == x for wm in w_mats)
        }

        return {
            "name": name,
            "dim": len(basis_ints),
            "coset_count": len(K_cosets),
            "perp_dim": len(perp_basis),
            "perp_coset_count": len(perp_cosets),
            "rref_basis": [describe_coset(ci) for ci in basis_ints],
            "perp_rref_basis": [describe_coset(ci) for ci in perp_basis],
            "perp_all_nonzero_cosets": [describe_coset(ci) for ci in sorted(perp_cosets) if ci != 0],
            "contains_D4": D4_span.issubset(K_cosets),
            "contains_D4_perp": D4_perp.issubset(K_cosets),
            "inside_c_PF_perp": K_cosets.issubset(c_PF_perp),
            "inside_D4_plus_D4_perp": K_cosets.issubset(D4_span | f2_span_ints(list(D4_span) + list(D4_perp))),
            "dim_intersection_with_D4_perp": len(f2_basis_rref(K_cosets & D4_perp)),
            "dim_intersection_with_D5": len(f2_basis_rref(K_cosets & D5_span)),
            "dim_intersection_with_A3_16D": len(f2_basis_rref(K_cosets & A3_16D_span)),
            "same_w_ratios_coset_count": len(same_w_ratios),
            "same_w_ratios_span_dim": len(f2_basis_rref(same_w_span)),
            "same_w_ratios_span_equals_K": same_w_span == K_cosets,
            "W_fixed_subspace_in_F2_8_dim": len(f2_basis_rref(fixed_sub)),
            "W_fixed_subspace_equals_K_perp": fixed_sub == perp_cosets,
            "W_fixed_subspace_contains_K_perp": perp_cosets.issubset(fixed_sub),
            "q_e8_on_K_counts": dict(Counter(q_e8(int_to_coset(ci)) for ci in K_cosets)),
            "q_e8_on_perp_counts": dict(Counter(q_e8(int_to_coset(ci)) for ci in perp_cosets)),
        }

    k_all_info = analyze_kernel("K_all", K_all_cosets, by_w_all)
    k_neut_info = analyze_kernel("K_neutral", K_neut_cosets, by_w_neut)
    k_chg_info = analyze_kernel("K_charged", K_chg_cosets, by_w_chg)

    # Check relationships among K_all, K_neutral, K_charged, D4, D4_perp
    K_n_inter_c = K_neut_cosets & K_chg_cosets
    K_n_plus_c = f2_span_ints(list(K_neut_cosets) + list(K_chg_cosets))
    D4_inter_perp = D4_span & D4_perp
    D4_plus_perp = f2_span_ints(list(D4_span) + list(D4_perp))

    relations = {
        "D4_dim": len(f2_basis_rref(D4_span)),
        "D4_basis": [describe_coset(ci) for ci in f2_basis_rref(D4_span)],
        "D4_perp_dim": len(f2_basis_rref(D4_perp)),
        "D4_perp_basis": [describe_coset(ci) for ci in f2_basis_rref(D4_perp)],
        "D4_inter_D4_perp_dim": len(f2_basis_rref(D4_inter_perp)),
        "D4_inter_D4_perp_basis": [describe_coset(ci) for ci in f2_basis_rref(D4_inter_perp)],
        "D4_plus_D4_perp_dim": len(f2_basis_rref(D4_plus_perp)),
        "D4_plus_D4_perp_equals_K_all": D4_plus_perp == K_all_cosets,
        "A3_neut_dim": len(f2_basis_rref(A3_neut_span)),
        "A3_neut_basis": [describe_coset(ci) for ci in f2_basis_rref(A3_neut_span)],
        "A3_chg_dim": len(f2_basis_rref(A3_chg_span)),
        "A3_chg_basis": [describe_coset(ci) for ci in f2_basis_rref(A3_chg_span)],
        "K_neut_subset_K_all": K_neut_cosets.issubset(K_all_cosets),
        "K_chg_subset_K_all": K_chg_cosets.issubset(K_all_cosets),
        "K_neut_plus_K_chg_equals_K_all": K_n_plus_c == K_all_cosets,
        "K_neut_inter_K_chg_dim": len(f2_basis_rref(K_n_inter_c)),
        "K_neut_inter_K_chg_equals_D4": K_n_inter_c == D4_span,
        "K_neut_inter_K_chg_basis": [describe_coset(ci) for ci in f2_basis_rref(K_n_inter_c)],
        "K_neut_equals_A3_neut_plus_D4_perp": f2_span_ints(list(A3_neut_span) + list(D4_perp)) == K_neut_cosets,
        "K_chg_equals_A3_chg_plus_D4_perp": f2_span_ints(list(A3_chg_span) + list(D4_perp)) == K_chg_cosets,
        "form_duals": {k: describe_coset(v) for k, v in form_duals.items()},
    }

    # Also compute exact 4-qubit Pauli decompositions of a clean generating set of K_all, K_neut, K_chg
    # Notice D4_inter_perp (2-dim) + complement in D4 (2-dim) + complement in D4_perp (2-dim)!
    elapsed = round(time.time() - t0, 3)

    results = {
        "runtime_seconds": elapsed,
        "part1_256cut_chirality_and_s0": {
            "total_cuts": 256,
            "verified_256_cuts_x_8_conj": verified_256_conj,
            "verified_pf_rev_dyadic_pairs": verified_pf_rev_dyadic,
            "verified_16x16_matrix_pairs": verified_matrix_pairs,
            "pair_15_mismatches": pair_15_mismatch_count,
            "k15_PF_mismatches": pf_exp_15_mismatch_count,
            "m0_zero_count_when_diagonal": m0_zero_count,
            "flip_counts_vplus_vminus_when_not_pm_PF": {str(k): v for k, v in sorted(flip_counts_when_not_pm_PF.items())},
            "per_k_revival_summary": per_k_revival_summary,
            "trajectory_families_count": len(family_records),
            "trajectory_families": family_records,
        },
        "part2_J_kernel_f2_anatomy": {
            "K_all": k_all_info,
            "K_neutral": k_neut_info,
            "K_charged": k_chg_info,
            "relations": relations,
        },
    }

    out_path = "<local-path>"
    with open(out_path, "w") as f:
        json.dump(results, f, indent=2)

    print(f"\n=== RUN 1538 COMPLETE ({elapsed:.3f}s) ===")
    print("PART 1: Per-k revival summary (k=1..29):")
    for k_str, info in sorted(per_k_revival_summary.items(), key=lambda kv: int(kv[0])):
        print(f"  k={k_str:>2s}: PF_rev={info['pf_revival_count']} (Q0:{info['pf_Q0_count']}, Q+-1:{info['pf_Qpm1_count']}) "
              f"paulis={info['pf_paulis']} S={info['pf_S_bits']} | S0_rev={info['s0_revival_count']} (Q0:{info['s0_Q0_count']}, Q+-1:{info['s0_Qpm1_count']}) PF={info['s0_PF_values']}")
    print(f"  m0_zero_count_when_diagonal: {m0_zero_count}")
    print(f"  flip_counts_vplus_vminus_when_not_pm_PF: {dict(flip_counts_when_not_pm_PF)}")
    print(f"  Trajectory families ({len(family_records)}):")
    for idx_f, fam in enumerate(family_records):
        print(f"    Family {idx_f+1}: {fam['cut_count']} cuts, o2==o3:{fam['o2_eq_o3_values']}, Q:{fam['Q_r_values']}, "
              f"k15_S={fam['k15_S_values']}, const_bits={fam['constant_orient_bits']}, const_xors={fam['constant_pair_xors']}")
        print(f"      interm_pf={fam['interm_pf_revivals']}")
        print(f"      interm_s0={fam['interm_s0_revivals']}")

    print("\nPART 2: J(o) kernel F_2 & Pauli anatomy:")
    for kinfo in (k_all_info, k_neut_info, k_chg_info):
        print(f"  {kinfo['name']}: dim={kinfo['dim']} ({kinfo['coset_count']} cosets), perp_dim={kinfo['perp_dim']} "
              f"| in c_PF^perp={kinfo['inside_c_PF_perp']}, contains D4={kinfo['contains_D4']}, contains D4^perp={kinfo['contains_D4_perp']}")
        print(f"    same_w_ratios_span==K: {kinfo['same_w_ratios_span_equals_K']} (ratios={kinfo['same_w_ratios_coset_count']}, span_dim={kinfo['same_w_ratios_span_dim']})")
        print(f"    W_fixed_subspace_dim: {kinfo['W_fixed_subspace_in_F2_8_dim']}, == K^perp: {kinfo['W_fixed_subspace_equals_K_perp']}, contains K^perp: {kinfo['W_fixed_subspace_contains_K_perp']}")
        print("    RREF basis:")
        for b in kinfo["rref_basis"]:
            print(f"      {b['coset']}  pauli={b['pauli_4q']}  q={b['q_e8']}  combo={b['simple_combo']}")
        print("    Perp RREF basis:")
        for b in kinfo["perp_rref_basis"]:
            print(f"      {b['coset']}  pauli={b['pauli_4q']}  q={b['q_e8']}  combo={b['simple_combo']}  root_cnt={b['root_mod2_count']}")
        print("    All nonzero perp cosets:")
        for b in kinfo["perp_all_nonzero_cosets"]:
            print(f"      {b['coset']}  pauli={b['pauli_4q']}  q={b['q_e8']}  combo={b['simple_combo']}")

    print("  Relations:")
    for rk in (
        "D4_dim", "D4_perp_dim", "D4_inter_D4_perp_dim", "D4_plus_D4_perp_dim",
        "D4_plus_D4_perp_equals_K_all", "K_neut_subset_K_all", "K_chg_subset_K_all",
        "K_neut_plus_K_chg_equals_K_all", "K_neut_inter_K_chg_dim", "K_neut_inter_K_chg_equals_D4",
        "K_neut_equals_A3_neut_plus_D4_perp", "K_chg_equals_A3_chg_plus_D4_perp",
    ):
        print(f"    {rk}: {relations[rk]}")
    print("    K_neut inter K_chg basis:")
    for b in relations["K_neut_inter_K_chg_basis"]:
        print(f"      {b['coset']}  pauli={b['pauli_4q']}  q={b['q_e8']}  combo={b['simple_combo']}")
    print("    D4 basis:")
    for b in relations["D4_basis"]:
        print(f"      {b['coset']}  pauli={b['pauli_4q']}  q={b['q_e8']}  combo={b['simple_combo']}")
    print("    D4_perp basis:")
    for b in relations["D4_perp_basis"]:
        print(f"      {b['coset']}  pauli={b['pauli_4q']}  q={b['q_e8']}  combo={b['simple_combo']}")
    print("    form_duals:")
    for fk, fb in relations["form_duals"].items():
        print(f"      {fk}: {fb['coset']} pauli={fb['pauli_4q']} combo={fb['simple_combo']}")


if __name__ == "__main__":
    main()

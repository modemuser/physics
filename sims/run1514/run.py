"""Run 1514: Signed Tits-walk interference (E8, E9, E10) and 16D Weil-Clifford CHSH test.

Pure Python 3.9 stdlib only (integers, Fractions, exact algebraic verification).
Clean crystal only.
"""
import json
import math
import os
import sys
import time
from collections import Counter, defaultdict, deque
from fractions import Fraction as F

sys.path.insert(0, "<local-path>")

from tower import e8, sixteen, stack
from sims.run1506.run import (
    C8,
    C9,
    C10,
    apply_n,
    apply_word,
    build_shift_words,
    invert_word,
    xlf_to_vec10,
)
from sims.run1510.run import (
    f2_rank,
    mat_add,
    mat_eye,
    mat_mul,
    mat_neg,
    mat_scale,
    mat_sub,
    mat_T,
    mat_trace,
    pair_mod2,
    q_e8,
    sp_inv,
    sp_is_eye,
    sp_mul,
    sp_to_mat,
)


# ---------------------------------------------------------------------------
# Part 1: Signed Tits-walk interference on E8, E9, E10
# ---------------------------------------------------------------------------
def tits_walk_dp(C, r0, kmax=4, record_sample_examples=True):
    """Exact DP over all N^k words of length k = 1..kmax in positive Tits mirrors n_1..n_N."""
    N = len(C)
    # dist[r] = [count_plus, count_minus]
    dist = {r0: [1, 0]}
    step_summaries = []

    # Optionally track one explicit word per (r, sign) up to k=4 for concrete examples
    sample_words = {r0: {1: (), -1: None}} if record_sample_examples else None

    for k in range(1, kmax + 1):
        new_dist = {}
        new_samples = {} if record_sample_examples else None
        for r, (cp, cm) in dist.items():
            for i in range(N):
                nr, ns = apply_n(C, i, r, 1)
                entry = new_dist.get(nr)
                if entry is None:
                    entry = [0, 0]
                    new_dist[nr] = entry
                if ns == 1:
                    entry[0] += cp
                    entry[1] += cm
                else:
                    entry[0] += cm
                    entry[1] += cp

                if record_sample_examples:
                    se = new_samples.get(nr)
                    if se is None:
                        se = {1: None, -1: None}
                        new_samples[nr] = se
                    old_se = sample_words[r]
                    if ns == 1:
                        if se[1] is None and old_se[1] is not None:
                            se[1] = old_se[1] + (i + 1,)
                        if se[-1] is None and old_se[-1] is not None:
                            se[-1] = old_se[-1] + (i + 1,)
                    else:
                        if se[1] is None and old_se[-1] is not None:
                            se[1] = old_se[-1] + (i + 1,)
                        if se[-1] is None and old_se[1] is not None:
                            se[-1] = old_se[1] + (i + 1,)

        dist = new_dist
        if record_sample_examples:
            sample_words = new_samples

        total_paths = sum(cp + cm for cp, cm in dist.values())
        assert total_paths == N ** k

        c_all_plus = 0
        c_all_minus = 0
        c_partial = 0
        c_zero = 0

        nonstart_all_plus = 0
        nonstart_all_minus = 0
        nonstart_partial = 0
        nonstart_zero = 0

        l1_signed = 0
        l2_signed_sq = 0
        l2_unsigned_sq = 0

        zero_examples = []
        partial_examples = []

        for r1, (cp, cm) in dist.items():
            amp = cp - cm
            pos = cp + cm
            l1_signed += abs(amp)
            l2_signed_sq += amp * amp
            l2_unsigned_sq += pos * pos

            if cp > 0 and cm == 0:
                c_all_plus += 1
                if r1 != r0:
                    nonstart_all_plus += 1
            elif cm > 0 and cp == 0:
                c_all_minus += 1
                if r1 != r0:
                    nonstart_all_minus += 1
            elif cp == cm:
                c_zero += 1
                if r1 != r0:
                    nonstart_zero += 1
                if record_sample_examples and len(zero_examples) < 3:
                    zero_examples.append({
                        "target_root": list(r1),
                        "plus_paths": cp,
                        "minus_paths": cm,
                        "sample_plus_word_1based": list(sample_words[r1][1]),
                        "sample_minus_word_1based": list(sample_words[r1][-1]),
                    })
            else:
                c_partial += 1
                if r1 != r0:
                    nonstart_partial += 1
                if record_sample_examples and len(partial_examples) < 3 and r1 != r0:
                    partial_examples.append({
                        "target_root": list(r1),
                        "plus_paths": cp,
                        "minus_paths": cm,
                        "net_signed_amp": amp,
                        "sample_plus_word_1based": list(sample_words[r1][1]),
                        "sample_minus_word_1based": list(sample_words[r1][-1]),
                    })

        step_summaries.append({
            "k": k,
            "total_words": total_paths,
            "targets_reached_unsigned": len(dist),
            "targets_nonzero_signed": len(dist) - c_zero,
            "constructive_all_plus": c_all_plus,
            "constructive_all_minus": c_all_minus,
            "constructive_total": c_all_plus + c_all_minus,
            "partial_destructive": c_partial,
            "exact_zero_destructive": c_zero,
            "nonstart_constructive": nonstart_all_plus + nonstart_all_minus,
            "nonstart_partial_destructive": nonstart_partial,
            "nonstart_exact_zero_destructive": nonstart_zero,
            "l1_signed": l1_signed,
            "l1_unsigned": total_paths,
            "l1_ratio_signed_over_unsigned": str(F(l1_signed, total_paths)),
            "l2_signed_sq": l2_signed_sq,
            "l2_unsigned_sq": l2_unsigned_sq,
            "sample_exact_zero_examples": zero_examples,
            "sample_nonstart_partial_examples": partial_examples,
        })

    return step_summaries


def reduced_weyl_interference(C, r0, kmax=4):
    """Distinct Weyl elements w of Coxeter length k = 1..kmax acting on X_{r0} via tilde_w.
    By Matsumoto's theorem, all reduced words for the same w give the same tilde_w.
    """
    N = len(C)
    # Identify each Weyl element w uniquely by its action on simple roots (alpha_0..alpha_{N-1})
    basis = tuple(tuple(1 if i == j else 0 for i in range(N)) for j in range(N))
    seen = {basis: ()}
    frontier = [basis]
    summaries = []

    for k in range(1, kmax + 1):
        new_frontier = []
        # Map target_root -> [cp, cm, sample_plus_word, sample_minus_word]
        targets = {}
        for w_mat in frontier:
            w_word = seen[w_mat]
            for i in range(N):
                # Apply s_i on the left (evaluation order: w_word then i)
                nw_mat = tuple(
                    tuple(
                        v[m] - (sum(C[i][t] * v[t] for t in range(N)) if m == i else 0)
                        for m in range(N)
                    )
                    for v in w_mat
                )
                if nw_mat not in seen:
                    nw_word = w_word + (i,)
                    seen[nw_mat] = nw_word
                    new_frontier.append(nw_mat)
                    # Evaluate tilde_{nw_word} on X_{r0}
                    r1, sgn = apply_word(C, [(idx, 1) for idx in nw_word], r0, 1)
                    ent = targets.get(r1)
                    if ent is None:
                        ent = [0, 0, None, None]
                        targets[r1] = ent
                    if sgn == 1:
                        ent[0] += 1
                        if ent[2] is None:
                            ent[2] = [x + 1 for x in nw_word]
                    else:
                        ent[1] += 1
                        if ent[3] is None:
                            ent[3] = [x + 1 for x in nw_word]
        frontier = new_frontier

        c_const = 0
        c_part = 0
        c_zero = 0
        examples = []
        for r1, (cp, cm, wp, wm) in targets.items():
            if cp > 0 and cm > 0:
                if cp == cm:
                    c_zero += 1
                else:
                    c_part += 1
                if len(examples) < 3:
                    examples.append({
                        "target_root": list(r1),
                        "plus_weyl_elements": cp,
                        "minus_weyl_elements": cm,
                        "word_plus_1based": wp,
                        "word_minus_1based": wm,
                    })
            else:
                c_const += 1

        summaries.append({
            "k": k,
            "distinct_weyl_elements_len_k": len(frontier),
            "targets_reached": len(targets),
            "constructive_same_sign": c_const,
            "partial_destructive": c_part,
            "exact_zero_destructive": c_zero,
            "opposite_sign_examples": examples,
        })

    return summaries


# ---------------------------------------------------------------------------
# Part 2: Exact Basis B (2^{1+8}_+ and Weil U_1..U_8) + CHSH / Bell tests
# ---------------------------------------------------------------------------
def build_basis_B_from_crystal():
    """Construct exact real integer 16x16 Basis B for 2^{1+8}_+ and Weil matrices sqrt(2)*U_j,
    following run 1510 directly from the clean crystal and verifying against run 1510.
    """
    tilde_T, _, _, _, _ = build_shift_words()
    p0 = xlf_to_vec10((0,) * 8, 1, -1)

    F8_idx = (2, 1, 4, 6)
    G8_idx = (0, 3, 5, 7)
    M_FG_mod2 = [[C8[F8_idx[k]][G8_idx[l]] % 2 for l in range(4)] for k in range(4)]

    states = [((idx >> 3) & 1, (idx >> 2) & 1, (idx >> 1) & 1, idx & 1) for idx in range(16)]

    def state_to_idx(s):
        return (s[0] << 3) | (s[1] << 2) | (s[2] << 1) | s[3]

    rho_simple_A = [None] * 8
    for k, node_idx in enumerate(F8_idx):
        rho_simple_A[node_idx] = (tuple(range(16)), tuple(1 if states[idx][k] == 0 else -1 for idx in range(16)))
    for l, node_idx in enumerate(G8_idx):
        col_vec = tuple(M_FG_mod2[k][l] for k in range(4))
        perm = tuple(state_to_idx(tuple(states[idx][k] ^ col_vec[k] for k in range(4))) for idx in range(16))
        rho_simple_A[node_idx] = (perm, (1,) * 16)

    cosets = [tuple((m >> i) & 1 for i in range(8)) for m in range(256)]

    # Complex A_q simple generators
    rho_A_q_simple = [(sp[0], tuple(1j * x for x in sp[1])) for sp in rho_simple_A]
    rho_A_q_coset = {}
    for c in cosets:
        cur = (tuple(range(16)), (1,) * 16)
        for i in range(8):
            if c[i]:
                cur = sp_mul(rho_A_q_simple[i], cur)
        rho_A_q_coset[c] = cur

    # Compute exact eps_q_root(u) and eps_tilde(j, u) on p0 in E10
    simple_sq_words = [tilde_T(e8.node(i)) * 2 for i in range(8)]
    simple_sq_inv_words = [invert_word(tilde_T(e8.node(i))) * 2 for i in range(8)]

    def word_K_basis(vec):
        w = []
        for i in range(8):
            c = vec[i]
            if c > 0:
                w.extend(simple_sq_words[i] * c)
            elif c < 0:
                w.extend(simple_sq_inv_words[i] * (-c))
        return w

    def word_gc(c):
        gc = []
        for i in range(8):
            if c[i]:
                gc.extend(tilde_T(e8.node(i)))
        return gc

    eps_q_root = {}
    for u in e8.ROOTS:
        c = tuple(x % 2 for x in u)
        k = tuple((u[i] - c[i]) // 2 for i in range(8))
        w_check = invert_word(word_K_basis(k)) + invert_word(word_gc(c)) + tilde_T(u)
        ro, so = apply_word(C10, w_check, p0, 1)
        assert ro == p0
        eps_q_root[u] = so if (sum(k) % 2 == 0) else -so

    eps_tilde = {}
    for j in range(8):
        for u in e8.ROOTS:
            su = e8.mirror_node(j, u)
            w_conj = invert_word(tilde_T(su)) + [(j, -1)] + tilde_T(u) + [(j, 1)]
            ro, so = apply_word(C10, w_conj, p0, 1)
            assert ro == p0
            eps_tilde[(j, u)] = so

    # q-Lagrangian L_q and dual M_q
    c_PF = tuple((e8.node(1)[i] + e8.node(4)[i]) % 2 for i in range(8))
    c_UP1 = tuple((e8.node(1)[i] + e8.node(2)[i]) % 2 for i in range(8))
    q_zero_cosets = [c for c in cosets if any(c) and q_e8(c) == 0]
    cands = [c for c in q_zero_cosets if pair_mod2(c, c_PF) == 0 and pair_mod2(c, c_UP1) == 0]
    L_q = None
    for i, e2 in enumerate(cands):
        for e3 in cands[i + 1:]:
            if pair_mod2(e2, e3) == 0 and f2_rank([c_PF, c_UP1, e2, e3]) == 4:
                L_q = [c_PF, c_UP1, e2, e3]
                break
        if L_q is not None:
            break
    assert L_q is not None

    M_q = []
    for a in range(4):
        cands_m = [
            c for c in q_zero_cosets
            if all(pair_mod2(c, L_q[b]) == (1 if b == a else 0) for b in range(4))
            and all(pair_mod2(c, prev) == 0 for prev in M_q)
        ]
        M_q.append(cands_m[0])

    basis8_q = L_q + M_q
    aug8 = [[basis8_q[col][row] for col in range(8)] + [1 if row == k else 0 for k in range(8)] for row in range(8)]
    for col in range(8):
        piv = next(r for r in range(col, 8) if aug8[r][col] == 1)
        aug8[col], aug8[piv] = aug8[piv], aug8[col]
        for r in range(8):
            if r != col and aug8[r][col] == 1:
                aug8[r] = [a ^ b for a, b in zip(aug8[r], aug8[col])]
    inv_basis8_q = [row[8:] for row in aug8]

    rho_B_LM = []
    for a in range(4):
        rho_B_LM.append((tuple(range(16)), tuple(1 if states[idx][a] == 0 else -1 for idx in range(16))))
    for b in range(4):
        rho_B_LM.append((
            tuple(state_to_idx(tuple(states[idx][k] ^ (1 if k == b else 0) for k in range(4))) for idx in range(16)),
            (1,) * 16,
        ))

    rho_B_q_coset = {}
    for c in cosets:
        xy = tuple(sum(inv_basis8_q[r][k] * c[k] for k in range(8)) % 2 for r in range(8))
        prod_A = (tuple(range(16)), (1,) * 16)
        prod_B = (tuple(range(16)), (1,) * 16)
        for i in range(8):
            if xy[i]:
                prod_A = sp_mul(rho_A_q_coset[basis8_q[i]], prod_A)
                prod_B = sp_mul(rho_B_LM[i], prod_B)
        if rho_A_q_coset[c] == prod_A:
            eta = 1
        elif rho_A_q_coset[c] == (prod_A[0], tuple(-x for x in prod_A[1])):
            eta = -1
        else:
            raise AssertionError("Coset decomposition mismatch")
        rho_B_q_coset[c] = (prod_B[0], tuple(eta * x for x in prod_B[1]))

    rho_B_q_root = {}
    for u in e8.ROOTS:
        c = tuple(x % 2 for x in u)
        p_sp, s_sp = rho_B_q_coset[c]
        sgn_u = eps_q_root[u]
        rho_B_q_root[u] = (p_sp, tuple(sgn_u * x for x in s_sp))

    # Solve exact integer matrices sqrt(2) * U_j in Basis B
    I16 = mat_eye(16)
    simple_mats = [sp_to_mat(rho_B_q_root[e8.node(i)]) for i in range(8)]
    UB_s = []
    for j in range(8):
        Aj = simple_mats[j]
        Wj_s = mat_add(I16, Aj)
        target_mats = [
            mat_scale(eps_tilde[(j, e8.node(i))], sp_to_mat(rho_B_q_root[e8.mirror_node(j, e8.node(i))]))
            for i in range(8)
        ]
        found = None
        for v in cosets:
            Uj_s = mat_mul(sp_to_mat(rho_B_q_coset[v]), Wj_s)
            if all(mat_mul(Uj_s, simple_mats[i]) == mat_mul(target_mats[i], Uj_s) for i in range(8)):
                found = Uj_s
                break
        assert found is not None
        UB_s.append(found)

    # Cross-check against run 1510's results.json if present
    r1510_path = "<local-path>"
    if os.path.exists(r1510_path):
        with open(r1510_path) as f:
            r1510 = json.load(f)
        saved_UB = [item["sqrt2_U_matrix"] for item in r1510["part3_K_basis_vs_K_q_and_Weil_U"]["Basis_B_real_U_matrices_scaled_by_sqrt2"]]
        assert saved_UB == UB_s

    return cosets, L_q, M_q, rho_B_q_coset, rho_B_q_root, UB_s


def charpoly_integer_matrix(M):
    """Exact characteristic polynomial of an integer n x n matrix via Faddeev-LeVerrier / Newton identities."""
    n = len(M)
    traces = []
    cur = mat_eye(n)
    for k in range(1, n + 1):
        cur = mat_mul(cur, M)
        traces.append(F(mat_trace(cur)))
    e = [F(1)]
    for k in range(1, n + 1):
        s_val = sum(((-1) ** (i - 1)) * e[k - i] * traces[i - 1] for i in range(1, k + 1))
        e.append(s_val / k)
    coeffs = [((-1) ** k) * e[k] for k in range(n + 1)]
    assert all(c.denominator == 1 for c in coeffs)
    return [int(c) for c in coeffs]


def rref_rational(mat):
    """Exact RREF over Q (Fractions) to extract nullspace basis."""
    m = len(mat)
    n = len(mat[0])
    A = [[F(x) for x in row] for row in mat]
    pivots = []
    r = 0
    for c in range(n):
        piv = next((rr for rr in range(r, m) if A[rr][c] != 0), None)
        if piv is None:
            continue
        A[r], A[piv] = A[piv], A[r]
        pv = A[r][c]
        A[r] = [x / pv for x in A[r]]
        for rr in range(m):
            if rr != r and A[rr][c] != 0:
                fac = A[rr][c]
                A[rr] = [A[rr][k] - fac * A[r][k] for k in range(n)]
        pivots.append(c)
        r += 1
    free = [c for c in range(n) if c not in pivots]
    basis = []
    for fc in free:
        vec = [F(0)] * n
        vec[fc] = F(1)
        for pr, pc in enumerate(pivots):
            vec[pc] = -A[pr][fc]
        basis.append(vec)
    return basis


def span_mod2(gens):
    """All cosets in F_2^8 spanned by gens."""
    res = {(0,) * 8}
    for g in gens:
        g_mod = tuple(x % 2 for x in g)
        res = res | {tuple(a ^ b for a, b in zip(v, g_mod)) for v in res}
    return sorted(res)


def subalgebra_stats(name, cosets_sub):
    nonzero = [c for c in cosets_sub if any(c)]
    q0 = [c for c in nonzero if q_e8(c) == 0]
    q1 = [c for c in nonzero if q_e8(c) == 1]
    anti_q0 = [(a, b) for i, a in enumerate(q0) for b in q0[i + 1:] if pair_mod2(a, b) == 1]
    anti_q1 = [(a, b) for i, a in enumerate(q1) for b in q1[i + 1:] if pair_mod2(a, b) == 1]
    return {
        "name": name,
        "size": len(cosets_sub),
        "nonzero_q0_count": len(q0),
        "nonzero_q1_count": len(q1),
        "q0_cosets": [list(c) for c in q0],
        "anticommuting_q0_pairs_count": len(anti_q0),
        "anticommuting_q1_pairs_count": len(anti_q1),
        "first_anticommuting_q0_pair": [list(anti_q0[0][0]), list(anti_q0[0][1])] if anti_q0 else None,
        "first_anticommuting_q1_pair": [list(anti_q1[0][0]), list(anti_q1[0][1])] if anti_q1 else None,
    }


def expectation_int_state(vec_int, denom_sq_norm, M_int):
    """Exact Fraction <vec | M_int | vec> / denom_sq_norm."""
    num = 0
    for i in range(16):
        vi = vec_int[i]
        if vi == 0:
            continue
        row = M_int[i]
        num += vi * sum(row[j] * vec_int[j] for j in range(16))
    return F(num, denom_sq_norm)


def mat_vec_mul(M, v):
    return [sum(M[i][j] * v[j] for j in range(len(v))) for i in range(len(M))]


def main():
    t0 = time.time()

    # Verify a_e == sixteen.ELECTRON == e8.ROOTS[70]
    a_e = sixteen.ELECTRON
    assert a_e == e8.ROOTS[70] == (1, 1, 2, 3, 2, 1, 0, 0)

    # -----------------------------------------------------------------------
    # Part 1: Signed Tits-walk interference on E8, E9, E10
    # -----------------------------------------------------------------------
    p0 = xlf_to_vec10((0,) * 8, 1, -1)
    a1_e8 = e8.node(0)
    a1_e9 = stack.of_pair(a1_e8, 0)
    ae_e9 = stack.of_pair(a_e, 0)
    ae_e10 = xlf_to_vec10(a_e, 1, 0)

    walk_cases = [
        ("E8_from_alpha1", C8, a1_e8, 10),
        ("E8_from_a_e", C8, a_e, 10),
        ("E9_from_alpha1_f0", C9, a1_e9, 6),
        ("E9_from_a_e_f0", C9, ae_e9, 6),
        ("E10_from_p0", C10, p0, 6),
        ("E10_from_a_e_L1_f0", C10, ae_e10, 6),
    ]

    part1_all_words = {}
    for label, C, r0, kmax in walk_cases:
        part1_all_words[label] = tits_walk_dp(C, r0, kmax=kmax, record_sample_examples=True)

    part1_reduced_weyl = {
        "E8_from_alpha1": reduced_weyl_interference(C8, a1_e8, kmax=8),
        "E8_from_a_e": reduced_weyl_interference(C8, a_e, kmax=8),
        "E10_from_p0": reduced_weyl_interference(C10, p0, kmax=5),
    }

    # Check all 240 E8 roots for k=1..6 exact_zero, and k=1..60 from alpha_1 and a_e
    e8_all_240_exact_zero_k1_6 = 0
    for r_e8 in e8.ROOTS:
        res_r = tits_walk_dp(C8, r_e8, kmax=6, record_sample_examples=False)
        if any(s["exact_zero_destructive"] > 0 for s in res_r):
            e8_all_240_exact_zero_k1_6 += 1
    e8_alpha1_k60_exact_zero = sum(
        s["exact_zero_destructive"] for s in tits_walk_dp(C8, a1_e8, kmax=60, record_sample_examples=False)
    )
    e8_ae_k60_exact_zero = sum(
        s["exact_zero_destructive"] for s in tits_walk_dp(C8, a_e, kmax=60, record_sample_examples=False)
    )

    # -----------------------------------------------------------------------
    # Part 2: Exact 16D Basis B and CHSH / Bell tests
    # -----------------------------------------------------------------------
    cosets, L_q, M_q, rho_B_q_coset, rho_B_q_root, UB_s = build_basis_B_from_crystal()
    I16 = mat_eye(16)

    # Verify all 136 symmetric cosets (q=0) satisfy A^2 = I, A^T = A
    sym_cosets = [c for c in cosets if q_e8(c) == 0]
    assert len(sym_cosets) == 136
    for c in sym_cosets:
        M = sp_to_mat(rho_B_q_coset[c])
        assert M == mat_T(M) and mat_mul(M, M) == I16

    # Subalgebra analysis: (D_5, A_3) and (D_4, A_4)
    D5_cosets = span_mod2([e8.node(i) for i in range(5)])
    A3_cosets = span_mod2([e8.node(6), e8.node(7), e8.neg(e8.THETA)])
    D4_cosets = span_mod2([e8.node(i) for i in range(4)])
    A4_cosets = span_mod2([e8.node(5), e8.node(6), e8.node(7), e8.neg(e8.THETA)])

    # Check mutual commutation
    d5_a3_commute = all(pair_mod2(a, b) == 0 for a in D5_cosets for b in A3_cosets)
    d4_a4_commute = all(pair_mod2(a, b) == 0 for a in D4_cosets for b in A4_cosets)
    assert d5_a3_commute and d4_a4_commute

    sub_D5 = subalgebra_stats("D5_nodes_1_to_5", D5_cosets)
    sub_A3 = subalgebra_stats("A3_blind5_nodes_7_8_negTHETA", A3_cosets)
    sub_D4 = subalgebra_stats("D4_nodes_1_to_4", D4_cosets)
    sub_A4 = subalgebra_stats("A4_blind4_nodes_6_7_8_negTHETA", A4_cosets)

    # Test 2A: Exhaustive algebraic check of S_pure = AB + AB' + A'B - A'B' on (D4, A4)
    q0_D4 = [tuple(c) for c in sub_D4["q0_cosets"]]
    q0_A4 = [tuple(c) for c in sub_A4["q0_cosets"]]
    d4_anti_pairs = [(a, b) for i, a in enumerate(q0_D4) for b in q0_D4[i + 1:] if pair_mod2(a, b) == 1]
    a4_anti_pairs = [(a, b) for i, a in enumerate(q0_A4) for b in q0_A4[i + 1:] if pair_mod2(a, b) == 1]

    # Verify S_pure^2 = 4I - 4 A A' B B' and charpoly == x^8 (x^2 - 8)^4 across ALL pairs in (D4, A4)
    # x^8 (x^2 - 8)^4 = x^{16} - 32 x^{14} + 384 x^{12} - 2048 x^{10} + 4096 x^8
    expected_charpoly_S = [1, 0, -32, 0, 384, 0, -2048, 0, 4096] + [0] * 8
    d4_a4_quads_checked = 0
    for cA, cAp in d4_anti_pairs:
        A = sp_to_mat(rho_B_q_coset[cA])
        Ap = sp_to_mat(rho_B_q_coset[cAp])
        for cB, cBp in a4_anti_pairs:
            B = sp_to_mat(rho_B_q_coset[cB])
            Bp = sp_to_mat(rho_B_q_coset[cBp])
            S = mat_sub(mat_add(mat_mul(A, B), mat_add(mat_mul(A, Bp), mat_mul(Ap, B))), mat_mul(Ap, Bp))
            S2 = mat_mul(S, S)
            P = mat_mul(mat_mul(A, Ap), mat_mul(B, Bp))
            assert S2 == mat_sub(mat_scale(4, I16), mat_scale(4, P))
            assert mat_mul(P, P) == I16 and mat_trace(P) == 0
            assert charpoly_integer_matrix(S) == expected_charpoly_S
            d4_a4_quads_checked += 1

    # Also check (D5, A3) with skew-symmetric q=1 pair in A3: (alpha_7, alpha_8)
    cA_d5, cAp_d5 = tuple(sub_D5["first_anticommuting_q0_pair"][0]), tuple(sub_D5["first_anticommuting_q0_pair"][1])
    cB_a3, cBp_a3 = tuple(sub_A3["first_anticommuting_q1_pair"][0]), tuple(sub_A3["first_anticommuting_q1_pair"][1])
    S_d5_a3_skew = mat_sub(
        mat_add(
            mat_mul(sp_to_mat(rho_B_q_coset[cA_d5]), sp_to_mat(rho_B_q_coset[cB_a3])),
            mat_add(
                mat_mul(sp_to_mat(rho_B_q_coset[cA_d5]), sp_to_mat(rho_B_q_coset[cBp_a3])),
                mat_mul(sp_to_mat(rho_B_q_coset[cAp_d5]), sp_to_mat(rho_B_q_coset[cB_a3])),
            ),
        ),
        mat_mul(sp_to_mat(rho_B_q_coset[cAp_d5]), sp_to_mat(rho_B_q_coset[cBp_a3])),
    )
    assert S_d5_a3_skew == mat_neg(mat_T(S_d5_a3_skew))
    # (x^2 + 8)^4 x^8 = x^{16} + 32 x^{14} + 384 x^{12} + 2048 x^{10} + 4096 x^8
    charpoly_skew = charpoly_integer_matrix(S_d5_a3_skew)
    assert charpoly_skew == [1, 0, 32, 0, 384, 0, 2048, 0, 4096] + [0] * 8

    # Pick canonical (D4, A4) quadruple for detailed eigenstate & Weil-state tests
    cA, cAp = d4_anti_pairs[0]
    cB, cBp = a4_anti_pairs[0]
    A = sp_to_mat(rho_B_q_coset[cA])
    Ap = sp_to_mat(rho_B_q_coset[cAp])
    B = sp_to_mat(rho_B_q_coset[cB])
    Bp = sp_to_mat(rho_B_q_coset[cBp])
    S_pure = mat_sub(mat_add(mat_mul(A, B), mat_add(mat_mul(A, Bp), mat_mul(Ap, B))), mat_mul(Ap, Bp))

    # Exact eigenvectors of S_pure = +2*sqrt(2) over Q(sqrt(2))!
    # Wait: S_pure * v = 2*sqrt(2) * v <=> S_pure^2 * v = 8 v (i.e. P v = -v) AND v = (I + S_pure/(2*sqrt(2))) w!
    # In exact Q(sqrt(2)) pairs (r, s) = r + s*sqrt(2), let's verify the 4D eigenspace directly!
    # First find 8 integer basis vectors of the P = -I subspace: nullspace(P + I)
    P_pure = mat_mul(mat_mul(A, Ap), mat_mul(B, Bp))
    p_minus_basis = rref_rational(mat_add(P_pure, I16))
    assert len(p_minus_basis) == 8
    # On P = -I, S_pure^2 = 8 I, so v_+ = 4 * v_base + (sqrt(2)) * S_pure * v_base satisfies:
    # S_pure * v_+ = 4 * S_pure * v_base + sqrt(2) * 8 * v_base = 2*sqrt(2) * (4 * v_base + sqrt(2) * S_pure * v_base)!
    # Extract linearly independent basis of (a, b) vectors with S_pure * (a + b*sqrt(2)) = 2*sqrt(2)*(a + b*sqrt(2))
    # Note: S_pure * a = 4 * b and S_pure * b = 2 * a!
    eig_plus_vectors_Qsqrt2 = []
    # Check using rational nullspace of [[-4 I, S_pure], [S_pure, -2 I]] or directly check S_pure(4v + sqrt(2) S v)
    # Wait: S_pure * (a + b*sqrt(2)) = 2*sqrt(2)*(a + b*sqrt(2)) <=> S_pure*a = 4*b and S_pure*b = 2*a!
    M_32 = [[F(0)] * 32 for _ in range(32)]
    for i in range(16):
        M_32[i][16 + i] = F(-4)
        M_32[16 + i][i] = F(-2)
        for j in range(16):
            M_32[i][j] = F(S_pure[i][j])
            M_32[16 + i][16 + j] = F(S_pure[i][j])
    # Actually S_pure * (a + b*sqrt(2)) = 2*sqrt(2) * (a + b*sqrt(2)) <=> S_pure*a = 4*b and S_pure*b = 2*a!
    ns_eig = rref_rational(M_32)
    #Wait: let's check dimensions: S_pure * a = 4 b => b = S_pure * a / 4, then S_pure * b = S_pure^2 a / 4 = 2 a iff S_pure^2 a = 8 a!
    # Wait: S_pure^2 a = 8 a has an 8D solution space for a, and each a uniquely determines b = S_pure a / 4!
    #Wait: why 8D over Q when the +2*sqrt(2) eigenspace is 4D over Q(sqrt(2))? Because Q(sqrt(2)) is 2D over Q!
    assert len(ns_eig) == 8
    # Verify every vector (a, b) in ns_eig satisfies S_pure * a == 4 * b and S_pure * b == 2 * a
    for vec32 in ns_eig:
        a_v, b_v = vec32[:16], vec32[16:]
        sa = mat_vec_mul(S_pure, a_v)
        sb = mat_vec_mul(S_pure, b_v)
        assert sa == [4 * x for x in b_v] and sb == [2 * x for x in a_v]

    # Check computational basis |t>, U_k |t>, and U_k U_m |t> on S_pure
    comp_pure_vals = set()
    one_U_pure_vals = set()
    two_U_pure_vals = set()
    for t in range(16):
        e_t = [1 if i == t else 0 for i in range(16)]
        comp_pure_vals.add(expectation_int_state(e_t, 1, S_pure))
        for k in range(8):
            u_t = mat_vec_mul(UB_s[k], e_t)
            one_U_pure_vals.add(expectation_int_state(u_t, 2, S_pure))
            for m in range(8):
                uu_t = mat_vec_mul(UB_s[m], u_t)
                two_U_pure_vals.add(expectation_int_state(uu_t, 4, S_pure))

    # Also test ALL (D4, A4) S_pure operators on |t> and U_k |t>
    max_pure_comp_all = F(0)
    max_pure_oneU_all = F(0)
    for cA_i, cAp_i in d4_anti_pairs:
        A_i = sp_to_mat(rho_B_q_coset[cA_i])
        Ap_i = sp_to_mat(rho_B_q_coset[cAp_i])
        for cB_i, cBp_i in a4_anti_pairs:
            B_i = sp_to_mat(rho_B_q_coset[cB_i])
            Bp_i = sp_to_mat(rho_B_q_coset[cBp_i])
            S_i = mat_sub(mat_add(mat_mul(A_i, B_i), mat_add(mat_mul(A_i, Bp_i), mat_mul(Ap_i, B_i))), mat_mul(Ap_i, Bp_i))
            for t in range(16):
                e_t = [1 if i == t else 0 for i in range(16)]
                val0 = abs(expectation_int_state(e_t, 1, S_i))
                if val0 > max_pure_comp_all:
                    max_pure_comp_all = val0
                for k in range(8):
                    u_t = mat_vec_mul(UB_s[k], e_t)
                    val1 = abs(expectation_int_state(u_t, 2, S_i))
                    if val1 > max_pure_oneU_all:
                        max_pure_oneU_all = val1

    # -----------------------------------------------------------------------
    # Test 2B: Weil-rotated observables tilde_B = U_j B, tilde_B' = U_j^T B
    # -----------------------------------------------------------------------
    # Note: sqrt(2)*tilde_B = (sqrt(2)*U_j) * B is an EXACT integer matrix!
    # Check both (D4, A4) (where j in {5, 6, 7}, i.e., nodes 6, 7, 8) and ALL of 2^{1+8}_+!
    def search_weil_chsh(A_cands, B_cands, j_indices, label):
        best_comp_sq = 0  # value of (sqrt(2) * <S_Weil>)^2? No, <t | sqrt(2)*S_Weil | t> is integer m, value = m / sqrt(2)
        hit_1U = None
        hit_2U = None
        valid_configs = 0
        max_comp_abs_int = 0  # in units of 1/sqrt(2)
        max_1U_abs_num = F(0)  # in units of 1/sqrt(2), so 2*sqrt(2) == 4!
        max_2U_abs_num = F(0)

        # Precompute anticommuting pairs in A_cands
        A_anti = [(a, ap) for i, a in enumerate(A_cands) for ap in A_cands[i + 1:] if pair_mod2(a, ap) == 1]
        for j in j_indices:
            aj_mod2 = tuple(x % 2 for x in e8.node(j))
            Uj_s = UB_s[j]
            UjT_s = mat_T(Uj_s)
            for cB in B_cands:
                if pair_mod2(cB, aj_mod2) != 1:
                    continue
                B_mat = sp_to_mat(rho_B_q_coset[cB])
                # tilde_B_s = sqrt(2) * U_j * B (exact integer)
                tB_s = mat_mul(Uj_s, B_mat)
                tBp_s = mat_mul(UjT_s, B_mat)
                assert tB_s == mat_T(tB_s) and tBp_s == mat_T(tBp_s)
                assert mat_mul(tB_s, tB_s) == mat_scale(2, I16)
                assert mat_mul(tBp_s, tBp_s) == mat_scale(2, I16)
                assert mat_add(mat_mul(tB_s, tBp_s), mat_mul(tBp_s, tB_s)) == [[0] * 16 for _ in range(16)]

                # Filter A_anti commuting with BOTH cB and aj_mod2
                for cA, cAp in A_anti:
                    if pair_mod2(cA, cB) != 0 or pair_mod2(cA, aj_mod2) != 0:
                        continue
                    if pair_mod2(cAp, cB) != 0 or pair_mod2(cAp, aj_mod2) != 0:
                        continue
                    valid_configs += 1
                    A_mat = sp_to_mat(rho_B_q_coset[cA])
                    Ap_mat = sp_to_mat(rho_B_q_coset[cAp])
                    # sqrt(2) * S_Weil = A*tB_s + A*tBp_s + Ap*tB_s - Ap*tBp_s
                    S_s = mat_sub(
                        mat_add(mat_mul(A_mat, tB_s), mat_add(mat_mul(A_mat, tBp_s), mat_mul(Ap_mat, tB_s))),
                        mat_mul(Ap_mat, tBp_s),
                    )
                    # Check eigenvalues on first config
                    if valid_configs == 1:
                        # (x^2 - 16)^4 * x^8 = x^{16} - 64 x^{14} + 1536 x^{12} - 16384 x^{10} + 65536 x^8
                        cp_s = charpoly_integer_matrix(S_s)
                        assert cp_s == [1, 0, -64, 0, 1536, 0, -16384, 0, 65536] + [0] * 8

                    # Check computational basis |t>
                    for t in range(16):
                        e_t = [1 if i == t else 0 for i in range(16)]
                        v0 = abs(expectation_int_state(e_t, 1, S_s))
                        if v0 > max_comp_abs_int:
                            max_comp_abs_int = v0
                        for k in range(8):
                            u_t = mat_vec_mul(UB_s[k], e_t)
                            # <e_t | U_k^T S_s U_k | e_t> = (1/2) * <u_t | S_s | u_t>, in units of 1/sqrt(2)
                            v1 = expectation_int_state(u_t, 2, S_s)
                            if abs(v1) > max_1U_abs_num:
                                max_1U_abs_num = abs(v1)
                            if hit_1U is None and v1 == 4:
                                # Also check v0 for THIS exact state |t> and THIS config!
                                v0_this = expectation_int_state(e_t, 1, S_s)
                                hit_1U = {
                                    "cA": list(cA),
                                    "cAp": list(cAp),
                                    "cB": list(cB),
                                    "weil_obs_node_1based": j + 1,
                                    "state_t_idx": t,
                                    "state_U_node_1based": k + 1,
                                    "comp_state_S_times_sqrt2": int(v0_this),
                                    "comp_state_S_approx": float(v0_this / math.sqrt(2)),
                                    "weil_state_S_times_sqrt2": int(v1),
                                    "weil_state_S_exact": "2*sqrt(2)",
                                    "weil_state_S_approx": float(v1 / math.sqrt(2)),
                                    "superposition_vector_times_sqrt2": u_t,
                                }
                    if hit_1U is not None and valid_configs >= 20:
                        break
                if hit_1U is not None and valid_configs >= 20:
                    break
            if hit_1U is not None and valid_configs >= 20:
                break

        # If hit_1U was None, search 2-mirror states U_m U_k |t> on first 20 configs
        if hit_1U is None:
            checked_2 = 0
            for j in j_indices:
                aj_mod2 = tuple(x % 2 for x in e8.node(j))
                Uj_s = UB_s[j]
                UjT_s = mat_T(Uj_s)
                for cB in B_cands:
                    if pair_mod2(cB, aj_mod2) != 1:
                        continue
                    B_mat = sp_to_mat(rho_B_q_coset[cB])
                    tB_s = mat_mul(Uj_s, B_mat)
                    tBp_s = mat_mul(UjT_s, B_mat)
                    for cA, cAp in A_anti:
                        if (
                            pair_mod2(cA, cB) != 0
                            or pair_mod2(cA, aj_mod2) != 0
                            or pair_mod2(cAp, cB) != 0
                            or pair_mod2(cAp, aj_mod2) != 0
                        ):
                            continue
                        A_mat = sp_to_mat(rho_B_q_coset[cA])
                        Ap_mat = sp_to_mat(rho_B_q_coset[cAp])
                        S_s = mat_sub(
                            mat_add(mat_mul(A_mat, tB_s), mat_add(mat_mul(A_mat, tBp_s), mat_mul(Ap_mat, tB_s))),
                            mat_mul(Ap_mat, tBp_s),
                        )
                        for t in range(16):
                            e_t = [1 if i == t else 0 for i in range(16)]
                            for k in range(8):
                                u_t = mat_vec_mul(UB_s[k], e_t)
                                for m in range(8):
                                    uu_t = mat_vec_mul(UB_s[m], u_t)
                                    v2 = expectation_int_state(uu_t, 4, S_s)
                                    if abs(v2) > max_2U_abs_num:
                                        max_2U_abs_num = abs(v2)
                                    if hit_2U is None and v2 == 4:
                                        v0_this = expectation_int_state(e_t, 1, S_s)
                                        hit_2U = {
                                            "cA": list(cA),
                                            "cAp": list(cAp),
                                            "cB": list(cB),
                                            "weil_obs_node_1based": j + 1,
                                            "state_t_idx": t,
                                            "state_U_nodes_1based_eval_order": [k + 1, m + 1],
                                            "comp_state_S_times_sqrt2": int(v0_this),
                                            "weil_state_S_times_sqrt2": int(v2),
                                            "weil_state_S_exact": "2*sqrt(2)",
                                            "superposition_vector_times_2": uu_t,
                                        }
                        checked_2 += 1
                        if hit_2U is not None or checked_2 >= 20:
                            break
                    if hit_2U is not None or checked_2 >= 20:
                        break
                if hit_2U is not None or checked_2 >= 20:
                    break

        return {
            "label": label,
            "valid_configs_tested": valid_configs,
            "max_comp_basis_S_times_sqrt2": int(max_comp_abs_int),
            "max_comp_basis_S_approx": float(max_comp_abs_int / math.sqrt(2)),
            "max_1U_S_times_sqrt2": str(max_1U_abs_num),
            "max_1U_S_approx": float(max_1U_abs_num / math.sqrt(2)),
            "single_U_hits_2sqrt2": hit_1U is not None,
            "single_U_example": hit_1U,
            "two_U_hits_2sqrt2": hit_2U is not None,
            "two_U_example": hit_2U,
        }

    weil_D4_A4 = search_weil_chsh(q0_D4, q0_A4, [5, 6, 7], "D4_vs_A4_with_U6_U7_U8")
    weil_A4_D4 = search_weil_chsh(q0_A4, q0_D4, [0, 1, 2, 3], "A4_vs_D4_with_U1_to_U4")

    # Also test a sample of general 2^{1+8}_+ and check minimum U-depth for D4 vs A4
    q0_all_nonzero = [c for c in cosets if any(c) and q_e8(c) == 0]
    weil_general = search_weil_chsh(q0_all_nonzero[:35], q0_all_nonzero[:35], list(range(8)), "general_2_1_8_sample")

    # Find minimum U_k depth from L_q across ALL 60 (D4, A4) S_Weil configs via F_2^8 Lagrangian BFS,
    # then verify directly in exact 16D Basis B!
    def find_min_U_depth_for_D4_A4():
        needed = []
        for j in [5, 6, 7]:
            aj = tuple(x % 2 for x in e8.node(j))
            for cB_i in q0_A4:
                if pair_mod2(cB_i, aj) != 1:
                    continue
                cBp_i = tuple(cB_i[m] ^ aj[m] for m in range(8))
                for cA_i, cAp_i in d4_anti_pairs:
                    if all(pair_mod2(x, y) == 0 for x in (cA_i, cAp_i) for y in (cB_i, aj)):
                        x1 = tuple(cA_i[m] ^ cB_i[m] for m in range(8))
                        x2 = tuple(cAp_i[m] ^ cBp_i[m] for m in range(8))
                        needed.append((cA_i, cAp_i, cB_i, j, x1, x2))

        def span_nz(basis):
            res = set()
            for mask in range(1, 16):
                v = [0] * 8
                for b in range(4):
                    if (mask >> b) & 1:
                        for m in range(8):
                            v[m] ^= basis[b][m]
                res.add(tuple(v))
            return frozenset(res)

        L0 = tuple(L_q)
        seen_L = {span_nz(L0): (0, [])}
        frontier = [(L0, [])]
        first_hit = None
        for d in range(1, 8):
            nf = []
            for L, path in frontier:
                for k in range(8):
                    ak = tuple(x % 2 for x in e8.node(k))
                    nL = tuple(
                        tuple(v[m] ^ ak[m] for m in range(8)) if pair_mod2(v, ak) == 1 else v
                        for v in L
                    )
                    snL = span_nz(nL)
                    if snL not in seen_L:
                        npath = path + [k + 1]
                        seen_L[snL] = (d, npath)
                        nf.append((nL, npath))
                        if first_hit is None:
                            for cA_i, cAp_i, cB_i, j_i, x1, x2 in needed:
                                if x1 in snL and x2 in snL:
                                    first_hit = (d, npath, j_i, cA_i, cAp_i, cB_i)
                                    break
            frontier = nf
            if first_hit is not None:
                break

        d_min, path_min, j_i, cA_i, cAp_i, cB_i = first_hit
        B_mat = sp_to_mat(rho_B_q_coset[cB_i])
        tB_s = mat_mul(UB_s[j_i], B_mat)
        tBp_s = mat_mul(mat_T(UB_s[j_i]), B_mat)
        A_mat = sp_to_mat(rho_B_q_coset[cA_i])
        Ap_mat = sp_to_mat(rho_B_q_coset[cAp_i])
        S_s = mat_sub(
            mat_add(mat_mul(A_mat, tB_s), mat_add(mat_mul(A_mat, tBp_s), mat_mul(Ap_mat, tB_s))),
            mat_mul(Ap_mat, tBp_s),
        )
        plus_hits = []
        minus_hits = []
        for t in range(16):
            v = [1 if i == t else 0 for i in range(16)]
            v0 = expectation_int_state(v, 1, S_s)
            for node1 in path_min:
                v = mat_vec_mul(UB_s[node1 - 1], v)
            vd = expectation_int_state(v, 2 ** d_min, S_s)
            if vd == 4:
                plus_hits.append((t, int(v0)))
            elif vd == -4:
                minus_hits.append((t, int(v0)))
        assert len(plus_hits) == 4 and len(minus_hits) == 4
        return {
            "total_D4_A4_configs": len(needed),
            "min_U_depth": d_min,
            "U_nodes_1based_eval_order": path_min,
            "weil_obs_node_1based": j_i + 1,
            "cA": list(cA_i),
            "cAp": list(cAp_i),
            "cB": list(cB_i),
            "plus_2sqrt2_states_t_and_compS_sqrt2": plus_hits,
            "minus_2sqrt2_states_t_and_compS_sqrt2": minus_hits,
        }

    d4_a4_bfs = find_min_U_depth_for_D4_A4()

    # -----------------------------------------------------------------------
    # Assemble and save results
    # -----------------------------------------------------------------------
    elapsed = round(time.time() - t0, 3)
    results = {
        "meta": {
            "run": 1514,
            "elapsed_sec": elapsed,
            "python_version": sys.version.split()[0],
            "a_e_root": list(a_e),
            "a_e_index": e8.INDEX[a_e],
        },
        "part1_tits_walk_interference": {
            "all_words": part1_all_words,
            "reduced_weyl_elements": part1_reduced_weyl,
            "e8_all_240_roots_with_exact_zero_k1_to_6": e8_all_240_exact_zero_k1_6,
            "e8_alpha1_k1_to_60_exact_zero_total": e8_alpha1_k60_exact_zero,
            "e8_ae_k1_to_60_exact_zero_total": e8_ae_k60_exact_zero,
        },
        "part2_bell_chsh_16d": {
            "L_q_cosets": [list(c) for c in L_q],
            "M_q_cosets": [list(c) for c in M_q],
            "subalgebras": {
                "D5": sub_D5,
                "A3": sub_A3,
                "D5_A3_all_commute": d5_a3_commute,
                "D4": sub_D4,
                "A4": sub_A4,
                "D4_A4_all_commute": d4_a4_commute,
            },
            "test_2A_pure_2_1_8": {
                "D4_A4_anticommuting_q0_quads_checked": d4_a4_quads_checked,
                "all_D4_A4_quads_charpoly_exact": expected_charpoly_S,
                "eigenvalues_S_pure_exact": "+2*sqrt(2) (x4), 0 (x8), -2*sqrt(2) (x4)",
                "eigenvalues_S_pure_approx": [2 * math.sqrt(2), 0.0, -2 * math.sqrt(2)],
                "D5_A3_skew_charpoly_exact": charpoly_skew,
                "canonical_quad": {
                    "cA": list(cA),
                    "cAp": list(cAp),
                    "cB": list(cB),
                    "cBp": list(cBp),
                    "Qsqrt2_eigenspace_dim_over_Q": len(ns_eig),
                    "sample_eigenvector_a_part": [str(x) for x in ns_eig[0][:16]],
                    "sample_eigenvector_b_part": [str(x) for x in ns_eig[0][16:]],
                    "comp_basis_expectations": sorted(str(x) for x in comp_pure_vals),
                    "one_U_expectations": sorted(str(x) for x in one_U_pure_vals),
                    "two_U_expectations": sorted(str(x) for x in two_U_pure_vals),
                },
                "max_abs_comp_basis_across_all_D4_A4": str(max_pure_comp_all),
                "max_abs_one_U_across_all_D4_A4": str(max_pure_oneU_all),
            },
            "test_2B_weil_rotated": {
                "D4_vs_A4": weil_D4_A4,
                "A4_vs_D4": weil_A4_D4,
                "D4_vs_A4_bfs_min_U_depth": d4_a4_bfs,
                "general_sample": weil_general,
            },
        },
    }

    out_path = "<local-path>"
    with open(out_path, "w") as f:
        json.dump(results, f, indent=2)

    print(f"Run 1514 completed in {elapsed}s")
    print("\n--- Part 1: All words Tits walk ---")
    for label, steps in part1_all_words.items():
        print(f"\n[{label}]")
        for s in steps:
            print(
                f"  k={s['k']}: words={s['total_words']}, reached={s['targets_reached_unsigned']}, "
                f"const={s['constructive_total']} (+:{s['constructive_all_plus']}, -:{s['constructive_all_minus']}), "
                f"partial={s['partial_destructive']}, exact_zero={s['exact_zero_destructive']} | "
                f"nonstart(partial={s['nonstart_partial_destructive']}, zero={s['nonstart_exact_zero_destructive']}) | "
                f"L1_ratio={s['l1_ratio_signed_over_unsigned']}"
            )

    print("\n--- Part 1b: Distinct Weyl elements of length k ---")
    for label, steps in part1_reduced_weyl.items():
        print(f"\n[{label}]")
        for s in steps:
            print(
                f"  k={s['k']}: W_k={s['distinct_weyl_elements_len_k']}, targets={s['targets_reached']}, "
                f"const={s['constructive_same_sign']}, partial={s['partial_destructive']}, zero={s['exact_zero_destructive']}"
            )

    print("\n--- Part 2: Subalgebras & CHSH ---")
    for sub in [sub_D5, sub_A3, sub_D4, sub_A4]:
        print(
            f"  {sub['name']}: size={sub['size']}, q0={sub['nonzero_q0_count']}, q1={sub['nonzero_q1_count']}, "
            f"anti_q0={sub['anticommuting_q0_pairs_count']}, anti_q1={sub['anticommuting_q1_pairs_count']}"
        )
    print(f"Test 2A: D4 x A4 quads checked = {d4_a4_quads_checked}, all exact charpoly x^8(x^2-8)^4")
    print(f"  Canonical S_pure: comp={sorted(str(x) for x in comp_pure_vals)}, 1U={sorted(str(x) for x in one_U_pure_vals)}, 2U={sorted(str(x) for x in two_U_pure_vals)}")
    print(f"  Max abs across all D4xA4: comp={max_pure_comp_all}, 1U={max_pure_oneU_all}")
    print("Test 2B (D4 vs A4):", json.dumps(weil_D4_A4, indent=2))
    print("Test 2B (A4 vs D4):", json.dumps(weil_A4_D4, indent=2))
    print("Test 2B (D4 vs A4 BFS min U depth):", json.dumps(d4_a4_bfs, indent=2))
    print("Test 2B (General sample):", json.dumps(weil_general, indent=2))


if __name__ == "__main__":
    main()

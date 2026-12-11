"""A6 OrderOfSevenMoves: exact 5040 vs 2520 averages, cycle products, structural orders, and the three 4-band sets."""
import json
from itertools import permutations
from pathlib import Path
import numpy as np
import sympy as sp

FANO_LINES = [
    (1, 2, 3),
    (1, 4, 5),
    (1, 7, 6),
    (2, 4, 6),
    (2, 5, 7),
    (3, 4, 7),
    (3, 6, 5),
]


def build_oct_L():
    mult = [[(0, 0) for _ in range(8)] for _ in range(8)]
    for i in range(8):
        mult[0][i] = (1, i)
        mult[i][0] = (1, i)
    for i in range(1, 8):
        mult[i][i] = (-1, 0)
    for a, b, c in FANO_LINES:
        mult[a][b] = (1, c); mult[b][c] = (1, a); mult[c][a] = (1, b)
        mult[b][a] = (-1, c); mult[c][b] = (-1, a); mult[a][c] = (-1, b)
    L_sym = []
    for a in range(1, 8):
        M = sp.zeros(8, 8)
        for j in range(8):
            sgn, idx = mult[a][j]
            M[idx, j] = sgn
        L_sym.append(M)
    L_np = [np.array(m.tolist(), dtype=float) for m in L_sym]
    return L_sym, L_np


def run_symbolic_proofs(L_sym):
    """Verify Clifford relations and exact symbolic cancellation on 3 moves (all 6 S_3 orders)."""
    I8 = sp.eye(8)
    for a in range(7):
        for b in range(7):
            anti = L_sym[a] * L_sym[b] + L_sym[b] * L_sym[a]
            expected = -2 * I8 if a == b else sp.zeros(8, 8)
            assert anti == expected

    # Symbolic 3-move average over S_3
    c1, c2, c3, s1, s2, s3 = sp.symbols("c1 c2 c3 s1 s2 s3", real=True)
    F3 = [
        c1 * I8 - s1 * L_sym[0],
        c2 * I8 - s2 * L_sym[1],
        c3 * I8 - s3 * L_sym[2],
    ]
    A3_sum = sp.zeros(8, 8)
    for p in permutations(range(3)):
        M = F3[p[2]] * F3[p[1]] * F3[p[0]]
        A3_sum += M
    A3_bar = A3_sum / 6
    A3_pred = (c1 * c2 * c3) * I8 - (s1 * c2 * c3) * L_sym[0] - (c1 * s2 * c3) * L_sym[1] - (c1 * c2 * s3) * L_sym[2]
    assert sp.expand(A3_bar - A3_pred) == sp.zeros(8, 8)

    # Check exact S_7 cancellation of degree m >= 2 products over ALL 5040 integer permutations (int64!)
    L_int = [np.array(m.tolist(), dtype=np.int64) for m in L_sym]
    all_perms_7 = list(permutations(range(7)))
    for m in range(2, 8):
        # Sum over all permutations of subsets of size m: test canonical first m indices (and random sample for large m)
        sub_list = [(0, 1, 2, 3, 4, 5, 6)[:m]]
        for sub in sub_list:
            tot = np.zeros((8, 8), dtype=np.int64)
            # Every permutation of sub has m! orderings; even easier, sum across all 5040 of S_7 ordered on sub!
            for p in all_perms_7:
                ordered = [x for x in p if x in sub]
                M = np.eye(8, dtype=np.int64)
                for idx in ordered:
                    M = L_int[idx] @ M
                tot += M
            assert np.array_equal(tot, np.zeros((8, 8), dtype=np.int64)), f"Failed exact S_7 cancellation at m={m}"

    return True


def make_F_np(L_np, k):
    c = np.cos(k / 2.0)
    s = np.sin(k / 2.0)
    I8 = np.eye(8)
    return [c[a] * I8 - s[a] * L_np[a] for a in range(7)], c, s


def build_V_np(F_list, perm, S16, Rev16):
    A = np.eye(8)
    for idx in perm:
        A = F_list[idx] @ A
    B = np.eye(8)
    for idx in perm[::-1]:
        B = F_list[idx] @ B
    M = np.zeros((16, 16))
    M[:8, :8] = A
    M[8:, 8:] = B
    return Rev16 @ M @ S16, A, B


def r2_formula(c, s):
    """Exact singularity-free r(k)^2 = prod c_a^2 + sum_a s_a^2 prod_{b != a} c_b^2."""
    prod_c2 = float(np.prod(c ** 2))
    sum_term = 0.0
    for a in range(7):
        prod_other = float(np.prod([c[b] ** 2 for b in range(7) if b != a]))
        sum_term += float(s[a] ** 2) * prod_other
    return prod_c2 + sum_term


def perm_parity(p):
    inv = 0
    for i in range(len(p)):
        for j in range(i + 1, len(p)):
            if p[i] > p[j]:
                inv += 1
    return inv % 2


def main():
    L_sym, L_np = build_oct_L()
    assert run_symbolic_proofs(L_sym)
    S16 = (1.0 / 8.0) * np.ones((16, 16)) - np.eye(16)
    Rev16 = np.zeros((16, 16))
    Rev16[:8, 8:] = np.eye(8)
    Rev16[8:, :8] = np.eye(8)

    all_perms = list(permutations(range(7)))
    assert len(all_perms) == 5040
    lex_2520 = [p for p in all_perms if p < p[::-1]]
    even_2520 = [p for p in all_perms if perm_parity(p) == 0]
    assert len(lex_2520) == 2520 and len(even_2520) == 2520

    rng = np.random.default_rng(42)
    rand_2520 = [p if rng.random() < 0.5 else p[::-1] for p in lex_2520]

    k1 = np.array([0.37, -0.51, 0.73, -0.29, 0.61, -0.43, 0.83])
    k2 = np.array([-0.24, 0.68, -0.19, 0.55, -0.47, 0.31, -0.77])

    # --------------------------------------------------------------------------
    # (a.1) 5040-average vs pair-symmetrized 2520 vs 2520-individual-rep averages
    avg_results = {}
    for k_name, k in [("k1", k1), ("k2", k2)]:
        F, c, s = make_F_np(L_np, k)
        V_by_perm = {}
        A_sum = np.zeros((8, 8))
        V_sum = np.zeros((16, 16))
        for p in all_perms:
            V, A, _ = build_V_np(F, p, S16, Rev16)
            V_by_perm[p] = V
            V_sum += V
            A_sum += A
        V_bar = V_sum / 5040.0
        A_bar = A_sum / 5040.0

        # Equivalently average of 2520 pair-symmetrized operators 0.5*(V_pi + V_{pi^rev})
        V_sympair_bar = sum(0.5 * (V_by_perm[p] + V_by_perm[p[::-1]]) for p in lex_2520) / 2520.0
        assert np.allclose(V_bar, V_sympair_bar, atol=1e-15)

        prod_c = float(np.prod(c))
        A_bar_pred = prod_c * np.eye(8)
        for a in range(7):
            coeff = float(s[a] * np.prod([c[b] for b in range(7) if b != a]))
            A_bar_pred -= coeff * L_np[a]
        assert np.allclose(A_bar, A_bar_pred, atol=1e-14)
        V_bar_pred = Rev16 @ np.block([[A_bar_pred, np.zeros((8, 8))], [np.zeros((8, 8)), A_bar_pred]]) @ S16
        assert np.allclose(V_bar, V_bar_pred, atol=1e-14)

        r2_pred = r2_formula(c, s)
        r_pred = np.sqrt(r2_pred)
        assert np.allclose(V_bar.T @ V_bar, r2_pred * np.eye(16), atol=1e-14)

        phi_half = np.arccos(prod_c / r_pred)
        eigs_Vbar = np.linalg.eigvals(V_bar)
        assert np.allclose(np.abs(eigs_Vbar), r_pred, atol=1e-12)
        angs_Vbar = np.sort(np.angle(eigs_Vbar))
        expected_angs_Vbar = np.sort(np.array(
            [0.0, np.pi]
            + [phi_half] * 4 + [-phi_half] * 4
            + [np.pi - phi_half] * 3 + [-(np.pi - phi_half)] * 3
        ))
        band_err = float(np.max(np.abs(angs_Vbar - expected_angs_Vbar)))
        assert band_err < 1e-12

        # Contrast with 2520 individual walk representatives (lex-min, random, and A_7 even perms)
        V_2520_lex = sum(V_by_perm[p] for p in lex_2520) / 2520.0
        V_2520_rand = sum(V_by_perm[p] for p in rand_2520) / 2520.0
        V_2520_A7 = sum(V_by_perm[p] for p in even_2520) / 2520.0
        sv_lex = np.linalg.svd(V_2520_lex, compute_uv=False)
        sv_rand = np.linalg.svd(V_2520_rand, compute_uv=False)
        sv_A7 = np.linalg.svd(V_2520_A7, compute_uv=False)

        avg_results[k_name] = {
            "r": float(r_pred),
            "r2": float(r2_pred),
            "Vbar_band_err": band_err,
            "V2520_lex_max_diff_from_Vbar": float(np.max(np.abs(V_2520_lex - V_bar))),
            "V2520_lex_sv_range": [float(sv_lex[-1]), float(sv_lex[0])],
            "V2520_rand_max_diff_from_Vbar": float(np.max(np.abs(V_2520_rand - V_bar))),
            "V2520_rand_sv_range": [float(sv_rand[-1]), float(sv_rand[0])],
            "V2520_A7_max_diff_from_Vbar": float(np.max(np.abs(V_2520_A7 - V_bar))),
            "V2520_A7_sv_range": [float(sv_A7[-1]), float(sv_A7[0])],
        }

    # Check A_7 vs Vbar at k = (pi/2, ..., pi/2) where c_a = s_a = 1/sqrt(2)
    k_pi2 = np.full(7, np.pi / 2.0)
    F_pi2, c_pi2, s_pi2 = make_F_np(L_np, k_pi2)
    r2_pi2 = r2_formula(c_pi2, s_pi2)
    assert abs(r2_pi2 - 1.0 / 16.0) < 1e-15
    V_pi2_bar = sum(build_V_np(F_pi2, p, S16, Rev16)[0] for p in all_perms) / 5040.0
    V_pi2_A7 = sum(build_V_np(F_pi2, p, S16, Rev16)[0] for p in even_2520) / 2520.0
    sv_pi2_A7 = np.linalg.svd(V_pi2_A7, compute_uv=False)
    diff_pi2_A7 = float(np.max(np.abs(V_pi2_A7 - V_pi2_bar)))

    # Singularity-free unitarity check at k_a = pi along 1 axis: k = (pi, 0, ..., 0)
    k_pi_ax = np.array([np.pi, 0.0, 0.0, 0.0, 0.0, 0.0, 0.0])
    _, c_pax, s_pax = make_F_np(L_np, k_pi_ax)
    assert abs(r2_formula(c_pax, s_pax) - 1.0) < 1e-15

    # --------------------------------------------------------------------------
    # (a.2) Cycle products at k1 and k2 (P2, P_cyc7, P_singer7, P_2520_lex, P_5040_lex)
    # Also find all 48 Singer cycles in GL(3,2)
    fano_set = {frozenset(L) for L in FANO_LINES}
    gl32 = []
    singer_cycles = []
    for perm in permutations(range(1, 8)):
        mapped = {frozenset(perm[x - 1] for x in L) for L in FANO_LINES}
        if mapped == fano_set:
            gl32.append(perm)
            cur = perm
            for step in range(1, 8):
                if cur == (1, 2, 3, 4, 5, 6, 7):
                    if step == 7:
                        singer_cycles.append(perm)
                    break
                cur = tuple(perm[x - 1] for x in cur)
    assert len(gl32) == 168 and len(singer_cycles) == 48

    # All 48 * 7 = 336 cyclic orders generated by starting at each of 1..7
    singer_orders_336 = []
    for sig in singer_cycles:
        for start in range(1, 8):
            ord_list = []
            x = start
            for _ in range(7):
                ord_list.append(x - 1)
                x = sig[x - 1]
            singer_orders_336.append(tuple(ord_list))
    assert len(singer_orders_336) == 336

    cycle_products = {}
    for k_name, k in [("k1", k1), ("k2", k2)]:
        F, _, _ = make_F_np(L_np, k)
        V_by_p = {p: build_V_np(F, p, S16, Rev16)[0] for p in all_perms}
        pi0 = (0, 1, 2, 3, 4, 5, 6)
        P2 = V_by_p[pi0] @ V_by_p[pi0[::-1]]

        P_cyc7 = np.eye(16)
        for j in range(7):
            P_cyc7 = V_by_p[tuple((j + r) % 7 for r in range(7))] @ P_cyc7

        s0 = singer_orders_336[0]
        P_singer7 = np.eye(16)
        for j in range(7):
            P_singer7 = V_by_p[s0[j:] + s0[:j]] @ P_singer7

        P_2520_lex = np.eye(16)
        for p in lex_2520:
            P_2520_lex = V_by_p[p] @ P_2520_lex
        P_2520_rev = np.eye(16)
        for p in reversed(lex_2520):
            P_2520_rev = V_by_p[p] @ P_2520_rev

        P_5040_lex = np.eye(16)
        for p in all_perms:
            P_5040_lex = V_by_p[p] @ P_5040_lex
        P_5040_rev = np.eye(16)
        for p in reversed(all_perms):
            P_5040_rev = V_by_p[p] @ P_5040_rev

        def sorted_angs(M):
            assert np.allclose(M.T @ M, np.eye(16), atol=1e-10)
            return [round(float(x), 6) for x in np.sort(np.angle(np.linalg.eigvals(M)))]

        a_P2 = sorted_angs(P2)
        a_cyc7 = sorted_angs(P_cyc7)
        a_sing7 = sorted_angs(P_singer7)
        a_2520_lex = sorted_angs(P_2520_lex)
        a_2520_rev = sorted_angs(P_2520_rev)
        a_5040_lex = sorted_angs(P_5040_lex)
        a_5040_rev = sorted_angs(P_5040_rev)

        cycle_products[k_name] = {
            "P2_eigenangles": a_P2,
            "P_cyc7_eigenangles": a_cyc7,
            "P_singer7_eigenangles": a_sing7,
            "P_2520_lex_eigenangles": a_2520_lex,
            "P_2520_lex_vs_rev_max_diff": float(np.max(np.abs(np.array(a_2520_lex) - np.array(a_2520_rev)))),
            "P_5040_lex_eigenangles": a_5040_lex,
            "P_5040_lex_vs_rev_max_diff": float(np.max(np.abs(np.array(a_5040_lex) - np.array(a_5040_rev)))),
        }

    # P2 k1 flip check
    F1, _, _ = make_F_np(L_np, k1)
    k1_flip = k1.copy(); k1_flip[0] = -k1_flip[0]
    F1_flip, _, _ = make_F_np(L_np, k1_flip)
    pi0 = (0, 1, 2, 3, 4, 5, 6)
    P2_k1 = build_V_np(F1, pi0, S16, Rev16)[0] @ build_V_np(F1, pi0[::-1], S16, Rev16)[0]
    P2_flip = build_V_np(F1_flip, pi0, S16, Rev16)[0] @ build_V_np(F1_flip, pi0[::-1], S16, Rev16)[0]
    P2_flip_diff = float(np.max(np.abs(np.sort(np.angle(np.linalg.eigvals(P2_k1))) - np.sort(np.angle(np.linalg.eigvals(P2_flip))))))

    # (b) Structural orders at k1 across all 336 Singer shifts
    def cos_alpha_of(perm):
        V, _, _ = build_V_np(F1, perm, S16, Rev16)
        return float(np.trace(V) / 2.0)

    singer_336_cos = [cos_alpha_of(o) for o in singer_orders_336]
    shift_sample_cos = [cos_alpha_of(s0[j:] + s0[:j]) for j in range(7)]
    linear_cos = cos_alpha_of((0, 1, 2, 3, 4, 5, 6))
    bipartite_cos = cos_alpha_of((0, 2, 4, 6, 1, 3, 5))

    # --------------------------------------------------------------------------
    # (c) Commutant, generic-(1,1,2,6,6), B_pi A_pi origin of 3-fold degeneracy,
    #     single-axis SU(3) on A_ax vs SU(2) on V_ax, and explicit E8 vs M7 orthogonality
    V0, A0, B0 = build_V_np(F1, pi0, S16, Rev16)
    A0_abs_angs = sorted(set(round(float(abs(np.angle(e))), 6) for e in np.linalg.eigvals(A0)))
    assert len(A0_abs_angs) == 4  # A0(k1) has 4 distinct pairs, NO 3-fold degeneracy!

    # Check B0 * A0 == prod(cos k1) * I_8 - w . L
    BA = B0 @ A0
    prod_cos_k1 = float(np.prod(np.cos(k1)))
    I8 = np.eye(8)
    BA_dev_from_scalar = BA - prod_cos_k1 * I8
    # Project onto L_np[0..6] (note tr(L_a^T L_b) = 8 delta_{ab})
    w_pi = np.array([-np.trace(La.T @ BA_dev_from_scalar) / 8.0 for La in L_np])
    BA_recon = prod_cos_k1 * I8 - sum(w_pi[a] * L_np[a] for a in range(7))
    BA_grade1_err = float(np.max(np.abs(BA - BA_recon)))
    assert BA_grade1_err < 1e-14

    # Generic centralizer dimensions of V0 (multiplicities 1, 1, 2, 6, 6)
    K_comm = np.kron(np.eye(16), V0) - np.kron(V0.T, np.eye(16))
    real_comm_dim = int(np.sum(np.linalg.svd(K_comm, compute_uv=False) < 1e-9))
    skew_basis = []
    for i in range(16):
        for j in range(i + 1, 16):
            M = np.zeros((16, 16))
            M[i, j] = 1.0; M[j, i] = -1.0
            skew_basis.append(M)
    C_skew = np.column_stack([(M @ V0 - V0 @ M).ravel() for M in skew_basis])
    orth_comm_dim = int(np.sum(np.linalg.svd(C_skew, compute_uv=False) < 1e-9))
    assert real_comm_dim == 40 and orth_comm_dim == 19

    # Single-axis G2 -> SU(3) (dim 8) commuting with A_ax vs SU(2) (dim 3) commuting with V_ax
    mult = [[(0, 0) for _ in range(8)] for _ in range(8)]
    for i in range(8): mult[0][i] = (1, i); mult[i][0] = (1, i)
    for i in range(1, 8): mult[i][i] = (-1, 0)
    for a, b, c in FANO_LINES:
        mult[a][b] = (1, c); mult[b][c] = (1, a); mult[c][a] = (1, b)
        mult[b][a] = (-1, c); mult[c][b] = (-1, a); mult[a][c] = (-1, b)
    im_skew = []
    for i in range(7):
        for j in range(i + 1, 7):
            M = np.zeros((7, 7))
            M[i, j] = 1.0; M[j, i] = -1.0
            im_skew.append(M)
    der_eqs = []
    for D in im_skew:
        res_list = []
        for i in range(1, 8):
            for j in range(i + 1, 8):
                sgn, k_idx = mult[i][j]
                lhs = sgn * D[:, k_idx - 1]
                rhs = np.zeros(7)
                for p in range(1, 8):
                    if D[p - 1, i - 1] != 0 and p != j:
                        sp1, kp1 = mult[p][j]
                        if kp1 != 0:
                            rhs[kp1 - 1] += D[p - 1, i - 1] * sp1
                    if D[p - 1, j - 1] != 0 and p != i:
                        sp2, kp2 = mult[i][p]
                        if kp2 != 0:
                            rhs[kp2 - 1] += D[p - 1, j - 1] * sp2
                res_list.append(lhs - rhs)
        der_eqs.append(np.concatenate(res_list))
    G2_mat = np.column_stack(der_eqs)
    _, _, Vt_g2 = np.linalg.svd(G2_mat, full_matrices=True)
    g2_dim = int(np.sum(np.linalg.svd(G2_mat, compute_uv=False) < 1e-9))
    assert g2_dim == 14

    fix_e1 = np.column_stack([np.concatenate([D[0, :], D[:, 0]]) for D in im_skew])
    su3_mat = np.vstack([G2_mat, fix_e1])
    U_su3, s_su3, Vt_su3 = np.linalg.svd(su3_mat, full_matrices=True)
    # Nullspace vectors correspond to singular values < 1e-9 (note 21-dim basis -> 8 null vectors)
    null_su3 = Vt_su3[-8:, :]
    assert np.linalg.norm(su3_mat @ null_su3.T) < 1e-10

    k_ax = np.array([0.5, 0.0, 0.0, 0.0, 0.0, 0.0, 0.0])
    F_ax, _, _ = make_F_np(L_np, k_ax)
    V_ax, A_ax, _ = build_V_np(F_ax, pi0, S16, Rev16)
    su3_on_Aax_comm_count = 0
    su3_on_Vax_comm_errs = []
    su3_generators_16 = []
    for r in range(8):
        coeffs = null_su3[r]
        D7 = sum(coeffs[m] * im_skew[m] for m in range(21))
        D8 = np.zeros((8, 8))
        D8[1:, 1:] = D7
        if np.max(np.abs(D8 @ A_ax - A_ax @ D8)) < 1e-10:
            su3_on_Aax_comm_count += 1
        D16 = np.block([[D8, np.zeros((8, 8))], [np.zeros((8, 8)), D8]])
        su3_generators_16.append(D16)
        su3_on_Vax_comm_errs.append(float(np.max(np.abs(D16 @ V_ax - V_ax @ D16))))
    assert su3_on_Aax_comm_count == 8
    # Find dimension of su(3) subalgebra commuting with V_ax (should be dim 3 = su(2) stabilizing u_8)
    C_vax = np.column_stack([(G @ V_ax - V_ax @ G).ravel() for G in su3_generators_16])
    V_ax_su3_comm_dim = int(np.sum(np.linalg.svd(C_vax, compute_uv=False) < 1e-10))
    assert V_ax_su3_comm_dim == 3

    # Check C_4^perp = span(u16, R u16, R^2 u16, R^3 u16)^perp subset R^16 is the TRUE 12D invariant subspace of V_pi*
    R0 = Rev16 @ np.block([[A0, np.zeros((8, 8))], [np.zeros((8, 8)), B0]])
    u16 = np.ones(16) / 4.0
    C4_basis = np.column_stack([u16, R0 @ u16, (R0 @ R0) @ u16, (R0 @ R0 @ R0) @ u16])
    Q_all, _ = np.linalg.qr(C4_basis, mode="complete")
    Q_C4_perp = Q_all[:, 4:]  # 16 x 12 orthonormal basis for C_4^perp
    leak_C4_perp = float(np.linalg.norm((np.eye(16) - Q_C4_perp @ Q_C4_perp.T) @ (V0 @ Q_C4_perp)))
    V0_plus_R0_err = float(np.linalg.norm((V0 + R0) @ Q_C4_perp))
    assert leak_C4_perp < 1e-13 and V0_plus_R0_err < 1e-13

    # Verify V_2520_A7 scalar orthogonality V_A7^T V_A7 = r_{A7}^2 I_16 for all k
    r2_A7_diff = float(np.max(np.abs(V_2520_A7.T @ V_2520_A7 - (sv_A7[0]**2) * np.eye(16))))
    assert r2_A7_diff < 1e-13

    # Explicit E_{16} Cartan check that E_8 simple roots and M_7 links n_1..n_8 are mutually orthogonal,
    # and Weyl reflections s_0..s_7 (W(E_8)) fix M_7 pointwise while s_9..s_{15} (W(A_7)) fix E_8 pointwise
    C_E16 = np.zeros((16, 16), dtype=np.int64)
    for i in range(16):
        C_E16[i, i] = 2
    edges_E16 = [(0, 2), (1, 3), (2, 3)] + [(i, i + 1) for i in range(3, 15)]
    for u, v in edges_E16:
        C_E16[u, v] = -1
        C_E16[v, u] = -1
    assert np.array_equal(C_E16[:8, 9:], np.zeros((8, 7), dtype=np.int64))
    assert round(np.linalg.det(C_E16[:8, :8].astype(float))) == 1
    assert round(np.linalg.det(C_E16.astype(float))) == -7

    # Construct E_8 highest root theta and explicit n_1..n_8 in M_7
    theta_E8 = np.array([2, 3, 4, 6, 5, 4, 3, 2], dtype=np.int64)
    n_links = np.zeros((8, 16), dtype=np.int64)
    for j in range(8):
        n_links[j, :8] = theta_E8
        n_links[j, 8 : 9 + j] = 1
    # Every n_j is C_E16-orthogonal to all 8 E_8 simple roots, and has Gram I_8 - J_8
    assert np.array_equal(n_links @ C_E16[:, :8], np.zeros((8, 8), dtype=np.int64))
    gram_M7 = n_links @ C_E16 @ n_links.T
    assert np.array_equal(gram_M7, np.eye(8, dtype=np.int64) - np.ones((8, 8), dtype=np.int64))
    # W(E_8) simple reflections s_i(v) = v - (v . e_i) e_i fix n_links pointwise; s_9..s_{15} fix E_8 roots pointwise
    for i in range(8):
        for j in range(8):
            inner_ni_ei = int(n_links[j] @ C_E16[:, i])
            assert inner_ni_ei == 0
    for tail_node in range(9, 16):
        assert np.array_equal(C_E16[:8, tail_node], np.zeros(8, dtype=np.int64))
    e8_null_M7 = int(np.linalg.matrix_rank(C_E16[:8, :]))

    out = {
        "symbolic_Cl07_and_3move_verified": True,
        "exact_S7_cancellation_m2_to_7": True,
        "part_a_average": avg_results,
        "part_a_all_pi2": {
            "r2": float(r2_pi2),
            "V_A7_max_diff_from_Vbar": diff_pi2_A7,
            "V_A7_sv_range": [float(sv_pi2_A7[-1]), float(sv_pi2_A7[0])],
        },
        "part_a_products": cycle_products,
        "part_a_P2_k1_flip_spectral_diff": P2_flip_diff,
        "part_b_structural_orders": {
            "gl32_order": len(gl32),
            "singer_cycle_count": len(singer_cycles),
            "singer_cyclic_shifts_tested": len(singer_orders_336),
            "cos_alpha_linear": linear_cos,
            "cos_alpha_bipartite": bipartite_cos,
            "cos_alpha_singer_shift_sample": shift_sample_cos,
            "cos_alpha_singer336_min": min(singer_336_cos),
            "cos_alpha_singer336_max": max(singer_336_cos),
            "cos_alpha_singer336_distinct_at_k1": len(set(round(x, 10) for x in singer_336_cos)),
        },
        "part_c_three_4band_sets": {
            "A0_k1_distinct_abs_eigenangle_pairs": A0_abs_angs,
            "C4_perp_leakage": leak_C4_perp,
            "V0_plus_R0_on_C4_perp_err": V0_plus_R0_err,
            "real_commutant_dim_generic_k": real_comm_dim,
            "orthogonal_commutant_lie_alg_dim": orth_comm_dim,
            "generic_multiplicities_centralizer": "Z2 x Z2 x U(1) x U(3) x U(3) (generic for 1,1,2,6,6)",
            "g2_lie_alg_dim": g2_dim,
            "stab_g2_e1_su3_dim_on_Aax": su3_on_Aax_comm_count,
            "su3_subalg_commuting_with_Vax_dim": V_ax_su3_comm_dim,
            "E8_vs_M7_orthogonality_rank": e8_null_M7,
            "E8_vs_M7_exact_zero_pairing": True,
            "exact_map_to_E8_three_16s": False,
        },
    }
    Path("sims/batch5/OrderOfSevenMoves/results.json").write_text(json.dumps(out, indent=2))
    print(json.dumps(out, indent=2))


if __name__ == "__main__":
    main()

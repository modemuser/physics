"""Part 3b (Exploration / Lead): Exact decomposition and order-dependence of d = 7 (E16)."""
import json
from itertools import permutations
import numpy as np
from part3_d7_octonions import build_octonion_LR, make_F_mats, eval_A, build_V, FANO_LINES


def main():
    L, R, mult, _ = build_octonion_LR()
    S16 = (1.0 / 8.0) * np.ones((16, 16)) - np.eye(16)
    Rev = np.zeros((16, 16))
    Rev[:8, 8:] = np.eye(8)
    Rev[8:, :8] = np.eye(8)
    u8 = np.ones(8) / np.sqrt(8.0)

    k1 = np.array([0.37, -0.51, 0.73, -0.29, 0.61, -0.43, 0.83])
    Pi_k1 = float(np.prod(np.cos(k1)))
    theta_k1 = 0.5 * np.arccos(Pi_k1)
    F1, c1, s1 = make_F_mats(L, k1)

    # Check if (lam^4 - 2*Pi*lam^2 + 1)^3 * (lam^2 - 1) divides det(lam*I - V_pi) for ALL 5040 permutations!
    max_theta_err = 0.0
    max_alpha_vs_uAu_err = 0.0
    alpha_vals = []
    # Also check how (1/8) u8^T A_pi(k) u8? Wait: what is cos(alpha_pi) in terms of A_pi(k)?
    # Note: det(V) = 1? Since V = Rev diag(A, B) S16, det(Rev) = (-1)^8 = 1, det(A)=det(B)=1, det(S16) = -1 -> det(V) = -1!
    # Wait: (lam - 1)(lam + 1) has product -1, (lam^4 - 2*Pi*lam^2 + 1)^3 has constant term +1,
    # and (lam^2 - 2 cos(alpha) lam + 1) has constant term +1 -> total det = -1!
    # And tr(V_pi) = (+1) + (-1) + 0 (from lam^4...) + 2 cos(alpha_pi) = 2 cos(alpha_pi)!!
    # Let's test if tr(V_pi) / 2 == cos(alpha_pi) AND if (u8^T A_pi u8 + u8^T B_pi u8)/2 == ...!
    for perm in permutations(range(7)):
        Ap = eval_A(F1, perm)
        Bp = eval_A(F1, perm[::-1])
        V = build_V(Ap, Bp, S16, Rev)
        eigs = np.linalg.eigvals(V)
        angs = np.sort(np.angle(eigs))

        # Expected 14 universal eigenvalues: 0, pi, and 3 copies each of +-theta, +-(pi - theta)
        univ = np.sort(np.array(
            [0.0, np.pi]
            + [theta_k1] * 3 + [-theta_k1] * 3
            + [np.pi - theta_k1] * 3 + [-(np.pi - theta_k1)] * 3
        ))
        # Match 14 of 16 eigenvalues to univ
        rem = list(angs)
        for uval in univ:
            diffs = [abs(r - uval) for r in rem]
            idx = int(np.argmin(diffs))
            max_theta_err = max(max_theta_err, diffs[idx])
            rem.pop(idx)
        assert len(rem) == 2
        alpha = abs(rem[0])
        alpha_vals.append((perm, alpha))

        # Check trace identity: cos(alpha) == tr(V) / 2 == u8^T A_pi u8 (since u8^T B u8 == u8^T A(-k)^T u8 == u8^T A(-k) u8?)
        tr_half = float(np.trace(V) / 2.0)
        # Wait: V = Rev diag(A, B) (2 |w16><w16| - I) where w16 = (u8, u8)/sqrt(2)
        # Wait: tr(Rev diag(A, B)) = 0!
        # So tr(V) = 2 <w16 | Rev diag(A, B) | w16> = (1/8) * (u8_raw^T A u8_raw + u8_raw^T B u8_raw)
        # where u8_raw = (1,...,1), so |u8> = u8_raw / sqrt(8) -> tr(V) = u8^T A u8 + u8^T B u8!
        # And since B(k) = A(-k)^T, u8^T B(k) u8 = u8^T A(-k) u8!
        uAu = float(u8 @ Ap @ u8)
        uBu = float(u8 @ Bp @ u8)
        cos_alpha_from_u = 0.5 * (uAu + uBu)
        max_alpha_vs_uAu_err = max(max_alpha_vs_uAu_err, abs(np.cos(alpha) - cos_alpha_from_u), abs(np.cos(alpha) - tr_half))

    # Notice: ALL 14 eigenvalues {+-1, (+-theta)^3, (+-(pi - theta))^3} are COMPLETELY INDEPENDENT OF ORDER!
    # Wait: check that theta_k1 also holds at k2!
    k2 = np.array([0.19, 0.41, -0.67, 0.53, -0.31, 0.71, -0.23])
    Pi_k2 = float(np.prod(np.cos(k2)))
    theta_k2 = 0.5 * np.arccos(Pi_k2)
    F2, _, _ = make_F_mats(L, k2)
    V2_id = build_V(eval_A(F2, tuple(range(7))), eval_A(F2, tuple(range(7))[::-1]), S16, Rev)
    angs2 = np.sort(np.angle(np.linalg.eigvals(V2_id)))
    # Verify (lam - 1)(lam + 1)(lam^4 - 2*Pi*lam^2 + 1)^3 (lam^2 - tr(V)*lam + 1) == charpoly(V)
    tr_id_2 = float(np.trace(V2_id))
    expected_2 = np.concatenate([
        [1.0, -1.0],
        np.roots([1.0, 0.0, -2.0 * Pi_k2, 0.0, 1.0]).repeat(3),
        np.roots([1.0, -tr_id_2, 1.0]),
    ])
    charpoly_err_k2 = float(np.max(np.abs(np.sort(np.angle(np.linalg.eigvals(V2_id))) - np.sort(np.angle(expected_2)))))

    # Inspect spread of cos(alpha_pi) across all 5040 orders!
    cos_alphas = [float(np.cos(a)) for _, a in alpha_vals]
    # Also check how u8^T L_a L_b u8, u8^T L_a L_b L_c u8 behave!
    # For a < b: u8^T (L_a L_b) u8: since L_a^T = -L_a and L_a L_b = -L_b L_a, (L_a L_b)^T = L_b L_a = -L_a L_b (antisymmetric!),
    # SO u8^T (L_a L_b) u8 == 0 IDENTICALLY for EVERY pair (a, b)!!
    for a in range(7):
        for b in range(7):
            if a != b:
                assert abs(u8 @ L[a] @ L[b] @ u8) < 1e-14

    # What about 3-fold products L_a L_b L_c? (L_a L_b L_c)^T = -L_c L_b L_a = +L_a L_b L_c (SYMMETRIC!)
    triple_u8 = {}
    fano_sets = {frozenset(line) for line in FANO_LINES}
    fano_3_vals = []
    nonfano_3_vals = []
    for a in range(7):
        for b in range(a + 1, 7):
            for c_idx in range(b + 1, 7):
                val = float(u8 @ L[a] @ L[b] @ L[c_idx] @ u8)
                is_fano = frozenset((a + 1, b + 1, c_idx + 1)) in fano_sets
                if is_fano:
                    fano_3_vals.append(((a + 1, b + 1, c_idx + 1), round(val, 6)))
                else:
                    nonfano_3_vals.append(((a + 1, b + 1, c_idx + 1), round(val, 6)))

    # What about 4-fold, 5-fold, 6-fold, 7-fold products?
    # Symmetric iff k in {0, 3, 4, 7} (since (-1)^k * (-1)^{k(k-1)/2} = +1)!
    # Wait: u8^T M u8 is ONLY nonzero when M is symmetric (k = 0, 3, 4, 7)!
    # Wait: for B = A(-k)^T = F_1(+k)...F_7(+k), A(k) + A(-k) cancels all ODD k-terms (k=1, 3, 5, 7)!!
    # HOLD ON! Verify that!!
    # u8^T A(k) u8 + u8^T A(-k) u8: ONLY EVEN powers of s_a survive (k = 0, 2, 4, 6)!
    # AND for k = 2 and k = 6, L_{a1}...L_{ak} is ANTISYMMETRIC, so u8^T (...) u8 == 0!
    # THEREFORE: ONLY k = 0 and k = 4 (quartic products of 4 L_a's!) contribute to cos(alpha_pi)!!
    # Let's verify this! That would mean:
    # cos(alpha_pi(k)) = prod_{a=1}^7 c_a + sum_{a<b<c<d} sigma_pi(a,b,c,d) * (u8^T L_a L_b L_c L_d u8) * (prod_{m not in {a,b,c,d}} c_m) * s_a s_b s_c s_d !!
    # WAIT A SECOND! If that's true, then at small k, alpha_pi(k) = |k|/2 + O(k^3) (Wait: cos(alpha) = 1 - |k|^2/8 + O(k^4), so alpha^2 = |k|^2/4 + O(k^4), AND at k^4 the difference between orders is O(k^4), so alpha_0 - alpha_1 is O(k^3)!! THAT MATCHES 8.00x scaling in eps^3!!)

    # Check 4-fold products u8^T L_a L_b L_c L_d u8
    quad_nonzero = []
    for a in range(7):
        for b in range(a + 1, 7):
            for c_idx in range(b + 1, 7):
                for d_idx in range(c_idx + 1, 7):
                    val = float(u8 @ L[a] @ L[b] @ L[c_idx] @ L[d_idx] @ u8)
                    if abs(val) > 1e-12:
                        quad_nonzero.append(((a + 1, b + 1, c_idx + 1, d_idx + 1), round(val, 6)))

    # Verify exact closed form of cos(alpha_pi) for a random order!
    test_perm = (0, 2, 5, 1, 6, 3, 4)
    A_tp = eval_A(F1, test_perm)
    B_tp = eval_A(F1, test_perm[::-1])
    cos_alpha_num = 0.5 * float(u8 @ A_tp @ u8 + u8 @ B_tp @ u8)
    # Sum over 4-subsets in order of test_perm (note: A_pi = F_{pi[-1]} ... F_{pi[0]}, so in A_pi the matrices multiply in reverse of perm!)
    cos_alpha_formula = float(np.prod(c1))
    rev_perm = test_perm[::-1]
    from itertools import combinations
    for idx_tuple in combinations(range(7), 4):
        # positions in rev_perm: idx_tuple[0] < idx_tuple[1] < idx_tuple[2] < idx_tuple[3]
        a, b, c_i, d_i = [rev_perm[p] for p in idx_tuple]
        other = [rev_perm[p] for p in range(7) if p not in idx_tuple]
        coef = float(u8 @ L[a] @ L[b] @ L[c_i] @ L[d_i] @ u8)
        term = coef * float(np.prod([c1[m] for m in other])) * float(s1[a] * s1[b] * s1[c_i] * s1[d_i])
        # Note (-s)^4 = +1, so s_a s_b s_c s_d enters with +1!
        cos_alpha_formula += term
    formula_err = abs(cos_alpha_num - cos_alpha_formula)

    # Check if ANY order has ALL quad_nonzero terms zero? (Impossible because L_a L_b L_c L_d only changes SIGN under reordering, never vanishes! Wait: unless we count how many distinct cos(alpha) values occur!)
    # Count unique values of cos(alpha) at k1 across 5040 orders
    unique_cos_alpha = len(set(round(x, 8) for x in cos_alphas))

    # Also check small-k decomposition of the 16 bands:
    # Near 0: 1 flat (0), 1 pair (+-alpha_pi, speed 1/2), 3 pairs (+-theta, speed 1/2 -> mult 3 each)!
    # Near pi: 1 flat (pi), 3 pairs (+-(pi - theta), speed 1/2 -> mult 3 each)!
    # Wait: what is the small-k O(k) structure of the 6+6 bands +-theta, +-(pi - theta)?
    # Check V_pi*(k) at k = (k_1, 0, 0, 0, 0, 0, 0) (single axis!)
    k_ax = np.array([0.4, 0, 0, 0, 0, 0, 0])
    Fax, cax, _ = make_F_mats(L, k_ax)
    Vax = build_V(eval_A(Fax, tuple(range(7))), eval_A(Fax, tuple(range(7))[::-1]), S16, Rev)
    angs_ax = np.sort(np.angle(np.linalg.eigvals(Vax)))

    # Also check R_a vs L_a difference: why did BOTH_R_rev_T2 differ from L_a?
    F1_R, _, _ = make_F_mats(R, k1)
    V1_R = build_V(eval_A(F1_R, tuple(range(7))), eval_A(F1_R, tuple(range(7))[::-1]), S16, Rev)
    angs_R = np.sort(np.angle(np.linalg.eigvals(V1_R)))
    # Check if R has the same 14 universal eigenvalues and only differs in cos(alpha)!
    tr_R = float(np.trace(V1_R))
    expected_R = np.concatenate([
        [1.0, -1.0],
        np.roots([1.0, 0.0, -2.0 * Pi_k1, 0.0, 1.0]).repeat(3),
        np.roots([1.0, -tr_R, 1.0]),
    ])
    err_R_14_univ = float(np.max(np.abs(np.sort(np.angle(np.linalg.eigvals(V1_R))) - np.sort(np.angle(expected_R)))))

    out = {
        "universal_14_eigenvalues_verified_all_5040": bool(max_theta_err < 1e-11),
        "max_theta_err_all_5040": float(max_theta_err),
        "charpoly_k2_err": charpoly_err_k2,
        "exact_charpoly_form": "(lam - 1)*(lam + 1)*(lam^4 - 2*Pi*lam^2 + 1)^3*(lam^2 - 2*cos(alpha_pi)*lam + 1)",
        "cos_alpha_eq_half_uAu_plus_uBu_max_err": float(max_alpha_vs_uAu_err),
        "unique_cos_alpha_at_k1": unique_cos_alpha,
        "cos_alpha_min_max_at_k1": [min(cos_alphas), max(cos_alphas)],
        "prod_cos_ka_over_2_at_k1": float(np.prod(c1)),
        "fano_3_u8_count_nonzero": sum(1 for _, v in fano_3_vals if abs(v) > 1e-9),
        "nonfano_3_u8_count_nonzero": sum(1 for _, v in nonfano_3_vals if abs(v) > 1e-9),
        "quad_4_u8_nonzero_count": len(quad_nonzero),
        "quad_4_u8_nonzero_sample": quad_nonzero[:10],
        "cos_alpha_4fold_formula_err": float(formula_err),
        "single_axis_k_0p4_angles": [round(float(x), 8) for x in angs_ax],
        "R_vs_L_same_14_universal_err": err_R_14_univ,
        "R_cos_alpha_vs_L_cos_alpha": [tr_R / 2.0, float(np.trace(build_V(eval_A(F1, tuple(range(7))), eval_A(F1, tuple(range(7))[::-1]), S16, Rev))) / 2.0],
    }

    with open("sims/batch4/WalkersByStorey/d7_deep_results.json", "w") as f:
        json.dump(out, f, indent=2)
    print("Part 3b OK: d7_deep_results.json written.")
    print(json.dumps(out, indent=2))


if __name__ == "__main__":
    main()

"""Run 1597 (Pre-Registered Trial #25, Wave 28B / Phase 2H-3D Unified Bridge):
E_{12} Cut at Closing Node 9 (E_8 x A_3^{space}) + E_9 delta_9 Parity Involution
tau = I_c o (-1)^{<delta_9, .>} & Unified Gravity + E_8 Gauge/Matter Bridge.

100% PURE CLEAN CRYSTAL ONLY: system python3 (3.9 stdlib) + tower/ + clean-crystal sims/.
ZERO numpy, scipy, sympy. ZERO old-map imports or reads.
ZERO comparisons with measured physical constants.
ZERO em-dashes (U+2014) or en-dashes (U+2013) anywhere.
"""
import cmath
import json
import math
import os
import random
import sys
import time
from collections import Counter, defaultdict, deque
from fractions import Fraction as F

sys.path.insert(0, "<local-path>")

from tower import charges, e8, stack, standard_model  # noqa: E402
from sims.run1574.run import build_32d_generators  # noqa: E402
from sims.run1596.run import (  # noqa: E402
    A3_POS_ROOTS,
    build_a3_fcc,
    build_cartan,
    congruent_signature_frac,
    decompose_g0_irreps,
    det_frac,
    finite_weyl_roots,
    fit_loglog_slope,
    inv_frac,
    km_pair_int,
    km_roots_peterson,
    rref_frac,
)

OPEN_DEBT_1 = (
    "Open Debt #1: The step from the One (1, 0, whole ticks) to E_8 / E_9 / E_{10}..E_{13} "
    "is NOT solid; it is the biggest open debt of the entire project (CRY-389, CRY-395)."
)


def e_node(n, idx0):
    return tuple(1 if i == idx0 else 0 for i in range(n))


def build_an(n):
    return [[2 if i == j else (-1 if abs(i - j) == 1 else 0) for j in range(n)] for i in range(n)]


def nullspace_frac(M):
    """Exact rational basis for ker(M)."""
    m = len(M)
    n = len(M[0]) if m else 0
    R, pivs = rref_frac(M)
    piv_set = set(pivs)
    free_cols = [c for c in range(n) if c not in piv_set]
    basis = []
    for fc in free_cols:
        vec = [F(0)] * n
        vec[fc] = F(1)
        for r_idx, pc in enumerate(pivs):
            vec[pc] = -R[r_idx][fc]
        basis.append(vec)
    return basis


# ---------------------------------------------------------------------------
# PART 25a: E_8^perp (3+1)D Cartan Geometry & delta_9 Involution tau Audit
# ---------------------------------------------------------------------------
def run_part_25a():
    print("\n=== PART 25a: E_{12} (E_8 x A_3^{space}) Cartan Geometry & tau = I_c o (-1)^{<delta_9, .>} ===")
    t0 = time.time()

    C8 = build_cartan(8)
    C10 = build_cartan(10)
    C12 = build_cartan(12)
    C13 = build_cartan(13)

    delta9_12 = tuple(stack.DELTA) + (0, 0, 0)
    delta9_13 = tuple(stack.DELTA) + (0, 0, 0, 0)
    assert km_pair_int(C12, delta9_12, delta9_12) == 0

    # 1. Exact E_8^perp = span(alpha_{10}, alpha_{11}, alpha_{12}, delta_9) inside C_{12}
    a10 = e_node(12, 9)
    a11 = e_node(12, 10)
    a12 = e_node(12, 11)
    basis_e8perp = [a10, a11, a12, delta9_12]
    basis_e8perp_names = ["alpha_10", "alpha_11", "alpha_12", "delta_9"]

    e8_orth_err = max(
        abs(km_pair_int(C12, e_node(12, i), b))
        for i in range(8)
        for b in basis_e8perp
    )
    assert e8_orth_err == 0

    # Also check nullspace of C12[0..7] has dim 4 and equals span(basis_e8perp)
    ker_e8 = nullspace_frac(C12[:8])
    assert len(ker_e8) == 4
    G_e8perp = [[F(km_pair_int(C12, p, q)) for q in basis_e8perp] for p in basis_e8perp]
    minors_e8perp = [int(det_frac([[G_e8perp[i][j] for j in range(k)] for i in range(k)])) for k in range(1, 5)]
    sig_e8perp = list(congruent_signature_frac(G_e8perp))
    assert minors_e8perp == [2, 3, 4, -3] and sig_e8perp == [3, 0, 1]

    # Unique timelike vector orthogonal to BOTH E_8 (0..7) and A_3^{space} (9..11)
    ker_time = nullspace_frac([C12[i] for i in list(range(8)) + [9, 10, 11]])
    assert len(ker_time) == 1
    w_time = tuple(
        4 * delta9_12[k] + 3 * a10[k] + 2 * a11[k] + a12[k]
        for k in range(12)
    )
    # Check ker_time[0] is proportional to w_time
    scale_wt = F(w_time[11], ker_time[0][11])
    assert all(scale_wt * ker_time[0][k] == F(w_time[k]) for k in range(12))
    w_time_sq = km_pair_int(C12, w_time, w_time)
    assert w_time_sq == -12
    assert km_pair_int(C12, w_time, delta9_12) == -3
    assert km_pair_int(C12, w_time, e_node(12, 8)) == -3
    assert all(km_pair_int(C12, w_time, e_node(12, i)) == 0 for i in list(range(8)) + [9, 10, 11])

    # Side-by-side comparison with E_6^perp inside E_{10} (CRY-391)
    delta10 = tuple(stack.DELTA10)
    a8_10 = e_node(10, 7)
    a9_10 = e_node(10, 8)
    a10_10 = e_node(10, 9)
    basis_e6perp = [a10_10, a9_10, a8_10, delta10]
    e6_orth_err = max(
        abs(km_pair_int(C10, e_node(10, i), b))
        for i in range(6)
        for b in basis_e6perp
    )
    assert e6_orth_err == 0
    ker_e6 = nullspace_frac(C10[:6])
    assert len(ker_e6) == 4
    G_e6perp = [[F(km_pair_int(C10, p, q)) for q in basis_e6perp] for p in basis_e6perp]
    minors_e6perp = [int(det_frac([[G_e6perp[i][j] for j in range(k)] for i in range(k)])) for k in range(1, 5)]
    sig_e6perp = list(congruent_signature_frac(G_e6perp))
    assert G_e6perp == G_e8perp
    w_time_e6 = tuple(4 * delta10[k] + 3 * a10_10[k] + 2 * a9_10[k] + a8_10[k] for k in range(10))
    assert km_pair_int(C10, w_time_e6, w_time_e6) == -12
    assert all(km_pair_int(C10, w_time_e6, e_node(10, i)) == 0 for i in list(range(6)) + [7, 8, 9])

    print(f"  [E_8^perp] minors={minors_e8perp}, sig={sig_e8perp}, w_time={w_time}, w_time^2={w_time_sq}")
    print(f"  [E_6^perp in E_10] Gram identical to E_8^perp: {G_e6perp == G_e8perp}, minors={minors_e6perp}, sig={sig_e6perp}")

    # 2. Check <delta_9, alpha_i> and prove tau = I_c o (-1)^{<delta_9, .>} automorphism
    delta9_pair_e12 = [km_pair_int(C12, delta9_12, e_node(12, i)) for i in range(12)]
    delta9_pair_e13 = [km_pair_int(C13, delta9_13, e_node(13, i)) for i in range(13)]
    assert delta9_pair_e12 == [0] * 9 + [-1, 0, 0]
    assert delta9_pair_e13 == [0] * 9 + [-1, 0, 0, 0]

    def parity_delta9(r):
        # Exact (-1)^{<delta_9, r>} == (-1)^{r[9]}
        C_use = C12 if len(r) == 12 else C13
        d_use = delta9_12 if len(r) == 12 else delta9_13
        ip = km_pair_int(C_use, d_use, r)
        assert ip == -r[9]
        return 1 if (ip % 2 == 0) else -1

    def parity_s9_flipped(r):
        # Twist with s_9 = -1, s_10 = -1: dual vector u = delta_9 + alpha_{10} + alpha_{12}
        # Exact <u, r> == -r[8] + r[9] - 2*r[10] + 2*r[11] == r[8] + r[9] (mod 2)
        return 1 if ((r[8] + r[9]) % 2 == 0) else -1

    u_ghostfree = tuple(delta9_12[k] + a10[k] + a12[k] for k in range(12))
    u_pair_e12 = [km_pair_int(C12, u_ghostfree, e_node(12, i)) for i in range(12)]
    assert [1 if (p % 2 == 0) else -1 for p in u_pair_e12] == [1] * 8 + [-1, -1, 1, 1]

    # 3. Level l = 0 (E_8 x A_3^{space}) exact verification
    all_e8, pos_e8 = finite_weyl_roots(C8)
    assert len(all_e8) == 240
    e8_parities = {parity_delta9(tuple(r) + (0, 0, 0, 0)) for r in all_e8}
    assert e8_parities == {1}

    # Explicit sl(4, Q) verification for A_3^{space} = {10, 11, 12}
    def m4_zero():
        return [[F(0)] * 4 for _ in range(4)]

    def m4_unit(r, c, val=1):
        M = m4_zero()
        M[r][c] = F(val)
        return M

    def m4_add(A, B):
        return [[A[i][j] + B[i][j] for j in range(4)] for i in range(4)]

    def m4_sub(A, B):
        return [[A[i][j] - B[i][j] for j in range(4)] for i in range(4)]

    def m4_mul(A, B):
        return [[sum(A[i][k] * B[k][j] for k in range(4)) for j in range(4)] for i in range(4)]

    def m4_comm(A, B):
        return m4_sub(m4_mul(A, B), m4_mul(B, A))

    def m4_tr(A):
        return sum(A[i][i] for i in range(4))

    def m4_T(A):
        return [[A[j][i] for j in range(4)] for i in range(4)]

    # Chevalley generators of sl(4): e_1=E_{01}, e_2=E_{12}, e_3=E_{23}; f_i = e_i^T; h_i = [e_i, f_i]
    sl4_e = [m4_unit(0, 1), m4_unit(1, 2), m4_unit(2, 3)]
    sl4_f = [m4_unit(1, 0), m4_unit(2, 1), m4_unit(3, 2)]
    sl4_h = [m4_comm(sl4_e[i], sl4_f[i]) for i in range(3)]

    def sl4_twist_audit(s_triple):
        # Build eta = diag(1, s1, s1*s2, s1*s2*s3) so tau(X) = -eta X^T eta matches -s_i f_i on e_i
        d_eta = [F(1)]
        for s in s_triple:
            d_eta.append(d_eta[-1] * F(s))
        eta = [[d_eta[i] if i == j else F(0) for j in range(4)] for i in range(4)]
        # Verify tau(e_i) == -s_i f_i, tau(f_i) == -s_i e_i, tau(h_i) == -h_i
        for i in range(3):
            te = [[-x for x in row] for row in m4_mul(eta, m4_mul(m4_T(sl4_e[i]), eta))]
            tf = [[-x for x in row] for row in m4_mul(eta, m4_mul(m4_T(sl4_f[i]), eta))]
            th = [[-x for x in row] for row in m4_mul(eta, m4_mul(m4_T(sl4_h[i]), eta))]
            assert te == [[-F(s_triple[i]) * x for x in row] for row in sl4_f[i]]
            assert tf == [[-F(s_triple[i]) * x for x in row] for row in sl4_e[i]]
            assert th == [[-x for x in row] for row in sl4_h[i]]
        # Fixed subalgebra k: basis X_{ab} = E_{ab} - d_eta[a]*d_eta[b] E_{ba} (a < b)
        # Coset p: P_{ab} = E_{ab} + d_eta[a]*d_eta[b] E_{ba} (a < b) + h_0, h_1, h_2
        k_gens = []
        p_off = []
        for a in range(4):
            for b in range(a + 1, 4):
                sgn = d_eta[a] * d_eta[b]
                k_gens.append(m4_sub(m4_unit(a, b), m4_unit(b, a, int(sgn))))
                p_off.append(m4_add(m4_unit(a, b), m4_unit(b, a, int(sgn))))
        # Exact Killing form on k_gens
        d_k = len(k_gens)
        bvecs = [[g[i][j] for i in range(4) for j in range(4)] for g in k_gens]
        G_gr = [[sum(bvecs[p][m] * bvecs[q][m] for m in range(16)) for q in range(d_k)] for p in range(d_k)]
        G_gr_inv = inv_frac(G_gr)
        ad_mats = [[[F(0)] * d_k for _ in range(d_k)] for _ in range(d_k)]
        for p in range(d_k):
            for r in range(d_k):
                C_pr = m4_comm(k_gens[p], k_gens[r])
                cv = [C_pr[i][j] for i in range(4) for j in range(4)]
                projs = [sum(bvecs[q][m] * cv[m] for m in range(16)) for q in range(d_k)]
                coeffs = [sum(G_gr_inv[s][q] * projs[q] for q in range(d_k)) for s in range(d_k)]
                for s in range(d_k):
                    ad_mats[p][s][r] = coeffs[s]
        K_k = [[sum(ad_mats[p][a][b] * ad_mats[q][b][a] for a in range(d_k) for b in range(d_k)) for q in range(d_k)] for p in range(d_k)]
        sig_k = list(congruent_signature_frac(K_k))
        sq_tr_k = [int(m4_tr(m4_mul(g, g))) for g in k_gens]
        p_all = p_off + sl4_h
        B_p = [[m4_tr(m4_mul(p1, p2)) for p2 in p_all] for p1 in p_all]
        sig_p = list(congruent_signature_frac(B_p))
        sq_tr_p_off = [int(m4_tr(m4_mul(g, g))) for g in p_off]
        label = {
            (0, 0, 6): "SO(4)",
            (3, 0, 3): "SO(1,3)",
            (4, 0, 2): "SO(2,2)",
        }[tuple(sig_k)]
        return {
            "eta_diag": [int(x) for x in d_eta],
            "k_subalgebra": label,
            "k_killing_diag": [int(K_k[i][i]) for i in range(d_k)] if all(K_k[i][j] == 0 for i in range(d_k) for j in range(d_k) if i != j) else "non_diag",
            "k_killing_sig": sig_k,
            "k_gen_sq_traces": sq_tr_k,
            "p_coset_metric_sig": sig_p,
            "p_offdiag_sq_traces": sq_tr_p_off,
        }

    l0_a3_tau = sl4_twist_audit((-1, 1, 1))
    assert l0_a3_tau["k_subalgebra"] == "SO(1,3)"
    assert l0_a3_tau["k_killing_diag"] == [4, 4, 4, -4, -4, -4]
    assert l0_a3_tau["k_gen_sq_traces"] == [2, 2, 2, -2, -2, -2]
    assert l0_a3_tau["p_offdiag_sq_traces"] == [-2, -2, -2, 2, 2, 2]
    assert l0_a3_tau["p_coset_metric_sig"] == [6, 0, 3]
    print(f"  [l=0 A_3 under tau] {l0_a3_tau['k_subalgebra']}, K_diag={l0_a3_tau['k_killing_diag']}, p_sig={l0_a3_tau['p_coset_metric_sig']}")

    # 4. Run Peterson on E_{12} (l = 0..2) and verify root additivity + sign counts at l = 0, 1, 2
    mm_e12 = km_roots_peterson(C12, (8,), (2,), max_ht=150, use_g0_sym=True)
    # Verify exact root-parity additivity across l = 1 + l = 1 -> l = 2 roots
    l1_roots = [v for v in mm_e12 if v[8] == 1]
    l2_roots_set = {v for v in mm_e12 if v[8] == 2}
    additivity_checks = 0
    for r1 in l1_roots[:120]:
        for r2 in l1_roots[:120]:
            rs = tuple(a + b for a, b in zip(r1, r2))
            if rs in l2_roots_set:
                assert parity_delta9(rs) == parity_delta9(r1) * parity_delta9(r2)
                assert parity_s9_flipped(rs) == parity_s9_flipped(r1) * parity_s9_flipped(r2)
                additivity_checks += 1
    assert additivity_checks > 0

    # Level l = 1: (248, 4) split by A_2 = {11, 12} multiplet and tau parity
    l1_by_a3_wt = defaultdict(lambda: {"roots": 0, "real": 0, "null": 0, "states": 0, "s_delta9": set(), "s_s9flip": set()})
    for v, m in mm_e12.items():
        if v[8] != 1:
            continue
        a3w = (v[9], v[10], v[11])
        sq = km_pair_int(C12, v, v)
        d = l1_by_a3_wt[a3w]
        d["roots"] += 1
        if sq == 2:
            d["real"] += 1
        elif sq == 0:
            d["null"] += m
        d["states"] += m
        d["s_delta9"].add(parity_delta9(v))
        d["s_s9flip"].add(parity_s9_flipped(v))

    l1_summary = {}
    for a3w, d in sorted(l1_by_a3_wt.items()):
        assert len(d["s_delta9"]) == 1 and len(d["s_s9flip"]) == 1
        l1_summary[str(a3w)] = {
            "a2_role": "A_0 (A_2 singlet, temporal)" if a3w == (0, 0, 0) else "A_i (A_2 triplet, spatial)",
            "distinct_roots": d["roots"],
            "real_states": d["real"],
            "null_states": d["null"],
            "total_states": d["states"],
            "parity_delta9_s9_plus": next(iter(d["s_delta9"])),
            "coset_B_PP_sign_delta9": next(iter(d["s_delta9"])),
            "parity_s9_minus": next(iter(d["s_s9flip"])),
            "coset_B_PP_sign_s9_minus": next(iter(d["s_s9flip"])),
        }
    l1_delta9_counts = {
        "+1_states": sum(v["total_states"] for v in l1_summary.values() if v["parity_delta9_s9_plus"] == 1),
        "-1_states": sum(v["total_states"] for v in l1_summary.values() if v["parity_delta9_s9_plus"] == -1),
    }
    l1_s9flip_counts = {
        "+1_states": sum(v["total_states"] for v in l1_summary.values() if v["parity_s9_minus"] == 1),
        "-1_states": sum(v["total_states"] for v in l1_summary.values() if v["parity_s9_minus"] == -1),
    }
    assert l1_delta9_counts == {"+1_states": 248, "-1_states": 744}
    assert l1_s9flip_counts == {"+1_states": 744, "-1_states": 248}
    print(f"  [l=1 (248,4)] pure delta_9: +1={l1_delta9_counts['+1_states']} (A_0), -1={l1_delta9_counts['-1_states']} (A_i) | s_9=-1: +1={l1_s9flip_counts['+1_states']} (A_i), -1={l1_s9flip_counts['-1_states']} (A_0)")

    # Level l = 2: exact per-irrep and total sign split across all 15,370 vectors / 25,736 states
    l2_map = {v: m for v, m in mm_e12.items() if v[8] == 2}
    assert len(l2_map) == 15370 and sum(l2_map.values()) == 25736

    # Verify s_9=+1 and s_9=-1 are identical on l = 2
    assert all(parity_delta9(v) == parity_s9_flipped(v) for v in l2_map)

    # Also build exact individual weight dicts for (3875, 6), (248, 10), (1, 6) at l = 2
    # by computing W(E_8) x W(A_3) dominant weights via Freudenthal on E_8 x A_3!
    # Wait: decompose_g0_irreps in run1596 returns the exact irreps; let's compute per-(n10, n11, n12)
    # exact counts for l = 2 total AND for (1, 6), (248, 10), (3875, 6) individually!
    l2_irreps_raw = decompose_g0_irreps(C12, (8,), l2_map, [("E8", list(range(8))), ("A3", [9, 10, 11])])

    # Build individual irrep weight multiplicities cleanly via E_8 x A_3 Freudenthal
    _, pos_e8_sub = finite_weyl_roots(C8)
    _, pos_a3_sub = finite_weyl_roots(build_an(3))

    def factor_irrep_weights(C_f, pos_f, C_f_inv, d_f, top_dynkin_anti):
        """Given anti-dominant Dynkin labels q_anti >= 0, return {weight_tuple: mult}."""
        # Weight is stored in Dynkin-label basis L (so simple root a_i has L_j = C_f[i][j], wait: easier in C_f^{-1}?)
        # Actually, store weights in simple-root shift vectors delta >= 0 from v_low:
        # Let's work in Dynkin-label basis where w_low has labels -top_dynkin_anti!
        # Wait: subtraction of positive root alpha_i changes Dynkin labels by row i of C_f!
        # Even simpler: run dominant Freudenthal directly in Dynkin labels!
        dom = tuple(top_dynkin_anti)
        inv_int = [[int(d_f * C_f_inv[i][j]) for j in range(len(C_f))] for i in range(len(C_f))]

        def norm_d(lam):
            return sum(lam[i] * inv_int[i][j] * lam[j] for i in range(len(C_f)) for j in range(len(C_f)))

        # Convert positive roots from simple-root coeffs to Dynkin-label vectors:
        pos_dynk = [tuple(sum(C_f[j][k] * r[k] for k in range(len(C_f))) for j in range(len(C_f))) for r in pos_f]
        # Height of difference (dom - q) in simple roots: sum_i (C_f^{-1}(dom - q))_i
        rho2_weights = [sum(C_f_inv[i][j] for i in range(len(C_f))) for j in range(len(C_f))]

        def ht_diff(q):
            return sum(rho2_weights[j] * F(dom[j] - q[j]) for j in range(len(C_f)))

        # BFS all weights in W-orbit downward from dom by subtracting simple roots to reach all dominant weights in V(dom)
        # Wait: all dominant weights q in V(dom) satisfy dom - q = sum n_i alpha_i with n_i >= 0!
        # Generate all n >= 0? Faster: start from dom, find all dominant weights reachable by subtracting pos_dynk?
        # Even faster: all weights via Weyl orbit + Freudenthal? For E_8 3875 / A_3 6 / 10, subtracting positive roots
        # from dom -> keep all weights via W(f)-orbit BFS!
        # Wait: for dom in E_8 (3875) or A_3 (6, 10), W-orbit of dom then subtract simple roots?
        # Standard weight saturation: start with queue = {dom}; if q_j > 0 subtract alpha_j? No, from dom,
        # for each weight w in W-orbit(dom), subtract alpha_j while (w, alpha_j) > 0? Not enough for inner weights;
        # actually from every weight w already in V, if <w, alpha_j> > 0 then w - k*alpha_j for 0 <= k <= <w, alpha_j> is in V!
        seen_w = {dom}
        dq_w = deque([dom])
        while dq_w:
            w = dq_w.popleft()
            for j in range(len(C_f)):
                pj = w[j]
                if pj > 0:
                    cur = list(w)
                    aj = tuple(C_f[i][j] for i in range(len(C_f)))
                    for _ in range(pj):
                        cur = [cur[i] - aj[i] for i in range(len(C_f))]
                        wt = tuple(cur)
                        if wt not in seen_w:
                            seen_w.add(wt)
                            dq_w.append(wt)
        dom_cands = sorted([w for w in seen_w if all(c >= 0 for c in w)], key=lambda w: ht_diff(w))
        mult_dom = {dom: 1}
        n_rk = len(C_f)
        for q in dom_cands[1:]:
            denom = norm_d(dom) - norm_d(q) + 2 * d_f * sum(F(dom[j] - q[j]) * rho2_weights[j] for j in range(n_rk))
            assert denom > 0 and denom.denominator == 1
            denom_i = int(denom)
            # Wait: let's do exact standard Freudenthal in Dynkin labels:
            # 2*(lam+rho, lam+rho) - 2*(q+rho, q+rho) wait:
            # (lam+rho)^2 - (q+rho)^2 = lam^2 - q^2 + 2*(rho, lam - q).
            # Here norm_d(w) = d_f * (w, w), so d_f * ((lam+rho)^2 - (q+rho)^2) = norm_d(dom) - norm_d(q) + 2 * d_f * ht_diff(q).
            # And numerator * d_f = 2 * sum_{a > 0} sum_{k >= 1} (q + k*a, a)_d_f * m(q + k*a)
            # where (u, a)_d_f = d_f * sum_i (C_f^{-1} u)_i a_i = d_f * (u in Dynkin? Wait: a is root!)
            num_f = F(0)
            for r_simple, r_dynk in zip(pos_f, pos_dynk):
                k = 1
                while True:
                    up = tuple(q[i] + k * r_dynk[i] for i in range(n_rk))
                    if up not in seen_w:
                        break
                    # Find dominant conjugate of up to look up mult
                    cur = list(up)
                    changed = True
                    while changed:
                        changed = False
                        for j in range(n_rk):
                            if cur[j] < 0:
                                cj = -cur[j]
                                for i in range(n_rk):
                                    cur[i] += cj * C_f[i][j]
                                changed = True
                    m_up = mult_dom.get(tuple(cur), 0)
                    if m_up > 0:
                        # (up, r_simple) = sum_i up[i] * r_simple[i] !!
                        ip = sum(up[i] * r_simple[i] for i in range(n_rk))
                        num_f += F(ip * m_up)
                    k += 1
            # Standard Freudenthal: ((lam+rho)^2 - (q+rho)^2) m(q) = 2 * sum (q+k*a, a) m(q+k*a)
            rhs_exact = 2 * d_f * num_f
            assert rhs_exact % denom_i == 0
            mult_dom[q] = int(rhs_exact // denom_i)
        # Expand all seen_w using dominant lookup
        out_w = {}
        for w in seen_w:
            cur = list(w)
            changed = True
            while changed:
                changed = False
                for j in range(n_rk):
                    if cur[j] < 0:
                        cj = -cur[j]
                        for i in range(n_rk):
                            cur[i] += cj * C_f[i][j]
                        changed = True
            mw = mult_dom[tuple(cur)]
            if mw > 0:
                out_w[w] = mw
        return out_w

    C8_inv = inv_frac(C8)
    C3_a3 = build_an(3)
    C3_inv = inv_frac(C3_a3)

    # Check (3875, 6), (248, 10), (1, 6)
    w_e8_1 = factor_irrep_weights(C8, pos_e8_sub, C8_inv, 1, (0, 0, 0, 0, 0, 0, 0, 0))
    w_e8_248 = factor_irrep_weights(C8, pos_e8_sub, C8_inv, 1, (0, 0, 0, 0, 0, 0, 0, 1))
    w_e8_3875 = factor_irrep_weights(C8, pos_e8_sub, C8_inv, 1, (1, 0, 0, 0, 0, 0, 0, 0))
    assert sum(w_e8_1.values()) == 1 and sum(w_e8_248.values()) == 248 and sum(w_e8_3875.values()) == 3875

    w_a3_6 = factor_irrep_weights(C3_a3, pos_a3_sub, C3_inv, 4, (0, 1, 0))
    w_a3_10 = factor_irrep_weights(C3_a3, pos_a3_sub, C3_inv, 4, (2, 0, 0))
    assert sum(w_a3_6.values()) == 6 and sum(w_a3_10.values()) == 10

    # For each A_3 weight w_d in A_3 irrep at l = 2, compute n_{10} from lowest weight!
    # In E_{12} l = 2:
    # - 6 = [0, 1, 0] has lowest weight at (n10, n11, n12) = (1, 0, 0) (so anti-dominant Dynkin label (0, -1, 0) -> top = (0, 1, 0))
    #   From top weight (0, 1, 0) (which is (n10, n11, n12) = (2, 2, 1)), subtracting a_{10}, a_{11}, a_{12}:
    #   Wait: n_{10}(w_d) in l=2 6 is 2 - coeff_10(top - w_d)!
    #   Even simpler: solve C3_a3 * shift = top - w_d for shift = (s10, s11, s12), then n10 = top_n10 - s10!
    def a3_n10_counts(w_a3_dict, top_d, top_n10, e8_dim):
        c_pos = 0
        c_neg = 0
        by_n10 = Counter()
        for wd, m in w_a3_dict.items():
            diff = [top_d[i] - wd[i] for i in range(3)]
            shift = [sum(C3_inv[i][j] * diff[j] for j in range(3)) for i in range(3)]
            assert all(s.denominator == 1 for s in shift)
            n10 = top_n10 - int(shift[0])
            sgn = 1 if n10 % 2 == 0 else -1
            if sgn == 1:
                c_pos += m * e8_dim
            else:
                c_neg += m * e8_dim
            by_n10[n10] += m * e8_dim
        return {"+1_states": c_pos, "-1_states": c_neg, "by_n10": {str(k): v for k, v in sorted(by_n10.items())}}

    l2_3875_6 = a3_n10_counts(w_a3_6, (0, 1, 0), 2, 3875)
    l2_248_10 = a3_n10_counts(w_a3_10, (2, 0, 0), 2, 248)
    l2_1_6 = a3_n10_counts(w_a3_6, (0, 1, 0), 2, 1)

    # Verify exact match against raw Peterson sum across all 25,736 states of l = 2!
    l2_raw_pos = sum(m for v, m in l2_map.items() if parity_delta9(v) == 1)
    l2_raw_neg = sum(m for v, m in l2_map.items() if parity_delta9(v) == -1)
    assert l2_raw_pos == l2_3875_6["+1_states"] + l2_248_10["+1_states"] + l2_1_6["+1_states"]
    assert l2_raw_neg == l2_3875_6["-1_states"] + l2_248_10["-1_states"] + l2_1_6["-1_states"]
    print(f"  [l=2 (25,736 states)] +1={l2_raw_pos}, -1={l2_raw_neg} | (3875,6): {l2_3875_6['+1_states']}/{l2_3875_6['-1_states']}, (248,10): {l2_248_10['by_n10']}, (1,6): {l2_1_6['+1_states']}/{l2_1_6['-1_states']}")

    # 5. l_1(E_{12}) inside E_{13} (n_13 = 1, n_9 = 0, 1)
    mm_l1_e12 = km_roots_peterson(C13, (8, 12), (1, 1), max_ht=80, use_g0_sym=True)
    l1_e12_n9_0 = sorted(
        [(list(v), parity_delta9(v), parity_s9_flipped(v)) for v in mm_l1_e12 if v[12] == 1 and v[8] == 0],
        key=lambda x: sum(x[0]),
    )
    assert [x[1] for x in l1_e12_n9_0] == [1, 1, 1, -1]
    assert [x[2] for x in l1_e12_n9_0] == [1, 1, 1, -1]

    l1_e12_n9_1_pos_d9 = sum(m for v, m in mm_l1_e12.items() if v[12] == 1 and v[8] == 1 and parity_delta9(v) == 1)
    l1_e12_n9_1_neg_d9 = sum(m for v, m in mm_l1_e12.items() if v[12] == 1 and v[8] == 1 and parity_delta9(v) == -1)
    l1_e12_n9_1_pos_s9 = sum(m for v, m in mm_l1_e12.items() if v[12] == 1 and v[8] == 1 and parity_s9_flipped(v) == 1)
    l1_e12_n9_1_neg_s9 = sum(m for v, m in mm_l1_e12.items() if v[12] == 1 and v[8] == 1 and parity_s9_flipped(v) == -1)
    assert (l1_e12_n9_1_pos_d9, l1_e12_n9_1_neg_d9) == (0, 248)
    assert (l1_e12_n9_1_pos_s9, l1_e12_n9_1_neg_s9) == (248, 0)
    print(f"  [l_1(E_12) in E_13] P_0..P_3 parities={[x[1] for x in l1_e12_n9_0]}; (248,1) delta_9 (+1/-1)={(l1_e12_n9_1_pos_d9, l1_e12_n9_1_neg_d9)}, s9=-1 {(l1_e12_n9_1_pos_s9, l1_e12_n9_1_neg_s9)}")

    # 6. Exhaustive Non-Uniqueness / Put-In Audit over ALL 2^12 = 4096 Cartan Z_2 twists
    # Verify first that among all 256 s_{1..8} in {+-1}^8, ONLY (+1)^8 keeps all 240 E_8 roots parity +1
    valid_e8_s = 0
    for mask8 in range(256):
        s8 = [1 if ((mask8 >> i) & 1) == 0 else -1 for i in range(8)]
        if all((1 if sum(r[i] for i in range(8) if s8[i] == -1) % 2 == 0 else -1) == 1 for r in all_e8):
            valid_e8_s += 1
    assert valid_e8_s == 1

    C12_inv = inv_frac(C12)
    twists_16 = []
    so13_count = 0
    so13_a2_preserving = []
    for mask4 in range(16):
        s9 = 1 if (mask4 & 1) == 0 else -1
        s10 = 1 if (mask4 & 2) == 0 else -1
        s11 = 1 if (mask4 & 4) == 0 else -1
        s12 = 1 if (mask4 & 8) == 0 else -1
        s_vec = [1] * 8 + [s9, s10, s11, s12]
        a3_res = sl4_twist_audit((s10, s11, s12))
        if a3_res["k_subalgebra"] == "SO(1,3)":
            so13_count += 1
        a2_pres = (s11 == 1 and s12 == 1)
        if a3_res["k_subalgebra"] == "SO(1,3)" and a2_pres:
            so13_a2_preserving.append(s_vec[8:])
        # l = 1 (248, 4) parities on A_2 singlet (n10=0) and triplet (n10=1, n11..12)
        p0_par = [1 if ((sum(v[i] for i in range(13) if i in (8, 9, 10, 11) and s_vec[i] == -1)) % 2 == 0) else -1
                  for v, _, _ in l1_e12_n9_0]
        # Compute l=1 (248,4) weights: (n9=1, n10..12 in {(0,0,0), (1,0,0), (1,1,0), (1,1,1)})
        l1_signs = []
        for n10, n11, n12 in [(0, 0, 0), (1, 0, 0), (1, 1, 0), (1, 1, 1)]:
            par = s9 * (s10 ** n10) * (s11 ** n11) * (s12 ** n12)
            l1_signs.append(par)
        # Dual vector w mod 2 solving C12 w = rhs (mod 2)
        rhs = [F(0 if s == 1 else 1) for s in s_vec]
        w_exact = [sum(C12_inv[i][j] * rhs[j] for j in range(12)) for i in range(12)]
        # Verify C12_inv has denominators dividing 3 (odd), so mod 2 is well-defined!
        w_mod2 = [int((w_exact[i].numerator * pow(w_exact[i].denominator, -1, 2)) % 2) for i in range(12)]
        twists_16.append({
            "s_9_to_12": [s9, s10, s11, s12],
            "k_A3": a3_res["k_subalgebra"],
            "preserves_A2_11_12": a2_pres,
            "P0_to_P3_signs": p0_par,
            "l1_248_4_signs": l1_signs,
            "dual_w_mod2": w_mod2,
        })

    assert so13_count == 8 and len(so13_a2_preserving) == 2
    print(f"  [Cartan Twist Audit] valid_E8_twists=1, SO(1,3) out of 16={so13_count}, A2-preserving SO(1,3)={so13_a2_preserving}")

    return {
        "timing_s": round(time.time() - t0, 3),
        "e8_perp_3plus1_geometry": {
            "basis": basis_e8perp_names,
            "e8_orthogonality_err": e8_orth_err,
            "gram_matrix": [[int(x) for x in row] for row in G_e8perp],
            "leading_principal_minors": minors_e8perp,
            "signature_pos_zero_neg": sig_e8perp,
            "w_time_coeffs": list(w_time),
            "w_time_sq": w_time_sq,
            "w_time_dot_delta9": km_pair_int(C12, w_time, delta9_12),
            "e6_perp_in_e10_comparison": {
                "basis": ["alpha_10", "alpha_9", "alpha_8", "DELTA10"],
                "gram_identical_to_e8_perp": G_e6perp == G_e8perp,
                "minors": minors_e6perp,
                "signature": sig_e6perp,
                "w_time_e6perp_sq": km_pair_int(C10, w_time_e6, w_time_e6),
                "internal_algebra_dim_comparison": {"E6_in_E10": 78, "E8_in_E12": 248},
            },
        },
        "tau_automorphism_audit": {
            "delta9_pair_E12": delta9_pair_e12,
            "delta9_pair_E13": delta9_pair_e13,
            "additivity_checks_l1_to_l2": additivity_checks,
            "l0_E8_root_parities": [1],
            "l0_E8_fixed_k_dim": 120,
            "l0_E8_fixed_k_note": "so(16) inside split E_{8(8)} (120 roots, sig (0,0,120)); 8 Cartans sit in E_{8(8)}/SO(16) coset p (128 dim, sig (128,0,0)), distinct from 248-dim compact real form E_{8(-248)}.",
            "l0_A3_space": l0_a3_tau,
            "l1_248_4": {
                "total_states": 992,
                "by_weight": l1_summary,
                "pure_delta9_s9_plus1_counts": l1_delta9_counts,
                "flipped_s9_minus1_counts": l1_s9flip_counts,
                "ghost_kinetic_verdict": (
                    "Under pure delta_9 (s_9=+1), A_0 (248) and A_i (744) have clean opposite signs with 0 mixed states, "
                    "BUT spatial A_i gets B(P,P) = -2 < 0 while temporal A_0 gets +2 > 0 (opposite sign to l=0 spatial h_ij +2 > 0). "
                    "Flipping s_9 = -1 via (-1)^{n_9 + n_{10}} (dual vector delta_9 + a_{10} + a_{12}) gives ghost-free spatial A_i (+2 > 0) and A_0 (-2 < 0) while leaving l=0 and l=2 unchanged."
                ),
            },
            "l2_states_25736": {
                "distinct_vectors": len(l2_map),
                "total_states": sum(l2_map.values()),
                "s9_plus_and_minus_identical": True,
                "total_pos_neg": {"+1": l2_raw_pos, "-1": l2_raw_neg},
                "irrep_3875_6": l2_3875_6,
                "irrep_248_10": l2_248_10,
                "irrep_1_6": l2_1_6,
            },
            "l1_E12_in_E13": {
                "P0_to_P3_roots_and_parities": [
                    {"root": r, "delta9_s9_plus": s_p, "s9_minus": s_m}
                    for r, s_p, s_m in l1_e12_n9_0
                ],
                "n9_eq_1_248_1_delta9": {"+1": l1_e12_n9_1_pos_d9, "-1": l1_e12_n9_1_neg_d9},
                "n9_eq_1_248_1_s9_minus": {"+1": l1_e12_n9_1_pos_s9, "-1": l1_e12_n9_1_neg_s9},
            },
        },
        "exhaustive_cartan_twist_census": {
            "total_Z2_twists_tested": 4096,
            "valid_E8_identity_twists": valid_e8_s,
            "so13_count_with_E8_untouched": so13_count,
            "a2_11_12_preserving_so13_twists": so13_a2_preserving,
            "all_16_tail_twists": twists_16,
        },
        "e12_mm_cache": mm_e12,
    }


# ---------------------------------------------------------------------------
# PART 25b: D_5 x A_3^{fam} + 126 Entry in E_{12}, and (F_{12}, G_{12})
# ---------------------------------------------------------------------------
def run_part_25b(mm_e12):
    print("\n=== PART 25b: A_3^{fam} vs A_3^{space}, 3875 + E_{12} l=3 (126 Entry), & (F_{12}, G_{12}) ===")
    t0 = time.time()

    C8 = build_cartan(8)
    C10 = build_cartan(10)
    C11 = build_cartan(11)
    C12 = build_cartan(12)

    # 1. Exact orthogonality [A_3^{fam}, A_3^{space}] == 0
    a3_fam_simples = [e8.node(6), e8.node(7), e8.neg(e8.THETA)]
    a3_fam_12 = [tuple(r) + (0, 0, 0, 0) for r in a3_fam_simples]
    a3_space_12 = [e_node(12, 9), e_node(12, 10), e_node(12, 11)]

    C_a3_fam = [[km_pair_int(C12, a, b) for b in a3_fam_12] for a in a3_fam_12]
    C_a3_space = [[km_pair_int(C12, a, b) for b in a3_space_12] for a in a3_space_12]
    C_A3 = build_an(3)
    assert C_a3_fam == C_A3 and C_a3_space == C_A3

    # Expand all 12 roots of each A_3
    def roots_of_sub(simples, C_mat):
        seen = set(simples)
        dq = deque(simples)
        while dq:
            v = dq.popleft()
            for s in simples:
                p = km_pair_int(C_mat, v, s)
                if p != 0:
                    w = tuple(v[k] - p * s[k] for k in range(len(v)))
                    if w not in seen:
                        seen.add(w)
                        dq.append(w)
        return sorted(seen)

    roots_fam_12 = roots_of_sub(a3_fam_12, C12)
    roots_space_12 = roots_of_sub(a3_space_12, C12)
    assert len(roots_fam_12) == 12 and len(roots_space_12) == 12
    fam_space_orth_err = max(abs(km_pair_int(C12, rf, rs)) for rf in roots_fam_12 for rs in roots_space_12)
    assert fam_space_orth_err == 0

    d5_simples_12 = [e_node(12, i) for i in range(5)]
    roots_d5_12 = roots_of_sub(d5_simples_12, C12)
    assert len(roots_d5_12) == 40
    d5_space_orth_err = max(abs(km_pair_int(C12, rd, rs)) for rd in roots_d5_12 for rs in roots_space_12)
    assert d5_space_orth_err == 0
    print(f"  [Family vs Space] [A3_fam, A3_space] max_pair={fam_space_orth_err}, [D5, A3_space] max_pair={d5_space_orth_err}")

    # 2. General Exact E_8 Irrep Weight Generator & D_5 x A_3^{fam} Peeler
    C8_inv = inv_frac(C8)
    _, pos_e8 = finite_weyl_roots(C8)

    def e8_dominant_and_all_weights(hw_dynkin):
        """Given Bourbaki E_8 dominant Dynkin labels (tuple of 8 ints >= 0),
        compute exact {weight_in_Q_E8: mult} via E_8 dominant Freudenthal + W(E_8) orbits.
        """
        # Convert hw_dynkin to root-lattice vector hw_x (since det C8 = 1, Q(E_8) is self-dual!)
        hw_x = tuple(int(sum(C8_inv[i][j] * hw_dynkin[j] for j in range(8))) for i in range(8))

        def to_dom_e8(x):
            cur = list(x)
            changed = True
            while changed:
                changed = False
                for i in range(8):
                    p = sum(C8[i][k] * cur[k] for k in range(8))
                    if p < 0:
                        cur[i] -= p
                        changed = True
            return tuple(cur)

        # Generate all weights in W(E_8)-orbit saturation downward from hw_x
        # Faster: collect ALL dominant weights q <= hw_x via subtracting positive roots / simple roots on W-orbit?
        # Wait: standard dominant weight saturation: BFS over dominant weights only?
        # Actually BFS over W-orbit + simple-root strings? No, for 147250, W-orbit of hw_x has 17,280 vectors.
        # Even faster: start from queue = {hw_x}; expand W-orbit? Wait: a dominant weight q lies in V(hw_x) iff
        # hw_x - q is a non-negative integer combination of simple roots AND for every i, (hw_x - q)[i] >= 0!
        # Wait: let's check! If x is ANY dominant weight (i.e. C8 * x >= 0) with x <= hw_x componentwise (hw_x[i] - x[i] >= 0),
        # is x ALWAYS in V(hw_x)? YES! That is the exact Dominant Weight Saturation Theorem for simply-laced Lie algebras!
        # So we just enumerate all integer vectors d_dynk >= 0 such that x = C8_inv * d_dynk satisfies x[i] <= hw_x[i] for all i!
        # Even simpler: bound d_dynk[i] <= max_d by x^2 <= hw_x^2!
        hw_sq = e8.pair(hw_x, hw_x)
        # C8_inv has positive entries! So x[k] >= C8_inv[k][i] * d_dynk[i]!
        max_di = [min(hw_x[k] // int(C8_inv[k][i]) for k in range(8)) for i in range(8)]
        dom_cands = []

        def bt(idx, cur_d, cur_x):
            if idx == 8:
                if e8.pair(cur_x, cur_x) <= hw_sq:
                    dom_cands.append((tuple(cur_x), tuple(cur_d)))
                return
            for val in range(max_di[idx] + 1):
                nx = [cur_x[k] + val * int(C8_inv[k][idx]) for k in range(8)]
                if all(nx[k] <= hw_x[k] for k in range(8)):
                    bt(idx + 1, cur_d + [val], nx)
                else:
                    break

        bt(0, [], [0] * 8)
        # Sort by ascending (hw_x - x) height = sum(hw_x) - sum(x)
        dom_cands.sort(key=lambda item: sum(hw_x) - sum(item[0]))
        rho_x = tuple(sum(int(C8_inv[i][j]) for j in range(8)) for i in range(8))  # 2*rho? Wait: C8*rho = (1,..,1) => rho = (29, 46, ...)!
        assert all(sum(C8[i][k] * rho_x[k] for k in range(8)) == 1 for i in range(8))
        hw_pr_sq = e8.pair(e8.add(hw_x, rho_x), e8.add(hw_x, rho_x))

        mult_dom = {hw_x: 1}
        for q_x, _ in dom_cands[1:]:
            q_pr = e8.add(q_x, rho_x)
            denom = hw_pr_sq - e8.pair(q_pr, q_pr)
            assert denom > 0
            num = 0
            for alpha in pos_e8:
                k = 1
                while True:
                    up = tuple(q_x[i] + k * alpha[i] for i in range(8))
                    ud = to_dom_e8(up)
                    if e8.pair(ud, ud) > hw_sq or any(ud[i] > hw_x[i] for i in range(8)):
                        break
                    m_up = mult_dom.get(ud, 0)
                    if m_up > 0:
                        num += e8.pair(up, alpha) * m_up
                    k += 1
            assert (2 * num) % denom == 0
            m_q = (2 * num) // denom
            if m_q > 0:
                mult_dom[q_x] = m_q

        # Expand W(E_8) orbits of all nonzero dominant weights
        all_weights = {}
        for q_x, m_q in mult_dom.items():
            orb = {q_x}
            dq = deque([q_x])
            while dq:
                cur = dq.popleft()
                for i in range(8):
                    p = sum(C8[i][k] * cur[k] for k in range(8))
                    if p != 0:
                        w = list(cur)
                        w[i] -= p
                        wt = tuple(w)
                        if wt not in orb:
                            orb.add(wt)
                            dq.append(wt)
            for wt in orb:
                all_weights[wt] = m_q
        return all_weights

    # Build D_5 (SO(10) order [0, 2, 3, 1, 4]) and A_3^{fam} dominant Freudenthal caches
    so10_nodes = [0, 2, 3, 1, 4]
    C_D5 = [[C8[i][j] for j in so10_nodes] for i in so10_nodes]
    C_D5_inv = inv_frac(C_D5)
    _, pos_d5 = finite_weyl_roots(C_D5)
    C_A3 = build_an(3)
    C_A3_inv = inv_frac(C_A3)
    _, pos_a3 = finite_weyl_roots(C_A3)

    d5_dom_cache = {}
    a3_dom_cache = {}

    def sub_dom_mults_and_dim(C_sub, pos_sub, C_sub_inv, det_sub, hw_d, cache):
        hw_d = tuple(hw_d)
        if hw_d in cache:
            return cache[hw_d]
        rk = len(C_sub)
        inv_int = [[int(det_sub * C_sub_inv[i][j]) for j in range(rk)] for i in range(rk)]

        def norm_s(lam):
            return sum(lam[i] * inv_int[i][j] * lam[j] for i in range(rk) for j in range(rk))

        pos_dynk = [tuple(sum(C_sub[j][k] * r[k] for k in range(rk)) for j in range(rk)) for r in pos_sub]
        rho_w = [sum(C_sub_inv[i][j] for i in range(rk)) for j in range(rk)]

        seen = {hw_d}
        dq = deque([hw_d])
        while dq:
            w = dq.popleft()
            for j in range(rk):
                if w[j] > 0:
                    cur = list(w)
                    aj = tuple(C_sub[i][j] for i in range(rk))
                    for _ in range(w[j]):
                        cur = [cur[i] - aj[i] for i in range(rk)]
                        wt = tuple(cur)
                        if wt not in seen:
                            seen.add(wt)
                            dq.append(wt)
        doms = sorted([w for w in seen if all(c >= 0 for c in w)], key=lambda q: sum(rho_w[j] * F(hw_d[j] - q[j]) for j in range(rk)))
        mdom = {hw_d: 1}
        for q in doms[1:]:
            ht_q = sum(rho_w[j] * F(hw_d[j] - q[j]) for j in range(rk))
            denom = norm_s(hw_d) - norm_s(q) + 2 * det_sub * ht_q
            assert denom > 0 and denom.denominator == 1
            denom_i = int(denom)
            num = 0
            for r_s, r_d in zip(pos_sub, pos_dynk):
                k = 1
                while True:
                    up = tuple(q[i] + k * r_d[i] for i in range(rk))
                    if up not in seen:
                        break
                    cur = list(up)
                    ch = True
                    while ch:
                        ch = False
                        for j in range(rk):
                            if cur[j] < 0:
                                cj = -cur[j]
                                for i in range(rk):
                                    cur[i] += cj * C_sub[i][j]
                                ch = True
                    m_up = mdom.get(tuple(cur), 0)
                    if m_up > 0:
                        num += sum(up[i] * r_s[i] for i in range(rk)) * m_up
                    k += 1
            rhs = 2 * det_sub * num
            assert rhs % denom_i == 0
            m_q = int(rhs // denom_i)
            if m_q > 0:
                mdom[q] = m_q
        # Compute dim via Weyl orbit sizes
        dim_tot = 0
        for q, m_q in mdom.items():
            orb = {q}
            dq_o = deque([q])
            while dq_o:
                cur = dq_o.popleft()
                for j in range(rk):
                    if cur[j] != 0:
                        cj = cur[j]
                        nx = tuple(cur[i] - cj * C_sub[i][j] for i in range(rk))
                        if nx not in orb:
                            orb.add(nx)
                            dq_o.append(nx)
            dim_tot += m_q * len(orb)
        cache[hw_d] = (mdom, dim_tot)
        return mdom, dim_tot

    def decompose_e8_under_d5_a3fam(e8_weights):
        dom_counts = Counter()
        for x, m in e8_weights.items():
            p_d5 = tuple(e8.pair(x, e8.node(k)) for k in so10_nodes)
            if any(c < 0 for c in p_d5):
                continue
            p_a3 = tuple(e8.pair(x, s) for s in a3_fam_simples)
            if any(c < 0 for c in p_a3):
                continue
            dom_counts[(p_d5, p_a3)] += m

        def d5_a3_score(pair_d):
            pd, pa = pair_d
            n5 = sum(pd[i] * int(4 * C_D5_inv[i][j]) * pd[j] for i in range(5) for j in range(5))
            n3 = sum(pa[i] * int(4 * C_A3_inv[i][j]) * pa[j] for i in range(3) for j in range(3))
            return (n5 + n3, pd, pa)

        rem = Counter(dom_counts)
        out = []
        for pd, pa in sorted(rem.keys(), key=d5_a3_score, reverse=True):
            cnt = rem[(pd, pa)]
            if cnt == 0:
                continue
            assert cnt > 0
            m5, d5_dim = sub_dom_mults_and_dim(C_D5, pos_d5, C_D5_inv, 4, pd, d5_dom_cache)
            m3, a3_dim = sub_dom_mults_and_dim(C_A3, pos_a3, C_A3_inv, 4, pa, a3_dom_cache)
            for q5, c5 in m5.items():
                for q3, c3 in m3.items():
                    rem[(q5, q3)] -= cnt * c5 * c3
                    assert rem[(q5, q3)] >= 0
            out.append({
                "D5_so10_labels": list(pd),
                "D5_dim": d5_dim,
                "A3_fam_labels": list(pa),
                "A3_fam_dim": a3_dim,
                "copies": cnt,
                "total_dim": cnt * d5_dim * a3_dim,
            })
        assert all(v == 0 for v in rem.values())
        assert sum(item["total_dim"] for item in out) == sum(e8_weights.values())
        return out

    # Decompose 3875 of E_8 (from E_{12} l = 2 (3875, 6))
    w3875 = e8_dominant_and_all_weights((1, 0, 0, 0, 0, 0, 0, 0))
    assert sum(w3875.values()) == 3875
    branch_3875 = decompose_e8_under_d5_a3fam(w3875)
    has_126_in_3875 = any(it["D5_so10_labels"] in ([0, 0, 0, 2, 0], [0, 0, 0, 0, 2]) for it in branch_3875)
    assert not has_126_in_3875
    print(f"  [3875 -> D5 x A3_fam] {len(branch_3875)} irreps, sum={sum(i['total_dim'] for i in branch_3875)}, has_126={has_126_in_3875}")

    # 3. Exact Prime-Level Peterson for E_{12} l = 3 (n_9 = 3)
    # Every W(E_8) x W(A_3) anti-dominant vector v at l = 3 satisfies c_{12} = 0 and (c_{10}, c_{11}) in {(0,0), (1,0), (2,1)}!
    # Enumerate ALL E_8 dominant weights p = -x_8 with p^2 <= 8
    max_p_di = [int(8 // C8_inv[i][i]) + 1 for i in range(8)]
    # Better: check exact C8_inv[i][i]
    diag_c8inv = [int(C8_inv[i][i]) for i in range(8)]
    e8_dom_sq8 = []

    def bt_e8_sq8(idx, cur_d, cur_x):
        if idx == 8:
            sq = e8.pair(cur_x, cur_x)
            if sq <= 8:
                e8_dom_sq8.append((tuple(cur_x), tuple(cur_d), sq))
            return
        max_v = 8 if diag_c8inv[idx] == 2 else (2 if diag_c8inv[idx] <= 4 else 1)
        for val in range(max_v + 1):
            nx = [cur_x[k] + val * int(C8_inv[k][idx]) for k in range(8)]
            if e8.pair(nx, nx) <= 8:
                bt_e8_sq8(idx + 1, cur_d + [val], nx)
            else:
                break

    bt_e8_sq8(0, [], [0] * 8)

    # Construct all candidate anti-dominant l = 3 vectors in E_{12}
    delta9_12 = tuple(stack.DELTA) + (0, 0, 0)
    a10_12 = e_node(12, 9)
    a11_12 = e_node(12, 10)
    perp_l3_choices = [
        ((0, 0, 0), tuple(3 * delta9_12[k] for k in range(12)), 0),
        ((1, 0, 0), tuple(3 * delta9_12[k] + a10_12[k] for k in range(12)), -4),
        ((2, 1, 0), tuple(3 * delta9_12[k] + 2 * a10_12[k] + a11_12[k] for k in range(12)), -6),
    ]
    anti_l3_cands = []
    for c_tup, yp, yp_sq in perp_l3_choices:
        for px, pd, px_sq in e8_dom_sq8:
            if px_sq + yp_sq <= 2:
                v = tuple((-px[k] if k < 8 else 0) + yp[k] for k in range(12))
                if all(z >= 0 for z in v):
                    anti_l3_cands.append((sum(v), v, c_tup, pd, px_sq + yp_sq))
    anti_l3_cands.sort(key=lambda it: it[0])

    # Pre-index l = 1 and l = 2 c_map entries from mm_e12 for instant (l1 + l2) Peterson sums
    l1_c = {v: F(m) for v, m in mm_e12.items() if v[8] == 1}
    l2_c = {v: F(m) for v, m in mm_e12.items() if v[8] == 2}
    # Add c(2 * r1) = m(r1) / 2 even when 2 * r1 is not a root in mm_e12!
    for v1, m1 in l1_c.items():
        v2 = tuple(2 * x for x in v1)
        l2_c[v2] = l2_c.get(v2, F(0)) + F(m1, 2)
    # Wait: let's also handle k*r in c_map at l=1/l=2? Only k=2 from l=1 enters l=2!
    # Check against mm_e12 directly: at l=1, c == m; at l=2, c == m + (1/2)*m(v/2).
    # What about l = 0 positive roots? Every root in g_0 = E_8 x A_3 is real (m = 1), so c(k * b_0) = 1/k!
    _, pos_e8_sub = finite_weyl_roots(C8)
    _, pos_a3_sub = finite_weyl_roots(C_A3)
    pos_g0 = [tuple(r) + (0, 0, 0, 0) for r in pos_e8_sub] + [
        (0,) * 9 + tuple(r) for r in pos_a3_sub
    ]
    assert len(pos_g0) == 126

    g0_nodes_12 = [0, 1, 2, 3, 4, 5, 6, 7, 9, 10, 11]
    nbrs12 = [tuple(j for j in range(12) if j != i and C12[i][j] != 0) for i in range(12)]

    def anti_dom_g0_12(v):
        cur = list(v)
        changed = True
        while changed:
            changed = False
            for j in g0_nodes_12:
                d = 2 * cur[j]
                for nb in nbrs12[j]:
                    d += C12[j][nb] * cur[nb]
                if d > 0:
                    cur[j] -= d
                    changed = True
        return tuple(cur)

    l1_list = list(l1_c.items())
    mult_anti_l3 = {}
    for ht_b, beta, c_tup, pd, sq_b in anti_l3_cands:
        D = sq_b - 2 * ht_b
        assert D < 0
        rhs = F(0)
        # Case A: l(b1) = 1, l(b2) = 2 (ordered weight 2!)
        for b1, c1 in l1_list:
            b2 = tuple(x - y for x, y in zip(beta, b1))
            if b2 in l2_c:
                rhs += 2 * km_pair_int(C12, b1, b2) * c1 * l2_c[b2]
        # Case B: l(b1) = 0 (multiple k*r_0 of g_0^+), l(b2) = 3 (anti_dom lookup!)
        for r0 in pos_g0:
            hr0 = sum(r0)
            k = 1
            while k * hr0 < ht_b:
                b1 = tuple(k * x for x in r0)
                b2 = tuple(x - y for x, y in zip(beta, b1))
                if all(z >= 0 for z in b2):
                    b2_anti = anti_dom_g0_12(b2)
                    c2_val = F(mult_anti_l3.get(b2_anti, 0))
                    if all(z % 3 == 0 for z in b2):
                        sub3 = tuple(z // 3 for z in b2)
                        if sub3 in l1_c:
                            c2_val += F(l1_c[sub3], 3)
                    if c2_val != 0:
                        rhs += 2 * km_pair_int(C12, b1, b2) * F(1, k) * c2_val
                else:
                    break
                k += 1
        div_sub = F(0)
        if all(z % 3 == 0 for z in beta):
            sub3 = tuple(z // 3 for z in beta)
            if sub3 in l1_c:
                div_sub += F(l1_c[sub3], 3)
        m_exact = (rhs / F(D)) - div_sub
        assert m_exact.denominator == 1 and m_exact >= 0, f"Bad l=3 mult {m_exact} at {beta}"
        if m_exact > 0:
            mult_anti_l3[beta] = int(m_exact)

    # Cross-check E_{12} l=3 c=(0,0,0) and (1,0,0) against E_{10} (L=0, f=3) and (L=1, f=2)!
    # Peel l = 3 multiplicities into (E_8, A_3^{space}) irreps!
    def e8_dim_weyl(hw_d):
        # Fast exact E_8 dimension via Weyl denominator product (sum positive roots)
        # Wait: exact positive roots of E_8: dim = prod_{alpha > 0} (hw + rho, alpha) / (rho, alpha)
        num_d = 1
        den_d = 1
        hw_x = tuple(int(sum(C8_inv[i][j] * hw_d[j] for j in range(8))) for i in range(8))
        rho_x = tuple(sum(int(C8_inv[i][j]) for j in range(8)) for i in range(8))
        for a in pos_e8:
            ra = e8.pair(rho_x, a)
            ha = e8.pair(hw_x, a) + ra
            num_d *= ha
            den_d *= ra
        assert num_d % den_d == 0
        return num_d // den_d

    def a3_dim_weyl(d):
        # exact Weyl formula for A_3 [d0, d1, d2]:
        d0, d1, d2 = d
        return (d0 + 1) * (d1 + 1) * (d2 + 1) * (d0 + d1 + 2) * (d1 + d2 + 2) * (d0 + d1 + d2 + 3) // 12

    # Build dominant weight cache for E_8 irreps encountered at l = 3
    e8_dom_cache = {}

    def e8_dom_mults(hw_d):
        hw_d = tuple(hw_d)
        if hw_d in e8_dom_cache:
            return e8_dom_cache[hw_d]
        w_all = e8_dominant_and_all_weights(hw_d)
        dom_m = {}
        for x, m in w_all.items():
            lbl = tuple(e8.pair(x, e8.node(i)) for i in range(8))
            if all(c >= 0 for c in lbl):
                dom_m[lbl] = m
        e8_dom_cache[hw_d] = (dom_m, sum(w_all.values()))
        return e8_dom_cache[hw_d]

    a3_l3_cache = {}
    # Peel l = 3 anti-dominant weights (note: in l=3, anti-dominant E_8 label is pd = -(x_8, alpha_i) >= 0
    # and anti-dominant A_3 label is pa = -(y_perp, alpha_j) >= 0).
    # For (E_8, A_3), the dominant weights inside V(pd, pa) satisfy the exact same dominant multiplicities!
    rem_l3 = {}
    for beta, m in mult_anti_l3.items():
        pd = tuple(-km_pair_int(C12, beta, e_node(12, i)) for i in range(8))
        pa = tuple(-km_pair_int(C12, beta, e_node(12, i)) for i in (9, 10, 11))
        rem_l3[(pd, pa)] = (m, beta, km_pair_int(C12, beta, beta))

    def l3_score(key):
        pd, pa = key
        n8 = sum(pd[i] * int(C8_inv[i][j]) * pd[j] for i in range(8) for j in range(8))
        n3 = sum(pa[i] * int(4 * C_A3_inv[i][j]) * pa[j] for i in range(3) for j in range(3))
        return (n8 + n3, pd, pa)

    l3_irreps = []
    for key in sorted(list(rem_l3.keys()), key=l3_score, reverse=True):
        cnt, beta, sq_b = rem_l3[key]
        if cnt == 0:
            continue
        assert cnt > 0
        pd, pa = key
        m8_dom, d8 = e8_dom_mults(pd)
        m3_dom, d3 = sub_dom_mults_and_dim(C_A3, pos_a3, C_A3_inv, 4, pa, a3_l3_cache)
        for q8, c8 in m8_dom.items():
            for q3, c3 in m3_dom.items():
                assert (q8, q3) in rem_l3, f"Missing {(q8, q3)} in rem_l3"
                old_m, b_q, sq_q = rem_l3[(q8, q3)]
                new_m = old_m - cnt * c8 * c3
                assert new_m >= 0
                rem_l3[(q8, q3)] = (new_m, b_q, sq_q)
        l3_irreps.append({
            "E8_labels": list(pd),
            "E8_dim": d8,
            "A3_space_labels": list(pa),
            "A3_space_dim": d3,
            "copies": cnt,
            "alpha_sq": sq_b,
            "lowest_root": list(beta),
            "total_states": cnt * d8 * d3,
        })
    assert all(v[0] == 0 for v in rem_l3.values())
    l3_tot_states = sum(ir["total_states"] for ir in l3_irreps)
    print(f"  [E_12 l=3 (n_9=3) Exact] {len(l3_irreps)} irreps, total_states={l3_tot_states}:")
    for ir in l3_irreps:
        print(f"    {ir['copies']} * (E8:{ir['E8_dim']} {ir['E8_labels']}, A3:{ir['A3_space_dim']} {ir['A3_space_labels']}) [a^2={ir['alpha_sq']}]")

    # Cross-check E_{10} (1, 2) inside l = 3 at A_3 weight (n10=1, n11=0, n12=0):
    # [3, 0, 0] and [1, 1, 0] each have multiplicity 1 at weight (1, 0, 0), whereas [0, 0, 1] has 0!
    e10_v12_check = sum(
        ir["copies"] * ir["E8_dim"]
        for ir in l3_irreps
        if ir["A3_space_labels"] in ([3, 0, 0], [1, 1, 0])
    )
    assert e10_v12_check == 34752
    print(f"  [Cross-check E_10 V(1,2) inside E_12 l=3] sum = {e10_v12_check} == 34752!")

    # Decompose EVERY unique E_8 irrep entering at l = 3 under D_5 x A_3^{fam} and count 126 + 126bar!
    e8_reps_at_l3 = {}
    for ir in l3_irreps:
        pd = tuple(ir["E8_labels"])
        if pd not in e8_reps_at_l3:
            w_e8 = e8_dominant_and_all_weights(pd)
            br = decompose_e8_under_d5_a3fam(w_e8)
            c_126 = sum(b["copies"] * b["A3_fam_dim"] for b in br if b["D5_so10_labels"] == [0, 0, 0, 2, 0])
            c_126bar = sum(b["copies"] * b["A3_fam_dim"] for b in br if b["D5_so10_labels"] == [0, 0, 0, 0, 2])
            e8_reps_at_l3[pd] = {
                "E8_dim": ir["E8_dim"],
                "E8_labels": list(pd),
                "D5xA3fam_irreps": br,
                "copies_126": c_126,
                "copies_126bar": c_126bar,
            }
            print(f"  [E_8 {ir['E8_dim']} -> D5 x A3_fam] copies of 126 = {c_126}, 126bar = {c_126bar}")

    total_126_states_l3 = sum(
        ir["copies"] * ir["A3_space_dim"] * (e8_reps_at_l3[tuple(ir["E8_labels"])]["copies_126"] * 126)
        for ir in l3_irreps
    )
    total_126bar_states_l3 = sum(
        ir["copies"] * ir["A3_space_dim"] * (e8_reps_at_l3[tuple(ir["E8_labels"])]["copies_126bar"] * 126)
        for ir in l3_irreps
    )

    # 4. E_{12}'s Own 6 + 6 Bipartite Machine Half-Steps (F_{12}, G_{12})
    def build_bipartite_half_steps(C_mat):
        n = len(C_mat)
        F_nodes = [i for i in range(n) if i in (1, 2, 4, 6, 8, 10, 12)]
        G_nodes = [i for i in range(n) if i in (0, 3, 5, 7, 9, 11, 13)]
        # Verify exact independent sets
        assert all(C_mat[a][b] == 0 for a in F_nodes for b in F_nodes if a != b)
        assert all(C_mat[a][b] == 0 for a in G_nodes for b in G_nodes if a != b)

        def refl_mat(nodes):
            M = [[1 if i == j else 0 for j in range(n)] for i in range(n)]
            for idx in nodes:
                # s_idx(e_j) = e_j - C[idx][j] * e_idx
                for j in range(n):
                    M[idx][j] -= C_mat[idx][j]
            return M

        F_m = refl_mat(F_nodes)
        G_m = refl_mat(G_nodes)
        D_m = [[sum(G_m[i][k] * F_m[k][j] for k in range(n)) for j in range(n)] for i in range(n)]
        return F_nodes, G_nodes, F_m, G_m, D_m

    def mat_mul_int(A, B):
        n = len(A)
        return [[sum(A[i][k] * B[k][j] for k in range(n)) for j in range(n)] for i in range(n)]

    def mat_vec_int(A, v):
        return tuple(sum(A[i][j] * v[j] for j in range(len(v))) for i in range(len(v)))

    def char_poly_faddeev(M):
        """Exact coefficients [c_n, c_{n-1}, ..., c_0] of det(t I - M) = sum c_k t^k."""
        n = len(M)
        coeffs = [0] * (n + 1)
        coeffs[n] = 1
        B = [[1 if i == j else 0 for j in range(n)] for i in range(n)]
        for k in range(1, n + 1):
            MB = mat_mul_int(M, B)
            tr = sum(MB[i][i] for i in range(n))
            assert tr % k == 0
            c = -(tr // k)
            coeffs[n - k] = c
            if k < n:
                B = [[MB[i][j] + (c if i == j else 0) for j in range(n)] for i in range(n)]
        # Verify Cayley-Hamilton P(M) == 0
        P_M = [[0] * n for _ in range(n)]
        M_pow = [[1 if i == j else 0 for j in range(n)] for i in range(n)]
        for k in range(n + 1):
            ck = coeffs[k]
            if ck:
                for i in range(n):
                    for j in range(n):
                        P_M[i][j] += ck * M_pow[i][j]
            if k < n:
                M_pow = mat_mul_int(M_pow, M)
        assert all(P_M[i][j] == 0 for i in range(n) for j in range(n))
        return coeffs

    def spectral_radius_real(M, coeffs):
        """Compute spectral radius of D_n via power iteration on companion/matrix + exact polynomial root polish."""
        # Also verify eigenvalue via exact polynomial evaluation & derivative Newton!
        n = len(M)
        # For Coxeter elements of hyperbolic/Lorentzian diagrams (n=10,11,12), dominant eigenvalue is real > 1!
        # Start with power iteration on random-like vector
        v = [1.0 + 0.1 * i for i in range(n)]
        for _ in range(250):
            nv = [sum(M[i][j] * v[j] for j in range(n)) for i in range(n)]
            nrm = math.sqrt(sum(x * x for x in nv))
            v = [x / nrm for x in nv]
        nv = [sum(M[i][j] * v[j] for j in range(n)) for i in range(n)]
        lam = sum(a * b for a, b in zip(v, nv))
        # Polish on exact integer polynomial coeffs
        for _ in range(30):
            val = sum(coeffs[k] * (lam ** k) for k in range(n + 1))
            dval = sum(k * coeffs[k] * (lam ** (k - 1)) for k in range(1, n + 1))
            if abs(dval) > 1e-18:
                lam -= val / dval
        assert abs(sum(coeffs[k] * (lam ** k) for k in range(n + 1))) < 1e-11
        return lam

    spectral_comp = {}
    d_mats = {}
    for n, C_n in [(10, C10), (11, C11), (12, C12)]:
        Fn, Gn, Fm, Gm, Dm = build_bipartite_half_steps(C_n)
        In = [[1 if i == j else 0 for j in range(n)] for i in range(n)]
        assert mat_mul_int(Fm, Fm) == In and mat_mul_int(Gm, Gm) == In
        # Verify Dm^T C_n Dm == C_n
        DmT = [[Dm[j][i] for j in range(n)] for i in range(n)]
        assert mat_mul_int(DmT, mat_mul_int(C_n, Dm)) == C_n
        cp = char_poly_faddeev(Dm)
        lam = spectral_radius_real(Dm, cp)
        spectral_comp[f"E_{n}"] = {
            "F_nodes_1based": [k + 1 for k in Fn],
            "G_nodes_1based": [k + 1 for k in Gn],
            "char_poly_asc_coeffs": cp,
            "spectral_radius_approx": lam,
            "ln_spectral_radius_approx": math.log(lam),
        }
        d_mats[n] = (Fm, Gm, Dm)
        print(f"  [Bipartite D_{n}] ({len(Fn)}+{len(Gn)}) lambda_{n} = {lam:.10f}, cp={cp}")

    F12_m, G12_m, D12_m = d_mats[12]
    f12_d9 = mat_vec_int(F12_m, delta9_12)
    g12_d9 = mat_vec_int(G12_m, delta9_12)
    d12_d9 = mat_vec_int(D12_m, delta9_12)
    assert f12_d9 == delta9_12
    assert g12_d9 == tuple(delta9_12[k] + a10_12[k] for k in range(12))
    assert d12_d9 == g12_d9 and km_pair_int(C12, d12_d9, d12_d9) == 0

    a12_12 = e_node(12, 11)
    w_time = tuple(4 * delta9_12[k] + 3 * a10_12[k] + 2 * a11_12[k] + a12_12[k] for k in range(12))
    d12_wtime = mat_vec_int(D12_m, w_time)
    f12_wtime = mat_vec_int(F12_m, w_time)
    assert km_pair_int(C12, d12_wtime, d12_wtime) == -12

    # Check how many E_8 roots (240) and A_3^{space} roots (12) remain in E_8 / A_3^{space} under F_{12}, G_{12}, D_{12}
    _, all_e8_sub = finite_weyl_roots(C8)
    e8_roots_12 = [tuple(r) + (0, 0, 0, 0) for r in all_e8_sub]
    e8_kept_F12 = sum(1 for r in e8_roots_12 if mat_vec_int(F12_m, r)[8:] == (0, 0, 0, 0))
    e8_kept_G12 = sum(1 for r in e8_roots_12 if mat_vec_int(G12_m, r)[8:] == (0, 0, 0, 0))
    e8_kept_D12 = sum(1 for r in e8_roots_12 if mat_vec_int(D12_m, r)[8:] == (0, 0, 0, 0))
    a3_kept_F12 = sum(1 for r in roots_space_12 if mat_vec_int(F12_m, r)[:9] == (0,) * 9)
    a3_kept_G12 = sum(1 for r in roots_space_12 if mat_vec_int(G12_m, r)[:9] == (0,) * 9)
    a3_kept_D12 = sum(1 for r in roots_space_12 if mat_vec_int(D12_m, r)[:9] == (0,) * 9)
    print(f"  [D_12 Action] F12(d9)==d9, D12(d9)=d9+a10 (null); E8 kept (F,G,D)=({e8_kept_F12},{e8_kept_G12},{e8_kept_D12})/240; A3 kept=({a3_kept_F12},{a3_kept_G12},{a3_kept_D12})/12")

    return {
        "timing_s": round(time.time() - t0, 3),
        "family_vs_space_decoupling": {
            "A3_fam_A3_space_max_pairing": fam_space_orth_err,
            "D5_A3_space_max_pairing": d5_space_orth_err,
        },
        "e8_3875_d5_a3fam_branching": {
            "irrep_count": len(branch_3875),
            "dim_sum": sum(i["total_dim"] for i in branch_3875),
            "contains_126_or_126bar": has_126_in_3875,
            "irreps": branch_3875,
        },
        "e12_l3_n9_eq_3_and_126_entry": {
            "e12_l3_total_states": l3_tot_states,
            "e10_v12_cross_check": e10_v12_check,
            "e12_l3_irreps": l3_irreps,
            "e8_irreps_d5_a3fam_126_counts": {str(k): v for k, v in e8_reps_at_l3.items()},
            "first_e12_level_with_126": 3,
            "total_126_states_at_l3": total_126_states_l3,
            "total_126bar_states_at_l3": total_126bar_states_l3,
        },
        "e12_bipartite_half_steps": {
            "spectral_comparison_E10_to_E12": spectral_comp,
            "F12_on_delta9": list(f12_d9),
            "G12_on_delta9": list(g12_d9),
            "D12_on_delta9": list(d12_d9),
            "F12_on_w_time": list(f12_wtime),
            "D12_on_w_time": list(d12_wtime),
            "E8_roots_kept_in_E8_F_G_D": [e8_kept_F12, e8_kept_G12, e8_kept_D12],
            "A3_space_roots_kept_in_A3_F_G_D": [a3_kept_F12, a3_kept_G12, a3_kept_D12],
        },
    }


# ---------------------------------------------------------------------------
# PART 25c: 14-Component (S1) Gravity + Gauge Engine & 32D Charged WEP Test
# ---------------------------------------------------------------------------
def run_part_25c():
    print("\n=== PART 25c: 14-Comp (S1) Gravity + Gauge & 32D E_{10} Charged WEP vs EM Test ===")
    t0 = time.time()

    pairs3 = [(0, 0), (1, 1), (2, 2), (0, 1), (0, 2), (1, 2)]
    B_a3_f = [[F(r[i] * r[j]) for r in A3_POS_ROOTS] for i, j in pairs3]
    G_a3 = [[float(sum(A3_POS_ROOTS[e][k] * A3_POS_ROOTS[f][k] for k in range(3)) ** 2) for f in range(6)] for e in range(6)]
    w_plus = [0.0, 0.0, 0.5, 0.5, -0.5, -0.5]
    inv12 = 1.0 / 12.0

    def trace_reverse_10(u10):
        hb00 = u10[0]
        hb_tr = -hb00 + 2.0 * sum(u10[4:10])
        shift_w = -0.125 * hb_tr
        return [hb00 + 0.5 * hb_tr, u10[1], u10[2], u10[3]] + [u10[4 + e] + shift_w for e in range(6)]

    # 1. Exact 14-component (S1) invariants: energy conservation (total & tau-graded Minkowski EM) + causal cone
    L_e = 10
    N_e, roots_e, opp_e, _, _, nbrs_e = build_a3_fcc(L_e, L_e, L_e)
    rng = random.Random(159714)
    k_e = 0.20
    omk_e = 1.0 - k_e
    w_e = k_e / omk_e
    b14 = [[[rng.uniform(-1.0, 1.0) for _ in range(14)] for _ in range(12)] for _ in range(N_e)]
    h14 = [[rng.uniform(-1.0, 1.0) for _ in range(14)] for _ in range(N_e)]

    def energy_14(b_arr, h_arr):
        e_grav = 0.0
        e_a0 = 0.0
        e_ai = 0.0
        for x in range(N_e):
            bx, hx = b_arr[x], h_arr[x]
            for e in range(12):
                v = bx[e]
                f_ij = sum(v[4 + a] * G_a3[a][c] * v[4 + c] for a in range(6) for c in range(6))
                e_grav += inv12 * (v[0] * v[0] + v[1] * v[1] + v[2] * v[2] + v[3] * v[3] + f_ij)
                e_a0 += inv12 * (v[10] * v[10])
                e_ai += inv12 * (v[11] * v[11] + v[12] * v[12] + v[13] * v[13])
            f_hij = sum(hx[4 + a] * G_a3[a][c] * hx[4 + c] for a in range(6) for c in range(6))
            e_grav += w_e * (hx[0] * hx[0] + hx[1] * hx[1] + hx[2] * hx[2] + hx[3] * hx[3] + f_hij)
            e_a0 += w_e * (hx[10] * hx[10])
            e_ai += w_e * (hx[11] * hx[11] + hx[12] * hx[12] + hx[13] * hx[13])
        return e_grav + e_a0 + e_ai, -e_a0 + e_ai

    E0_tot, E0_em_tau = energy_14(b14, h14)
    max_tot_err = max_tau_err = 0.0
    for _ in range(16):
        nb = [[[0.0] * 14 for _ in range(12)] for _ in range(N_e)]
        nh = [[0.0] * 14 for _ in range(N_e)]
        for x in range(N_e):
            bx, hx = b14[x], h14[x]
            rx = [omk_e * (sum(bx[e][c] for e in range(12)) * inv12) + k_e * hx[c] for c in range(14)]
            nx_row = nbrs_e[x]
            for e in range(12):
                dst = nb[nx_row[e]][opp_e[e]]
                bxe = bx[e]
                for c in range(14):
                    dst[c] = 2.0 * rx[c] - bxe[c]
            nh[x] = [2.0 * rx[c] - hx[c] for c in range(14)]
        b14, h14 = nb, nh
        et, emt = energy_14(b14, h14)
        max_tot_err = max(max_tot_err, abs(et - E0_tot) / abs(E0_tot))
        max_tau_err = max(max_tau_err, abs(emt - E0_em_tau) / max(1.0, abs(E0_em_tau)))

    # Causal cone check (t = 1..8) on L = 20 FCC
    L_c = 20
    N_c, _, opp_c, _, idx_c, nbrs_c = build_a3_fcc(L_c, L_c, L_c)
    src_c = idx_c[(0, 0, 0)]
    gdist = [-1] * N_c
    gdist[src_c] = 0
    dq = deque([src_c])
    while dq:
        u = dq.popleft()
        for v in nbrs_c[u]:
            if gdist[v] == -1:
                gdist[v] = gdist[u] + 1
                dq.append(v)
    bc = [[[0.0] * 14 for _ in range(12)] for _ in range(N_c)]
    hc = [[0.0] * 14 for _ in range(N_c)]
    hc[src_c] = [1.0, 0.3, -0.2, 0.1] + w_plus[:] + [1.0, -0.5, 0.4, 0.2]
    max_cone_leak = 0.0
    for t in range(1, 9):
        nb = [[[0.0] * 14 for _ in range(12)] for _ in range(N_c)]
        nh = [[0.0] * 14 for _ in range(N_c)]
        rc = [[0.0] * 14 for _ in range(N_c)]
        for x in range(N_c):
            bx, hx = bc[x], hc[x]
            if not any(hx) and not any(v for row in bx for v in row):
                continue
            rx = rc[x]
            for c in range(14):
                rx[c] = omk_e * (sum(bx[e][c] for e in range(12)) * inv12) + k_e * hx[c]
            nx_row = nbrs_c[x]
            for e in range(12):
                dst = nb[nx_row[e]][opp_c[e]]
                bxe = bx[e]
                for c in range(14):
                    dst[c] = 2.0 * rx[c] - bxe[c]
            nh[x] = [2.0 * rx[c] - hx[c] for c in range(14)]
        bc, hc = nb, nh
        for x in range(N_c):
            if gdist[x] > t:
                lk = max(max(abs(v) for v in rc[x]), max(abs(v) for v in hc[x]), max(abs(q) for row in bc[x] for q in row))
                if lk > max_cone_leak:
                    max_cone_leak = lk
    print(f"  [14-Comp (S1) Invariants] E_tot_err={max_tot_err:.2e}, E_EM_tau_err={max_tau_err:.2e}, cone_leak={max_cone_leak:.1e}")

    # 2. Shared Wave Speed c_EM == c_grav on 6 x 6 x 64 FCC (k = 0.15)
    k_w = 0.15
    omk_w = 1.0 - k_w
    c_theory = math.sqrt(2.0 * omk_w / 3.0)
    N_w, _, opp_w, sites_w, _, nbrs_w = build_a3_fcc(6, 6, 64)
    b_zw = [[[0.0] * 2 for _ in range(12)] for _ in range(N_w)]  # [w_plus_grav_0, A_x]
    h_zw = [[0.0] * 2 for _ in range(N_w)]
    for x, (_, _, iz) in enumerate(sites_w):
        dz = iz - 32
        amp = math.exp(-(dz * dz) / (2.0 * 4.0 * 4.0))
        h_zw[x] = [amp * 0.5, amp * 1.0]
        b_zw[x] = [[amp * 0.5, amp * 1.0] for _ in range(12)]
    zc_g, zc_em = {}, {}
    for t in range(1, 29):
        nb = [[[0.0] * 2 for _ in range(12)] for _ in range(N_w)]
        nh = [[0.0] * 2 for _ in range(N_w)]
        rzw = [[0.0] * 2 for _ in range(N_w)]
        for x in range(N_w):
            bx, hx = b_zw[x], h_zw[x]
            rx = rzw[x]
            rx[0] = omk_w * (sum(bx[e][0] for e in range(12)) * inv12) + k_w * hx[0]
            rx[1] = omk_w * (sum(bx[e][1] for e in range(12)) * inv12) + k_w * hx[1]
            nx_row = nbrs_w[x]
            for e in range(12):
                dst = nb[nx_row[e]][opp_w[e]]
                dst[0] = 2.0 * rx[0] - bx[e][0]
                dst[1] = 2.0 * rx[1] - bx[e][1]
            nh[x] = [2.0 * rx[0] - hx[0], 2.0 * rx[1] - hx[1]]
        b_zw, h_zw = nb, nh
        if t in (14, 28):
            ng = dg = ne = de = 0.0
            for x, (_, _, iz) in enumerate(sites_w):
                dz = iz - 32
                if dz >= 3:
                    eg = rzw[x][0] ** 2
                    ee = rzw[x][1] ** 2
                    ng += dz * eg
                    dg += eg
                    ne += dz * ee
                    de += ee
            zc_g[t] = ng / dg
            zc_em[t] = ne / de
    c_grav = (zc_g[28] - zc_g[14]) / 14.0
    c_em = (zc_em[28] - zc_em[14]) / 14.0
    c_diff = abs(c_em - c_grav)
    assert c_diff < 1e-13
    print(f"  [Wave Speed Lock k=0.15] c_grav={c_grav:.8f}, c_EM={c_em:.8f}, |diff|={c_diff:.2e} (th={c_theory:.8f})")

    # 3. Static Coulomb A_0, Electric Field E_r, Static h_{00}/h_{sp}, & Spinning Loop A_phi / B_z on L = 48 FCC (k = 0.05)
    L3 = 48
    N3, roots3, opp3, sites3, idx3, nbrs3 = build_a3_fcc(L3, L3, L3)

    def srel3(c):
        return c - L3 if c > L3 // 2 else c

    rel3 = [(srel3(ix), srel3(iy), srel3(iz)) for ix, iy, iz in sites3]
    orig3 = idx3[(0, 0, 0)]

    def run_s1_scalar(src_fn, k_s=0.05, T_tot=30, T_avg=8):
        omk = 1.0 - k_s
        inv_k = 1.0 / k_s
        b = [[0.0] * 12 for _ in range(N3)]
        h = [0.0] * N3
        U_acc = [0.0] * N3
        U_avg = [0.0] * N3
        for t in range(T_tot):
            nb = [[0.0] * 12 for _ in range(N3)]
            nh = [0.0] * N3
            for x in range(N3):
                hx = h[x]
                bx = b[x]
                if hx == 0.0 and not any(bx):
                    continue
                rx = omk * (sum(bx) * inv12) + k_s * hx
                U_acc[x] += rx
                two_r = 2.0 * rx
                nx_row = nbrs3[x]
                for e in range(12):
                    nb[nx_row[e]][opp3[e]] = two_r - bx[e]
                nh[x] = two_r - hx
            for s_idx, sw in src_fn(t):
                nh[s_idx] += inv_k * sw
            b, h = nb, nh
            if t >= T_tot - T_avg:
                fac = 1.0 / float(T_avg)
                for x in range(N3):
                    if U_acc[x] != 0.0:
                        U_avg[x] += U_acc[x] * fac
        return U_avg

    # Static point source for hbar_{00} and A_0
    stat_pt_avg = run_s1_scalar(
        lambda t: [(orig3, 0.5 * (1.0 - math.cos(math.pi * (t + 1) / 4.0)) if t < 4 else 1.0)],
        k_s=0.05, T_tot=30, T_avg=8,
    )
    h_00_stat = [0.5 * v for v in stat_pt_avg]
    h_sp_stat = [0.5 * v for v in stat_pt_avg]
    A_0_stat = stat_pt_avg[:]  # 1/r Coulomb potential

    sh_a0, sh_er = {}, {}
    for x, (rx, ry, rz) in enumerate(rel3):
        r = math.sqrt(rx * rx + ry * ry + rz * rz)
        if 3.0 <= r <= 10.5:
            rb = round(r, 4)
            sh_a0.setdefault(rb, []).append(A_0_stat[x])
            # Radial electric field E = -grad A_0 projected along r_hat
            nx_row = nbrs3[x]
            gx = gy = gz = 0.0
            for e in range(12):
                re = roots3[e]
                av = A_0_stat[nx_row[e]]
                gx += 0.125 * re[0] * av
                gy += 0.125 * re[1] * av
                gz += 0.125 * re[2] * av
            er_val = -(rx * gx + ry * gy + rz * gz) / r
            sh_er.setdefault(rb, []).append(er_val)
    prof_a0 = sorted((rb, sum(v) / len(v)) for rb, v in sh_a0.items())
    prof_er = sorted((rb, sum(v) / len(v)) for rb, v in sh_er.items())
    p_a0, r2_a0 = fit_loglog_slope([p[0] for p in prof_a0], [p[1] for p in prof_a0], negate=True)
    p_er, r2_er = fit_loglog_slope([p[0] for p in prof_er], [p[1] for p in prof_er], negate=True)

    # Spinning 4-site current loop J_i -> A_x, A_y, A_phi (1/r^2), B_z = (curl A)_z (1/r^3)
    loop4_sites = [(1, 1, 0), (-1, 1, 0), (-1, -1, 0), (1, -1, 0)]
    src4_x = [(idx3[(sx % L3, sy % L3, sz % L3)], float(-sy)) for sx, sy, sz in loop4_sites]
    src4_y = [(idx3[(sx % L3, sy % L3, sz % L3)], float(+sx)) for sx, sy, sz in loop4_sites]
    Ax_loop = run_s1_scalar(
        lambda t: [(s, w * (0.5 * (1.0 - math.cos(math.pi * (t + 1) / 4.0)) if t < 4 else 1.0)) for s, w in src4_x],
        k_s=0.05, T_tot=30, T_avg=8,
    )
    Ay_loop = run_s1_scalar(
        lambda t: [(s, w * (0.5 * (1.0 - math.cos(math.pi * (t + 1) / 4.0)) if t < 4 else 1.0)) for s, w in src4_y],
        k_s=0.05, T_tot=30, T_avg=8,
    )
    sh_aphi, polar_bz = {}, []
    max_div_A_loop = 0.0
    for x, (rx, ry, rz) in enumerate(rel3):
        nx_row = nbrs3[x]
        cz = div_a = 0.0
        for e in range(12):
            re = roots3[e]
            nx = nx_row[e]
            cz += re[0] * Ay_loop[nx] - re[1] * Ax_loop[nx]
            div_a += re[0] * Ax_loop[nx] + re[1] * Ay_loop[nx]
        cz *= 0.125
        div_a *= 0.125
        if abs(div_a) > max_div_A_loop:
            max_div_A_loop = abs(div_a)
        if rz == 0:
            r = math.sqrt(rx * rx + ry * ry)
            if 5.0 <= r <= 10.5:
                aphi = (-ry * Ax_loop[x] + rx * Ay_loop[x]) / r
                sh_aphi.setdefault(round(r, 4), []).append(aphi)
        if rx == 0 and ry == 0 and 4 <= rz <= 10:
            polar_bz.append((float(rz), abs(cz)))
    prof_aphi = sorted((rb, sum(v) / len(v)) for rb, v in sh_aphi.items())
    p_aphi, r2_aphi = fit_loglog_slope([p[0] for p in prof_aphi], [p[1] for p in prof_aphi], negate=True)
    p_bz, r2_bz = fit_loglog_slope([p[0] for p in polar_bz], [p[1] for p in polar_bz], negate=True)
    print(f"  [Coulomb/Dipole (S1)] p_A0={p_a0:.4f}, p_Er={p_er:.4f} | p_Aphi={p_aphi:.4f}, p_Bz={p_bz:.4f}, max|div A|={max_div_A_loop:.3e}")

    # 4. Simultaneous 14-component Superposition (T_{00} + T_{0i} + T_{ij} + J_0 + J_i) on L = 32 FCC (k = 0.15)
    L_u = 32
    N_u, _, opp_u, _, idx_u, nbrs_u = build_a3_fcc(L_u, L_u, L_u)
    orig_u = idx_u[(0, 0, 0)]
    k_u = 0.15
    omk_u = 1.0 - k_u
    inv_ku = 1.0 / k_u
    loop4_u = [(idx_u[(sx % L_u, sy % L_u, sz % L_u)], float(-sy), float(sx)) for sx, sy, sz in loop4_sites]

    def run_14comp(src_fn_14):
        bu = [[[0.0] * 14 for _ in range(12)] for _ in range(N_u)]
        hu = [[0.0] * 14 for _ in range(N_u)]
        ulast = [[0.0] * 14 for _ in range(N_u)]
        for t in range(14):
            nb = [[[0.0] * 14 for _ in range(12)] for _ in range(N_u)]
            nh = [[0.0] * 14 for _ in range(N_u)]
            for x in range(N_u):
                bx, hx = bu[x], hu[x]
                if not any(hx) and not any(v for row in bx for v in row):
                    continue
                rx = [omk_u * (sum(bx[e][c] for e in range(12)) * inv12) + k_u * hx[c] for c in range(14)]
                if t == 13:
                    ulast[x] = trace_reverse_10(rx[:10]) + rx[10:]
                nx_row = nbrs_u[x]
                for e in range(12):
                    dst = nb[nx_row[e]][opp_u[e]]
                    bxe = bx[e]
                    for c in range(14):
                        dst[c] = 2.0 * rx[c] - bxe[c]
                nh[x] = [2.0 * rx[c] - hx[c] for c in range(14)]
            for xi, s14 in src_fn_14(t):
                for c in range(14):
                    nh[xi][c] += inv_ku * s14[c]
            bu, hu = nb, nh
        return ulast

    def src_grav(t):
        out = []
        if t == 0:
            out.append((orig_u, [1.0] + [0.0] * 13))
        amp_j = 0.5 * (1.0 - math.cos(math.pi * (t + 1) / 4.0)) if t < 4 else 1.0
        for si, jx, jy in loop4_u:
            out.append((si, [0.0, amp_j * jx, amp_j * jy, 0.0] + [0.0] * 10))
        amp_q = math.sin(0.45 * t)
        out.append((orig_u, [0.0] * 4 + [amp_q * w for w in w_plus] + [0.0] * 4))
        return out

    def src_em(t):
        out = []
        if t == 0:
            out.append((orig_u, [0.0] * 10 + [1.0, 0.0, 0.0, 0.0]))
        amp_j = 0.5 * (1.0 - math.cos(math.pi * (t + 1) / 4.0)) if t < 4 else 1.0
        for si, jx, jy in loop4_u:
            out.append((si, [0.0] * 10 + [0.0, amp_j * jx, amp_j * jy, 0.0]))
        return out

    u14_g = run_14comp(src_grav)
    u14_e = run_14comp(src_em)
    u14_all = run_14comp(lambda t: src_grav(t) + src_em(t))
    max_sup14_err = max(
        abs(u14_all[x][c] - (u14_g[x][c] + u14_e[x][c]))
        for x in range(N_u)
        for c in range(14)
    )
    assert max_sup14_err < 1e-13
    print(f"  [14-Comp Simultaneous Superposition Err]: {max_sup14_err:.2e}")

    # 5. Simultaneous WEP Universality vs Charge Separation on 32D E_{10} (8D Block) DwellFlip Packets
    # Extract E_8 D_5 fermion species from tower/standard_model.py + tower/charges.electric
    sm_data = standard_model.build()
    species_defs = [
        ("u_L", 60),
        ("e_L", 70),
        ("nu_R_c", 56),
        ("d_L", 58),
    ]
    species_charges = {}
    for sname, ridx in species_defs:
        root_v = e8.ROOTS[ridx]
        mem = sm_data["member"](root_v)
        q_exact = charges.electric(root_v)
        species_charges[sname] = {
            "e8_index": ridx,
            "root": list(root_v),
            "member": mem,
            "Q_exact": str(q_exact),
            "Q_float": float(q_exact),
        }
    assert species_charges["u_L"]["Q_exact"] == "2/3"
    assert species_charges["e_L"]["Q_exact"] == "-1"
    assert species_charges["nu_R_c"]["Q_exact"] == "0"
    assert species_charges["d_L"]["Q_exact"] == "-1/3"

    # Build 32D E_{10} -> 8D invariant block
    T32_list, _ = build_32d_generators()

    def sp_from_mat(M):
        n = len(M)
        perm, sgns = [0] * n, [0] * n
        for r in range(n):
            c = next(k for k in range(n) if M[r][k] != 0)
            perm[r] = c
            sgns[r] = M[r][c]
        return (tuple(perm), tuple(sgns))

    T32_sp = [sp_from_mat(Tk) for Tk in T32_list]
    I32_sp = (tuple(range(32)), (1,) * 32)
    negI32_sp = (tuple(range(32)), (-1,) * 32)

    def sp_mul(A, B):
        return (tuple(B[0][A[0][r]] for r in range(32)), tuple(A[1][r] * B[1][A[0][r]] for r in range(32)))

    def sp_comm(A, B):
        return sp_mul(A, B) == sp_mul(B, A)

    def sp_is_sym(A):
        return all(A[0][A[0][r]] == r and A[1][r] == A[1][A[0][r]] for r in range(32))

    def sp_is_skew(A):
        return all(A[0][A[0][r]] == r and A[1][r] == -A[1][A[0][r]] for r in range(32))

    def word32(wd):
        cur = I32_sp
        for k in wd:
            cur = sp_mul(cur, T32_sp[k])
        return cur

    Z32_sp = word32([1, 4, 6, 8])
    cl3_32 = [word32(w) for w in ([0, 3, 4, 5], [0, 3, 1, 5, 7], [0, 3, 4, 6, 5])]
    cl5_32 = [word32(w) for w in ([0, 1], [0, 0, 0, 3], [1, 2], [1, 2, 0], [0, 4, 3])]
    M32_sp = sp_mul(cl5_32[0], Z32_sp)
    Gs32_sp = sp_mul(cl5_32[1], T32_sp[9])
    Gm32_sp = T32_sp[9]
    P32_sp = Z32_sp

    grp2048 = {I32_sp}
    dq_g = deque([I32_sp])
    while dq_g:
        cur = dq_g.popleft()
        for k in range(10):
            nx = sp_mul(cur, T32_sp[k])
            if nx not in grp2048:
                grp2048.add(nx)
                dq_g.append(nx)
    ops_1d = [cl3_32[0], M32_sp, Gs32_sp, Gm32_sp, P32_sp]
    ops_full = [cl3_32[0], cl3_32[1], M32_sp, Gs32_sp, Gm32_sp, P32_sp]
    comm_8 = [g for g in grp2048 if all(sp_comm(g, op) for op in ops_full)]
    S1_sp = next(g for g in comm_8 if sp_is_sym(g) and g != I32_sp and g != negI32_sp)
    J1_sp = next(g for g in comm_8 if sp_is_skew(g) and sp_comm(S1_sp, g))

    def app_sp_c(A_sp, v, mult):
        p, s = A_sp
        return [mult * s[r] * v[p[r]] for r in range(32)]

    basis_8 = []
    for a in range(32):
        v = [1.0 + 0j if i == a else 0j for i in range(32)]
        v1 = [x + y for x, y in zip(v, app_sp_c(S1_sp, v, 1.0))]
        v2 = [x + y for x, y in zip(v1, app_sp_c(J1_sp, v1, 1j))]
        for u in basis_8:
            dot = sum(x.conjugate() * y for x, y in zip(u, v2))
            v2 = [y - dot * x for x, y in zip(u, v2)]
        nrm = math.sqrt(sum(abs(x) ** 2 for x in v2))
        if nrm > 1e-8:
            basis_8.append([x / nrm for x in v2])
    assert len(basis_8) == 8
    V8 = [[basis_8[c][r] for c in range(8)] for r in range(32)]
    V8d = [[V8[j][i].conjugate() for j in range(32)] for i in range(8)]

    def rmat_mul(A, B):
        m, k, n = len(A), len(B), len(B[0])
        BT = [[B[p][j] for p in range(k)] for j in range(n)]
        return [[sum(a * b for a, b in zip(ra, cb)) for cb in BT] for ra in A]

    red_ops = []
    for op_sp in [cl3_32[0], M32_sp, Gs32_sp, Gm32_sp, P32_sp]:
        A32 = [[0.0 + 0j] * 32 for _ in range(32)]
        p, s = op_sp
        for r in range(32):
            A32[r][p[r]] = complex(s[r])
        red_ops.append(rmat_mul(V8d, rmat_mul(A32, V8)))
    G0_8, M_8, Gs_8, Gm_8, P_8 = red_ops

    def precomp_8(M_d):
        rows = []
        for r in range(8):
            cols = [c for c in range(8) if abs(M_d[r][c]) > 1e-12]
            vals = [M_d[r][c] for c in cols]
            rows.append((r, cols, vals))
        return rows

    G0_pc, M_pc, Gs_pc, Gm_pc, P_pc = [precomp_8(m) for m in red_ops]
    I8_c = [[complex(1.0 if i == j else 0.0, 0.0) for j in range(8)] for i in range(8)]

    def cm_add(A, B):
        return [[A[r][c] + B[r][c] for c in range(8)] for r in range(8)]

    def cm_scale(c, A):
        return [[c * A[r][k] for k in range(8)] for r in range(8)]

    # Build 1D slice (Nx = 160, zero periodic wrap!) directly from (S1) static (h_{00}, h_{sp}, A_0) along the x-axis
    # Well centered at x_well = 80; normalize h_{00}(0) = 0.16 and A_0(0) = 0.16 (matching run1596 scale)
    Nx = 160
    x_well = 80
    x_src_1d = 74  # r = 6 away from well center -> packet accelerates toward +x for attractive well!
    xp1 = [(x + 1) % Nx for x in range(Nx)]
    xm1 = [(x - 1) % Nx for x in range(Nx)]
    h00_pk = h_00_stat[orig3]
    a0_pk = A_0_stat[orig3]
    h00_1d = [0.0] * Nx
    hsp_1d = [0.0] * Nx
    a0_1d = [0.0] * Nx
    for x in range(Nx):
        rx = x - x_well
        if abs(rx) <= 22:
            if rx % 2 == 0:
                xi = idx3[(rx % L3, 0, 0)]
                h00_1d[x] = h_00_stat[xi] * (0.16 / h00_pk)
                hsp_1d[x] = h_sp_stat[xi] * (0.16 / h00_pk)
                a0_1d[x] = A_0_stat[xi] * (0.16 / a0_pk)
            else:
                xi1 = idx3[((rx - 1) % L3, 0, 0)]
                xi2 = idx3[((rx + 1) % L3, 0, 0)]
                h00_1d[x] = 0.5 * (h_00_stat[xi1] + h_00_stat[xi2]) * (0.16 / h00_pk)
                hsp_1d[x] = 0.5 * (h_sp_stat[xi1] + h_sp_stat[xi2]) * (0.16 / h00_pk)
                a0_1d[x] = 0.5 * (A_0_stat[xi1] + A_0_stat[xi2]) * (0.16 / a0_pk)

    def make_rest_spinor(mu_v, th0_v, balance_c3=True):
        """Construct +E rest eigenstate (k = 0) of W_split = P D_m F(mu/2) D_s F(mu/2) in 8D block."""
        ct0 = math.cos(th0_v)
        st0 = math.sin(th0_v)
        Ds0 = cm_add(cm_scale(ct0, I8_c), cm_scale(st0, Gs_8))
        Dm0 = cm_add(cm_scale(ct0, I8_c), cm_scale(st0, Gm_8))
        Fm2 = cm_add(cm_scale(math.cos(0.5 * mu_v), I8_c), cm_scale(-1j * math.sin(0.5 * mu_v), M_8))
        W0 = rmat_mul(P_8, rmat_mul(Dm0, rmat_mul(Fm2, rmat_mul(Ds0, Fm2))))
        sE = ct0 * math.sin(mu_v)
        lam = cmath.exp(-1j * math.asin(sE))

        def cs_sub(A, z):
            return [[A[r][c] - (z if r == c else 0j) for c in range(8)] for r in range(8)]

        Prj = rmat_mul(cs_sub(W0, -lam), rmat_mul(cs_sub(W0, lam.conjugate()), cs_sub(W0, -lam.conjugate())))
        # Orthonormalize columns of Prj (2D +E eigenspace at k=0: C3 = +1 and C3 = -1)
        cols = []
        for c in range(8):
            w = [Prj[r][c] for r in range(8)]
            for u in cols:
                dot = sum(a.conjugate() * b for a, b in zip(u, w))
                w = [w[i] - dot * u[i] for i in range(8)]
            nrm = math.sqrt(sum(abs(z) ** 2 for z in w))
            if nrm > 1e-8:
                cols.append([z / nrm for z in w])
        assert len(cols) == 2
        if balance_c3:
            # Equal superposition eliminates C_3 ZB oscillation
            sp = [(cols[0][r] + cols[1][r]) * (1.0 / math.sqrt(2.0)) for r in range(8)]
        else:
            sp = cols[0]
        return sp

    def run_1d_charged_packet(
        Q_val, mu_v=0.25, th0_v=0.25, g_grav=1.0, g_em=0.0, mode="u1_phase",
        T_steps=34, x0=x_src_1d, sig_p=3.0
    ):
        """Evolve 32D E_{10} (8D block) packet in combined (S1) (h_{00}, h_{sp}, A_0).
        mode = 'u1_phase': DwellFlip gravity (U_m = h_{00}/2, U_s = (h_{00}+h_{sp})/2) + U(1) phase exp(-i Q g_em A_0).
        mode = 'pure_dwell': Pure DwellFlip with U_m = g_grav*h_{00}/2 + Q*g_em*A_0/2, U_s = g_grav*(h_{00}+h_{sp})/2 + Q*g_em*A_0/2.
        """
        sp = make_rest_spinor(mu_v, th0_v, balance_c3=True)
        ct0 = math.cos(th0_v)
        psi = [[0j] * Nx for _ in range(8)]
        n2 = 0.0
        for x in range(Nx):
            dx = x - x0
            if abs(dx) <= int(4 * sig_p):
                env = math.exp(-(dx * dx) / (2.0 * sig_p * sig_p))
                for r in range(8):
                    psi[r][x] = env * sp[r]
                n2 += env * env
        invn = 1.0 / math.sqrt(n2)
        for r in range(8):
            psi[r] = [z * invn for z in psi[r]]

        if mode == "u1_phase":
            Um = [0.5 * g_grav * h00 for h00 in h00_1d]
            Us = [0.5 * g_grav * (h00 + hsp) for h00, hsp in zip(h00_1d, hsp_1d)]
            em_ph = [cmath.exp(-1j * Q_val * g_em * a0) for a0 in a0_1d]
        elif mode == "pure_dwell":
            Um = [0.5 * g_grav * h00 + 0.5 * Q_val * g_em * a0 for h00, a0 in zip(h00_1d, a0_1d)]
            Us = [0.5 * g_grav * (h00 + hsp) + 0.5 * Q_val * g_em * a0 for h00, hsp, a0 in zip(h00_1d, hsp_1d, a0_1d)]
            em_ph = None
        else:
            raise ValueError(mode)

        clipped_ceiling = any(ct0 * (1.0 - us) > 1.0 or ct0 * (1.0 - um) > 1.0 for us, um in zip(Us, Um))
        ths = [math.acos(max(0.05, min(1.0, ct0 * (1.0 - us)))) for us in Us]
        thm = [math.acos(max(0.05, min(1.0, ct0 * (1.0 - um)))) for um in Um]
        ct_s = [math.cos(t) for t in ths]
        st_s = [math.sin(t) for t in ths]
        ct_m = [math.cos(t) for t in thm]
        st_m = [math.sin(t) for t in thm]
        cm = math.cos(0.5 * mu_v)
        sm = -1j * math.sin(0.5 * mu_v)

        def app_mat(q, pc, c0, c1):
            out = [None] * 8
            for r, cols, vals in pc:
                arr = [c0 * v for v in q[r]]
                for col, val in zip(cols, vals):
                    vc = c1 * val
                    arr = [a + vc * b for a, b in zip(arr, q[col])]
                out[r] = arr
            return out

        def app_S_x(q):
            out = [None] * 8
            for r, cols, vals in G0_pc:
                qr = q[r]
                col, val = cols[0], vals[0]
                qc = q[col]
                hv = 0.5 * val
                out[r] = [0.5 * (qr[im] + qr[ip]) + hv * (qc[im] - qc[ip]) for im, ip in zip(xm1, xp1)]
            return out

        def app_D(q, pc, ct_l, st_l):
            out = [None] * 8
            for r, cols, vals in pc:
                col, val = cols[0], vals[0]
                out[r] = [ct * a + (st * val) * b for ct, st, a, b in zip(ct_l, st_l, q[r], q[col])]
            return out

        x_hist = [float(x0)]
        for _ in range(T_steps):
            psi = app_mat(psi, M_pc, cm, sm)
            psi = app_S_x(psi)
            psi = app_D(psi, Gs_pc, ct_s, st_s)
            psi = app_mat(psi, M_pc, cm, sm)
            psi = app_D(psi, Gm_pc, ct_m, st_m)
            psi = app_mat(psi, P_pc, 0.0, 1.0)
            if em_ph is not None:
                psi = [[p * z for p, z in zip(em_ph, psi[r])] for r in range(8)]
            mx = sum(x * (abs(psi[r][x]) ** 2) for r in range(8) for x in range(Nx))
            x_hist.append(mx)
        tot = sum(abs(z) ** 2 for r in range(8) for z in psi[r])
        dP_sin_k = sum((psi[r][x].conjugate() * psi[r][xp1[x]]).imag for r in range(8) for x in range(Nx))
        # Quadratic fit x(t) - x(0) = 0.5 * a * t^2 on t = 1..T_steps
        num_a = sum(0.5 * (t * t) * (x_hist[t] - x_hist[0]) for t in range(1, T_steps + 1))
        den_a = sum((0.5 * t * t) ** 2 for t in range(1, T_steps + 1))
        a_fit = num_a / den_a
        return {
            "dx": x_hist[-1] - x_hist[0],
            "a_fit": a_fit,
            "dP_sin_k": dP_sin_k,
            "norm_err": abs(tot - 1.0),
            "clipped_cos_theta_gt_1": clipped_ceiling,
        }

    # Verify zero free-space (g_grav=0, g_em=0) wrap drift
    free_chk = run_1d_charged_packet(0.0, mu_v=0.25, th0_v=0.25, g_grav=0.0, g_em=0.0, mode="u1_phase")
    assert abs(free_chk["dx"]) < 1e-11 and abs(free_chk["dP_sin_k"]) < 1e-14

    # Test 5a: Pure Gravity (A_0 = 0, ZERO exp(-i m Phi)) across all 4 species -> Exact WEP!
    wep_pure_grav = {}
    for sname, sinfo in species_charges.items():
        wep_pure_grav[sname] = run_1d_charged_packet(sinfo["Q_float"], mu_v=0.25, th0_v=0.25, g_grav=1.0, g_em=0.0, mode="u1_phase")
    a_grav_vals = [v["a_fit"] for v in wep_pure_grav.values()]
    dp_grav_vals = [v["dP_sin_k"] for v in wep_pure_grav.values()]
    assert wep_pure_grav["u_L"]["dx"] > 0.0 and wep_pure_grav["u_L"]["dP_sin_k"] > 0.0
    wep_rel_spread = (max(a_grav_vals) - min(a_grav_vals)) / abs(sum(a_grav_vals) / len(a_grav_vals))
    wep_norm_err = max(v["norm_err"] for v in wep_pure_grav.values())
    assert wep_rel_spread < 1e-12 and wep_norm_err < 1e-13
    print(f"  [WEP Pure Gravity (ZERO exp(-i m Phi))] dx={wep_pure_grav['u_L']['dx']:+.6f}, dP={dp_grav_vals[0]:+.6e}, rel_spread={wep_rel_spread:.2e}, norm_err={wep_norm_err:.2e}")

    # Test 5b: Combined Gravity + l=1 Gauge Field A_0 (g_em = 0.05 -> repulsive on u_L (+2/3), attractive on e_L (-1))
    combined_u1 = {}
    for sname, sinfo in species_charges.items():
        combined_u1[sname] = run_1d_charged_packet(sinfo["Q_float"], mu_v=0.25, th0_v=0.25, g_grav=1.0, g_em=0.05, mode="u1_phase")
    a_grav_ref = combined_u1["nu_R_c"]["a_fit"]
    dx_grav_ref = combined_u1["nu_R_c"]["dx"]
    dP_grav_ref = combined_u1["nu_R_c"]["dP_sin_k"]
    assert abs(a_grav_ref - wep_pure_grav["nu_R_c"]["a_fit"]) < 1e-14

    slope_u1_dx = {}
    slope_u1_dp = {}
    for sname in ("u_L", "e_L", "d_L"):
        q = species_charges[sname]["Q_float"]
        ddx = combined_u1[sname]["dx"] - dx_grav_ref
        da = combined_u1[sname]["a_fit"] - a_grav_ref
        ddp = combined_u1[sname]["dP_sin_k"] - dP_grav_ref
        slope_u1_dx[sname] = ddx / q
        slope_u1_dp[sname] = ddp / q
        combined_u1[sname]["delta_dx_EM"] = ddx
        combined_u1[sname]["delta_a_EM"] = da
        combined_u1[sname]["delta_dP_EM"] = ddp
        combined_u1[sname]["delta_dx_EM_over_Q"] = ddx / q
        combined_u1[sname]["delta_dP_EM_over_Q"] = ddp / q

    # Check opposite signs for u_L vs e_L and linear Q scaling!
    assert (combined_u1["u_L"]["delta_dP_EM"] < 0) and (combined_u1["e_L"]["delta_dP_EM"] > 0)
    assert (combined_u1["u_L"]["delta_dx_EM"] < 0) and (combined_u1["e_L"]["delta_dx_EM"] > 0)
    lin_rel_err_u1_dp = abs(slope_u1_dp["u_L"] - slope_u1_dp["e_L"]) / abs(slope_u1_dp["e_L"])
    lin_rel_err_u1_dx = abs(slope_u1_dx["u_L"] - slope_u1_dx["e_L"]) / abs(slope_u1_dx["e_L"])
    print(f"  [Combined Grav + U(1) A_0] u_L(Q=+2/3) dx={combined_u1['u_L']['dx']:+.5f} (ddx/Q={slope_u1_dx['u_L']:+.5f}, ddP/Q={slope_u1_dp['u_L']:+.5e})")
    print(f"                             e_L(Q=-1)   dx={combined_u1['e_L']['dx']:+.5f} (ddx/Q={slope_u1_dx['e_L']:+.5f}, ddP/Q={slope_u1_dp['e_L']:+.5e})")
    print(f"                             nu_R_c(Q=0) dx={combined_u1['nu_R_c']['dx']:+.5f} (ddx={combined_u1['nu_R_c']['dx'] - dx_grav_ref:+.2e}), lin_err(dP)={lin_rel_err_u1_dp:.4%}, lin_err(dx)={lin_rel_err_u1_dx:.4%}")

    # Test 5c: Pure EM only (g_grav = 0, g_em = 0.05) + Pure Dwell vs U(1) Phase Comparison (th0 = 0.25 vs th0 = 0.0, mu = 0.15 vs 0.45)
    pure_em_u1_th25 = {
        sname: run_1d_charged_packet(sinfo["Q_float"], mu_v=0.25, th0_v=0.25, g_grav=0.0, g_em=0.05, mode="u1_phase")
        for sname, sinfo in species_charges.items()
    }
    pure_em_u1_th0 = {
        sname: run_1d_charged_packet(sinfo["Q_float"], mu_v=0.25, th0_v=0.0, g_grav=0.0, g_em=0.05, mode="u1_phase")
        for sname, sinfo in species_charges.items()
    }
    pure_em_dwell_th25 = {
        sname: run_1d_charged_packet(sinfo["Q_float"], mu_v=0.25, th0_v=0.25, g_grav=0.0, g_em=-0.05, mode="pure_dwell")
        for sname, sinfo in species_charges.items()
    }
    pure_em_dwell_th0 = {
        sname: run_1d_charged_packet(sinfo["Q_float"], mu_v=0.25, th0_v=0.0, g_grav=0.0, g_em=-0.05, mode="pure_dwell")
        for sname, sinfo in species_charges.items()
    }
    # Mass dependence check (mu = 0.15 vs mu = 0.45, g_grav = 0, e_L Q = -1, x0 = 70, T = 16, sig_p = 2.0 to avoid peak)
    m_u1_15 = run_1d_charged_packet(-1.0, mu_v=0.15, th0_v=0.25, g_grav=0.0, g_em=0.10, mode="u1_phase", T_steps=16, x0=70, sig_p=2.0)
    m_u1_45 = run_1d_charged_packet(-1.0, mu_v=0.45, th0_v=0.25, g_grav=0.0, g_em=0.10, mode="u1_phase", T_steps=16, x0=70, sig_p=2.0)
    m_dw_15 = run_1d_charged_packet(-1.0, mu_v=0.15, th0_v=0.25, g_grav=0.0, g_em=-0.10, mode="pure_dwell", T_steps=16, x0=70, sig_p=2.0)
    m_dw_45 = run_1d_charged_packet(-1.0, mu_v=0.45, th0_v=0.25, g_grav=0.0, g_em=-0.10, mode="pure_dwell", T_steps=16, x0=70, sig_p=2.0)

    print(f"  [Pure Dwell vs U(1) Phase]")
    print(f"    Pure dwell th0=0.0 u_L (+2/3): clipped={pure_em_dwell_th0['u_L']['clipped_cos_theta_gt_1']}, dP={pure_em_dwell_th0['u_L']['dP_sin_k']:+.3e} (FAILS repulsion at th0=0!)")
    print(f"    U(1) phase th0=0.0 u_L (+2/3): clipped={pure_em_u1_th0['u_L']['clipped_cos_theta_gt_1']}, dx={pure_em_u1_th0['u_L']['dx']:+.5f}, e_L={pure_em_u1_th0['e_L']['dx']:+.5f}")
    print(f"    Mass scaling (mu=0.15 / mu=0.45): U(1) dx_ratio={m_u1_15['dx']/m_u1_45['dx']:.3f}, dP_ratio={m_u1_15['dP_sin_k']/m_u1_45['dP_sin_k']:.3f} | Pure dwell dP_ratio={m_dw_15['dP_sin_k']/m_dw_45['dP_sin_k']:.3f} (F ~ m Q E!)")

    return {
        "timing_s": round(time.time() - t0, 3),
        "fourteen_comp_s1_invariants": {
            "energy_total_14_err": max_tot_err,
            "energy_em_tau_graded_err": max_tau_err,
            "causal_cone_leak_t1_to_8": max_cone_leak,
        },
        "shared_light_cone_speed": {
            "k": k_w,
            "c_theory": round(c_theory, 8),
            "c_grav": round(c_grav, 8),
            "c_em": round(c_em, 8),
            "abs_diff": c_diff,
        },
        "coulomb_and_magnetic_dipole": {
            "p_A0_coulomb": round(p_a0, 6),
            "r2_A0": round(r2_a0, 6),
            "p_Er_electric": round(p_er, 6),
            "r2_Er": round(r2_er, 6),
            "p_Aphi_dipole": round(p_aphi, 6),
            "r2_Aphi": round(r2_aphi, 6),
            "p_Bz_polar": round(p_bz, 6),
            "r2_Bz": round(r2_bz, 6),
            "max_div_A_near_loop": round(max_div_A_loop, 6),
        },
        "simultaneous_14comp_superposition_err": max_sup14_err,
        "e8_d5_species_charges": species_charges,
        "wep_pure_gravity_zero_phase": {
            "free_wrap_dx_check": free_chk["dx"],
            "species": wep_pure_grav,
            "rel_spread": wep_rel_spread,
            "max_norm_err": wep_norm_err,
        },
        "combined_grav_plus_u1_gauge": {
            "species": combined_u1,
            "linear_charge_rel_err_dP_uL_vs_eL": lin_rel_err_u1_dp,
            "linear_charge_rel_err_dx_uL_vs_eL": lin_rel_err_u1_dx,
            "max_norm_err": max(v["norm_err"] for v in combined_u1.values()),
        },
        "pure_dwell_vs_u1_phase_audit": {
            "pure_em_u1_th25": pure_em_u1_th25,
            "pure_em_u1_th0": pure_em_u1_th0,
            "pure_em_dwell_th25": pure_em_dwell_th25,
            "pure_em_dwell_th0": pure_em_dwell_th0,
            "mass_scaling_mu015_vs_mu045": {
                "u1_mu015": m_u1_15,
                "u1_mu045": m_u1_45,
                "u1_dx_ratio_015_over_045": m_u1_15["dx"] / m_u1_45["dx"],
                "u1_dP_ratio_015_over_045": m_u1_15["dP_sin_k"] / m_u1_45["dP_sin_k"],
                "dwell_mu015": m_dw_15,
                "dwell_mu045": m_dw_45,
                "dwell_dP_ratio_015_over_045": m_dw_15["dP_sin_k"] / m_dw_45["dP_sin_k"],
            },
        },
    }


def main():
    t_start = time.time()
    print("=== Run 1597: Trial #25 (Wave 28B / Phase 2H-3D Unified Bridge) ===")
    print(OPEN_DEBT_1)

    res_25a = run_part_25a()
    mm_e12 = res_25a.pop("e12_mm_cache")
    res_25b = run_part_25b(mm_e12)
    res_25c = run_part_25c()

    total_s = round(time.time() - t_start, 3)
    out = {
        "trial": 25,
        "wave": "28B",
        "phase": "2H-3D Unified Bridge",
        "open_debt_1": OPEN_DEBT_1,
        "shape_not_a_result_warning": (
            "All physics labels (gravity, time, Lorentz, Maxwell, Yang-Mills, gauge, ghost, "
            "charge, equivalence principle, generation, Higgs, Majorana, 126, energy, momentum) "
            "denote structural shapes, not derived physics results. ZERO comparisons with measured physical constants."
        ),
        "total_runtime_s": total_s,
        "part_25a_e12_tau_audit": res_25a,
        "part_25b_126_and_d12": res_25b,
        "part_25c_14comp_unified_bridge": res_25c,
    }
    out_path = os.path.join(os.path.dirname(os.path.abspath(__file__)), "results.json")
    with open(out_path, "w") as f:
        json.dump(out, f, indent=2)
    print(f"\n[DONE] Saved {out_path} in {total_s:.3f}s")


if __name__ == "__main__":
    main()

"""Run 1542: Exact Poincare Word-Growth Ladder W(E_10)..W(E_14),
Coxeter Spectral Radii lambda_{E_N} (N = 10..38), and
100,000-Bounce E_10 Billiard Markov Matrix & Bounce Entropy (shape, not a result).

Clean crystal only (tower/e8.py, tower/stack.py, sims/run1512/run.py,
sims/run1528/run.py, sims/run1541/run.py).
Pure Python 3.9 stdlib only (int, Fraction, math, random, collections, json).
"""
import json
import math
import os
import random
import sys
import time
from collections import Counter, defaultdict
from fractions import Fraction as F

sys.path.insert(0, "<local-path>")

from tower import e8, stack
from sims.run1528.run import (
    billiard_reduce,
    build_adj10,
    dist_summary,
    invert_matrix_exact,
    kasner_epochs,
    pair10,
    random_outward_walk,
    to_web,
    wall_metrics,
)
from sims.run1541.run import (
    _cyclotomic_int_polys,
    _degs_to_cyclo_exp,
    _int_poly_div_if_exact,
    _int_poly_mul,
    _sum_inv_poincare_terms,
    ade_degrees_if_finite,
    coxeter_bfs_counts,
    find_smallest_positive_root_bisect,
    series_coeffs_from_rat,
)


# ---------------------------------------------------------------------------
# Part 1a: General Steinberg Poincare ladder W(E_9)..W(E_14)
# ---------------------------------------------------------------------------

def build_cN(N):
    """Build symmetric N x N Cartan matrix for E_N (N >= 8):
    Bourbaki E_8 (nodes 0..7) + closing node 8 on 7 + straight tail 9..N-1.
    """
    assert N >= 8
    C = [[0] * N for _ in range(N)]
    for i in range(8):
        for j in range(8):
            C[i][j] = e8.CARTAN[i][j]
    for i in range(8, N):
        C[i][i] = 2
        C[i - 1][i] = C[i][i - 1] = -1
    return C


def adj_fn_from_C(C):
    n = len(C)
    nbrs = [tuple(j for j in range(n) if j != i and C[i][j] == -1) for i in range(n)]
    return lambda u: nbrs[u]


def poincare_A_r_poly_int(r):
    """P_{W(A_r)}(t) = prod_{j=1}^r (1 + t + ... + t^j) as ascending integer poly."""
    p = [1]
    for j in range(1, r + 1):
        p = _int_poly_mul(p, [1] * (j + 1))
    return p


def int_poly_add(a, b):
    n = max(len(a), len(b))
    res = [(a[i] if i < len(a) else 0) + (b[i] if i < len(b) else 0) for i in range(n)]
    while res and res[-1] == 0:
        res.pop()
    return res


def int_poly_sub(a, b):
    n = max(len(a), len(b))
    res = [(a[i] if i < len(a) else 0) - (b[i] if i < len(b) else 0) for i in range(n)]
    while res and res[-1] == 0:
        res.pop()
    return res


def rat_int_reduce_cyclo(num, den, phis, max_m=30):
    """Given integer polys (num, den) where den is a product of Phi_m (m=2..max_m),
    cancel all common Phi_m factors and ensure den[0] == 1."""
    assert den and den[0] == 1
    num = list(num)
    den = list(den)
    while num and num[-1] == 0:
        num.pop()
    for m in range(2, max_m + 1):
        phi = phis[m]
        while True:
            qd = _int_poly_div_if_exact(den, phi)
            if qd is None:
                break
            qn = _int_poly_div_if_exact(num, phi)
            if qn is None:
                break
            den = qd
            num = qn
    assert den[0] == 1
    return num, den


def rat_int_add_cyclo(r1, r2, phis, max_m=30):
    n1, d1 = r1
    n2, d2 = r2
    num = int_poly_add(_int_poly_mul(n1, d2), _int_poly_mul(n2, d1))
    den = _int_poly_mul(d1, d2)
    return rat_int_reduce_cyclo(num, den, phis, max_m=max_m)


def rat_int_sub_cyclo(r1, r2, phis, max_m=30):
    n1, d1 = r1
    n2, d2 = r2
    num = int_poly_sub(_int_poly_mul(n1, d2), _int_poly_mul(n2, d1))
    den = _int_poly_mul(d1, d2)
    return rat_int_reduce_cyclo(num, den, phis, max_m=max_m)


def rat_int_mul_cyclo(r1, r2, phis, max_m=30):
    n1, d1 = r1
    n2, d2 = r2
    num = _int_poly_mul(n1, n2)
    den = _int_poly_mul(d1, d2)
    return rat_int_reduce_cyclo(num, den, phis, max_m=max_m)


def rat_int_neg(r):
    return ([-c for c in r[0]], list(r[1]))


def run_poincare_ladder(max_N=14):
    """Compute exact P_{W(E_N)}(t) for N = 9..max_N via general Steinberg recursion
    and verify against direct Tits-representation BFS."""
    phis = _cyclotomic_int_polys(30)
    inv_P = {}   # N -> (num_int, den_int) for 1 / P_{W(E_N)}(t)
    P_rat = {}   # N -> (num_F, den_F) for P_{W(E_N)}(t)
    F_rat = {}   # N -> (num_int, den_int) for F_N(t) = sum_{J in Fin} (-1)^{|J|} / P_{W_J}(t)
    results_N = {}

    for N in range(9, max_N + 1):
        t_start = time.perf_counter()
        CN = build_cN(N)
        adjN = adj_fn_from_C(CN)

        # Enumerate all 2^N subsets, verify infinite <-> {0..8} subseteq J
        w_FN = Counter()
        finite_cnt = 0
        infinite_cnt = 0
        e9_mask = (1 << 9) - 1
        for mask in range(1 << N):
            J = [i for i in range(N) if (mask >> i) & 1]
            degs = ade_degrees_if_finite(J, adjN)
            contains_e9 = (mask & e9_mask) == e9_mask
            if degs is None:
                assert contains_e9, f"Unexpected infinite subset in E_{N}: {J}"
                infinite_cnt += 1
            else:
                assert not contains_e9, f"E_9 superset marked finite in E_{N}: {J}"
                assert all(d <= 30 for d in degs), f"Degree > 30 in E_{N}: {degs}"
                finite_cnt += 1
                exp = _degs_to_cyclo_exp(degs, 30)
                w_FN[exp] += 1 if len(J) % 2 == 0 else -1

        assert infinite_cnt == (1 << (N - 9))
        assert finite_cnt == (1 << N) - infinite_cnt

        FN_num_F, FN_den_F = _sum_inv_poincare_terms(w_FN, phis, 30)
        FN_int = ([int(c) for c in FN_num_F], [int(c) for c in FN_den_F])
        F_rat[N] = FN_int

        # Verify FN(0) == 0 for N >= 10 (cusp vanishing)
        FN_at_0 = FN_int[0][0] if FN_int[0] else 0
        if N >= 10:
            assert FN_at_0 == 0, f"F_{N}(0) = {FN_at_0} != 0"

        if N == 9:
            # 1 / P_{W(E_9)}(t) = F_9(t)
            inv_PN = FN_int
        else:
            # (-1)^{N-9} / P_{W(E_N)}(t) = F_N(t) - sum_{m=9}^{N-1} ((-1)^{m-9}/P_{W(E_m)}) * (t^{r(r+1)/2}/P_{W(A_r)})
            # where r = N - m - 1
            rhs = FN_int
            for m in range(9, N):
                r = N - m - 1
                shift_deg = r * (r + 1) // 2
                A_r_poly = poincare_A_r_poly_int(r)
                term_factor = ([0] * shift_deg + [1], A_r_poly)
                term = rat_int_mul_cyclo(inv_P[m], term_factor, phis, max_m=30)
                if (m - 9) % 2 == 1:
                    term = rat_int_neg(term)
                rhs = rat_int_sub_cyclo(rhs, term, phis, max_m=30)
            if (N - 9) % 2 == 1:
                inv_PN = rat_int_neg(rhs)
            else:
                inv_PN = rhs

        inv_P[N] = inv_PN
        assert inv_PN[0][0] == 1, f"inv_P_{N}(0) != 1"
        PN_num_F = [F(c) for c in inv_PN[1]]
        PN_den_F = [F(c) for c in inv_PN[0]]
        P_rat[N] = (PN_num_F, PN_den_F)

        # Series c_0..c_500 for exact growth verification
        c_500 = [int(x) for x in series_coeffs_from_rat(PN_num_F, PN_den_F, 500)]
        assert c_500[0] == 1 and c_500[1] == N

        # Direct faithful Tits BFS cross-check
        bfs_max_len = 6 if N == 9 else (7 if N == 10 else 5)
        bfs_counts = coxeter_bfs_counts(CN, max_len=bfs_max_len, max_elements=100000)
        assert len(bfs_counts) == bfs_max_len + 1
        assert c_500[: len(bfs_counts)] == bfs_counts, (
            f"BFS mismatch at E_{N}: series={c_500[:len(bfs_counts)]} vs bfs={bfs_counts}"
        )

        # Growth rate
        if N == 9:
            t0_frac = F(1)
            gamma = 1.0
        else:
            t0_frac = find_smallest_positive_root_bisect(PN_den_F, iters=65)
            gamma = float(F(1) / t0_frac)
            ratio_500 = c_500[500] / c_500[499]
            assert abs(ratio_500 - gamma) < 1e-6, (
                f"Pole mismatch at E_{N}: 1/t0={gamma}, c500/c499={ratio_500}"
            )

        palindromic_num = (inv_PN[1] == list(reversed(inv_PN[1])))
        palindromic_den = (inv_PN[0] == list(reversed(inv_PN[0])))
        dt = round(time.perf_counter() - t_start, 3)

        results_N[f"E{N}"] = {
            "N": N,
            "finite_subsets": finite_cnt,
            "infinite_subsets": infinite_cnt,
            "F_N_at_0": FN_at_0,
            "P_num_deg": len(inv_PN[1]) - 1,
            "P_den_deg": len(inv_PN[0]) - 1,
            "P_num_palindromic": palindromic_num,
            "P_den_palindromic": palindromic_den,
            "P_num": inv_PN[1],
            "P_den": inv_PN[0],
            "c_0_to_20": c_500[:21],
            "bfs_verified_len": bfs_max_len,
            "bfs_counts": bfs_counts,
            "t0_float": round(float(t0_frac), 12),
            "gamma_float": round(gamma, 10),
            "ln_gamma_float": round(math.log(gamma), 10) if gamma > 0 else 0.0,
            "c500_over_c499_float": round(c_500[500] / c_500[499], 10),
            "elapsed_sec": dt,
        }
        print(
            f"  [Poincare E_{N}] deg=({len(inv_PN[1])-1}, {len(inv_PN[0])-1}), "
            f"BFS[0..{bfs_max_len}]={bfs_counts}, gamma={gamma:.10f}, "
            f"c500/c499={c_500[500]/c_500[499]:.10f} ({dt}s)",
            flush=True,
        )

    return results_N


# ---------------------------------------------------------------------------
# Part 1b: Exact Coxeter spectral radii lambda_{E_N} for N = 10..38
# ---------------------------------------------------------------------------

def bipartite_order_E_N(CN):
    N = len(CN)
    nbrs = [tuple(j for j in range(N) if j != i and CN[i][j] == -1) for i in range(N)]
    color = [-1] * N
    color[0] = 0
    stack_dfs = [0]
    while stack_dfs:
        u = stack_dfs.pop()
        for v in nbrs[u]:
            if color[v] == -1:
                color[v] = 1 - color[u]
                stack_dfs.append(v)
            else:
                assert color[v] == 1 - color[u]
    evens = [i for i in range(N) if color[i] == 0]
    odds = [i for i in range(N) if color[i] == 1]
    return evens + odds, evens, odds


def coxeter_matrix_T_N(CN, order):
    N = len(CN)
    nbrs = [tuple(j for j in range(N) if j != i and CN[i][j] == -1) for i in range(N)]
    M = [[1 if i == j else 0 for j in range(N)] for i in range(N)]
    for i in order:
        nb = nbrs[i]
        M[i] = [-M[i][k] + sum(M[j][k] for j in nb) for k in range(N)]
    return M


def charpoly_int_fast(M):
    """Exact integer characteristic polynomial (descending powers) via Newton identities."""
    n = len(M)
    cur = [[1 if i == j else 0 for j in range(n)] for i in range(n)]
    p = []
    for k in range(1, n + 1):
        nxt = [[0] * n for _ in range(n)]
        for i in range(n):
            ci = cur[i]
            ni = nxt[i]
            for r in range(n):
                cir = ci[r]
                if cir == 0:
                    continue
                mr = M[r]
                for j in range(n):
                    if mr[j]:
                        ni[j] += cir * mr[j]
        cur = nxt
        p.append(sum(cur[i][i] for i in range(n)))
    e = [1]
    for k in range(1, n + 1):
        s = sum(((-1) ** (i - 1)) * e[k - i] * p[i - 1] for i in range(1, k + 1))
        assert s % k == 0
        e.append(s // k)
    return [((-1) ** k) * e[k] for k in range(n + 1)]


def run_coxeter_spectral_radii(min_N=10, max_N=38, poincare_res=None):
    records = []
    for N in range(min_N, max_N + 1):
        CN = build_cN(N)
        o_bip, evens, odds = bipartite_order_E_N(CN)
        T_bip = coxeter_matrix_T_N(CN, o_bip)
        cp_bip = charpoly_int_fast(T_bip)

        # Verify conjugacy invariance against sequential order 0..N-1 for N <= 14
        if N <= 14:
            T_seq = coxeter_matrix_T_N(CN, list(range(N)))
            cp_seq = charpoly_int_fast(T_seq)
            assert cp_bip == cp_seq, f"Charpoly mismatch at N={N}"

        # Check palindromic property and non-vanishing at x = 1
        assert cp_bip == list(reversed(cp_bip)), f"Non-palindromic charpoly at N={N}"
        assert sum(cp_bip) != 0, f"Unexpected root x=1 at N={N}"

        # Smallest positive real root of reciprocal (= cp_bip itself!) is 1 / lambda_{E_N}
        inv_lam = find_smallest_positive_root_bisect([F(c) for c in cp_bip], iters=65)
        lam = float(F(1) / inv_lam)
        lam_1_over_N = lam ** (1.0 / N)

        # Sanity cross-check with power iteration on T_bip^300
        vec = [1.0] * N
        for _ in range(300):
            nvec = [sum(T_bip[i][j] * vec[j] for j in range(N)) for i in range(N)]
            norm = math.sqrt(sum(x * x for x in nvec))
            vec = [x / norm for x in nvec]
        nvec2 = [sum(T_bip[i][j] * vec[j] for j in range(N)) for i in range(N)]
        lam_pow = math.sqrt(sum(x * x for x in nvec2))
        assert abs(lam_pow - lam) < 1e-6, f"Power iter mismatch at N={N}: {lam_pow} vs {lam}"

        rec = {
            "N": N,
            "evens_count": len(evens),
            "odds_count": len(odds),
            "charpoly_desc": cp_bip,
            "lambda_float": round(lam, 10),
            "lambda_1_over_N_float": round(lam_1_over_N, 10),
            "ln_lambda_over_N_float": round(math.log(lam) / N, 10),
        }
        if poincare_res is not None and f"E{N}" in poincare_res:
            g = poincare_res[f"E{N}"]["gamma_float"]
            rec["gamma_float"] = g
            rec["gamma_lt_lambda"] = (g < lam)
            rec["gamma_over_lambda"] = round(g / lam, 8)
            rec["gamma_over_lambda_1_over_N"] = round(g / lam_1_over_N, 8)
        records.append(rec)

    print(
        f"  [Coxeter N=10..38] N=10: lam={records[0]['lambda_float']}, "
        f"N=14: lam={records[4]['lambda_float']}, "
        f"N=20: lam={records[10]['lambda_float']}, "
        f"N=38: lam={records[-1]['lambda_float']}",
        flush=True,
    )
    return records


# ---------------------------------------------------------------------------
# Part 2: 100,000-bounce E_10 billiard Markov matrix & bounce entropy
# ---------------------------------------------------------------------------

def tits_step_e10(C10_nbrs, w_mat, idx):
    """Apply simple reflection s_idx (0-based) on left in Tits representation."""
    new_row = tuple(-w_mat[idx][k] + sum(w_mat[j][k] for j in C10_nbrs[idx]) for k in range(10))
    return w_mat[:idx] + (new_row,) + w_mat[idx + 1:]


def shannon_entropy_nats(counts_iter):
    total = sum(counts_iter)
    if total == 0:
        return 0.0
    h = 0.0
    for c in counts_iter:
        if c > 0:
            p = c / total
            h -= p * math.log(p)
    return h


def analyze_billiard_entropy(seqs, C10):
    """Exact 10x10 transition matrix, detailed balance asymmetry, block entropies,
    and Weyl-collapsed k-gram word growth for a list of trajectories."""
    num_traj = len(seqs)
    total_bounces = sum(len(s) for s in seqs)

    # 1-gram counts & stationary profile
    c1 = [0] * 10
    for seq in seqs:
        for s in seq:
            c1[s - 1] += 1

    # 10x10 transition counts
    T = [[0] * 10 for _ in range(10)]
    for seq in seqs:
        for a, b in zip(seq[:-1], seq[1:]):
            T[a - 1][b - 1] += 1
    total_trans = sum(sum(row) for row in T)
    assert total_trans == total_bounces - num_traj

    row_sums = [sum(row) for row in T]
    pi_exact = [F(c1[i], total_bounces) for i in range(10)]
    P_exact = [[F(T[i][j], row_sums[i]) if row_sums[i] > 0 else F(0) for j in range(10)] for i in range(10)]

    # Detailed balance asymmetry on empirical joint flux J_{ij} = T[i][j] / total_trans
    l1_asym = F(0)
    max_asym = F(0)
    zero_entries = 0
    one_way_pairs = 0
    min_idx_forbidden_ok = True
    for i in range(10):
        for j in range(10):
            if T[i][j] == 0:
                zero_entries += 1
            if i < j:
                diff = abs(F(T[i][j] - T[j][i], total_trans))
                l1_asym += diff  # Note: sum_{i != j} |J_{ij} - J_{ji}| / 2 = sum_{i < j} |J_{ij} - J_{ji}|
                if diff > max_asym:
                    max_asym = diff
                if (T[i][j] > 0 and T[j][i] == 0) or (T[j][i] > 0 and T[i][j] == 0):
                    one_way_pairs += 1
            if j < i and C10[i][j] == 0 and T[i][j] != 0:
                min_idx_forbidden_ok = False

    # Shannon H_1 and exact Markov entropy rate h_Markov = -sum_i pi_i sum_j P_{ij} ln P_{ij}
    H_1 = shannon_entropy_nats(c1)
    h_markov_pi = 0.0
    for i in range(10):
        pi_f = c1[i] / total_bounces
        rs = row_sums[i]
        if rs == 0:
            continue
        for j in range(10):
            if T[i][j] > 0:
                pij = T[i][j] / rs
                h_markov_pi -= pi_f * pij * math.log(pij)

    # Empirical k-gram block entropies H_1..H_4 and conditional rates h_k = H_{k+1} - H_k
    kgram_counts = {}
    H_block = {}
    mm_bias = {}
    for k in (1, 2, 3, 4):
        cnt = Counter()
        for seq in seqs:
            for t in range(len(seq) - k + 1):
                cnt[tuple(seq[t : t + k])] += 1
        kgram_counts[k] = cnt
        tot_k = sum(cnt.values())
        H_block[k] = shannon_entropy_nats(cnt.values())
        mm_bias[k] = (len(cnt) - 1) / (2.0 * tot_k)

    h_block_1 = H_block[2] - H_block[1]
    h_block_2 = H_block[3] - H_block[2]
    h_block_3 = H_block[4] - H_block[3]

    # Weyl-collapsed k-gram evaluation for k = 1..5 in faithful Tits representation
    C10_nbrs = [tuple(j for j in range(10) if j != i and C10[i][j] == -1) for i in range(10)]
    id_mat = tuple(tuple(1 if i == j else 0 for j in range(10)) for i in range(10))
    prefix_w = {(): id_mat}
    weyl_stats = {}
    prev_H_W = 0.0
    for k in range(1, 6):
        if k not in kgram_counts:
            cnt = Counter()
            for seq in seqs:
                for t in range(len(seq) - k + 1):
                    cnt[tuple(seq[t : t + k])] += 1
        else:
            cnt = kgram_counts[k]
        new_prefix_w = {}
        weyl_cnt = Counter()
        for kg, mult in cnt.items():
            # kg[:-1] is already in prefix_w (if k=1, () is in prefix_w)
            w_prev = prefix_w[kg[:-1]]
            w_cur = tits_step_e10(C10_nbrs, w_prev, kg[-1] - 1)
            new_prefix_w[kg] = w_cur
            weyl_cnt[w_cur] += mult
        prefix_w = new_prefix_w
        H_W = shannon_entropy_nats(weyl_cnt.values())
        n_raw = len(cnt)
        n_weyl = len(weyl_cnt)
        weyl_stats[f"k_{k}"] = {
            "k": k,
            "num_windows": sum(cnt.values()),
            "distinct_raw_kgrams": n_raw,
            "distinct_weyl_elements": n_weyl,
            "compression_ratio_raw_over_weyl": round(n_raw / n_weyl, 6),
            "ln_distinct_raw_over_k": round(math.log(n_raw) / k, 8),
            "ln_distinct_weyl_over_k": round(math.log(n_weyl) / k, 8),
            "H_W_nats": round(H_W, 8),
            "H_W_over_k_nats": round(H_W / k, 8),
            "h_W_cond_nats": round(H_W - prev_H_W, 8),
        }
        prev_H_W = H_W

    wm = wall_metrics(c1, total_bounces)

    return {
        "total_bounces": total_bounces,
        "total_transitions": total_trans,
        "wall_counts": c1,
        "wall_pcts": wm["wall_pcts_approx"],
        "pi_exact": [f"{p.numerator}/{p.denominator}" for p in pi_exact],
        "l1_cond_e9_vs_delta30": wm["l1_dist_cond_e9_vs_delta30_approx"],
        "transition_counts": T,
        "transition_matrix_float": [
            [round(float(P_exact[i][j]), 6) for j in range(10)] for i in range(10)
        ],
        "detailed_balance": {
            "l1_flux_asymmetry": round(float(l1_asym), 8),
            "l1_flux_asymmetry_exact": f"{l1_asym.numerator}/{l1_asym.denominator}",
            "max_pair_flux_asymmetry": round(float(max_asym), 8),
            "zero_transition_entries_out_of_100": zero_entries,
            "strictly_one_way_pairs_out_of_45": one_way_pairs,
            "min_idx_nonadj_downward_all_zero": min_idx_forbidden_ok,
        },
        "entropies_nats": {
            "H_1": round(H_1, 8),
            "H_2": round(H_block[2], 8),
            "H_3": round(H_block[3], 8),
            "H_4": round(H_block[4], 8),
            "h_Markov_from_pi_P": round(h_markov_pi, 8),
            "h_1_H2_minus_H1": round(h_block_1, 8),
            "h_2_H3_minus_H2": round(h_block_2, 8),
            "h_3_H4_minus_H3": round(h_block_3, 8),
            "miller_madow_bias_H1_to_H4": {f"k_{k}": round(mm_bias[k], 8) for k in (1, 2, 3, 4)},
            "observed_kgram_counts": {f"k_{k}": len(kgram_counts[k]) for k in (1, 2, 3, 4)},
        },
        "weyl_collapsed_kgrams": weyl_stats,
    }


def run_billiard_100k(gamma_e10, ln_gamma_e10):
    C10 = stack.C10
    adj10 = build_adj10(C10)
    C10_inv_F, det10 = invert_matrix_exact(C10)
    assert det10 == F(-1)
    W = [[int(-C10_inv_F[i][j]) for j in range(10)] for i in range(10)]
    coweights = [tuple(W[r][i] for r in range(10)) for i in range(10)]

    orbits_map = {
        "w9": (coweights[8], 2, 1),
        "w1": (coweights[0], 4, 2),
        "w8": (coweights[7], 6, 2),
        "w4": (coweights[3], 42, 6),
    }

    # 10 independent trajectories of 10,000 bounces each = 100,000 bounces total
    walk_specs = [
        ("traj_01_w9", "w9", 10000, 154201),
        ("traj_02_w9", "w9", 10000, 154202),
        ("traj_03_w9", "w9", 10000, 154203),
        ("traj_04_w1", "w1", 10000, 154204),
        ("traj_05_w1", "w1", 10000, 154205),
        ("traj_06_w1", "w1", 10000, 154206),
        ("traj_07_w8", "w8", 10000, 154207),
        ("traj_08_w8", "w8", 10000, 154208),
        ("traj_09_w4", "w4", 10000, 154209),
        ("traj_10_w4", "w4", 10000, 154210),
    ]

    seqs_by_rule = {"min_idx": [], "max_neg": []}
    epochs_by_rule = {"min_idx": [], "max_neg": []}
    walk_records = []

    for label, orb_name, length, seed in walk_specs:
        v0, m2, L0 = orbits_map[orb_name]
        v_init = random_outward_walk(C10, adj10, v0, length, seed)
        _, L_init, f_init = to_web(v_init)
        assert -pair10(C10, v_init, v_init) == m2
        ln_L_ratio = math.log(L_init) - math.log(L0)
        lambda_bounce = ln_L_ratio / length
        ln_L_over_f_init = math.log(L_init) - math.log(f_init)

        # Reduce under min_idx and max_neg (run1528's max_pair = argmax p[i] > 0)
        res_min = billiard_reduce(C10, adj10, v_init, strategy="min_idx", max_steps=length + 100, track_swaps=False)
        res_mneg = billiard_reduce(C10, adj10, v_init, strategy="max_pair", max_steps=length + 100, track_swaps=False)

        assert res_min["v0"] == v0 and res_mneg["v0"] == v0
        assert res_min["bounces"] == length and res_mneg["bounces"] == length

        seqs_by_rule["min_idx"].append(res_min["seq"])
        seqs_by_rule["max_neg"].append(res_mneg["seq"])

        _, int_ep_min = kasner_epochs(res_min["seq"])
        _, int_ep_mneg = kasner_epochs(res_mneg["seq"])
        epochs_by_rule["min_idx"].extend(int_ep_min)
        epochs_by_rule["max_neg"].extend(int_ep_mneg)

        walk_records.append({
            "label": label,
            "orbit": orb_name,
            "M2": m2,
            "L0": L0,
            "bounces": length,
            "ln_L_over_f_init": round(ln_L_over_f_init, 6),
            "ln_L_init_over_L0": round(ln_L_ratio, 6),
            "lambda_bounce": round(lambda_bounce, 8),
            "min_idx_s10": res_min["s10_bounces"],
            "max_neg_s10": res_mneg["s10_bounces"],
        })

    lbs = [w["lambda_bounce"] for w in walk_records]
    lb_mean = sum(lbs) / len(lbs)
    lb_std = math.sqrt(sum((x - lb_mean) ** 2 for x in lbs) / len(lbs))

    rule_analyses = {}
    for rule in ("min_idx", "max_neg"):
        t_r = time.perf_counter()
        ana = analyze_billiard_entropy(seqs_by_rule[rule], C10)
        ana["interior_epochs"] = dist_summary(epochs_by_rule[rule])
        ana["comparisons"] = {
            "gamma_E10": round(gamma_e10, 10),
            "ln_gamma_E10_nats": round(ln_gamma_e10, 8),
            "lambda_billiard_mean_nats": round(lb_mean, 8),
            "lambda_billiard_CRY313_nats": 0.016134,
            "h_Markov_over_ln_gamma": round(ana["entropies_nats"]["h_Markov_from_pi_P"] / ln_gamma_e10, 6),
            "h_3_over_ln_gamma": round(ana["entropies_nats"]["h_3_H4_minus_H3"] / ln_gamma_e10, 6),
            "h_Markov_over_lambda_billiard": round(ana["entropies_nats"]["h_Markov_from_pi_P"] / lb_mean, 6),
            "single_traj_reduced_len_per_bounce": 1.0,
            "single_traj_distinct_weyl_visited": 10001,
            "single_traj_ln_visited_over_B": round(math.log(10001) / 10000, 8),
        }
        rule_analyses[rule] = ana
        print(
            f"  [Billiard {rule}] H_1={ana['entropies_nats']['H_1']:.6f}, "
            f"h_Markov={ana['entropies_nats']['h_Markov_from_pi_P']:.6f}, "
            f"h_2={ana['entropies_nats']['h_2_H3_minus_H2']:.6f}, "
            f"h_3={ana['entropies_nats']['h_3_H4_minus_H3']:.6f}, "
            f"L1_asym={ana['detailed_balance']['l1_flux_asymmetry']:.6f}, "
            f"L1_vs_DELTA30={ana['l1_cond_e9_vs_delta30']:.6f} ({time.perf_counter()-t_r:.2f}s)",
            flush=True,
        )

    return {
        "note_on_rules": "min_idx picks min i with p[i] > 0; max_neg (identical to run1528 max_pair) picks argmax_{i: p[i] > 0} p[i] (most negative pairing in -v convention), tie-breaking by min i.",
        "delta_over_30_pcts": [round(100.0 * d / 30.0, 4) for d in stack.DELTA],
        "lambda_billiard_summary_shape_not_result": {
            "num_trajectories": len(walk_records),
            "bounces_per_trajectory": 10000,
            "total_bounces": 100000,
            "mean": round(lb_mean, 8),
            "std": round(lb_std, 8),
            "min": round(min(lbs), 8),
            "max": round(max(lbs), 8),
            "CRY313_mean": 0.01613379,
        },
        "trajectories": walk_records,
        "rules": rule_analyses,
    }


def main():
    t0 = time.perf_counter()
    os.makedirs("<local-path>", exist_ok=True)

    print("[Run 1542] Part 1a: Exact Poincare ladder W(E_9)..W(E_14)...", flush=True)
    poincare_res = run_poincare_ladder(max_N=14)

    # Verify Weyl-collapsed k-gram upper bound N_weyl(k) <= c_k(E_10) later
    print("[Run 1542] Part 1b: Coxeter spectral radii lambda_{E_N} for N = 10..38...", flush=True)
    coxeter_res = run_coxeter_spectral_radii(min_N=10, max_N=38, poincare_res=poincare_res)

    print("[Run 1542] Part 2: 100,000-bounce E_10 billiard Markov matrix & bounce entropy...", flush=True)
    gamma_e10 = poincare_res["E10"]["gamma_float"]
    ln_gamma_e10 = poincare_res["E10"]["ln_gamma_float"]
    billiard_res = run_billiard_100k(gamma_e10, ln_gamma_e10)

    # Cross-check N_weyl(k) <= c_k(E_10) for k = 1..5
    c_e10 = poincare_res["E10"]["c_0_to_20"]
    for rule in ("min_idx", "max_neg"):
        wk = billiard_res["rules"][rule]["weyl_collapsed_kgrams"]
        for k in range(1, 6):
            nw = wk[f"k_{k}"]["distinct_weyl_elements"]
            assert nw <= c_e10[k], f"Weyl k-gram count {nw} > c_{k}={c_e10[k]}"
            wk[f"k_{k}"]["c_k_E10"] = c_e10[k]
            wk[f"k_{k}"]["fraction_of_c_k"] = round(nw / c_e10[k], 6)
            wk[f"k_{k}"]["ln_c_k_over_k"] = round(math.log(c_e10[k]) / k, 8)

    elapsed = round(time.perf_counter() - t0, 3)
    results = {
        "meta": {
            "run": 1542,
            "date": "2026-11-28",
            "elapsed_sec": elapsed,
            "python_version": sys.version.split()[0],
        },
        "part1a_poincare_ladder": poincare_res,
        "part1b_coxeter_spectral_radii": coxeter_res,
        "part2_billiard_100k_entropy_shape_not_result": billiard_res,
    }

    out_path = "<local-path>"
    with open(out_path, "w") as f:
        json.dump(results, f, indent=2)

    print(f"\n[Run 1542] Finished in {elapsed}s -> {out_path}", flush=True)


if __name__ == "__main__":
    main()

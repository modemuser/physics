"""Run 1568 (Wave 19D):
Part 1: Breaking the |w| = 19 odd Salem uniqueness wall:
  - |w| = 19 targeted rare partitions + s_i * w_{18} across ALL 4 even cores (1.176, 1.216, 1.261, 1.293)
  - |w| = 21 (>= 30,000 random/uniform + (3, 2^9) + structured products w10*sa*w10', si*w20, w15*w6)
  - |w| = 23 (>= 30,000 random/uniform + structured products w12*sa*w10, w15*w8)
  - |w| = 25, 29, 35, 51 (10,000 each) to pin down exact minimal odd length of 2nd+ Salem polys
  - Full invariants (deg-10 charpoly, Salem core, mu, iterated minimal odd length, witness,
    O^+(10, 2) and SO(32) finite orders) for all small-length and smallest-mu distinct cores.

Part 2: Structural investigation of irreducible |w| = 13 words in (3, 2, 1^8) and (2, 2, 2, 1^7):
  - Collect >= 100 genuinely irreducible length-13 words in EACH partition
  - Classify every distinct charpoly, cyclotomic factorization, finite vs parabolic order,
    O^+(10, 2) / SO(32) orders, and exact rational Lorentzian signatures of ker(M - I) and ker(M + I).

Clean crystal only. Pure Python 3.9 stdlib only.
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

from tower import stack
from sims.run1552.run import poly_div_linear
from sims.run1555.run import (
    build_sparse_nbrs,
    cyclo_reduce_palindromic,
    random_reduced_word_all10,
    verify_odd_parity_charpoly,
)
from sims.run1560.run import (
    build_cyclotomics_upto_60,
    charpoly_o91_fast,
    exact_coxeter_len_fast,
    exact_spectral_radius_from_cp,
    factor_cyclotomic_complete,
    random_word_partition,
    shortlex_reduce_word,
    word_matrix_fast,
)
from sims.run1564.run import (
    build_so32_homomorphism_ctx,
    is_hyperbolic_o91_exact,
    iterated_cyclic_min,
    random_uniform_full_support_cyclically_reduced,
    word_so32_order,
)
from sims.run1552.run import invert_matrix_exact


# ---------------------------------------------------------------------------
# Fast approximate mu from charpoly (for quick ranking before exact 80-bit)
# ---------------------------------------------------------------------------

def fast_approx_mu_from_cp(cp):
    """Fast float bisection for largest real root >= 1 of charpoly cp."""
    p = list(cp)
    for r in (1, -1):
        while True:
            q = poly_div_linear(p, r)
            if q is None:
                break
            p = q
    if len(p) <= 1:
        return 1.0, 1
    for sign in (1, -1):
        ps = p if sign == 1 else [((-1) ** k) * c for k, c in enumerate(p)]
        prev = float(ps[0])
        for m in range(1, 200):
            t = m / 200.0
            val = 0.0
            for c in reversed(ps):
                val = val * t + c
            if (prev > 0.0 and val <= 0.0) or (prev < 0.0 and val >= 0.0) or val == 0.0:
                lo = (m - 1) / 200.0
                hi = t
                f_lo = 0.0
                for c in reversed(ps):
                    f_lo = f_lo * lo + c
                for _ in range(52):
                    mid = 0.5 * (lo + hi)
                    f_mid = 0.0
                    for c in reversed(ps):
                        f_mid = f_mid * mid + c
                    if f_mid == 0.0:
                        lo = hi = mid
                        break
                    if (f_lo > 0.0 and f_mid > 0.0) or (f_lo < 0.0 and f_mid < 0.0):
                        lo = mid
                        f_lo = f_mid
                    else:
                        hi = mid
                t0 = 0.5 * (lo + hi)
                return (1.0 / t0 if t0 > 0.0 else 1.0), sign
            prev = val
    return 1.0, 1


# ---------------------------------------------------------------------------
# Exact rational linear algebra & Lorentzian signature of ker(A)
# ---------------------------------------------------------------------------

def rational_nullspace(A_int):
    """Exact rational basis of ker(A_int) for an n x n integer matrix."""
    n = len(A_int)
    M = [[F(A_int[r][c]) for c in range(n)] for r in range(n)]
    pivots = []
    row = 0
    for col in range(n):
        piv = -1
        for r in range(row, n):
            if M[r][col] != 0:
                piv = r
                break
        if piv == -1:
            continue
        if piv != row:
            M[row], M[piv] = M[piv], M[row]
        inv_p = F(1) / M[row][col]
        for c in range(col, n):
            M[row][c] *= inv_p
        for r in range(n):
            if r != row and M[r][col] != 0:
                factor = M[r][col]
                for c in range(col, n):
                    M[r][c] -= factor * M[row][c]
        pivots.append((row, col))
        row += 1
        if row == n:
            break

    piv_cols = {col for _, col in pivots}
    free_cols = [c for c in range(n) if c not in piv_cols]
    basis = []
    for fc in free_cols:
        vec = [F(0)] * n
        vec[fc] = F(1)
        for pr, pc in pivots:
            vec[pc] = -M[pr][fc]
        # Verify exact kernel membership
        for r in range(n):
            assert sum(F(A_int[r][c]) * vec[c] for c in range(n)) == 0
        basis.append(vec)
    return basis


def lagrange_signature_of_subspace(basis, C10):
    """Given rational basis [b_1, ..., b_d] of a subspace of Q^{10}, compute the
    exact Lorentzian signature (n_pos, n_zero, n_neg) of C_{10} restricted to it.
    """
    d = len(basis)
    if d == 0:
        return {"dim": 0, "n_pos": 0, "n_zero": 0, "n_neg": 0, "label": "zero_dim", "diag_signs": []}
    C_f = [[F(C10[i][j]) for j in range(10)] for i in range(10)]
    Cb = [[sum(C_f[i][j] * b[j] for j in range(10)) for i in range(10)] for b in basis]
    G = [[sum(basis[a][i] * Cb[b][i] for i in range(10)) for b in range(d)] for a in range(d)]
    for a in range(d):
        for b in range(a + 1, d):
            assert G[a][b] == G[b][a]

    # Exact symmetric congruence diagonalization
    for k in range(d):
        if G[k][k] == 0:
            swapped = False
            for j in range(k + 1, d):
                if G[j][j] != 0:
                    G[k], G[j] = G[j], G[k]
                    for r in range(d):
                        G[r][k], G[r][j] = G[r][j], G[r][k]
                    swapped = True
                    break
            if not swapped:
                found_off = None
                for i in range(k, d):
                    for j in range(i + 1, d):
                        if G[i][j] != 0:
                            found_off = (i, j)
                            break
                    if found_off is not None:
                        break
                if found_off is None:
                    # Remaining submatrix is identically zero
                    break
                i, j = found_off
                # Add row j to row i, col j to col i
                for c in range(d):
                    G[i][c] += G[j][c]
                for r in range(d):
                    G[r][i] += G[r][j]
                assert G[i][i] != 0
                if i != k:
                    G[k], G[i] = G[i], G[k]
                    for r in range(d):
                        G[r][k], G[r][i] = G[r][i], G[r][k]
        piv = G[k][k]
        assert piv != 0
        for j in range(k + 1, d):
            if G[k][j] != 0:
                fac = G[k][j] / piv
                for r in range(k, d):
                    G[r][j] -= fac * G[r][k]
                for c in range(k, d):
                    G[j][c] -= fac * G[k][c]
                G[k][j] = F(0)
                G[j][k] = F(0)

    diag_signs = []
    n_pos = n_zero = n_neg = 0
    for k in range(d):
        val = G[k][k]
        if val > 0:
            n_pos += 1
            diag_signs.append(1)
        elif val < 0:
            n_neg += 1
            diag_signs.append(-1)
        else:
            n_zero += 1
            diag_signs.append(0)

    if n_neg > 0 and n_pos > 0 and n_zero == 0:
        label = "lorentzian_indefinite"
    elif n_neg > 0 and n_pos == 0 and n_zero == 0:
        label = "purely_timelike"
    elif n_pos > 0 and n_neg == 0 and n_zero == 0:
        label = "purely_spacelike"
    elif n_zero > 0 and n_pos == 0 and n_neg == 0:
        label = "purely_null"
    elif n_pos > 0 and n_zero > 0 and n_neg == 0:
        label = "degenerate_spacelike_null"
    elif n_neg > 0 and n_zero > 0 and n_pos == 0:
        label = "degenerate_timelike_null"
    else:
        label = "degenerate_indefinite"

    return {
        "dim": d,
        "n_pos": n_pos,
        "n_zero": n_zero,
        "n_neg": n_neg,
        "label": label,
        "diag_signs": diag_signs,
        "contains_timelike": n_neg > 0,
        "contains_null": (n_zero > 0) or (n_pos > 0 and n_neg > 0),
        "contains_spacelike": n_pos > 0,
    }


def int_mat_mul_10(A, B):
    return [[sum(A[i][k] * B[k][j] for k in range(10)) for j in range(10)] for i in range(10)]


def int_mat_pow_10(A, exp):
    res = [[1 if i == j else 0 for j in range(10)] for i in range(10)]
    base = [list(r) for r in A]
    e = exp
    while e > 0:
        if e & 1:
            res = int_mat_mul_10(res, base)
        e >>= 1
        if e > 0:
            base = int_mat_mul_10(base, base)
    return res


def mat_rank_rational(A_int):
    n = len(A_int)
    return n - len(rational_nullspace(A_int))


def exact_order_if_finite(M, lcm_ord):
    I10 = [[1 if i == j else 0 for j in range(10)] for i in range(10)]
    if int_mat_pow_10(M, lcm_ord) != I10:
        return None
    divs = [d for d in range(1, lcm_ord + 1) if lcm_ord % d == 0]
    for d in divs:
        if int_mat_pow_10(M, d) == I10:
            return d
    return lcm_ord


# ---------------------------------------------------------------------------
# Part 1: Breaking the |w| = 19 Odd Salem Uniqueness Wall
# ---------------------------------------------------------------------------

def collect_len18_witnesses_all_4_cores(nbrs, C10, v_in, rng):
    """Collect >= 60 distinct cyclically reduced length-18 witnesses for EACH of the
    4 even Salem cores (1.176281, 1.216392, 1.261231, 1.293486).
    """
    # Known minimal even witnesses from Run 1564 (1-based -> 0-based)
    seed_cores = [
        ("1.176281", [x - 1 for x in [7, 10, 6, 5, 4, 8, 2, 1, 3, 9]]),
        ("1.216392", [x - 1 for x in [3, 1, 6, 5, 4, 2, 3, 4, 8, 7, 10, 9]]),
        ("1.261231", [x - 1 for x in [6, 5, 4, 3, 9, 8, 7, 6, 5, 4, 2, 3, 1, 10]]),
        ("1.293486", [x - 1 for x in [10, 5, 1, 4, 6, 8, 7, 2, 6, 5, 8, 6, 7, 4, 9, 3]]),
    ]
    by_core = {}
    core_tags = {}
    for tag, w_seed in seed_cores:
        M = word_matrix_fast(w_seed, nbrs)
        cp = charpoly_o91_fast(M, False)
        core, _ = cyclo_reduce_palindromic(cp)
        ct = tuple(core)
        by_core[ct] = set()
        core_tags[ct] = tag

    # 1. Sample 12,000 random length-18 words
    for _ in range(12000):
        w = random_reduced_word_all10(18, rng)
        M = word_matrix_fast(w, nbrs)
        hyp, cp = is_hyperbolic_o91_exact(M, False)
        if not hyp:
            continue
        core, _ = cyclo_reduce_palindromic(cp)
        ct = tuple(core)
        if ct in by_core and len(by_core[ct]) < 120:
            by_core[ct].add(tuple(w))

    # 2. For any core with < 80 length-18 words, generate non-cancelling conjugates / cyclic shifts
    for tag, w_seed in seed_cores:
        M = word_matrix_fast(w_seed, nbrs)
        cp = charpoly_o91_fast(M, False)
        ct = tuple(cyclo_reduce_palindromic(cp)[0])
        pool = [list(w_seed)]
        seen_pool = {tuple(w_seed)}
        tries = 0
        while len(by_core[ct]) < 80 and tries < 5000:
            tries += 1
            base = list(pool[rng.randrange(len(pool))])
            # Random cyclic shift
            sh = rng.randrange(len(base))
            cur = base[sh:] + base[:sh]
            # Conjugate by 1, 2, 3, or 4 generators until length == 18 (or <= 16 into pool)
            need = (18 - len(cur)) // 2
            if need > 0:
                conj = [rng.randrange(10) for _ in range(need)]
                cand = conj + cur + list(reversed(conj))
            else:
                g = rng.randrange(10)
                cand = [g] + cur + [g]
            # Check reduced and cyclically reduced
            if any(cand[i] == cand[i + 1] for i in range(len(cand) - 1)) or cand[0] == cand[-1]:
                continue
            sl = shortlex_reduce_word(cand, nbrs, v_in)
            if len(sl) == 18 and sl[0] != sl[-1]:
                by_core[ct].add(tuple(sl))
                # Also add original cand if len == 18
                if len(cand) == 18:
                    by_core[ct].add(tuple(cand))
            elif len(sl) <= 16 and tuple(sl) not in seen_pool and len(pool) < 300:
                seen_pool.add(tuple(sl))
                pool.append(sl)

    out_words = []
    counts_by_tag = {}
    for ct, wset in by_core.items():
        wlist = [list(w) for w in sorted(wset)[:80]]
        counts_by_tag[core_tags[ct]] = len(wlist)
        for w in wlist:
            for i in range(10):
                if i != w[0] and i != w[-1]:
                    out_words.append([i] + w)
                    out_words.append(w + [i])
    return out_words, counts_by_tag


def build_structured_words_21_23(nbrs, v_in, rng):
    """Build structured hyperbolic-product words for |w| = 21 and |w| = 23."""
    # Known minimal witnesses (0-based)
    w10_seed = [x - 1 for x in [7, 10, 6, 5, 4, 8, 2, 1, 3, 9]]
    w12_seed = [x - 1 for x in [3, 1, 6, 5, 4, 2, 3, 4, 8, 7, 10, 9]]
    w15_seeds = [
        [x - 1 for x in [1, 3, 6, 4, 5, 9, 1, 6, 10, 3, 4, 2, 7, 8, 5]],
        [x - 1 for x in [10, 1, 6, 4, 3, 9, 4, 8, 7, 5, 6, 4, 2, 5, 7]],
        [x - 1 for x in [2, 5, 6, 5, 4, 3, 10, 9, 8, 7, 6, 5, 4, 3, 1]],
    ]

    # Collect ~180 hyperbolic w_{20} words from 3,000 random len-20 words
    hyp20 = []
    for _ in range(3000):
        w = random_reduced_word_all10(20, rng)
        hyp, _ = is_hyperbolic_o91_exact(word_matrix_fast(w, nbrs), False)
        if hyp:
            hyp20.append(w)
            if len(hyp20) >= 180:
                break

    # Collect ~120 hyperbolic w_{12} words from 4,000 random len-12 words
    hyp12 = [list(w12_seed)]
    for _ in range(4000):
        w = random_reduced_word_all10(12, rng)
        hyp, _ = is_hyperbolic_o91_exact(word_matrix_fast(w, nbrs), False)
        if hyp:
            hyp12.append(w)
            if len(hyp12) >= 120:
                break

    # Collect ~120 Coxeter 10-elements
    cox10 = [list(w10_seed)]
    for _ in range(120):
        p = list(range(10))
        rng.shuffle(p)
        cox10.append(p)

    # |w| = 21 structured batches
    # 1. w10 * s_a * w10'
    b21_w10_sa_w10 = []
    seen = set()
    tries = 0
    while len(b21_w10_sa_w10) < 2500 and tries < 20000:
        tries += 1
        u = cox10[rng.randrange(len(cox10))]
        v = cox10[rng.randrange(len(cox10))]
        a = rng.randrange(10)
        if a != u[-1] and a != v[0] and u[0] != v[-1]:
            w = u + [a] + v
            tw = tuple(w)
            if tw not in seen:
                seen.add(tw)
                b21_w10_sa_w10.append(w)

    # 2. s_i * w20 and w20 * s_i
    b21_si_w20 = []
    for w20 in hyp20:
        for i in range(10):
            if i != w20[0] and i != w20[-1]:
                b21_si_w20.append([i] + w20)
                b21_si_w20.append(w20 + [i])
                if len(b21_si_w20) >= 3000:
                    break
        if len(b21_si_w20) >= 3000:
            break

    # 3. w15 * w6
    b21_w15_w6 = []
    seen2 = set()
    tries = 0
    while len(b21_w15_w6) < 2500 and tries < 20000:
        tries += 1
        base = list(w15_seeds[rng.randrange(len(w15_seeds))])
        sh = rng.randrange(15)
        u = base[sh:] + base[:sh]
        w6 = [rng.randrange(10)]
        for _ in range(5):
            g = rng.randrange(9)
            if g >= w6[-1]:
                g += 1
            w6.append(g)
        if u[-1] != w6[0] and u[0] != w6[-1]:
            w = u + w6
            tw = tuple(w)
            if tw not in seen2:
                seen2.add(tw)
                b21_w15_w6.append(w)

    # |w| = 23 structured batches
    # 1. w12 * s_a * w10
    b23_w12_sa_w10 = []
    seen3 = set()
    tries = 0
    while len(b23_w12_sa_w10) < 2500 and tries < 25000:
        tries += 1
        u = hyp12[rng.randrange(len(hyp12))]
        sh = rng.randrange(12)
        u = u[sh:] + u[:sh]
        v = cox10[rng.randrange(len(cox10))]
        a = rng.randrange(10)
        if a != u[-1] and a != v[0] and u[0] != v[-1]:
            w = u + [a] + v
            tw = tuple(w)
            if tw not in seen3:
                seen3.add(tw)
                b23_w12_sa_w10.append(w)

    # 2. w15 * w8
    b23_w15_w8 = []
    seen4 = set()
    tries = 0
    while len(b23_w15_w8) < 2500 and tries < 25000:
        tries += 1
        base = list(w15_seeds[rng.randrange(len(w15_seeds))])
        sh = rng.randrange(15)
        u = base[sh:] + base[:sh]
        w8 = [rng.randrange(10)]
        for _ in range(7):
            g = rng.randrange(9)
            if g >= w8[-1]:
                g += 1
            w8.append(g)
        if u[-1] != w8[0] and u[0] != w8[-1]:
            w = u + w8
            tw = tuple(w)
            if tw not in seen4:
                seen4.add(tw)
                b23_w15_w8.append(w)

    return {
        "len_21": {
            "w10_sa_w10": b21_w10_sa_w10,
            "si_w20": b21_si_w20,
            "w15_w6": b21_w15_w6,
        },
        "len_23": {
            "w12_sa_w10": b23_w12_sa_w10,
            "w15_w8": b23_w15_w8,
        },
    }


def run_part1(rate_lehmer, nbrs, C10, v_in, so_ctx):
    t_part1 = time.perf_counter()
    rng = random.Random(156801)

    # 1. Build |w| = 19 targeted batches
    t_19 = time.perf_counter()
    rare_19_specs = [
        ("part_2x9_1", [2] * 9 + [1], 10000),
        ("part_3_2x7_1x2", [3] + [2] * 7 + [1] * 2, 8000),
        ("part_3x2_2x5_1x3", [3] * 2 + [2] * 5 + [1] * 3, 8000),
        ("part_4_3x2_2x2_1x5", [4, 3, 3, 2, 2] + [1] * 5, 6000),
        ("part_6_3x2_1x7", [6, 3, 3] + [1] * 7, 6000),
    ]
    batches_19 = []
    for pname, base_cnts, n_w in rare_19_specs:
        assert sum(base_cnts) == 19 and len(base_cnts) == 10
        wlist = []
        for _ in range(n_w):
            c = list(base_cnts)
            rng.shuffle(c)
            wlist.append(random_word_partition(c, rng))
        batches_19.append((pname, wlist))

    w19_all4_ext, w18_core_counts = collect_len18_witnesses_all_4_cores(nbrs, C10, v_in, rng)
    batches_19.append(("si_w18_all4_cores", w19_all4_ext))

    # 2. Build |w| = 21 and |w| = 23 batches
    struct_21_23 = build_structured_words_21_23(nbrs, v_in, rng)

    p3_2x9 = []
    for _ in range(5000):
        c = [3] + [2] * 9
        rng.shuffle(c)
        p3_2x9.append(random_word_partition(c, rng))

    batches_21 = [
        ("random_all10", [random_reduced_word_all10(21, rng) for _ in range(15000)]),
        ("uniform_full_support", [random_uniform_full_support_cyclically_reduced(21, rng) for _ in range(15000)]),
        ("part_3_2x9", p3_2x9),
        ("w10_sa_w10", struct_21_23["len_21"]["w10_sa_w10"]),
        ("si_w20", struct_21_23["len_21"]["si_w20"]),
        ("w15_w6", struct_21_23["len_21"]["w15_w6"]),
    ]

    batches_23 = [
        ("random_all10", [random_reduced_word_all10(23, rng) for _ in range(15000)]),
        ("uniform_full_support", [random_uniform_full_support_cyclically_reduced(23, rng) for _ in range(15000)]),
        ("w12_sa_w10", struct_21_23["len_23"]["w12_sa_w10"]),
        ("w15_w8", struct_21_23["len_23"]["w15_w8"]),
    ]

    # 3. Random walks at |w| = 25, 29, 35, 51 (10,000 each)
    walk_lengths = [
        (19, batches_19),
        (21, batches_21),
        (23, batches_23),
    ]
    for L_walk in (25, 29, 35, 51):
        b_walk = [
            ("random_all10", [random_reduced_word_all10(L_walk, rng) for _ in range(5000)]),
            ("uniform_full_support", [random_uniform_full_support_cyclically_reduced(L_walk, rng) for _ in range(5000)]),
        ]
        walk_lengths.append((L_walk, b_walk))

    # Global registry of distinct odd hyperbolic charpolys/cores across all lengths
    global_cores = {}
    length_summaries = {}

    for L_odd, batch_list in walk_lengths:
        t_L = time.perf_counter()
        batch_stats = {}
        local_keys = Counter()
        local_hits = 0
        local_tested = 0

        for bname, blist in batch_list:
            bhits = 0
            b_keys = set()
            for w in blist:
                M = word_matrix_fast(w, nbrs)
                hyp, cp = is_hyperbolic_o91_exact(M, True)
                if not hyp:
                    continue
                bhits += 1
                q_pal = verify_odd_parity_charpoly(cp)
                core, removed = cyclo_reduce_palindromic(q_pal)
                key = (tuple(cp), tuple(core))
                local_keys[key] += 1
                b_keys.add(key)
                if key not in global_cores:
                    mu_approx, sgn = fast_approx_mu_from_cp(cp)
                    global_cores[key] = {
                        "charpoly_deg10": list(cp),
                        "quotient_deg8_palindromic": q_pal,
                        "salem_core": list(core),
                        "core_degree": len(core) - 1,
                        "cyclotomic_removed": removed,
                        "mu_approx": mu_approx,
                        "sign_pair": sgn,
                        "first_seen_len": L_odd,
                        "first_seen_batch": bname,
                        "seen_lengths": Counter(),
                        "total_hits": 0,
                        "witnesses_by_len": defaultdict(list),
                    }
                gc = global_cores[key]
                gc["seen_lengths"][L_odd] += 1
                gc["total_hits"] += 1
                if len(gc["witnesses_by_len"][L_odd]) < 3:
                    gc["witnesses_by_len"][L_odd].append(w)

            local_hits += bhits
            local_tested += len(blist)
            batch_stats[bname] = {
                "tested": len(blist),
                "hyperbolic_hits": bhits,
                "hyperbolic_pct": round(100.0 * bhits / len(blist), 5) if blist else 0.0,
                "distinct_charpolys_in_batch": len(b_keys),
            }

        dt_L = round(time.perf_counter() - t_L, 3)
        deg_hist = Counter(global_cores[k]["core_degree"] for k in local_keys)
        new_here = sum(1 for k in local_keys if global_cores[k]["first_seen_len"] == L_odd)
        mus_here = sorted(global_cores[k]["mu_approx"] for k in local_keys)
        print(
            f"  [Odd |w|={L_odd:2d} ({dt_L:5.2f}s)] hits={local_hits:4d}/{local_tested:5d}, "
            f"distinct_cp={len(local_keys):4d} (new={new_here:4d}), degs={dict(sorted(deg_hist.items()))}, "
            f"min_mu={mus_here[0]:.6f}" if mus_here else f"  [Odd |w|={L_odd:2d}] 0 hits",
            flush=True,
        )
        length_summaries[f"len_{L_odd}"] = {
            "length": L_odd,
            "elapsed_sec": dt_L,
            "total_tested": local_tested,
            "total_hyperbolic_hits": local_hits,
            "hyperbolic_pct": round(100.0 * local_hits / local_tested, 5),
            "distinct_charpolys": len(local_keys),
            "new_charpolys_first_seen_here": new_here,
            "core_degree_hist": dict(sorted(deg_hist.items())),
            "min_mu_seen": round(mus_here[0], 10) if mus_here else None,
            "max_mu_seen": round(mus_here[-1], 10) if mus_here else None,
            "batches": batch_stats,
        }

    # Select candidates for full exact audit (iterated_cyclic_min + exact 80-bit mu + O^+(10,2)/SO(32)):
    # 1. ALL distinct cores first seen at |w| <= 23
    # 2. ALL cores of degree < 8 (2, 4, or 6) across all lengths
    # 3. Smallest 30 cores by mu_approx across all lengths
    # 4. Also check 1-step cyclic_min_len on all cores from |w| = 25, 29 to catch any that reduce to <= 23!
    t_audit = time.perf_counter()
    audit_keys = set()
    for k, info in global_cores.items():
        if info["first_seen_len"] <= 23 or info["core_degree"] < 8:
            audit_keys.add(k)
        elif info["first_seen_len"] in (25, 29):
            # Quick ShortLex check on first witness
            w_first = next(iter(info["witnesses_by_len"].values()))[0]
            if exact_coxeter_len_fast(w_first, nbrs, v_in) <= 23:
                audit_keys.add(k)
    by_mu_sorted = sorted(global_cores.keys(), key=lambda k: global_cores[k]["mu_approx"])
    for k in by_mu_sorted[:30]:
        audit_keys.add(k)

    # Also take up to 35 smallest-mu cores from |w| = 25..51 if not already included
    audited_records = []
    for k in sorted(audit_keys, key=lambda kk: (global_cores[kk]["first_seen_len"], global_cores[kk]["mu_approx"])):
        info = global_cores[k]
        cp = info["charpoly_deg10"]
        mu_ex, sgn_ex = exact_spectral_radius_from_cp(cp)

        # Pick up to 2 shortest/earliest witnesses to minimize
        cand_ws = []
        for L_w in sorted(info["witnesses_by_len"].keys()):
            cand_ws.extend(info["witnesses_by_len"][L_w])
        cand_ws = cand_ws[:2]

        best_rm = None
        best_orig = None
        for w_ex in cand_ws:
            rm = iterated_cyclic_min(w_ex, nbrs, C10, v_in, max_states=700, braid_trials=800, rng=rng)
            if best_rm is None or rm["min_len"] < best_rm["min_len"]:
                best_rm = rm
                best_orig = w_ex

        w_min = best_rm["min_word_0based"]
        # Verify exact charpoly preserved
        M_min = word_matrix_fast(w_min, nbrs)
        assert charpoly_o91_fast(M_min, len(w_min) % 2 == 1) == cp

        so_min = word_so32_order(w_min, so_ctx)
        cmin = best_rm["min_len"]
        audited_records.append({
            "charpoly_deg10": cp,
            "quotient_deg8_palindromic": info["quotient_deg8_palindromic"],
            "salem_core": info["salem_core"],
            "core_degree": info["core_degree"],
            "cyclotomic_removed": info["cyclotomic_removed"],
            "mu": round(mu_ex, 12),
            "sign_pair": sgn_ex,
            "first_seen_len": info["first_seen_len"],
            "first_seen_batch": info["first_seen_batch"],
            "total_hits": info["total_hits"],
            "seen_at_lengths": {str(kk): vv for kk, vv in sorted(info["seen_lengths"].items())},
            "iterated_min_odd_len": cmin,
            "shortening_trace": best_rm["shortening_trace"],
            "rate_at_cmin": round(math.log(mu_ex) / cmin, 10),
            "rate_at_cmin_over_lehmer": round((math.log(mu_ex) / cmin) / rate_lehmer, 6),
            "orig_witness_1based": [x + 1 for x in best_orig],
            "min_witness_1based": [x + 1 for x in w_min],
            "ord_Oplus10_2": so_min["ord_Oplus10_2"],
            "ord_Ud_in_H10": so_min["ord_Ud_in_H10"],
            "ord_SO32": so_min["ord_SO32"],
            "f2_charpoly": so_min["f2_charpoly"],
        })

    # Deduplicate by salem_core to check distinct cores vs distinct charpolys
    distinct_cores_all = {tuple(info["salem_core"]) for info in global_cores.values()}
    distinct_cores_audited = {}
    for rec in audited_records:
        sc = tuple(rec["salem_core"])
        if sc not in distinct_cores_audited or rec["iterated_min_odd_len"] < distinct_cores_audited[sc]["iterated_min_odd_len"]:
            distinct_cores_audited[sc] = rec

    audited_by_mu = sorted(audited_records, key=lambda r: r["mu"])
    audited_by_cmin = sorted(audited_records, key=lambda r: (r["iterated_min_odd_len"], r["mu"]))

    print(
        f"  [Part 1 Audit ({time.perf_counter()-t_audit:.2f}s)] total_distinct_cp={len(global_cores)}, "
        f"total_distinct_salem_cores={len(distinct_cores_all)}, audited={len(audited_records)}",
        flush=True,
    )
    for idx, rec in enumerate(audited_by_cmin[:15]):
        print(
            f"    #{idx+1:2d}: cmin={rec['iterated_min_odd_len']:2d}, deg={rec['core_degree']}, "
            f"mu={rec['mu']:.10f} (sgn={rec['sign_pair']:+d}), first={rec['first_seen_len']}({rec['first_seen_batch']}), "
            f"O+={rec['ord_Oplus10_2']}, SO32={rec['ord_SO32']}, core={rec['salem_core']}",
            flush=True,
        )

    return {
        "elapsed_sec": round(time.perf_counter() - t_part1, 3),
        "w18_all4_cores_witness_counts": w18_core_counts,
        "total_distinct_odd_charpolys_found": len(global_cores),
        "total_distinct_odd_salem_cores_found": len(distinct_cores_all),
        "length_summaries": length_summaries,
        "audited_count": len(audited_records),
        "audited_sorted_by_min_odd_len_then_mu": audited_by_cmin,
        "audited_sorted_by_mu": audited_by_mu,
    }


# ---------------------------------------------------------------------------
# Part 2: Structural Investigation of Irreducible |w| = 13 Words
# ---------------------------------------------------------------------------

def collect_irreducible_len13(pname, make_cnts_fn, target_count, nbrs, C10, v_in, rng):
    """Sample cyclically reduced words in a given |w| = 13 partition and collect
    >= target_count genuinely irreducible minimal-length-13 words.
    """
    t0 = time.perf_counter()
    sampled = 0
    sl13 = 0
    cyc13 = 0
    irred_words = []
    seen_words = set()
    cp_counts = Counter()

    while len(irred_words) < target_count and sampled < 35000:
        sampled += 1
        cnts = make_cnts_fn(rng)
        w = random_word_partition(cnts, rng)
        tw = tuple(w)
        if tw in seen_words:
            continue
        # Fast pre-filter 1: ShortLex length must be 13
        sl = shortlex_reduce_word(w, nbrs, v_in)
        if len(sl) != 13:
            continue
        sl13 += 1
        # Fast pre-filter 2: all 12 cyclic shifts must have ShortLex length 13
        cyc_ok = True
        for s in range(1, 13):
            if len(shortlex_reduce_word(w[s:] + w[:s], nbrs, v_in)) < 13:
                cyc_ok = False
                break
        if not cyc_ok:
            continue
        cyc13 += 1
        # Full iterated conjugacy BFS + braid stress test
        rm = iterated_cyclic_min(w, nbrs, C10, v_in, max_states=400, braid_trials=500, rng=rng)
        if rm["min_len"] == 13:
            w_min = rm["min_word_0based"]
            t_min = tuple(w_min)
            if t_min in seen_words:
                continue
            seen_words.add(tw)
            seen_words.add(t_min)
            M = word_matrix_fast(w_min, nbrs)
            hyp, cp = is_hyperbolic_o91_exact(M, True)
            assert not hyp, f"Unexpected hyperbolic |w|=13 word {w_min}!"
            irred_words.append((w_min, tuple(cp)))
            cp_counts[tuple(cp)] += 1

    dt = round(time.perf_counter() - t0, 3)
    print(
        f"  [Irred |w|=13 {pname:15s} ({dt:5.2f}s)] sampled={sampled}, sl13={sl13}, "
        f"cyc13={cyc13}, irred={len(irred_words)}, distinct_cp={len(cp_counts)}",
        flush=True,
    )
    return {
        "partition": pname,
        "elapsed_sec": dt,
        "sampled_words": sampled,
        "shortlex_13_count": sl13,
        "all_cyclic_shifts_13_count": cyc13,
        "verified_irreducible_count": len(irred_words),
        "distinct_charpolys_count": len(cp_counts),
        "words_and_cps": irred_words,
        "cp_counts": cp_counts,
    }


def run_part2(nbrs, C10, v_in, so_ctx):
    t_part2 = time.perf_counter()
    rng = random.Random(156802)
    phis = build_cyclotomics_upto_60()

    def make_32(r):
        k1, k2 = r.sample(range(10), 2)
        c = [1] * 10
        c[k1] = 3
        c[k2] = 2
        return c

    def make_222(r):
        ks = r.sample(range(10), 3)
        c = [1] * 10
        for k in ks:
            c[k] = 2
        return c

    res_32 = collect_irreducible_len13("(3, 2, 1^8)", make_32, 110, nbrs, C10, v_in, rng)
    res_222 = collect_irreducible_len13("(2, 2, 2, 1^7)", make_222, 110, nbrs, C10, v_in, rng)

    # Combine and classify every distinct (cp, finite_vs_parabolic, ker(M-I)_sig, ker(M+I)_sig)
    # Check ALL collected irreducible words (220+)!
    I10 = [[1 if i == j else 0 for j in range(10)] for i in range(10)]
    all_records = []
    for pname, res_p in (("(3, 2, 1^8)", res_32), ("(2, 2, 2, 1^7)", res_222)):
        for w, cp_t in res_p["words_and_cps"]:
            all_records.append((pname, w, cp_t))

    by_cp = defaultdict(list)
    for pname, w, cp_t in all_records:
        by_cp[cp_t].append((pname, w))

    # Also track distinct invariant classes (cp, exact_order_or_parabolic, ker_minus_sig, ker_plus_sig)
    class_summary = []
    total_elliptic = 0
    total_parabolic = 0
    total_fixes_spacelike_or_null = 0
    total_fixes_spacelike_in_ker_minus = 0
    total_fixes_null_in_ker_minus = 0
    total_fixes_timelike_in_ker_minus = 0
    total_fixes_spacelike_in_ker_plus = 0

    for cp_t, items in sorted(by_cp.items(), key=lambda kv: -len(kv[1])):
        cp = list(cp_t)
        facs, rem = factor_cyclotomic_complete(cp, phis)
        assert rem == [1], f"Unfactored remainder {rem} in |w|=13 cp={cp}"
        lcm_ord = 1
        for m_cyc in facs:
            lcm_ord = (lcm_ord * m_cyc) // math.gcd(lcm_ord, m_cyc)

        sub_variants = defaultdict(list)
        for pname, w in items:
            M = word_matrix_fast(w, nbrs)
            ord_M = exact_order_if_finite(M, lcm_ord)
            M_minus_I = [[M[i][j] - (1 if i == j else 0) for j in range(10)] for i in range(10)]
            M_plus_I = [[M[i][j] + (1 if i == j else 0) for j in range(10)] for i in range(10)]
            basis_minus = rational_nullspace(M_minus_I)
            basis_plus = rational_nullspace(M_plus_I)
            sig_minus = lagrange_signature_of_subspace(basis_minus, C10)
            sig_plus = lagrange_signature_of_subspace(basis_plus, C10)
            # Check Jordan block at +1 or -1 if parabolic
            rk_m1 = 10 - sig_minus["dim"]
            rk_m2 = mat_rank_rational(int_mat_mul_10(M_minus_I, M_minus_I))
            rk_p1 = 10 - sig_plus["dim"]
            rk_p2 = mat_rank_rational(int_mat_mul_10(M_plus_I, M_plus_I))

            if ord_M is not None:
                total_elliptic += 1
            else:
                total_parabolic += 1
            fixes_sp_or_null = (
                sig_minus["contains_spacelike"]
                or sig_minus["contains_null"]
                or sig_plus["contains_spacelike"]
                or sig_plus["contains_null"]
            )
            if fixes_sp_or_null:
                total_fixes_spacelike_or_null += 1
            if sig_minus["contains_spacelike"]:
                total_fixes_spacelike_in_ker_minus += 1
            if sig_minus["contains_null"]:
                total_fixes_null_in_ker_minus += 1
            if sig_minus["contains_timelike"]:
                total_fixes_timelike_in_ker_minus += 1
            if sig_plus["contains_spacelike"]:
                total_fixes_spacelike_in_ker_plus += 1

            vkey = (
                ord_M,
                (sig_minus["dim"], sig_minus["n_pos"], sig_minus["n_zero"], sig_minus["n_neg"], sig_minus["label"]),
                (sig_plus["dim"], sig_plus["n_pos"], sig_plus["n_zero"], sig_plus["n_neg"], sig_plus["label"]),
                rk_m1 - rk_m2,
                rk_p1 - rk_p2,
            )
            sub_variants[vkey].append((pname, w, sig_minus, sig_plus))

        variant_list = []
        for vkey, vitems in sorted(sub_variants.items(), key=lambda kv: -len(kv[1])):
            ord_M, _, _, j_m, j_p = vkey
            ex_pname, ex_w, sig_m, sig_p = vitems[0]
            so_ex = word_so32_order(ex_w, so_ctx)
            cnt_by_part = Counter(x[0] for x in vitems)
            variant_list.append({
                "count": len(vitems),
                "count_by_partition": dict(cnt_by_part),
                "is_finite_order": ord_M is not None,
                "exact_order_in_W_E10": ord_M if ord_M is not None else "infinite_parabolic",
                "jordan_rank_drop_M_minus_I_sq": j_m,
                "jordan_rank_drop_M_plus_I_sq": j_p,
                "ker_M_minus_I": sig_m,
                "ker_M_plus_I": sig_p,
                "example_partition": ex_pname,
                "example_word_1based": [x + 1 for x in ex_w],
                "ord_Oplus10_2": so_ex["ord_Oplus10_2"],
                "ord_SO32": so_ex["ord_SO32"],
            })

        class_summary.append({
            "total_count": len(items),
            "count_by_partition": dict(Counter(x[0] for x in items)),
            "charpoly": cp,
            "cyclotomic_exponents": {f"Phi_{k}": v for k, v in sorted(facs.items())},
            "cyclotomic_lcm": lcm_ord,
            "sub_variants_by_order_and_signature": variant_list,
        })

    n_tot = len(all_records)
    print(
        f"  [Part 2 Summary ({time.perf_counter()-t_part2:.2f}s)] total_irred={n_tot}, distinct_cp={len(class_summary)}, "
        f"elliptic={total_elliptic}, parabolic={total_parabolic}, "
        f"ker(M-I)[timelike={total_fixes_timelike_in_ker_minus}, null={total_fixes_null_in_ker_minus}, spacelike={total_fixes_spacelike_in_ker_minus}], "
        f"ker(M+I)[spacelike={total_fixes_spacelike_in_ker_plus}], "
        f"fixes_sp_or_null={total_fixes_spacelike_or_null}/{n_tot}",
        flush=True,
    )
    for idx, cls in enumerate(class_summary):
        for sv in cls["sub_variants_by_order_and_signature"]:
            print(
                f"    cp#{idx+1:2d} (n={sv['count']:3d}, {sv['count_by_partition']}): "
                f"cyc={cls['cyclotomic_exponents']}, ord={sv['exact_order_in_W_E10']}, "
                f"ker(M-I)=({sv['ker_M_minus_I']['n_pos']}+,{sv['ker_M_minus_I']['n_zero']}0,{sv['ker_M_minus_I']['n_neg']}-:{sv['ker_M_minus_I']['label']}), "
                f"ker(M+I)=({sv['ker_M_plus_I']['n_pos']}+,{sv['ker_M_plus_I']['n_zero']}0,{sv['ker_M_plus_I']['n_neg']}-:{sv['ker_M_plus_I']['label']}), "
                f"O+={sv['ord_Oplus10_2']}, SO32={sv['ord_SO32']}",
                flush=True,
            )

    return {
        "elapsed_sec": round(time.perf_counter() - t_part2, 3),
        "total_irreducible_words_collected": n_tot,
        "partition_collection": {
            "partition_3_2_1x8": {k: v for k, v in res_32.items() if k not in ("words_and_cps", "cp_counts")},
            "partition_2_2_2_1x7": {k: v for k, v in res_222.items() if k not in ("words_and_cps", "cp_counts")},
        },
        "distinct_charpolys_count": len(class_summary),
        "global_tallies": {
            "total_words": n_tot,
            "hyperbolic_hits": 0,
            "elliptic_finite_order_count": total_elliptic,
            "parabolic_infinite_order_count": total_parabolic,
            "ker_M_minus_I_has_timelike": total_fixes_timelike_in_ker_minus,
            "ker_M_minus_I_has_null": total_fixes_null_in_ker_minus,
            "ker_M_minus_I_has_spacelike": total_fixes_spacelike_in_ker_minus,
            "ker_M_plus_I_has_spacelike": total_fixes_spacelike_in_ker_plus,
            "fixes_nonzero_spacelike_or_null_in_ker_pm1": total_fixes_spacelike_or_null,
        },
        "charpoly_classes": class_summary,
    }


def main():
    t0 = time.perf_counter()
    os.makedirs("<local-path>", exist_ok=True)
    C10 = stack.C10
    nbrs = build_sparse_nbrs(C10)
    Cinv, det = invert_matrix_exact(C10)
    assert det == F(-1)
    v_in = [sum(int(-Cinv[r][c]) for c in range(10)) for r in range(10)]

    cp_w10 = charpoly_o91_fast(word_matrix_fast(list(range(10)), nbrs), False)
    mu_lehmer, _ = exact_spectral_radius_from_cp(cp_w10)
    rate_lehmer = math.log(mu_lehmer) / 10.0

    so_ctx = build_so32_homomorphism_ctx()

    print("[Run 1568] Part 1: Breaking |w|=19 Odd Salem Wall (|w|=19 targeted, 21, 23, 25, 29, 35, 51)...", flush=True)
    part1 = run_part1(rate_lehmer, nbrs, C10, v_in, so_ctx)

    print("\n[Run 1568] Part 2: Irreducible |w|=13 Words in (3,2,1^8) and (2,2,2,1^7)...", flush=True)
    part2 = run_part2(nbrs, C10, v_in, so_ctx)

    elapsed = round(time.perf_counter() - t0, 3)
    results = {
        "meta": {
            "run": 1568,
            "date": "2026-11-28",
            "elapsed_sec": elapsed,
            "python_version": sys.version.split()[0],
        },
        "part1_odd_salem_wall_break": part1,
        "part2_len13_irreducible_obstruction": part2,
    }
    out_path = "<local-path>"
    with open(out_path, "w") as f:
        json.dump(results, f, indent=2)
    print(f"\n[Run 1568] Finished in {elapsed}s -> {out_path}", flush=True)


if __name__ == "__main__":
    main()

"""Run 1572 (Wave 20D):
Part 1: Structural Proof / Mechanism of the |w| = 13 Irreducible 4-Class Obstruction:
  - Fresh sample of >= 520 irreducible |w| = 13 words (>= 260 in (3,2,1^8) and >= 260 in (2,2,2,1^7))
  - Exact primitive -1-eigenvector v_- in ker(M + I) and its Lorentzian norm (v_-, v_-)
  - When (v_-, v_-) = 2, exact Coxeter root descent u(v_-) = alpha_i -> inspect u*w*u^{-1} and s_i*u*w*u^{-1}
  - Exact Coxeter chamber descent on ker(M - I) (v_+ timelike / v_0 null -> D_0) -> exact 9-node parabolic W_J and true shortened length
  - Norm (v_-, v_-) for all 11 odd hyperbolic classes from Run 1568 (including cmin=15, mu=1.280638) and sample even words
  - Exhaustive 9-reflection reduction and 9-root Gram signature census for ALL words in (3, 2, 1^8)

Part 2: Orthochronous sign_pair = +1 Proof, 100,000 Targeted Odd Word Hunt, & Exhaustive deg <= 8 Salem Minimum:
  - Verify s_i(v_in) in int(C^+) for all 10 generators (W(E_{10}) subset O^+(9, 1) => sign_pair = +1 always)
  - Screen 100,000 targeted odd words across s_i * W_{10}^k, s_i * w_{even} (all 4 even cores), rare flat odd partitions, and long walks (|w| = 31..81)
  - Exhaustive exact integer R(y) + Sturm root-count search over ALL degree <= 8 palindromic monic integer polynomials with 1 < mu <= 1.41 (verifying 1.280638156268 is the exact minimum)

Clean crystal only. Pure Python 3.9 stdlib only. Zero long dashes.
"""
import itertools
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
from sims.run1549.run import find_smallest_positive_root_exact_80bit
from sims.run1552.run import invert_matrix_exact, poly_div_linear
from sims.run1555.run import (
    build_sparse_nbrs,
    cyclo_reduce_palindromic,
    random_reduced_word_all10,
    verify_odd_parity_charpoly,
)
from sims.run1560.run import (
    build_cyclotomics_upto_60,
    charpoly_o91_fast,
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
from sims.run1568.run import (
    exact_order_if_finite,
    fast_approx_mu_from_cp,
    int_mat_mul_10,
    lagrange_signature_of_subspace,
    rational_nullspace,
)


# ---------------------------------------------------------------------------
# Exact integer & rational helpers for Lorentzian vectors and Coxeter descent
# ---------------------------------------------------------------------------

def form10_int(u, v, C10):
    """Exact integer bilinear form u^T C10 v."""
    acc = 0
    for i in range(10):
        ui = u[i]
        if ui:
            ci = C10[i]
            s = 0
            for j in range(10):
                if v[j]:
                    s += ci[j] * v[j]
            acc += ui * s
    return acc


def mat_vec_mul_10(M, v):
    return [sum(M[i][j] * v[j] for j in range(10)) for i in range(10)]


def primitive_int_vec_from_rational(vec_f):
    """Scale rational vector to primitive integer vector (gcd = 1)."""
    lcm_d = 1
    for x in vec_f:
        d = x.denominator
        lcm_d = (lcm_d * d) // math.gcd(lcm_d, d)
    ints = [int(x * lcm_d) for x in vec_f]
    g = 0
    for z in ints:
        g = math.gcd(g, abs(z))
    if g > 1:
        ints = [z // g for z in ints]
    return ints


def find_timelike_or_null_in_ker(basis_f, C10):
    """Given rational basis of ker(M - I), find a primitive integer vector v with
    (v, v) < 0 (if indefinite/timelike) or (v, v) == 0 (if null).
    """
    d = len(basis_f)
    if d == 0:
        return None, None
    if d == 1:
        v = primitive_int_vec_from_rational(basis_f[0])
        return v, form10_int(v, v, C10)
    # Orthogonalize basis rationally with respect to C10 to pick negative-norm or null vector
    ortho = []
    norms = []
    for b in basis_f:
        w = list(b)
        for o, oo in zip(ortho, norms):
            if oo != 0:
                num = sum(F(w[i]) * C10[i][j] * o[j] for i in range(10) for j in range(10))
                fac = num / oo
                w = [w[k] - fac * o[k] for k in range(10)]
        nw = sum(F(w[i]) * C10[i][j] * w[j] for i in range(10) for j in range(10))
        if any(x != 0 for x in w):
            ortho.append(w)
            norms.append(nw)
    # Prefer strictly timelike (nw < 0), else null (nw == 0)
    for w, nw in zip(ortho, norms):
        if nw < 0:
            v = primitive_int_vec_from_rational(w)
            return v, form10_int(v, v, C10)
    for w, nw in zip(ortho, norms):
        if nw == 0:
            v = primitive_int_vec_from_rational(w)
            return v, form10_int(v, v, C10)
    v = primitive_int_vec_from_rational(ortho[0])
    return v, form10_int(v, v, C10)


def coxeter_root_descent(v_root, nbrs):
    """Given v_root in Z^{10} with (v_root, v_root) == 2, normalize sign so all entries >= 0,
    then descend by greedy simple reflections s_i whenever (v, alpha_i) > 0 until reaching
    a simple root alpha_i. Returns (u_list, simple_idx, normalized_start_v).
    Here U = word_matrix_fast(u_list, nbrs) satisfies U * normalized_start_v == alpha_{simple_idx}.
    """
    v = list(v_root)
    if all(x <= 0 for x in v):
        v = [-x for x in v]
    assert all(x >= 0 for x in v) and any(x > 0 for x in v), f"Root has mixed signs: {v_root}"
    v_start = list(v)
    u = []
    for _ in range(500):
        # Check if simple root
        nz = [k for k in range(10) if v[k] != 0]
        if len(nz) == 1 and v[nz[0]] == 1:
            return u, nz[0], v_start
        # Find smallest i with (v, alpha_i) > 0
        chosen = -1
        for i in range(10):
            pair_i = 2 * v[i] - sum(v[j] for j in nbrs[i])
            if pair_i > 0:
                chosen = i
                v[i] -= pair_i
                u.append(i)
                break
        assert chosen != -1, f"Root descent stuck at {v}"
    raise RuntimeError("Exceeded max steps in coxeter_root_descent")


def coxeter_chamber_descent(v_vec, nbrs, C10, v_in):
    """Given v_vec in Z^{10} with (v_vec, v_vec) <= 0 (timelike or null), orient sign so
    (v, v_in) < 0 (future lightcone C^+), then apply s_j whenever (v, alpha_j) > 0 until
    (v^*, alpha_j) <= 0 for all j (fundamental chamber D_0).
    Returns (u_list, v_star, v_start, zero_wall_indices_J).
    """
    v = list(v_vec)
    ip_in = form10_int(v, v_in, C10)
    assert ip_in != 0, "Timelike/null vector orthogonal to v_in!"
    if ip_in > 0:
        v = [-x for x in v]
    v_start = list(v)
    u = []
    for _ in range(500):
        chosen = -1
        for j in range(10):
            pair_j = 2 * v[j] - sum(v[k] for k in nbrs[j])
            if pair_j > 0:
                chosen = j
                v[j] -= pair_j
                u.append(j)
                break
        if chosen == -1:
            J = [j for j in range(10) if (2 * v[j] - sum(v[k] for k in nbrs[j])) == 0]
            return u, v, v_start, J
    raise RuntimeError("Exceeded max steps in coxeter_chamber_descent")


def subgraph_label(J):
    """Identify induced subgraph type of J subset {0..9} in E_{10}."""
    Jset = set(J)
    if Jset == set(range(9)):
        return "E_9 (missing 10)"
    if Jset == (set(range(10)) - {8}):
        return "E_8 x A_1 (missing 9)"
    if Jset == (set(range(10)) - {7}):
        return "E_7 x A_2 (missing 8)"
    if Jset == set(range(8)):
        return "E_8 (missing 9,10)"
    return "nodes_" + "_".join(str(x + 1) for x in sorted(J))


# ---------------------------------------------------------------------------
# Part 1: |w| = 13 Irreducible Obstruction + (v_-, v_-) + Parabolic Descent + (3,2,1^8) Proof
# ---------------------------------------------------------------------------

def collect_irreducible_len13_fast(pname, make_cnts_fn, target_count, nbrs, C10, v_in, rng):
    """Collect >= target_count distinct genuinely irreducible minimal-length-13 words."""
    t0 = time.perf_counter()
    sampled = 0
    sl13 = 0
    cyc13 = 0
    irred_words = []
    seen_words = set()
    cp_counts = Counter()

    while len(irred_words) < target_count and sampled < 65000:
        sampled += 1
        cnts = make_cnts_fn(rng)
        w = random_word_partition(cnts, rng)
        tw = tuple(w)
        if tw in seen_words:
            continue
        sl = shortlex_reduce_word(w, nbrs, v_in)
        if len(sl) != 13:
            continue
        sl13 += 1
        cyc_ok = True
        for s in range(1, 13):
            if len(shortlex_reduce_word(w[s:] + w[:s], nbrs, v_in)) < 13:
                cyc_ok = False
                break
        if not cyc_ok:
            continue
        cyc13 += 1
        rm = iterated_cyclic_min(w, nbrs, C10, v_in, max_states=220, braid_trials=220, rng=rng)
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
            irred_words.append((w_min, w, tuple(cp)))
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
    }


def reduce_3218_to_9_roots(w, nbrs, C10):
    """Explicitly reduce ANY word w in (3, 2, 1^8) to a product of 9 reflections
    s_{r_9} ... s_{r_1} conjugate to M_w, returning (9_roots_list, root_word_len).
    Verify that the 9-reflection product has the exact same charpoly as w.
    """
    cnts = Counter(w)
    b = [g for g, c in cnts.items() if c == 2][0]
    a = [g for g, c in cnts.items() if c == 3][0]
    # Cyclic shift so b is at position 0
    idx0 = w.index(b)
    wc = w[idx0:] + w[:idx0]
    idx1 = wc.index(b, 1)
    u = wc[1:idx1]
    v = wc[idx1 + 1:]

    def ref_vec(g_root, target):
        ip = form10_int(g_root, target, C10)
        return [target[k] - ip * g_root[k] for k in range(10)]

    def unit(g):
        return [1 if k == g else 0 for k in range(10)]

    # Eliminate b: conjugate u by s_b
    alpha_b = unit(b)
    roots_11 = [ref_vec(alpha_b, unit(x)) for x in u] + [unit(y) for y in v]
    # Now eliminate 2 of the 3 copies of a (either in u-part or v-part)
    # Count how many copies of a are in u vs v
    u_a_pos = [idx for idx, x in enumerate(u) if x == a]
    v_a_pos = [len(u) + idx for idx, x in enumerate(v) if x == a]
    if len(u_a_pos) >= 2:
        p1, p2 = u_a_pos[0], u_a_pos[1]
    else:
        assert len(v_a_pos) >= 2
        p1, p2 = v_a_pos[0], v_a_pos[1]
    ra = roots_11[p1]
    assert roots_11[p2] == ra
    roots_9 = []
    for idx, r in enumerate(roots_11):
        if idx == p1 or idx == p2:
            continue
        if p1 < idx < p2:
            roots_9.append(ref_vec(ra, r))
        else:
            roots_9.append(r)
    assert len(roots_9) == 9
    return roots_9


def gram_signature_int(roots, C10):
    """Exact signature (n_pos, n_zero, n_neg) of Gram matrix G[i][j] = (roots[i], roots[j])."""
    basis_f = [[F(x) for x in r] for r in roots]
    # Compute Gram matrix directly
    d = len(roots)
    G = [[F(form10_int(roots[a], roots[b], C10)) for b in range(d)] for a in range(d)]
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
                    break
                i, j = found_off
                for c in range(d):
                    G[i][c] += G[j][c]
                for r in range(d):
                    G[r][i] += G[r][j]
                if i != k:
                    G[k], G[i] = G[i], G[k]
                    for r in range(d):
                        G[r][k], G[r][i] = G[r][i], G[r][k]
        piv = G[k][k]
        for j in range(k + 1, d):
            if G[k][j] != 0:
                fac = G[k][j] / piv
                for r in range(k, d):
                    G[r][j] -= fac * G[r][k]
                for c in range(k, d):
                    G[j][c] -= fac * G[k][c]
                G[k][j] = F(0)
                G[j][k] = F(0)
    n_pos = sum(1 for k in range(d) if G[k][k] > 0)
    n_zero = sum(1 for k in range(d) if G[k][k] == 0)
    n_neg = sum(1 for k in range(d) if G[k][k] < 0)
    return (n_pos, n_zero, n_neg)


def exhaustive_3218_gram_census(C10, nbrs):
    """Exhaustively enumerate ALL 9-root sets {r_1, ..., r_9} reachable via the
    9-reflection reduction of ANY word in (3, 2, 1^8), and compute their exact
    9 x 9 Gram matrix signatures (n_pos, n_zero, n_neg).
    """
    t0 = time.perf_counter()
    units = [[1 if k == i else 0 for k in range(10)] for i in range(10)]

    def ref_vec(g_root, target):
        ip = form10_int(g_root, target, C10)
        return tuple(target[k] - ip * g_root[k] for k in range(10))

    seen_sets = set()
    sig_counts = Counter()
    total_configs = 0
    neg_examples = []

    for b in range(10):
        alpha_b = units[b]
        for a in range(10):
            if a == b:
                continue
            alpha_a = units[a]
            sb_alpha_a = ref_vec(alpha_b, alpha_a)
            S8 = [x for x in range(10) if x != a and x != b]
            # Nodes in S8 unaffected by b and a always stay unit(x)
            # Only neighbors of a or b can change
            active = [x for x in S8 if C10[x][a] == -1 or C10[x][b] == -1]
            inactive_roots = tuple(tuple(units[x]) for x in S8 if x not in active)

            # k = number of copies of a in u (between the two b's): k in {0, 1, 2, 3}
            for k_in_u in (0, 1, 2, 3):
                # Remaining single copy of a is in u if k_in_u in (1, 3), else in v (k_in_u in (0, 2))
                ra_single = sb_alpha_a if k_in_u in (1, 3) else tuple(alpha_a)
                # The paired copies of a are in u (using sb_alpha_a) if k_in_u >= 2, else in v (using alpha_a)
                pair_in_u = (k_in_u >= 2)

                # For each active node x:
                # 1. Is x in u (in_u in {0, 1})?
                # 2. If x is on the same side as the paired a's, is x bracketed by the paired a's?
                choices_per_active = []
                for x in active:
                    ux = tuple(units[x])
                    sb_ux = ref_vec(alpha_b, ux)
                    opts = set()
                    # Case x not in u -> root starts as ux
                    if not pair_in_u:
                        opts.add(ux)
                        opts.add(ref_vec(alpha_a, ux))
                    else:
                        opts.add(ux)
                    # Case x in u -> root starts as sb_ux
                    if pair_in_u:
                        opts.add(sb_ux)
                        opts.add(ref_vec(sb_alpha_a, sb_ux))
                    else:
                        opts.add(sb_ux)
                    choices_per_active.append(sorted(opts))

                for prod in itertools.product(*choices_per_active):
                    total_configs += 1
                    rset = tuple(sorted((ra_single,) + inactive_roots + prod))
                    if rset in seen_sets:
                        continue
                    seen_sets.add(rset)
                    sig = gram_signature_int(rset, C10)
                    sig_counts[sig] += 1
                    if sig[2] > 0 and len(neg_examples) < 5:
                        neg_examples.append({"a": a + 1, "b": b + 1, "k_in_u": k_in_u, "sig": sig})

    dt = round(time.perf_counter() - t0, 3)
    return {
        "elapsed_sec": dt,
        "total_local_configs_scanned": total_configs,
        "distinct_9root_sets": len(seen_sets),
        "gram_signature_counts": {f"({k[0]}+,{k[1]}0,{k[2]}-)": v for k, v in sorted(sig_counts.items())},
        "any_negative_eigenvalue_in_gram": any(k[2] > 0 for k in sig_counts),
        "neg_examples": neg_examples,
    }


def run_part1(nbrs, C10, v_in, so_ctx):
    t_part1 = time.perf_counter()
    rng = random.Random(157201)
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

    res_32 = collect_irreducible_len13_fast("(3, 2, 1^8)", make_32, 260, nbrs, C10, v_in, rng)
    res_222 = collect_irreducible_len13_fast("(2, 2, 2, 1^7)", make_222, 260, nbrs, C10, v_in, rng)

    all_records = []
    partition_hops = Counter()
    for pname, res_p in (("(3, 2, 1^8)", res_32), ("(2, 2, 2, 1^7)", res_222)):
        for w_min, w_orig, cp_t in res_p["words_and_cps"]:
            part_min = tuple(sorted(Counter(w_min).values(), reverse=True))
            partition_hops[(pname, part_min)] += 1
            all_records.append((pname, w_min, w_orig, cp_t))

    # Analyze EVERY SINGLE ONE of the 520+ words:
    # (a) v_- in ker(M + I) and exact norm (v_-, v_-)
    # (b) When (v_-, v_-) == 2: Coxeter root descent u(v_-) = alpha_i -> w_conj, w' = s_i * w_conj
    # (c) Coxeter chamber descent on ker(M - I) (v_+ or v_0 -> D_0) -> parabolic W_J and len(w_parab)
    # (d) Verify 9-reflection reduction on ALL (3, 2, 1^8) words (using w_orig!)
    norm_minus_hist = Counter()
    root_node_hist = Counter()
    w_conj_len_hist = Counter()
    w_prime_len_hist = Counter()
    w_prime_in_E10_minus_i = 0
    w_prime_support_size_hist = Counter()

    parab_J_hist = Counter()
    parab_len_hist = Counter()
    parab_shortened_count = 0
    parab_support_strictly_inside_J = 0

    by_cp = defaultdict(list)
    class_details = defaultdict(lambda: {
        "count": 0,
        "by_part": Counter(),
        "norm_minus": Counter(),
        "root_nodes": Counter(),
        "w_conj_lens": Counter(),
        "w_prime_lens": Counter(),
        "w_prime_in_E10_minus_i": 0,
        "parab_J": Counter(),
        "parab_lens": Counter(),
        "parab_examples": [],
        "root_examples": [],
    })

    for pname, w, w_orig, cp_t in all_records:
        M = word_matrix_fast(w, nbrs)
        cp = list(cp_t)
        by_cp[cp_t].append((pname, w))
        cd = class_details[cp_t]
        cd["count"] += 1
        cd["by_part"][pname] += 1

        # Verify 9-reflection reduction on (3, 2, 1^8) original word
        if pname == "(3, 2, 1^8)":
            roots_9 = reduce_3218_to_9_roots(w_orig, nbrs, C10)
            sig_g = gram_signature_int(roots_9, C10)
            assert sig_g[2] == 0, f"Negative gram eigenvalue in (3,2,1^8): {sig_g}"

        # 1. ker(M + I) -> v_- and (v_-, v_-)
        M_plus_I = [[M[i][j] + (1 if i == j else 0) for j in range(10)] for i in range(10)]
        basis_plus = rational_nullspace(M_plus_I)
        assert len(basis_plus) == 1, f"Expected 1D ker(M+I), got {len(basis_plus)}"
        v_minus = primitive_int_vec_from_rational(basis_plus[0])
        nrm_minus = form10_int(v_minus, v_minus, C10)
        norm_minus_hist[nrm_minus] += 1
        cd["norm_minus"][nrm_minus] += 1

        if nrm_minus == 2:
            u_m, i_root, v_start = coxeter_root_descent(v_minus, nbrs)
            root_node_hist[i_root + 1] += 1
            cd["root_nodes"][i_root + 1] += 1

            # U M U^{-1} corresponds to word: reversed(u_m) + w + u_m
            w_conj_raw = list(reversed(u_m)) + w + u_m
            w_conj = shortlex_reduce_word(w_conj_raw, nbrs, v_in)
            w_prime = shortlex_reduce_word(w_conj + [i_root], nbrs, v_in)
            # Verify M'(alpha_i) == alpha_i and det(M') == +1
            M_conj = word_matrix_fast(w_conj, nbrs)
            alpha_i = [1 if k == i_root else 0 for k in range(10)]
            assert mat_vec_mul_10(M_conj, alpha_i) == [-x for x in alpha_i]
            M_prime = word_matrix_fast(w_prime, nbrs)
            assert mat_vec_mul_10(M_prime, alpha_i) == alpha_i
            assert len(w_prime) % 2 == 0

            w_conj_len_hist[len(w_conj)] += 1
            w_prime_len_hist[len(w_prime)] += 1
            cd["w_conj_lens"][len(w_conj)] += 1
            cd["w_prime_lens"][len(w_prime)] += 1
            supp_wp = set(w_prime)
            w_prime_support_size_hist[len(supp_wp)] += 1
            in_sub = (i_root not in supp_wp)
            if in_sub:
                w_prime_in_E10_minus_i += 1
                cd["w_prime_in_E10_minus_i"] += 1
            if len(cd["root_examples"]) < 2:
                cd["root_examples"].append({
                    "orig_w_1based": [x + 1 for x in w],
                    "v_minus": v_start,
                    "descent_u_1based": [x + 1 for x in u_m],
                    "simple_root_1based": i_root + 1,
                    "w_conj_1based": [x + 1 for x in w_conj],
                    "w_prime_1based": [x + 1 for x in w_prime],
                    "w_prime_in_E10_minus_i": in_sub,
                })

        # 2. ker(M - I) -> Coxeter chamber descent into D_0
        M_minus_I = [[M[i][j] - (1 if i == j else 0) for j in range(10)] for i in range(10)]
        basis_minus = rational_nullspace(M_minus_I)
        v_pos, nrm_pos = find_timelike_or_null_in_ker(basis_minus, C10)
        assert nrm_pos <= 0
        u_0, v_star, v_pos_start, J = coxeter_chamber_descent(v_pos, nbrs, C10, v_in)
        w_parab = shortlex_reduce_word(list(reversed(u_0)) + w + u_0, nbrs, v_in)
        M_parab = word_matrix_fast(w_parab, nbrs)
        assert mat_vec_mul_10(M_parab, v_star) == v_star

        J_lbl = subgraph_label(J)
        parab_J_hist[J_lbl] += 1
        parab_len_hist[len(w_parab)] += 1
        if len(w_parab) < 13:
            parab_shortened_count += 1
        if set(w_parab).issubset(set(J)):
            parab_support_strictly_inside_J += 1
        cd["parab_J"][J_lbl] += 1
        cd["parab_lens"][len(w_parab)] += 1
        if len(cd["parab_examples"]) < 2:
            cd["parab_examples"].append({
                "orig_w_1based": [x + 1 for x in w],
                "v_ker_minus_I": v_pos_start,
                "v_ker_norm": nrm_pos,
                "descent_u0_1based": [x + 1 for x in u_0],
                "v_star_in_D0": v_star,
                "parabolic_J_1based": [x + 1 for x in J],
                "parabolic_type": J_lbl,
                "w_parab_1based": [x + 1 for x in w_parab],
                "w_parab_len": len(w_parab),
            })

    # Build clean summary per charpoly class
    classes_out = []
    for cp_t, items in sorted(by_cp.items(), key=lambda kv: -len(kv[1])):
        cp = list(cp_t)
        facs, rem = factor_cyclotomic_complete(cp, phis)
        assert rem == [1]
        cd = class_details[cp_t]
        classes_out.append({
            "count": cd["count"],
            "count_by_partition": dict(cd["by_part"]),
            "charpoly": cp,
            "cyclotomic": {f"Phi_{k}": v for k, v in sorted(facs.items())},
            "v_minus_norms": dict(sorted(cd["norm_minus"].items())),
            "root_nodes_alpha_i": dict(sorted(cd["root_nodes"].items())),
            "w_conj_lengths": dict(sorted(cd["w_conj_lens"].items())),
            "w_prime_lengths": dict(sorted(cd["w_prime_lens"].items())),
            "w_prime_in_E10_minus_i_count": cd["w_prime_in_E10_minus_i"],
            "parabolic_subgroups_J": dict(sorted(cd["parab_J"].items())),
            "w_parab_lengths": dict(sorted(cd["parab_lens"].items())),
            "root_examples": cd["root_examples"],
            "parabolic_examples": cd["parab_examples"],
        })

    # Part 1(c): Check (v_-, v_-) for ALL 11 odd hyperbolic charpolys from Run 1568 + sample even words!
    odd_hyp_witnesses = [
        ("cmin15_mu1.280638", [3, 1, 6, 7, 6, 5, 4, 2, 10, 9, 8, 7, 6, 5, 4]),
        ("cmin19_mu1.360000", [1, 2, 5, 4, 2, 3, 1, 7, 6, 5, 4, 3, 8, 7, 9, 8, 7, 6, 10]),
        ("cmin21_deg6_Phi6_mu1.401268", [4, 3, 6, 5, 7, 6, 5, 4, 2, 3, 1, 4, 3, 5, 4, 2, 6, 5, 8, 9, 10]),
        ("cmin21_deg6_Phi3_mu1.401268", [4, 6, 5, 4, 2, 3, 1, 4, 3, 5, 4, 2, 6, 5, 4, 3, 1, 7, 9, 8, 10]),
        ("cmin21_deg8_mu1.425005", [5, 4, 2, 3, 1, 4, 3, 8, 7, 6, 5, 4, 2, 3, 4, 9, 8, 7, 6, 10, 9]),
        ("cmin23_deg8_mu1.457987", [4, 2, 3, 1, 5, 4, 2, 3, 4, 8, 7, 6, 5, 4, 9, 8, 7, 6, 5, 4, 2, 3, 10]),
        ("cmin25_deg6_Phi4_mu1.506136", [3, 4, 5, 4, 2, 3, 6, 5, 4, 7, 6, 5, 4, 2, 3, 10, 9, 8, 7, 6, 5, 4, 2, 3, 1]),
        ("cmin25_deg6_Phi3_mu1.506136", [1, 4, 3, 5, 4, 6, 5, 4, 2, 3, 7, 6, 5, 4, 3, 9, 8, 7, 6, 5, 4, 2, 10, 9, 8]),
        ("cmin25_deg6_Phi6_mu1.506136", [2, 3, 1, 5, 4, 2, 3, 7, 6, 5, 4, 2, 3, 1, 4, 3, 5, 8, 7, 6, 5, 4, 10, 9, 8]),
        ("cmin25_deg8_mu1.523060", [5, 6, 5, 4, 2, 3, 1, 7, 6, 5, 4, 2, 3, 8, 7, 6, 5, 4, 2, 3, 1, 10, 9, 8, 7]),
        ("cmin29_deg6_Phi1sq_mu1.582347", [1, 4, 3, 5, 4, 2, 3, 1, 7, 8, 7, 6, 5, 4, 2, 3, 1, 4, 3, 5, 10, 9, 8, 7, 6, 5, 4, 2, 3]),
    ]
    odd_hyp_vminus_audit = []
    for tag, w1 in odd_hyp_witnesses:
        w0 = [x - 1 for x in w1]
        M = word_matrix_fast(w0, nbrs)
        M_plus_I = [[M[i][j] + (1 if i == j else 0) for j in range(10)] for i in range(10)]
        bp = rational_nullspace(M_plus_I)
        vm = primitive_int_vec_from_rational(bp[0]) if bp else None
        nm = form10_int(vm, vm, C10) if vm is not None else None
        M_minus_I = [[M[i][j] - (1 if i == j else 0) for j in range(10)] for i in range(10)]
        bm = rational_nullspace(M_minus_I)
        vp = primitive_int_vec_from_rational(bm[0]) if len(bm) == 1 else None
        np_val = form10_int(vp, vp, C10) if vp is not None else None
        odd_hyp_vminus_audit.append({
            "tag": tag,
            "dim_ker_M_plus_I": len(bp),
            "v_minus": vm,
            "norm_v_minus": nm,
            "dim_ker_M_minus_I": len(bm),
            "v_plus_if_1d": vp,
            "norm_v_plus_if_1d": np_val,
        })

    # Sample even-length words (|w| = 10, 12, 14) with ker(M + I) != 0
    even_ker_plus_audit = []
    for L_ev in (10, 12, 14):
        found_ev = 0
        for _ in range(3000):
            we = random_reduced_word_all10(L_ev, rng)
            Me = word_matrix_fast(we, nbrs)
            MpI = [[Me[i][j] + (1 if i == j else 0) for j in range(10)] for i in range(10)]
            bp = rational_nullspace(MpI)
            if bp:
                found_ev += 1
                if len(even_ker_plus_audit) < 12:
                    hyp, cp = is_hyperbolic_o91_exact(Me, False)
                    vm = primitive_int_vec_from_rational(bp[0]) if len(bp) == 1 else None
                    even_ker_plus_audit.append({
                        "len": L_ev,
                        "is_hyperbolic": hyp,
                        "dim_ker_M_plus_I": len(bp),
                        "norm_first_vec": form10_int(primitive_int_vec_from_rational(bp[0]), primitive_int_vec_from_rational(bp[0]), C10),
                        "sig_ker_M_plus_I": lagrange_signature_of_subspace(bp, C10)["label"],
                    })

    # Exhaustive (3, 2, 1^8) 9-root Gram signature census
    gram_census_3218 = exhaustive_3218_gram_census(C10, nbrs)

    n_tot = len(all_records)
    print(
        f"  [Part 1 Summary ({time.perf_counter()-t_part1:.2f}s)] total_irred={n_tot}, "
        f"distinct_cp={len(classes_out)}, norm(v_-)={dict(norm_minus_hist)}, "
        f"w_prime_in_E10_minus_i={w_prime_in_E10_minus_i}/{n_tot}, "
        f"parab_shortened={parab_shortened_count}/{n_tot}, parab_lens={dict(parab_len_hist)}",
        flush=True,
    )
    print(
        f"  [Part 1 (3,2,1^8) Exhaustive 9-Root Gram] sets={gram_census_3218['distinct_9root_sets']}, "
        f"sigs={gram_census_3218['gram_signature_counts']}, any_neg={gram_census_3218['any_negative_eigenvalue_in_gram']}",
        flush=True,
    )
    for rec in odd_hyp_vminus_audit:
        print(
            f"    odd_hyp {rec['tag']:30s}: norm(v_-)={rec['norm_v_minus']}, "
            f"dim_ker(M-I)={rec['dim_ker_M_minus_I']}, norm(v_+)={rec['norm_v_plus_if_1d']}",
            flush=True,
        )

    return {
        "elapsed_sec": round(time.perf_counter() - t_part1, 3),
        "total_irreducible_len13": n_tot,
        "collection": {
            "partition_3_2_1x8": {k: v for k, v in res_32.items() if k != "words_and_cps"},
            "partition_2_2_2_1x7": {k: v for k, v in res_222.items() if k != "words_and_cps"},
            "partition_hops_after_iterated_min": {f"{k[0]} -> {list(k[1])}": v for k, v in partition_hops.items()},
        },
        "distinct_charpolys_count": len(classes_out),
        "global_v_minus_norm_hist": dict(sorted(norm_minus_hist.items())),
        "global_root_node_hist": dict(sorted(root_node_hist.items())),
        "global_w_conj_len_hist": dict(sorted(w_conj_len_hist.items())),
        "global_w_prime_len_hist": dict(sorted(w_prime_len_hist.items())),
        "global_w_prime_in_E10_minus_i": w_prime_in_E10_minus_i,
        "global_parabolic_J_hist": dict(sorted(parab_J_hist.items())),
        "global_parabolic_len_hist": dict(sorted(parab_len_hist.items())),
        "global_parabolic_shortened_below_13": parab_shortened_count,
        "global_parabolic_support_inside_J": parab_support_strictly_inside_J,
        "classes": classes_out,
        "odd_hyperbolic_v_minus_audit": odd_hyp_vminus_audit,
        "even_sample_ker_M_plus_I_audit": even_ker_plus_audit,
        "exhaustive_3218_gram_census": gram_census_3218,
    }


# ---------------------------------------------------------------------------
# Part 2: Orthochronous Theorem, 100k Targeted Odd Hunt, & Exhaustive deg <= 8 Salem Check
# ---------------------------------------------------------------------------

def poly_prim_part(p):
    """Divide integer polynomial by gcd of coefficients and make leading coeff positive."""
    while len(p) > 1 and p[0] == 0:
        p = p[1:]
    if p == [0]:
        return [0]
    g = 0
    for c in p:
        g = math.gcd(g, abs(c))
    if g > 1:
        p = [c // g for c in p]
    if p[0] < 0:
        p = [-c for c in p]
    return p


def poly_eval_rat(p, x_rat):
    val = F(0)
    for c in p:
        val = val * x_rat + c
    return val


def poly_deriv_int(p):
    d = len(p) - 1
    if d <= 0:
        return [0]
    return [p[k] * (d - k) for k in range(d)]


def poly_rem_rat_prim(a, b):
    """Exact polynomial remainder a mod b over Q, returned as primitive integer list."""
    r = [F(c) for c in a]
    db = len(b) - 1
    b_lead = F(b[0])
    while len(r) - 1 >= db and any(x != 0 for x in r):
        fac = r[0] / b_lead
        for j in range(db + 1):
            r[j] -= fac * b[j]
        while len(r) > 1 and r[0] == 0:
            r = r[1:]
    if all(x == 0 for x in r):
        return [0]
    # Clear denominators to integer primitive
    lcm_d = 1
    for x in r:
        lcm_d = (lcm_d * x.denominator) // math.gcd(lcm_d, x.denominator)
    ints = [int(x * lcm_d) for x in r]
    g = 0
    for c in ints:
        g = math.gcd(g, abs(c))
    if g > 1:
        ints = [c // g for c in ints]
    return ints


def poly_gcd_prim(a, b):
    p = poly_prim_part(a)
    q = poly_prim_part(b)
    while q != [0]:
        r = poly_rem_rat_prim(p, q)
        if r == [0]:
            return poly_prim_part(p if len(p) <= len(q) else q)
        p, q = q, poly_prim_part(r)
    return poly_prim_part(p)


def poly_div_exact_int(num, den):
    """Exact division of integer polynomial num by den."""
    if len(num) < len(den):
        return None
    rem = list(num)
    dd = len(den) - 1
    d0 = den[0]
    q = [0] * (len(rem) - dd)
    for i in range(len(rem) - dd):
        if rem[i] % d0 != 0:
            return None
        c = rem[i] // d0
        q[i] = c
        if c:
            for j in range(dd + 1):
                rem[i + j] -= c * den[j]
    if all(z == 0 for z in rem):
        return q
    return None


def sturm_distinct_roots_open(p_sf, lo, hi):
    """Number of distinct real roots of squarefree p_sf in (lo, hi), assuming p_sf(lo)!=0, p_sf(hi)!=0."""
    if len(p_sf) <= 1:
        return 0
    chain = [poly_prim_part(p_sf), poly_prim_part(poly_deriv_int(p_sf))]
    while len(chain[-1]) > 1:
        r = poly_rem_rat_prim(chain[-2], chain[-1])
        if r == [0]:
            break
        chain.append([-c for c in r])

    def var_count(x_rat):
        signs = []
        for poly in chain:
            v = poly_eval_rat(poly, x_rat)
            if v > 0:
                signs.append(1)
            elif v < 0:
                signs.append(-1)
        ch = 0
        for k in range(len(signs) - 1):
            if signs[k] != signs[k + 1]:
                ch += 1
        return ch

    return var_count(lo) - var_count(hi)


def count_roots_with_mult_open(p, lo, hi):
    """Exact number of real roots (with multiplicity) of integer polynomial p in (lo, hi),
    assuming p(lo) != 0 and p(hi) != 0.
    """
    p = poly_prim_part(p)
    if len(p) <= 1:
        return 0
    dp = poly_deriv_int(p)
    g = poly_gcd_prim(p, dp)
    if len(g) <= 1:
        return sturm_distinct_roots_open(p, lo, hi)
    p_sf = poly_div_exact_int(p, g)
    assert p_sf is not None
    return sturm_distinct_roots_open(p_sf, lo, hi) + count_roots_with_mult_open(g, lo, hi)


def chebyshev_R_to_palindromic_Q(R):
    """Convert descending R(y) = sum c_k y^{d-k} (deg d <= 4) to Q(x) = x^d R(x + x^{-1})."""
    d = len(R) - 1
    if d == 1:
        return [1, R[1], 1]
    if d == 2:
        c1, c2 = R[1], R[2]
        return [1, c1, c2 + 2, c1, 1]
    if d == 3:
        c1, c2, c3 = R[1], R[2], R[3]
        return [1, c1, c2 + 3, c3 + 2 * c1, c2 + 3, c1, 1]
    if d == 4:
        c1, c2, c3, c4 = R[1], R[2], R[3], R[4]
        return [1, c1, c2 + 4, c3 + 3 * c1, c4 + 2 * c2 + 6, c3 + 3 * c1, c2 + 4, c1, 1]
    raise ValueError(d)


def exhaustive_salem_deg_le_8(mu_cap_rat=F(141, 100)):
    """Exhaustively enumerate ALL monic palindromic integer polynomials Q(x) of degree <= 8
    (via Chebyshev trace polynomials R(y) of degrees 1, 2, 3, 4) having ONE real root
    y_0 in (2, y_max) and ALL remaining roots in [-2, 2], where y_max = mu_cap + 1/mu_cap.
    """
    t0 = time.perf_counter()
    y_max = mu_cap_rat + F(1) / mu_cap_rat  # e.g. 1.41 + 1/1.41 = 2.1192...
    ym_f = float(y_max)
    found = []

    def check_R(R, deg_Q):
        # Strip roots at y = 2 and y = -2
        r = list(R)
        while len(r) > 1:
            q = poly_div_exact_int(r, [1, -2])
            if q is None:
                break
            r = q
        while len(r) > 1:
            q = poly_div_exact_int(r, [1, 2])
            if q is None:
                break
            r = q
        if len(r) <= 1:
            return
        if poly_eval_rat(r, y_max) == 0:
            # Tiny perturbation if boundary hit
            return
        n_gt2 = count_roots_with_mult_open(r, F(2), y_max)
        if n_gt2 != 1:
            return
        n_in = count_roots_with_mult_open(r, F(-2), F(2))
        if n_in != (len(r) - 2):
            return
        Q = chebyshev_R_to_palindromic_Q(R)
        core, removed = cyclo_reduce_palindromic(Q)
        # Exact 80-bit mu
        t_root = find_smallest_positive_root_exact_80bit(core, iters=80)
        mu_ex = float(F(1) / t_root)
        found.append({
            "orig_Q_deg": deg_Q,
            "core_deg": len(core) - 1,
            "salem_core": core,
            "cyclotomic_removed": removed,
            "mu": round(mu_ex, 12),
            "R": R,
        })

    # Degree 2 (R deg 1): y + c1
    for c1 in range(-3, 4):
        check_R([1, c1], 2)

    # Degree 4 (R deg 2): y^2 + c1 y + c2
    for c1 in range(-4, 5):
        for c2 in range(-5, 9):
            check_R([1, c1, c2], 4)

    # Degree 6 (R deg 3): y^3 + c1 y^2 + c2 y + c3
    for c1 in range(-6, 7):
        for c2 in range(-6, 14):
            for c3 in range(-18, 18):
                R = [1, c1, c2, c3]
                if (8 + 4 * c1 + 2 * c2 + c3) <= 0 and (-8 + 4 * c1 - 2 * c2 + c3) <= 0:
                    # Wait: at -2, (-2-y0)(-2-y1)(-2-y2) <= 0, so R(-2) <= 0 for deg 3!
                    if (ym_f ** 3 + c1 * ym_f ** 2 + c2 * ym_f + c3) > -1e-9:
                        check_R(R, 6)

    # Degree 8 (R deg 4): y^4 + c1 y^3 + c2 y^2 + c3 y + c4
    ym2 = ym_f * ym_f
    ym3 = ym2 * ym_f
    ym4 = ym2 * ym2
    for c1 in range(-8, 9):
        for c2 in range(-8, 25):
            for c3 in range(-34, 34):
                r0_at_2 = 16 + 8 * c1 + 4 * c2 + 2 * c3
                r0_at_m2 = 16 - 8 * c1 + 4 * c2 - 2 * c3
                r0_at_ym = ym4 + c1 * ym3 + c2 * ym2 + c3 * ym_f
                # Conditions: R(2) <= 0, R(ym) > 0, R(-2) >= 0
                c4_max = min(17, -r0_at_2)
                c4_min = max(-17, -r0_at_m2, math.floor(-r0_at_ym) - 1)
                for c4 in range(c4_min, c4_max + 1):
                    check_R([1, c1, c2, c3, c4], 8)

    # Deduplicate by irreducible Salem core
    by_core = {}
    for rec in found:
        sc = tuple(rec["salem_core"])
        if sc not in by_core or rec["orig_Q_deg"] < by_core[sc]["orig_Q_deg"]:
            by_core[sc] = rec

    cores_sorted = sorted(by_core.values(), key=lambda r: r["mu"])
    dt = round(time.perf_counter() - t0, 3)
    return {
        "elapsed_sec": dt,
        "mu_cap": float(mu_cap_rat),
        "total_Q_matches_including_cyclotomic_multiples": len(found),
        "distinct_irreducible_salem_cores": len(cores_sorted),
        "cores_below_1_280638156268": [r for r in cores_sorted if r["mu"] < 1.28063815],
        "smallest_cores": cores_sorted,
    }


def run_part2(nbrs, C10, v_in, so_ctx):
    t_part2 = time.perf_counter()
    rng = random.Random(157202)

    # 1. Orthochronous verification: check (s_i(v_in), v_in) < 0 for all i = 0..9
    v_in_norm = form10_int(v_in, v_in, C10)
    orthochronous_checks = []
    for i in range(10):
        # s_i(v_in) = v_in - (v_in, alpha_i) alpha_i = v_in + alpha_i (since (v_in, alpha_i) = -1)
        si_vin = [v_in[k] + (1 if k == i else 0) for k in range(10)]
        ip = form10_int(si_vin, v_in, C10)
        assert ip == v_in_norm - 1 and ip < 0
        orthochronous_checks.append({"gen_1based": i + 1, "s_i_vin_dot_vin": ip})

    # 2. Build 100,000 targeted odd words
    words_batches = []

    # Batch A (15,000): s_i * W_{10}^k and conjugated u * s_i * u^{-1} * W_{10}^k
    b_si_w10k = []
    cox_list = []
    for _ in range(120):
        p = list(range(10))
        rng.shuffle(p)
        cox_list.append(p)
    for _ in range(15000):
        c10 = cox_list[rng.randrange(len(cox_list))]
        k_pow = rng.choice((1, 2, 3, 4))
        base = c10 * k_pow
        if rng.random() < 0.5:
            g = rng.randrange(10)
            w = shortlex_reduce_word([g] + base, nbrs, v_in)
        else:
            u_len = rng.randint(1, 3)
            u = [rng.randrange(10) for _ in range(u_len)]
            g = rng.randrange(10)
            w = shortlex_reduce_word(u + [g] + list(reversed(u)) + base, nbrs, v_in)
        if len(w) % 2 == 1 and len(w) >= 11:
            b_si_w10k.append(w)
    # Pad up to 15,000 if needed
    while len(b_si_w10k) < 15000:
        c10 = cox_list[rng.randrange(len(cox_list))]
        k_pow = rng.choice((2, 3))
        g = rng.randrange(10)
        if g != c10[0] and g != c10[-1]:
            b_si_w10k.append([g] + c10 * k_pow)
    words_batches.append(("si_W10k_and_conj", b_si_w10k[:15000]))

    # Batch B (25,000): extensions s_i * w_{even} and s_i s_j s_k * w_{even} from ALL 4 even cores
    seed_evens = [
        [x - 1 for x in [7, 10, 6, 5, 4, 8, 2, 1, 3, 9]],                    # 1.176281 (len 10)
        [x - 1 for x in [3, 1, 6, 5, 4, 2, 3, 4, 8, 7, 10, 9]],              # 1.216392 (len 12)
        [x - 1 for x in [6, 5, 4, 3, 9, 8, 7, 6, 5, 4, 2, 3, 1, 10]],        # 1.261231 (len 14)
        [x - 1 for x in [10, 5, 1, 4, 6, 8, 7, 2, 6, 5, 8, 6, 7, 4, 9, 3]],  # 1.293486 (len 16)
    ]
    # Also collect 150 random hyperbolic even words of lengths 12, 14, 16, 18, 20
    even_pool = list(seed_evens)
    for Le in (12, 14, 16, 18):
        for _ in range(1500):
            we = random_reduced_word_all10(Le, rng)
            hyp, _ = is_hyperbolic_o91_exact(word_matrix_fast(we, nbrs), False)
            if hyp:
                even_pool.append(we)
    b_even_ext = []
    for _ in range(25000):
        we = list(even_pool[rng.randrange(len(even_pool))])
        sh = rng.randrange(len(we))
        we = we[sh:] + we[:sh]
        mode = rng.randrange(3)
        if mode == 0:
            i = rng.randrange(10)
            w = shortlex_reduce_word([i] + we, nbrs, v_in)
        elif mode == 1:
            i, j, k = rng.randrange(10), rng.randrange(10), rng.randrange(10)
            w = shortlex_reduce_word([i, j, k] + we, nbrs, v_in)
        else:
            # Conjugate we by 1-2 letters and append s_i
            g = rng.randrange(10)
            i = rng.randrange(10)
            w = shortlex_reduce_word([g] + we + [g, i], nbrs, v_in)
        if len(w) % 2 == 1 and len(w) >= 15 and len(set(w)) == 10:
            b_even_ext.append(w)
        else:
            i = rng.randrange(10)
            w2 = [i] + we
            if len(w2) % 2 == 1:
                b_even_ext.append(w2)
    words_batches.append(("si_and_sijk_w_even_ext", b_even_ext[:25000]))

    # Batch C (30,000): Rare flat odd partitions at |w| = 15, 17, 19, 21, 23, 25 (5,000 each)
    flat_specs = [
        ("flat_15_2x5_1x5", [2] * 5 + [1] * 5, 5000),
        ("flat_17_2x7_1x3", [2] * 7 + [1] * 3, 5000),
        ("flat_19_2x9_1", [2] * 9 + [1], 5000),
        ("flat_21_3_2x9", [3] + [2] * 9, 5000),
        ("flat_23_3x3_2x7", [3] * 3 + [2] * 7, 5000),
        ("flat_25_3x5_2x5", [3] * 5 + [2] * 5, 5000),
    ]
    for bname, base_c, n_w in flat_specs:
        bl = []
        for _ in range(n_w):
            c = list(base_c)
            rng.shuffle(c)
            bl.append(random_word_partition(c, rng))
        words_batches.append((bname, bl))

    # Batch D (30,000): Long odd walks & powers/products (|w| = 31, 41, 61, 81 + w15*w10*w10 etc.)
    for Lw, nw in ((31, 8000), (41, 8000), (61, 7000)):
        bl = [random_uniform_full_support_cyclically_reduced(Lw, rng) for _ in range(nw)]
        words_batches.append((f"long_unif_{Lw}", bl))
    # 7,000 structured products of small-mu witnesses (w15 * w10^k, w15 * w12, etc.)
    w15_s = [x - 1 for x in [3, 1, 6, 7, 6, 5, 4, 2, 10, 9, 8, 7, 6, 5, 4]]
    w10_s = [x - 1 for x in [7, 10, 6, 5, 4, 8, 2, 1, 3, 9]]
    w12_s = [x - 1 for x in [3, 1, 6, 5, 4, 2, 3, 4, 8, 7, 10, 9]]
    b_prod = []
    for _ in range(7000):
        sh1 = rng.randrange(15)
        u1 = w15_s[sh1:] + w15_s[:sh1]
        base_ev = w10_s if rng.random() < 0.6 else w12_s
        sh2 = rng.randrange(len(base_ev))
        u2 = base_ev[sh2:] + base_ev[:sh2]
        g = rng.randrange(10)
        w = shortlex_reduce_word(u1 + [g] + u2 + [g], nbrs, v_in)
        if len(w) % 2 == 1 and len(set(w)) == 10:
            b_prod.append(w)
        else:
            b_prod.append(u1 + u2)
    words_batches.append(("small_mu_products", b_prod[:7000]))

    total_tested = sum(len(bl) for _, bl in words_batches)
    assert total_tested == 100000, f"Expected 100000, got {total_tested}"

    # Screen all 100,000 odd words
    t_screen = time.perf_counter()
    batch_stats = {}
    global_cores = {}
    total_hits = 0
    neg_sign_pair_hits = 0
    sub_128_hits = 0

    for bname, bl in words_batches:
        bhits = 0
        b_keys = set()
        b_min_mu = None
        for w in bl:
            M = word_matrix_fast(w, nbrs)
            hyp, cp = is_hyperbolic_o91_exact(M, True)
            if not hyp:
                continue
            bhits += 1
            q_pal = verify_odd_parity_charpoly(cp)
            core, removed = cyclo_reduce_palindromic(q_pal)
            mu_app, sgn = fast_approx_mu_from_cp(cp)
            if sgn != 1:
                neg_sign_pair_hits += 1
            if mu_app < 1.280638:
                sub_128_hits += 1
            if b_min_mu is None or mu_app < b_min_mu:
                b_min_mu = mu_app
            key = (tuple(cp), tuple(core))
            b_keys.add(key)
            if key not in global_cores:
                global_cores[key] = {
                    "charpoly_deg10": list(cp),
                    "salem_core": list(core),
                    "core_degree": len(core) - 1,
                    "cyclotomic_removed": removed,
                    "mu_approx": mu_app,
                    "sign_pair": sgn,
                    "first_seen_batch": bname,
                    "total_hits": 0,
                    "witnesses": [],
                }
            gc = global_cores[key]
            gc["total_hits"] += 1
            if len(gc["witnesses"]) < 2 or len(w) < len(gc["witnesses"][0]):
                if len(gc["witnesses"]) < 2:
                    gc["witnesses"].append(w)
                elif len(w) < len(gc["witnesses"][0]):
                    gc["witnesses"][0] = w
        total_hits += bhits
        batch_stats[bname] = {
            "tested": len(bl),
            "hits": bhits,
            "distinct_cp": len(b_keys),
            "min_mu": round(b_min_mu, 10) if b_min_mu is not None else None,
        }
        print(
            f"  [100k Odd {bname:24s}] hits={bhits:4d}/{len(bl):5d}, distinct_cp={len(b_keys):2d}, "
            f"min_mu={f'{b_min_mu:.8f}' if b_min_mu is not None else 'none'}",
            flush=True,
        )

    # Exact 80-bit audit on ALL discovered cores (especially smallest 25 by mu)
    t_audit = time.perf_counter()
    audited_cores = []
    for k in sorted(global_cores.keys(), key=lambda kk: global_cores[kk]["mu_approx"])[:25]:
        gc = global_cores[k]
        mu_ex, sgn_ex = exact_spectral_radius_from_cp(gc["charpoly_deg10"])
        w0 = gc["witnesses"][0]
        rm = iterated_cyclic_min(w0, nbrs, C10, v_in, max_states=300, braid_trials=300, rng=rng)
        w_min = rm["min_word_0based"]
        so_min = word_so32_order(w_min, so_ctx)
        audited_cores.append({
            "charpoly_deg10": gc["charpoly_deg10"],
            "salem_core": gc["salem_core"],
            "core_degree": gc["core_degree"],
            "cyclotomic_removed": gc["cyclotomic_removed"],
            "mu": round(mu_ex, 12),
            "sign_pair": sgn_ex,
            "first_seen_batch": gc["first_seen_batch"],
            "total_hits": gc["total_hits"],
            "iterated_min_odd_len": rm["min_len"],
            "min_witness_1based": [x + 1 for x in w_min],
            "ord_Oplus10_2": so_min["ord_Oplus10_2"],
            "ord_SO32": so_min["ord_SO32"],
        })

    # 3. Exhaustive mathematical search for degree <= 8 Salem numbers <= 1.41
    ex_salem = exhaustive_salem_deg_le_8(mu_cap_rat=F(141, 100))

    print(
        f"  [Part 2 Summary ({time.perf_counter()-t_part2:.2f}s)] tested={total_tested}, hits={total_hits}, "
        f"distinct_cp={len(global_cores)}, distinct_cores={len({tuple(v['salem_core']) for v in global_cores.values()})}, "
        f"neg_sign_pair={neg_sign_pair_hits}, sub_128={sub_128_hits}",
        flush=True,
    )
    print(
        f"  [Exhaustive deg<=8 Salem <=1.41 ({ex_salem['elapsed_sec']}s)] "
        f"distinct_cores={ex_salem['distinct_irreducible_salem_cores']}, "
        f"below_1.280638={len(ex_salem['cores_below_1_280638156268'])}",
        flush=True,
    )
    for r in ex_salem["smallest_cores"][:10]:
        print(
            f"    Salem deg={r['core_deg']} (origQ={r['orig_Q_deg']}, rem={r['cyclotomic_removed']}): "
            f"mu={r['mu']:.12f}, core={r['salem_core']}",
            flush=True,
        )

    return {
        "elapsed_sec": round(time.perf_counter() - t_part2, 3),
        "orthochronous_checks": orthochronous_checks,
        "total_odd_words_tested": total_tested,
        "total_hyperbolic_hits": total_hits,
        "neg_sign_pair_hits": neg_sign_pair_hits,
        "sub_1_280638_hits": sub_128_hits,
        "distinct_charpolys_found": len(global_cores),
        "distinct_salem_cores_found": len({tuple(v["salem_core"]) for v in global_cores.values()}),
        "batch_stats": batch_stats,
        "smallest_25_audited_by_mu": audited_cores,
        "exhaustive_deg_le_8_salem_search": ex_salem,
    }


def main():
    t0 = time.perf_counter()
    os.makedirs("<local-path>", exist_ok=True)
    C10 = stack.C10
    nbrs = build_sparse_nbrs(C10)
    Cinv, det = invert_matrix_exact(C10)
    assert det == F(-1)
    v_in = [sum(int(-Cinv[r][c]) for c in range(10)) for r in range(10)]

    so_ctx = build_so32_homomorphism_ctx()

    print("[Run 1572] Part 1: |w|=13 Irreducible Root/Parabolic Obstruction + (3,2,1^8) Exhaustive Gram...", flush=True)
    part1 = run_part1(nbrs, C10, v_in, so_ctx)

    print("\n[Run 1572] Part 2: Orthochronous Theorem + 100k Targeted Odd Hunt + Exhaustive deg<=8 Salem...", flush=True)
    part2 = run_part2(nbrs, C10, v_in, so_ctx)

    elapsed = round(time.perf_counter() - t0, 3)
    results = {
        "meta": {
            "run": 1572,
            "date": "2026-11-28",
            "elapsed_sec": elapsed,
            "python_version": sys.version.split()[0],
        },
        "part1_len13_structural_obstruction": part1,
        "part2_orthochronous_and_min_odd_salem": part2,
    }
    out_path = "<local-path>"
    with open(out_path, "w") as f:
        json.dump(results, f, indent=2)
    print(f"\n[Run 1572] Finished in {elapsed}s -> {out_path}", flush=True)


if __name__ == "__main__":
    main()

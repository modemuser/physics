"""Run 1549: Factored O(N^2) Poincare Ladder to E_38+ and
E_10 500,000-Bounce Block Entropy, Lempel-Ziv Rate, & 9D Lyapunov Spectrum (shape, not a result).

Clean crystal only (tower/e8.py, tower/stack.py, sims/run1528/run.py, sims/run1541/run.py, sims/run1542/run.py).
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
    pairing_vec,
    random_outward_walk,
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
)
from sims.run1542.run import (
    bipartite_order_E_N,
    build_cN,
    charpoly_int_fast,
    coxeter_matrix_T_N,
    int_poly_add,
    int_poly_sub,
    shannon_entropy_nats,
)


# ---------------------------------------------------------------------------
# Fast exact integer polynomial & cyclotomic-denominator rational arithmetic
# ---------------------------------------------------------------------------

def _pack_poly(arr, lo, hi, bits):
    if hi - lo <= 32:
        acc = 0
        for i in range(hi - 1, lo - 1, -1):
            acc = (acc << bits) + arr[i]
        return acc
    mid = (lo + hi) // 2
    return _pack_poly(arr, lo, mid, bits) + (_pack_poly(arr, mid, hi, bits) << ((mid - lo) * bits))


def _unpack_poly(val, n_coeffs, bits, out):
    if n_coeffs <= 32:
        mask = (1 << bits) - 1
        half = 1 << (bits - 1)
        b_full = 1 << bits
        rem = val
        for _ in range(n_coeffs):
            c = rem & mask
            if c >= half:
                c -= b_full
            out.append(c)
            rem = (rem - c) >> bits
        assert rem == 0
        return
    mid = n_coeffs // 2
    shift = mid * bits
    mask = (1 << shift) - 1
    half = 1 << (shift - 1)
    lo_val = val & mask
    if lo_val >= half:
        lo_val -= (1 << shift)
    hi_val = (val - lo_val) >> shift
    _unpack_poly(lo_val, mid, bits, out)
    _unpack_poly(hi_val, n_coeffs - mid, bits, out)


def poly_mul_fast(a, b):
    """Exact integer polynomial multiplication via signed Kronecker substitution."""
    if not a or not b:
        return []
    if len(a) < 28 or len(b) < 28:
        return _int_poly_mul(a, b)
    max_a = max(abs(x) for x in a)
    max_b = max(abs(x) for x in b)
    if max_a == 0 or max_b == 0:
        return []
    bound = max_a * max_b * min(len(a), len(b))
    bits = bound.bit_length() + 2
    A_int = _pack_poly(a, 0, len(a), bits)
    B_int = _pack_poly(b, 0, len(b), bits)
    C_int = A_int * B_int
    out = []
    _unpack_poly(C_int, len(a) + len(b) - 1, bits, out)
    while out and out[-1] == 0:
        out.pop()
    return out


def _poly_mod_xm_minus_1(a, m):
    """Exact remainder of integer polynomial a(t) modulo (t^m - 1)."""
    rem = [0] * m
    for idx, c in enumerate(a):
        if c:
            rem[idx % m] += c
    while rem and rem[-1] == 0:
        rem.pop()
    return rem


def poly_div_phi_if_exact(a, m, phi_m):
    """Fast exact test & division of integer poly a(t) by Phi_m(t)."""
    if len(a) < len(phi_m):
        return None
    if not a:
        return []
    # Necessary condition: Phi_m(t) | (a(t) mod (t^m - 1))
    rem = _poly_mod_xm_minus_1(a, m)
    if rem and _int_poly_div_if_exact(rem, phi_m) is None:
        return None
    return _int_poly_div_if_exact(a, phi_m)


def poly_tree_prod(polys):
    if not polys:
        return [1]
    cur = list(polys)
    while len(cur) > 1:
        nxt = []
        for i in range(0, len(cur), 2):
            if i + 1 < len(cur):
                nxt.append(poly_mul_fast(cur[i], cur[i + 1]))
            else:
                nxt.append(cur[i])
        cur = nxt
    return cur[0]


def poly_pow_fast(base, e):
    res = [1]
    b = list(base)
    while e > 0:
        if e & 1:
            res = poly_mul_fast(res, b)
        b = poly_mul_fast(b, b)
        e >>= 1
    return res


def cyclo_poly_from_exp(exp, phis, max_m):
    facs = []
    for idx in range(max_m - 1):
        e = exp[idx]
        if e:
            m = idx + 2
            facs.append(phis[m] if e == 1 else poly_pow_fast(phis[m], e))
    return poly_tree_prod(facs)


def sum_cyclo_rat_terms(terms, phis, max_m):
    """Given list of (num_int_poly, exp_tuple) representing sum num_i / prod Phi_m^{exp_i[m-2]},
    return reduced (num_int_poly, den_exp_tuple) with all common Phi_m cancelled."""
    terms = [(num, exp) for num, exp in terms if num]
    if not terms:
        return [], (0,) * (max_m - 1)
    L_exp = [max(exp[idx] for _, exp in terms) for idx in range(max_m - 1)]

    max_deg = 0
    shifted_nums = []
    for num, exp in terms:
        diff_exp = tuple(L_exp[idx] - exp[idx] for idx in range(max_m - 1))
        mul_poly = cyclo_poly_from_exp(diff_exp, phis, max_m)
        p = poly_mul_fast(num, mul_poly)
        if p:
            shifted_nums.append(p)
            if len(p) > max_deg:
                max_deg = len(p)

    num_acc = [0] * max_deg
    for p in shifted_nums:
        for k, val in enumerate(p):
            if val:
                num_acc[k] += val
    while num_acc and num_acc[-1] == 0:
        num_acc.pop()

    if not num_acc:
        return [], (0,) * (max_m - 1)

    den_exp = list(L_exp)
    for idx in range(max_m - 1):
        m = idx + 2
        phi_m = phis[m]
        while den_exp[idx] > 0:
            q = poly_div_phi_if_exact(num_acc, m, phi_m)
            if q is None:
                break
            num_acc = q
            den_exp[idx] -= 1

    return num_acc, tuple(den_exp)


def series_coeffs_int(num_int, den_int, n_max):
    """Exact integer series coefficients c_0..c_{n_max} for num(t)/den(t) with den[0] == 1."""
    assert den_int[0] == 1
    c = []
    d_len = len(den_int)
    n_len = len(num_int)
    for n in range(n_max + 1):
        val = num_int[n] if n < n_len else 0
        lim = min(n, d_len - 1)
        for k in range(1, lim + 1):
            dk = den_int[k]
            if dk:
                val -= dk * c[n - k]
        c.append(val)
    return c


def eval_int_poly_horner_float(p_int, t):
    acc = 0.0
    for c in reversed(p_int):
        acc = acc * t + c
    return acc


def eval_int_poly_at_frac(p_int, a, b):
    """Sign/value of p_int(a/b) * b^deg using exact integer Horner in O(deg)."""
    # p(a/b) * b^d = sum c_k a^k b^{d-k}
    # Horner from top: acc = c_d; acc = acc * a + c_k * b^{d-k}
    deg = len(p_int) - 1
    acc = p_int[deg]
    b_pow = 1
    for k in range(deg - 1, -1, -1):
        b_pow *= b
        ck = p_int[k]
        acc = acc * a + (ck * b_pow if ck else 0)
    return acc


def find_smallest_positive_root_exact_80bit(poly_int, iters=80):
    """Find smallest positive real root in (0, 1] using float scan + exact integer bracket & 80-bit bisection."""
    assert poly_int[0] != 0
    # Scan grid in float first, then refine & verify bracket with exact integer arithmetic
    steps = 2000
    bracket = None
    prev_f = float(poly_int[0])
    for m in range(1, steps + 1):
        t = m / steps
        vf = eval_int_poly_horner_float(poly_int, t)
        if vf == 0.0 or (prev_f > 0.0 and vf <= 0.0) or (prev_f < 0.0 and vf >= 0.0):
            # Verify exact signs at (m-1)/steps and m/steps
            a = F(m - 1, steps)
            b = F(m, steps)
            va = eval_int_poly_at_frac(poly_int, a.numerator, a.denominator)
            vb = eval_int_poly_at_frac(poly_int, b.numerator, b.denominator)
            if vb == 0:
                return b
            if (va > 0 and vb < 0) or (va < 0 and vb > 0):
                bracket = (a, b, va > 0)
                break
        prev_f = vf
    assert bracket is not None, "No positive root found in (0, 1]"
    a, b, pos_at_a = bracket
    for _ in range(iters):
        mid = (a + b) / 2
        vm = eval_int_poly_at_frac(poly_int, mid.numerator, mid.denominator)
        if vm == 0:
            return mid
        if (vm > 0) == pos_at_a:
            a = mid
        else:
            b = mid
    return (a + b) / 2


# ---------------------------------------------------------------------------
# Part 1: Factored O(N^2) Steinberg Poincare ladder to E_38 (and E_50)
# ---------------------------------------------------------------------------

def verify_steinberg_A_r_sign(phis, max_m):
    """Verify Steinberg finite identity sign on A_r for r = 0, 1, 2:
    sum_{K subseteq A_r} (-1)^{|K|} / P_{W_K}(t) = + t^{r(r+1)/2} / P_{W(A_r)}(t).
    """
    checks = {}
    for r in (0, 1, 2):
        adj_r = lambda u, r=r: [v for v in (u - 1, u + 1) if 0 <= v < r]
        w_terms = Counter()
        for mask in range(1 << r):
            K = [i for i in range(r) if (mask >> i) & 1]
            degs = ade_degrees_if_finite(K, adj_r)
            exp = _degs_to_cyclo_exp(degs, max_m)
            w_terms[exp] += 1 if len(K) % 2 == 0 else -1
        num_F, den_F = _sum_inv_poincare_terms(w_terms, phis, max_m)
        num_int = [int(x) for x in num_F]
        den_int = [int(x) for x in den_F]

        # Expected: + t^{r(r+1)/2} / P_{W(A_r)}(t)
        exp_Ar = _degs_to_cyclo_exp(list(range(2, r + 2)), max_m)
        exp_den = cyclo_poly_from_exp(exp_Ar, phis, max_m)
        exp_num = [0] * (r * (r + 1) // 2) + [1]
        assert num_int == exp_num and den_int == exp_den, f"Steinberg A_{r} mismatch!"
        checks[f"A_{r}"] = {"num": num_int, "den_deg": len(den_int) - 1, "sign_plus_one": True}
    return checks


def precompute_E8_components(phis, max_m):
    """Group the 255 subsets J_8 != {0..7} by their connected component C containing node 7.
    For each C, compute G_C(t) = sum_{R subseteq {0..7} \ N_adj(C)} (-1)^{|R|} / P_{W_R}(t).
    """
    adj8 = lambda u: [j for j in range(8) if e8.CARTAN[u][j] == -1]
    groups = defaultdict(Counter)
    for mask in range((1 << 8) - 1):  # 0..254, excludes {0..7}
        J8 = [i for i in range(8) if (mask >> i) & 1]
        if 7 not in J8:
            C = ()
            R = J8
        else:
            seen = {7}
            q = [7]
            while q:
                u = q.pop()
                for v in adj8(u):
                    if v in J8 and v not in seen:
                        seen.add(v)
                        q.append(v)
            C = tuple(sorted(seen))
            R = [i for i in J8 if i not in seen]
        degs_R = ade_degrees_if_finite(R, adj8)
        assert degs_R is not None
        exp_R = _degs_to_cyclo_exp(degs_R, max_m)
        groups[C][exp_R] += 1 if len(R) % 2 == 0 else -1

    assert len(groups) == 10, f"Expected 10 components C, got {len(groups)}"
    comp_data = []
    for C in sorted(groups.keys(), key=lambda c: (len(c), c)):
        num_F, den_F = _sum_inv_poincare_terms(groups[C], phis, max_m)
        num_int = [int(x) for x in num_F]
        # Convert den_F back to cyclo exponent tuple by exact trial division
        den_int = [int(x) for x in den_F]
        den_exp = [0] * (max_m - 1)
        rem = list(den_int)
        for idx in range(max_m - 1):
            m = idx + 2
            phi_m = phis[m]
            while True:
                q = poly_div_phi_if_exact(rem, m, phi_m)
                if q is None:
                    break
                rem = q
                den_exp[idx] += 1
        assert rem == [1], f"Non-cyclotomic denominator in G_C for C={C}"
        comp_data.append((C, num_int, tuple(den_exp)))

    # Also verify full E_8 Steinberg identity: sum_{J8 subseteq E8} (-1)^{|J8|} / P_{W(J8)} = t^120 / P_{W(E8)}
    w_e8 = Counter()
    for mask in range(1 << 8):
        J8 = [i for i in range(8) if (mask >> i) & 1]
        degs = ade_degrees_if_finite(J8, adj8)
        exp = _degs_to_cyclo_exp(degs, max_m)
        w_e8[exp] += 1 if len(J8) % 2 == 0 else -1
    n_e8_F, d_e8_F = _sum_inv_poincare_terms(w_e8, phis, max_m)
    assert [int(x) for x in n_e8_F] == [0] * 120 + [1]
    e8_degs = [2, 8, 12, 14, 18, 20, 24, 30]
    exp_e8 = _degs_to_cyclo_exp(e8_degs, max_m)
    assert [int(x) for x in d_e8_F] == cyclo_poly_from_exp(exp_e8, phis, max_m)

    return comp_data, exp_e8


def run_factored_poincare_ladder(max_N=50):
    t_all = time.perf_counter()
    max_m = max(30, 2 * max_N)
    phis = _cyclotomic_int_polys(max_m)
    steinberg_checks = verify_steinberg_A_r_sign(phis, max_m)
    comp_data, exp_e8 = precompute_E8_components(phis, max_m)

    # Precompute A_r exponent tuples and shifts for r = 0..max_N
    A_exp = {}
    A_shift = {}
    for r in range(max_N + 1):
        A_exp[r] = _degs_to_cyclo_exp(list(range(2, r + 2)), max_m)
        A_shift[r] = r * (r + 1) // 2

    # Precompute H_m(t) for m = 9..max_N
    # H_m(t) = sum_C (-1)^{|C| + m - 8} * G_C(t) / P_{W(C cup {8..m-1})}(t)
    CN_max = build_cN(max_N)
    nbrs_max = [tuple(j for j in range(max_N) if j != i and CN_max[i][j] == -1) for i in range(max_N)]
    adj_max = lambda u: nbrs_max[u]

    H_rat = {}
    for m in range(9, max_N + 1):
        terms = []
        tail = list(range(8, m))  # 0-based nodes {8..m-1}, length m - 8
        for C, g_num, g_exp in comp_data:
            nodes = list(C) + tail
            degs = ade_degrees_if_finite(nodes, adj_max)
            assert degs is not None
            left_exp = _degs_to_cyclo_exp(degs, max_m)
            sgn = 1 if (len(C) + m - 8) % 2 == 0 else -1
            num = g_num if sgn == 1 else [-x for x in g_num]
            tot_exp = tuple(a + b for a, b in zip(g_exp, left_exp))
            terms.append((num, tot_exp))
        H_rat[m] = sum_cyclo_rat_terms(terms, phis, max_m)

    # Load run 1542 results for exact cross-check on N = 9..14
    with open("<local-path>") as f:
        r1542 = json.load(f)["part1a_poincare_ladder"]

    inv_P = {}  # N -> (num_int, den_exp)
    results_N = {}

    for N in range(9, max_N + 1):
        t0_n = time.perf_counter()
        # F_N(t) = t^{120 + (N-9)(N-8)/2} / (P_{W(E8)} * P_{W(A_{N-9})})
        #        + sum_{m=9}^N H_m(t) * t^{(N-m-1)(N-m)/2} / P_{W(A_{N-m-1})}(t)
        # (-1)^{N-9} / P_{W(E_N)} = F_N(t) - sum_{m=9}^{N-1} ((-1)^{m-9}/P_{W(E_m)}) * t^{(N-m-1)(N-m)/2} / P_{W(A_{N-m-1})}
        # Notice we can compute F_N(t) explicitly (checking F_N(0) == 0 for N >= 10), then subtract!
        r_m8 = N - 9
        shift_m8 = 120 + A_shift[r_m8]
        exp_m8 = tuple(a + b for a, b in zip(exp_e8, A_exp[r_m8]))
        F_terms = [([0] * shift_m8 + [1], exp_m8)]
        for m in range(9, N + 1):
            r = max(0, N - m - 1)
            sh = A_shift[r]
            h_num, h_exp = H_rat[m]
            num = ([0] * sh + h_num) if sh > 0 else h_num
            exp = tuple(a + b for a, b in zip(h_exp, A_exp[r]))
            F_terms.append((num, exp))
        FN_num, FN_exp = sum_cyclo_rat_terms(F_terms, phis, max_m)
        FN_at_0 = FN_num[0] if FN_num else 0
        if N >= 10:
            assert FN_at_0 == 0, f"F_{N}(0) = {FN_at_0} != 0"

        if N == 9:
            inv_PN = (FN_num, FN_exp)
        else:
            rec_terms = [(FN_num, FN_exp)]
            for m in range(9, N):
                r = max(0, N - m - 1)
                sh = A_shift[r]
                im_num, im_exp = inv_P[m]
                # Subtract (-1)^{m-9} * inv_P[m] * t^sh / P_{W(A_r)}
                sgn = -1 if (m - 9) % 2 == 0 else 1
                num_s = [sgn * c for c in im_num]
                num = ([0] * sh + num_s) if sh > 0 else num_s
                exp = tuple(a + b for a, b in zip(im_exp, A_exp[r]))
                rec_terms.append((num, exp))
            rhs_num, rhs_exp = sum_cyclo_rat_terms(rec_terms, phis, max_m)
            if (N - 9) % 2 == 1:
                inv_PN = ([-c for c in rhs_num], rhs_exp)
            else:
                inv_PN = (rhs_num, rhs_exp)

        inv_P[N] = inv_PN
        inv_num_int, inv_den_exp = inv_PN
        assert inv_num_int[0] == 1, f"inv_P_{N}(0) != 1"

        # Expand P_{W(E_N)}(t) = P_num / P_den
        P_num_int = cyclo_poly_from_exp(inv_den_exp, phis, max_m)
        P_den_int = inv_num_int
        assert P_num_int[0] == 1 and P_den_int[0] == 1

        if N <= 14:
            ref = r1542[f"E{N}"]
            assert P_num_int == ref["P_num"], f"P_num mismatch at E_{N}"
            assert P_den_int == ref["P_den"], f"P_den mismatch at E_{N}"

        # Exact series coefficients c_0..c_600 (and 1000 for N == 38 or max_N)
        n_ser = 1000 if N in (38, max_N) else 600
        c_ser = series_coeffs_int(P_num_int, P_den_int, n_ser)
        assert c_ser[0] == 1 and c_ser[1] == N and c_ser[2] == N * (N + 1) // 2 - 1
        assert all(x > 0 for x in c_ser)

        # Direct faithful Tits BFS cross-check up to N = 18
        bfs_counts = None
        if N <= 18:
            bfs_len = 6 if N == 9 else (7 if N == 10 else 5)
            CN = build_cN(N)
            bfs_counts = coxeter_bfs_counts(CN, max_len=bfs_len, max_elements=60000)
            assert len(bfs_counts) == bfs_len + 1
            assert c_ser[: len(bfs_counts)] == bfs_counts, f"BFS mismatch at E_{N}"

        # Exact smallest positive pole t_0 (80-bit bisection)
        if N == 9:
            t0_frac = F(1)
            gamma = 1.0
        else:
            t0_frac = find_smallest_positive_root_exact_80bit(P_den_int, iters=80)
            gamma = float(F(1) / t0_frac)
            ratio_last = c_ser[n_ser] / c_ser[n_ser - 1]
            assert abs(ratio_last - gamma) < 1e-6, (
                f"Pole mismatch at E_{N}: gamma={gamma}, c_{n_ser}/c_{n_ser-1}={ratio_last}"
            )

        # Exact Coxeter spectral radius lambda_{E_N}
        # Verify charpoly formula up to N = 38 using charpoly_int_fast
        expected_cp = [1, 1, 0] + [-1] * (N - 5) + [0, 1, 1]
        if N <= 38 and N >= 10:
            CN = build_cN(N)
            o_bip, _, _ = bipartite_order_E_N(CN)
            T_bip = coxeter_matrix_T_N(CN, o_bip)
            cp = charpoly_int_fast(T_bip)
            assert cp == expected_cp, f"Charpoly formula failed at N={N}"
        if N == 9:
            lam = 1.0
        else:
            inv_lam_frac = find_smallest_positive_root_exact_80bit(expected_cp, iters=80)
            lam = float(F(1) / inv_lam_frac)

        dt = round(time.perf_counter() - t0_n, 3)
        results_N[f"E{N}"] = {
            "N": N,
            "F_N_at_0": FN_at_0,
            "P_num_deg": len(P_num_int) - 1,
            "P_den_deg": len(P_den_int) - 1,
            "P_num_palindromic": (P_num_int == list(reversed(P_num_int))),
            "P_den_palindromic": (P_den_int == list(reversed(P_den_int))),
            "c_0_to_10": c_ser[:11],
            "bfs_counts": bfs_counts,
            "t0_float": round(float(t0_frac), 14),
            "t0_frac_80bit": f"{t0_frac.numerator}/{t0_frac.denominator}",
            "gamma_float": round(gamma, 12),
            "ln_gamma_float": round(math.log(gamma), 12),
            "series_ratio_last": round(c_ser[n_ser] / c_ser[n_ser - 1], 12),
            "series_len_checked": n_ser,
            "lambda_float": round(lam, 12),
            "gamma_over_lambda": round(gamma / lam, 10),
            "elapsed_sec": dt,
        }
        if N in (9, 10, 11, 12, 13, 14, 15, 20, 25, 30, 35, 38, 40, 45, 50) or N == max_N:
            print(
                f"  [E_{N:2d}] deg=({len(P_num_int)-1}, {len(P_den_int)-1}), "
                f"gamma={gamma:.12f}, lam={lam:.12f}, g/lam={gamma/lam:.8f} ({dt}s)",
                flush=True,
            )

    # Plastic number rho = real root of x^3 - x - 1 = 0 (t = 1/x satisfies 1 - t^2 - t^3 = 0)
    rho_inv = find_smallest_positive_root_exact_80bit([1, 0, -1, -1], iters=80)
    rho = float(F(1) / rho_inv)

    # Asymptotic extrapolation of gamma_{E_N}
    gammas = [(N, results_N[f"E{N}"]["gamma_float"]) for N in range(10, max_N + 1)]
    diffs = [(N, gammas[i][1] - gammas[i - 1][1]) for i, (N, _) in enumerate(gammas) if i > 0]
    diff_ratios = [
        (diffs[i][0], round(diffs[i][1] / diffs[i - 1][1], 8))
        for i in range(1, len(diffs))
    ]
    # Aitken delta-squared on the last three gammas
    g_a, g_b, g_c = gammas[-3][1], gammas[-2][1], gammas[-1][1]
    aitken_gamma = g_c - ((g_c - g_b) ** 2) / (g_c - 2 * g_b + g_a)

    # Also test exact rational series/extrapolation using 80-bit Fractions
    t0_list = [F(results_N[f"E{N}"]["t0_frac_80bit"]) for N in range(max_N - 4, max_N + 1)]
    g_exact_list = [F(1) / t for t in t0_list]
    ga, gb, gc = g_exact_list[-3], g_exact_list[-2], g_exact_list[-1]
    aitken_frac = gc - ((gc - gb) * (gc - gb)) / (gc - 2 * gb + ga)
    # Richardson / second-order Aitken on geometric convergence
    # Check ratio of diffs
    last_r = (gc - gb) / (gb - ga)

    # LLL integer relation search on gamma_{E_{max_N}} and aitken_frac for degrees 2..6
    minpoly_candidates = lll_minpoly_search(float(aitken_frac), max_deg=6, scale=10**11)
    minpoly_lastN = lll_minpoly_search(float(gc), max_deg=6, scale=10**13)

    return {
        "max_N": max_N,
        "total_elapsed_sec": round(time.perf_counter() - t_all, 3),
        "steinberg_A_r_sign_checks": steinberg_checks,
        "run1542_E9_to_E14_exact_match": True,
        "plastic_number_rho": round(rho, 14),
        "ladder": results_N,
        "asymptotics": {
            "last_diff_ratio_delta_gamma": round(float(last_r), 10),
            "tail_diff_ratios": diff_ratios[-10:],
            "gamma_at_E38": results_N["E38"]["gamma_float"] if "E38" in results_N else None,
            "gamma_at_max_N": results_N[f"E{max_N}"]["gamma_float"],
            "aitken_extrapolated_gamma_inf": round(float(aitken_frac), 12),
            "gap_below_plastic_rho": round(rho - float(aitken_frac), 12),
            "gamma_inf_over_rho": round(float(aitken_frac) / rho, 10),
            "minpoly_search_aitken_approx": minpoly_candidates,
            "minpoly_search_lastN_approx": minpoly_lastN,
        },
    }


def lll_minpoly_search(x_val, max_deg=6, scale=10**11):
    """Pure-Python exact integer LLL to look for small-coefficient polynomials vanishing near x_val."""
    out = []
    for deg in range(2, max_deg + 1):
        # Lattice basis: (deg+1) rows of length (deg+2): [e_k, round(scale * x^k)]
        rows = []
        for k in range(deg + 1):
            row = [0] * (deg + 2)
            row[k] = 1
            row[deg + 1] = int(round(scale * (x_val ** k)))
            rows.append(row)
        reduced = _lll_reduce(rows)
        best = min(reduced, key=lambda r: sum(c * c for c in r[:-1]) + (abs(r[-1]) / scale) ** 2)
        coeffs = best[:-1]
        # Evaluate polynomial at x_val
        poly_val = sum(coeffs[k] * (x_val ** k) for k in range(deg + 1))
        out.append({
            "deg": deg,
            "coeffs_asc": coeffs,
            "residual_at_x": poly_val,
            "max_abs_coeff": max(abs(c) for c in coeffs),
        })
    return out


def _lll_reduce(basis):
    """Standard exact/Fraction LLL basis reduction (delta = 3/4)."""
    n = len(basis)
    B = [list(r) for r in basis]
    m = len(B[0])

    def dot(u, v):
        return sum(a * b for a, b in zip(u, v))

    def gram_schmidt():
        ortho = []
        mu = [[F(0)] * n for _ in range(n)]
        norm2 = [F(0)] * n
        for i in range(n):
            v = [F(x) for x in B[i]]
            for j in range(i):
                if norm2[j] == 0:
                    continue
                mu[i][j] = F(dot(B[i], ortho[j])) / norm2[j]
                v = [v[k] - mu[i][j] * ortho[j][k] for k in range(m)]
            ortho.append(v)
            norm2[i] = dot(v, v)
        return mu, norm2

    mu, norm2 = gram_schmidt()
    k = 1
    while k < n:
        for j in range(k - 1, -1, -1):
            q = round(float(mu[k][j]))
            if q != 0:
                B[k] = [B[k][c] - q * B[j][c] for c in range(m)]
                mu, norm2 = gram_schmidt()
        if norm2[k] >= (F(3, 4) - mu[k][k - 1] * mu[k][k - 1]) * norm2[k - 1]:
            k += 1
        else:
            B[k], B[k - 1] = B[k - 1], B[k]
            mu, norm2 = gram_schmidt()
            k = max(k - 1, 1)
    return B


# ---------------------------------------------------------------------------
# Part 2: 500,000-bounce E_10 block entropy, Lempel-Ziv, & 9D Lyapunov spectrum
# ---------------------------------------------------------------------------

def fast_kgram_entropies(seqs, max_m=11):
    """Compute exact m-gram entropies H_1..H_{max_m}, distinct counts V(m),
    Miller-Madow biases, and conditional entropies h_k = H_{k+1} - H_k (k = 0..max_m-1).
    Uses 4-bit packed integer k-grams for speed.
    """
    H = {}
    V = {}
    N_tot = {}
    mm_bias = {}
    for m in range(1, max_m + 1):
        mask = (1 << (4 * m)) - 1
        cnt = Counter()
        for seq in seqs:
            code = 0
            for idx, s in enumerate(seq):
                code = ((code << 4) | (s - 1)) & mask
                if idx + 1 >= m:
                    cnt[code] += 1
        tot = sum(cnt.values())
        N_tot[m] = tot
        V[m] = len(cnt)
        H[m] = shannon_entropy_nats(cnt.values())
        mm_bias[m] = (len(cnt) - 1) / (2.0 * tot)

    cond_h = {"h_0": H[1]}
    cond_h_mm = {"h_0_mm": H[1] + mm_bias[1]}
    for k in range(1, max_m):
        cond_h[f"h_{k}"] = H[k + 1] - H[k]
        cond_h_mm[f"h_{k}_mm"] = (H[k + 1] + mm_bias[k + 1]) - (H[k] + mm_bias[k])

    return {
        "H_block_nats": {f"H_{m}": round(H[m], 8) for m in range(1, max_m + 1)},
        "V_distinct": {f"V_{m}": V[m] for m in range(1, max_m + 1)},
        "N_windows": {f"N_{m}": N_tot[m] for m in range(1, max_m + 1)},
        "miller_madow_bias": {f"m_{m}": round(mm_bias[m], 8) for m in range(1, max_m + 1)},
        "h_cond_nats": {k: round(v, 8) for k, v in cond_h.items()},
        "h_cond_mm_nats": {k: round(v, 8) for k, v in cond_h_mm.items()},
    }


def lz78_entropy_rate(seq_bytes):
    """LZ78 incremental parsing entropy rate c_78 * ln(c_78) / n (nats/symbol)."""
    n = len(seq_bytes)
    seen = set()
    c = 0
    i = 0
    while i < n:
        j = i + 1
        while j <= n and seq_bytes[i:j] in seen:
            j += 1
        if j <= n:
            seen.add(seq_bytes[i:j])
        c += 1
        i = j
    return (c * math.log(c)) / n, c


def lz76_entropy_rate(seq_bytes):
    """LZ76 exhaustive parsing entropy rate c_76 * ln(n) / n (nats/symbol)."""
    n = len(seq_bytes)
    c = 0
    i = 0
    while i < n:
        pos = 0
        L = 1
        while i + L <= n:
            p = seq_bytes.find(seq_bytes[i : i + L], pos, i + L - 1)
            if p == -1:
                break
            pos = p
            while i + L < n and seq_bytes[pos + L] == seq_bytes[i + L]:
                L += 1
            L += 1
            pos += 1
        c += 1
        i += L
    return (c * math.log(n)) / n, c


def kontoyiannis_entropy_rate(seq_bytes, n_samples=4000):
    """Kontoyiannis (1998) / Grassberger match-length estimator on expanding history."""
    n = len(seq_bytes)
    start = min(5000, n // 10)
    end = n - 200
    step = max(1, (end - start) // n_samples)
    ratios = []
    lengths = []
    for i in range(start, end, step):
        # Find longest match of seq_bytes[i:] starting before i
        pos = 0
        L = 1
        while i + L <= n:
            p = seq_bytes.find(seq_bytes[i : i + L], pos, i + L - 1)
            if p == -1:
                break
            pos = p
            while i + L < n and seq_bytes[pos + L] == seq_bytes[i + L]:
                L += 1
            L += 1
            pos += 1
        ratios.append(L / math.log(i))
        lengths.append(L)
    mean_ratio = sum(ratios) / len(ratios)
    return 1.0 / mean_ratio, sum(lengths) / len(lengths), len(ratios)


def vec_to_scaled_floats(v):
    """Convert arbitrarily large integer vector v to float list scaled down by 2^s without OverflowError."""
    max_bits = max(abs(x).bit_length() for x in v)
    shift = max(0, max_bits - 60)
    if shift == 0:
        return [float(x) for x in v]
    return [float(x >> shift) for x in v]


def mgs_qr_columns(cols, log_norms):
    """Modified Gram-Schmidt QR on list of column vectors (in-place update of cols & log_norms).
    Returns orthonormalized columns (d x k)."""
    k = len(cols)
    d = len(cols[0])
    for j in range(k):
        cj = cols[j]
        for i in range(j):
            ci = cols[i]
            dot = sum(ci[r] * cj[r] for r in range(d))
            if dot != 0.0:
                for r in range(d):
                    cj[r] -= dot * ci[r]
        nrm2 = sum(x * x for x in cj)
        nrm = math.sqrt(nrm2)
        if nrm > 0.0:
            inv = 1.0 / nrm
            for r in range(d):
                cj[r] *= inv
            log_norms[j] += math.log(nrm)


def build_perp_basis_9d(C10, v_int):
    """Construct Euclidean orthonormal basis (9 columns of length 10) for v^perp in II_{9,1}."""
    vf = vec_to_scaled_floats(v_int)
    # Normal covector w = C10 * v
    w = [sum(C10[i][j] * vf[j] for j in range(10)) for i in range(10)]
    wnrm = math.sqrt(sum(x * x for x in w))
    w = [x / wnrm for x in w]
    # Find 9 standard basis vectors most orthogonal to w, then Gram-Schmidt
    piv = max(range(10), key=lambda i: abs(w[i]))
    cols = []
    for i in range(10):
        if i == piv:
            continue
        col = [1.0 if r == i else 0.0 for r in range(10)]
        dot = w[i]
        for r in range(10):
            col[r] -= dot * w[r]
        cols.append(col)
    dummy = [0.0] * 9
    mgs_qr_columns(cols, dummy)
    return cols


def lyapunov_spectrum_trajectory(C10, adj10, v_init, seq, qr_interval=1):
    """Track TWO 9D tangent-space Lyapunov spectra along a billiard_reduce trajectory (shape, not a result):
    1) Linear O(9,1) cocycle S_i on the 9D tangent space v_t^perp in II_{9,1} (Euclidean metric in R^10).
    2) Projective 9D Klein/web chart z = v / v[9] Jacobian d(z')/dz along s_i.
    """
    B = len(seq)
    nbrs = [tuple(j for j in range(10) if j != i and C10[i][j] == -1) for i in range(10)]

    # Initialize Mode A (10x9 columns in v_init^perp)
    cols_A = build_perp_basis_9d(C10, v_init)
    log_A = [0.0] * 9

    # Initialize Mode B (9x9 columns = identity in R^9 for z = (v[0]..v[8]) / v[9])
    cols_B = [[1.0 if r == c else 0.0 for r in range(9)] for c in range(9)]
    log_B = [0.0] * 9

    # Integer state for exact z = v/v[9] at s_10 bounces
    cur = list(v_init)
    p = pairing_vec(C10, cur)

    for step_idx, sym in enumerate(seq):
        i = sym - 1
        nb = nbrs[i]

        # Mode A update: apply s_i to each column of cols_A (modifies only row i)
        for col in cols_A:
            col[i] = -col[i] + sum(col[j] for j in nb)

        # Mode B update: Jacobian of z -> z' under s_i
        if i <= 7:
            for col in cols_B:
                col[i] = -col[i] + sum(col[j] for j in nb)
        elif i == 8:
            # z'_8 = -z_8 + z_7 + 1 -> row 8 becomes -row 8 + row 7
            for col in cols_B:
                col[8] = -col[8] + col[7]
        else:
            # i == 9 (s_10): z'_k = z_k / (z_8 - 1) for k = 0..8
            # Compute exact z_0..z_8 right before s_10 without overflow
            vs = vec_to_scaled_floats(cur)
            L_val = vs[9]
            z = [vs[k] / L_val for k in range(9)]
            denom = z[8] - 1.0  # = f / L > 0 (Wait: in billiard_reduce, L > f > 0, so z_8 - 1 = f/L in (0, 1))
            inv_d = 1.0 / denom
            inv_d2 = inv_d * inv_d
            for col in cols_B:
                c8 = col[8]
                for k in range(8):
                    col[k] = col[k] * inv_d - z[k] * inv_d2 * c8
                col[8] = -c8 * inv_d2

        # Advance exact integer vector cur
        c = p[i]
        cur[i] -= c
        for j in adj10[i]:
            p[j] -= c * C10[j][i]

        # QR re-orthonormalization
        if i == 9 or ((step_idx + 1) % qr_interval == 0) or (step_idx + 1 == B):
            mgs_qr_columns(cols_A, log_A)
            mgs_qr_columns(cols_B, log_B)

    spec_A = sorted([x / B for x in log_A], reverse=True)
    spec_B = sorted([x / B for x in log_B], reverse=True)
    return spec_A, spec_B


def run_billiard_500k(gamma_e10, ln_gamma_e10):
    t_start = time.perf_counter()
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

    # 10 trajectories x 50,000 bounces = 500,000 bounces for min_idx
    specs_500k = [
        ("traj_01_w9", "w9", 50000, 154901),
        ("traj_02_w9", "w9", 50000, 154902),
        ("traj_03_w9", "w9", 50000, 154903),
        ("traj_04_w1", "w1", 50000, 154904),
        ("traj_05_w1", "w1", 50000, 154905),
        ("traj_06_w1", "w1", 50000, 154906),
        ("traj_07_w8", "w8", 50000, 154907),
        ("traj_08_w8", "w8", 50000, 154908),
        ("traj_09_w4", "w4", 50000, 154909),
        ("traj_10_w4", "w4", 50000, 154910),
    ]

    # 10 trajectories x 20,000 bounces = 200,000 bounces for max_neg
    specs_200k = [
        ("traj_01_w9", "w9", 20000, 154921),
        ("traj_02_w9", "w9", 20000, 154922),
        ("traj_03_w9", "w9", 20000, 154923),
        ("traj_04_w1", "w1", 20000, 154924),
        ("traj_05_w1", "w1", 20000, 154925),
        ("traj_06_w1", "w1", 20000, 154926),
        ("traj_07_w8", "w8", 20000, 154927),
        ("traj_08_w8", "w8", 20000, 154928),
        ("traj_09_w4", "w4", 20000, 154929),
        ("traj_10_w4", "w4", 20000, 154930),
    ]

    # Step 1: Generate walks and reduce
    def run_rule_batch(specs, rule_name, strategy):
        t_b = time.perf_counter()
        seqs = []
        v_inits = []
        lbs = []
        s10_counts = []
        epochs_all = []
        for label, orb_name, length, seed in specs:
            v0, m2, L0 = orbits_map[orb_name]
            v_init = random_outward_walk(C10, adj10, v0, length, seed)
            assert -pair10(C10, v_init, v_init) == m2
            L_init = v_init[9]
            lambda_bounce = (math.log(L_init) - math.log(L0)) / length
            res = billiard_reduce(C10, adj10, v_init, strategy=strategy, max_steps=length + 100, track_swaps=False)
            assert res["v0"] == v0 and res["bounces"] == length
            seqs.append(res["seq"])
            v_inits.append(v_init)
            lbs.append(lambda_bounce)
            s10_counts.append(res["s10_bounces"])
            _, int_ep = kasner_epochs(res["seq"])
            epochs_all.extend(int_ep)

        total_b = sum(len(s) for s in seqs)
        c1 = [0] * 10
        for s in seqs:
            for sym in s:
                c1[sym - 1] += 1
        wm = wall_metrics(c1, total_b)
        lb_mean = sum(lbs) / len(lbs)
        lb_std = math.sqrt(sum((x - lb_mean) ** 2 for x in lbs) / len(lbs))

        # High-depth block entropies k = 0..10 (m = 1..11)
        block_ent = fast_kgram_entropies(seqs, max_m=11)

        # Lempel-Ziv estimators (per-trajectory and pooled)
        per_lz78 = []
        per_lz76 = []
        per_konto = []
        for s in seqs:
            b = bytes([x - 1 for x in s])
            r78, _ = lz78_entropy_rate(b)
            r76, _ = lz76_entropy_rate(b)
            rk, _, _ = kontoyiannis_entropy_rate(b, n_samples=1000)
            per_lz78.append(r78)
            per_lz76.append(r76)
            per_konto.append(rk)

        pooled_bytes = b"".join(bytes([x - 1 for x in s]) for s in seqs)
        pooled_r78, pooled_c78 = lz78_entropy_rate(pooled_bytes)
        pooled_r76, pooled_c76 = lz76_entropy_rate(pooled_bytes)
        pooled_rk, pooled_mean_L, pooled_nsamp = kontoyiannis_entropy_rate(pooled_bytes, n_samples=3000)

        # 9D Lyapunov spectra (Mode A: v^perp linear O(9,1); Mode B: 9D projective z = v/L)
        # First verify qr_interval=1 vs qr_interval=25 on trajectory 0 (prefix 5000 bounces)
        qr_check_diff = None
        if rule_name == "min_idx":
            sA_1, sB_1 = lyapunov_spectrum_trajectory(C10, adj10, v_inits[0], seqs[0][:5000], qr_interval=1)
            sA_25, sB_25 = lyapunov_spectrum_trajectory(C10, adj10, v_inits[0], seqs[0][:5000], qr_interval=25)
            qr_check_diff = max(max(abs(a - b) for a, b in zip(sA_1, sA_25)), max(abs(a - b) for a, b in zip(sB_1, sB_25)))
            assert qr_check_diff < 5e-4, f"QR interval discrepancy: {qr_check_diff}"

        specs_A = []
        specs_B = []
        for v_init, s in zip(v_inits, seqs):
            sA, sB = lyapunov_spectrum_trajectory(C10, adj10, v_init, s, qr_interval=25)
            specs_A.append(sA)
            specs_B.append(sB)

        mean_A = [sum(sp[k] for sp in specs_A) / len(specs_A) for k in range(9)]
        std_A = [math.sqrt(sum((sp[k] - mean_A[k]) ** 2 for sp in specs_A) / len(specs_A)) for k in range(9)]
        mean_B = [sum(sp[k] for sp in specs_B) / len(specs_B) for k in range(9)]
        std_B = [math.sqrt(sum((sp[k] - mean_B[k]) ** 2 for sp in specs_B) / len(specs_B)) for k in range(9)]

        pesin_pos_sum_A = sum(max(x, 0.0) for x in mean_A)
        pesin_pos_sum_B = sum(max(x, 0.0) for x in mean_B)
        # Also top 8 of Mode B (transverse) vs all 9
        pesin_top8_B = sum(max(x, 0.0) for x in mean_B[1:])

        dt_b = round(time.perf_counter() - t_b, 3)
        print(
            f"  [Billiard {rule_name}, {total_b} bounces ({dt_b}s)] "
            f"h_10={block_ent['h_cond_nats']['h_10']:.6f}, "
            f"LZ78={pooled_r78:.6f}, LZ76={pooled_r76:.6f}, Konto={pooled_rk:.6f}, "
            f"8*lam={8*lb_mean:.6f}, Pesin_B(top8/all9)=({pesin_top8_B:.6f}/{pesin_pos_sum_B:.6f})",
            flush=True,
        )

        return {
            "rule": rule_name,
            "total_bounces": total_b,
            "num_trajectories": len(seqs),
            "bounces_per_trajectory": len(seqs[0]),
            "elapsed_sec": dt_b,
            "wall_pcts": wm["wall_pcts_approx"],
            "l1_cond_e9_vs_delta30": wm["l1_dist_cond_e9_vs_delta30_approx"],
            "interior_epochs": dist_summary(epochs_all),
            "s10_bounces_mean": round(sum(s10_counts) / len(s10_counts), 2),
            "lambda_billiard_shape_not_result": {
                "mean": round(lb_mean, 8),
                "std": round(lb_std, 8),
                "eight_times_lambda": round(8.0 * lb_mean, 8),
                "nine_times_lambda": round(9.0 * lb_mean, 8),
                "ten_times_lambda": round(10.0 * lb_mean, 8),
            },
            "block_entropy_k0_to_10_shape_not_result": block_ent,
            "lempel_ziv_shape_not_result": {
                "per_traj_lz78_mean": round(sum(per_lz78) / len(per_lz78), 8),
                "per_traj_lz78_std": round(math.sqrt(sum((x - sum(per_lz78)/len(per_lz78))**2 for x in per_lz78)/len(per_lz78)), 8),
                "pooled_lz78": round(pooled_r78, 8),
                "pooled_lz78_phrases": pooled_c78,
                "per_traj_lz76_mean": round(sum(per_lz76) / len(per_lz76), 8),
                "pooled_lz76": round(pooled_r76, 8),
                "pooled_lz76_phrases": pooled_c76,
                "per_traj_kontoyiannis_mean": round(sum(per_konto) / len(per_konto), 8),
                "pooled_kontoyiannis": round(pooled_rk, 8),
                "pooled_kontoyiannis_mean_match_len": round(pooled_mean_L, 4),
                "pooled_kontoyiannis_samples": pooled_nsamp,
            },
            "lyapunov_spectrum_9d_shape_not_result": {
                "qr_interval_1_vs_25_5k_max_diff": round(qr_check_diff, 10) if qr_check_diff is not None else None,
                "mode_A_linear_v_perp_mean": [round(x, 8) for x in mean_A],
                "mode_A_linear_v_perp_std": [round(x, 8) for x in std_A],
                "mode_A_pesin_pos_sum": round(pesin_pos_sum_A, 8),
                "mode_B_projective_z_mean": [round(x, 8) for x in mean_B],
                "mode_B_projective_z_std": [round(x, 8) for x in std_B],
                "mode_B_pesin_pos_sum_all9": round(pesin_pos_sum_B, 8),
                "mode_B_pesin_sum_transverse8": round(pesin_top8_B, 8),
                "mode_B_lambda_ratios_to_lambda_billiard": [round(x / lb_mean, 6) for x in mean_B],
            },
            "comparisons_to_weyl_top_entropy": {
                "gamma_E10": round(gamma_e10, 10),
                "ln_gamma_E10_nats": round(ln_gamma_e10, 8),
                "h_10_over_ln_gamma": round(block_ent["h_cond_nats"]["h_10"] / ln_gamma_e10, 6),
                "lz78_over_ln_gamma": round(pooled_r78 / ln_gamma_e10, 6),
                "lz76_over_ln_gamma": round(pooled_r76 / ln_gamma_e10, 6),
                "kontoyiannis_over_ln_gamma": round(pooled_rk / ln_gamma_e10, 6),
                "eight_lambda_over_ln_gamma": round((8.0 * lb_mean) / ln_gamma_e10, 6),
                "pesin_B_trans8_over_ln_gamma": round(pesin_top8_B / ln_gamma_e10, 6),
                "pesin_B_all9_over_ln_gamma": round(pesin_pos_sum_B / ln_gamma_e10, 6),
            },
        }

    res_min = run_rule_batch(specs_500k, "min_idx", "min_idx")
    res_mneg = run_rule_batch(specs_200k, "max_neg", "max_pair")

    return {
        "total_elapsed_sec": round(time.perf_counter() - t_start, 3),
        "min_idx_500k": res_min,
        "max_neg_200k": res_mneg,
    }


def main():
    t0 = time.perf_counter()
    os.makedirs("<local-path>", exist_ok=True)

    print("[Run 1549] Part 1: Fast O(N^2) Factored Poincare Ladder W(E_9)..W(E_50)...", flush=True)
    part1 = run_factored_poincare_ladder(max_N=50)
    asym = part1["asymptotics"]
    print(
        f"  [Part 1 Asymptotics] gamma_E38={asym['gamma_at_E38']}, gamma_E50={asym['gamma_at_max_N']}, "
        f"Aitken_gamma_inf={asym['aitken_extrapolated_gamma_inf']}, "
        f"Plastic_rho={part1['plastic_number_rho']}, gap={asym['gap_below_plastic_rho']}",
        flush=True,
    )

    print("[Run 1549] Part 2: E_10 500k Billiard Entropy, LZ, & 9D Lyapunov Spectrum...", flush=True)
    gamma_e10 = part1["ladder"]["E10"]["gamma_float"]
    ln_gamma_e10 = part1["ladder"]["E10"]["ln_gamma_float"]
    part2 = run_billiard_500k(gamma_e10, ln_gamma_e10)

    elapsed = round(time.perf_counter() - t0, 3)
    results = {
        "meta": {
            "run": 1549,
            "date": "2026-11-28",
            "elapsed_sec": elapsed,
            "python_version": sys.version.split()[0],
        },
        "part1_poincare_ladder_to_E50": part1,
        "part2_billiard_500k_pesin_shape_not_result": part2,
    }

    out_path = "<local-path>"
    with open(out_path, "w") as f:
        json.dump(results, f, indent=2)

    print(f"\n[Run 1549] Finished in {elapsed}s -> {out_path}", flush=True)


if __name__ == "__main__":
    main()

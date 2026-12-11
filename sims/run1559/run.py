"""Run 1559 (Wave 17B):
Part 1: Exact Steinberg Poincare values W_{E_N}(-1), 1/W_{E_N}(-1), W_{E_N}(1/2),
        50-digit dominant-pole residues R_N (N = 10..20), c_n cross-checks,
        E_{10} subdominant poles inside |t| <= 1, and 1/W_{E_{10}}(t) Taylor series at t = 1.
Part 2: Modular forms (phi, eta, E_4, E_6, Delta, j, Theta_{E_8}^{(P_F)}, p_8)
        at clean-crystal canonical nomes + S-duality check + E_{10} Kac-Moody level ratios.
Part 3: Parameter-free exponential Koide scan Q(exp(c * x)) on (G_0^+-)^T G_0^+- cubics
        and E_{13..38} pocket norms, plus exact Koide-2/3 scales c^*.
Part 4: E_{10} hyperbolic periodic-orbit & billiard dimensionless ratio ledger (shape, not a result).

Clean crystal only (tower/e8.py, tower/stack.py, sims/run1542, run1547, run1549, run1550, run1554, run1555, run1556).
Pure Python 3.9.6 stdlib only (int, Fraction, Decimal, math, cmath, json).
Zero comparisons or tuning against experimental measurements.
"""
import cmath
import decimal
import json
import math
import os
import sys
import time
from collections import Counter
from fractions import Fraction as F

sys.path.insert(0, "<local-path>")

from tower import e8, stack  # noqa: E402
from sims.run1542.run import bipartite_order_E_N, charpoly_int_fast, coxeter_matrix_T_N  # noqa: E402
from sims.run1549.run import (  # noqa: E402
    _cyclotomic_int_polys,
    _degs_to_cyclo_exp,
    _int_poly_div_if_exact,
    ade_degrees_if_finite,
    build_cN,
    cyclo_poly_from_exp,
    eval_int_poly_at_frac,
    find_smallest_positive_root_exact_80bit,
    lll_minpoly_search,
    poly_div_phi_if_exact,
    precompute_E8_components,
    series_coeffs_int,
    sum_cyclo_rat_terms,
)

D = decimal.Decimal
decimal.getcontext().prec = 85


def fr(x):
    x = F(x)
    return str(x.numerator) if x.denominator == 1 else f"{x.numerator}/{x.denominator}"


def dec_str(x, dp=50):
    """Format Decimal to fixed dp decimal places or clean scientific if very small/large."""
    x = D(x)
    if x == 0:
        return "0." + "0" * dp
    ax = abs(x)
    if ax < D("1e-6") or ax >= D("1e20"):
        return f"{x:.{dp}e}"
    q = D(10) ** (-dp)
    return str(x.quantize(q))


def compute_pi_dec(prec=220):
    """Machin's formula pi/4 = 4*atan(1/5) - atan(1/239) at high Decimal precision."""
    with decimal.localcontext() as ctx:
        ctx.prec = prec + 20
        def atan_inv(n_int):
            inv_n = D(1) / D(n_int)
            inv_n2 = inv_n * inv_n
            term = inv_n
            s = term
            k = 1
            while True:
                term = -term * inv_n2
                denom = 2 * k + 1
                add = term / D(denom)
                if abs(add) < D(10) ** (-(prec + 15)):
                    break
                s += add
                k += 1
            return s
        pi_val = 16 * atan_inv(5) - 4 * atan_inv(239)
        return +pi_val


PI_220 = compute_pi_dec(220)


def pi_at_prec():
    return +PI_220


def dec_poly_eval(coeffs_asc, x):
    acc = D(0)
    for c in reversed(coeffs_asc):
        acc = acc * x + D(c)
    return acc


def dec_poly_deriv_eval(coeffs_asc, x):
    acc = D(0)
    for deg_idx in range(len(coeffs_asc) - 1, 0, -1):
        acc = acc * x + D(deg_idx) * D(coeffs_asc[deg_idx])
    return acc


def dec_poly_root_newton(coeffs_asc, init_x, tol=D("1e-72"), max_iter=40):
    x = D(init_x)
    for _ in range(max_iter):
        fx = dec_poly_eval(coeffs_asc, x)
        dfx = dec_poly_deriv_eval(coeffs_asc, x)
        assert dfx != 0, "Zero derivative in Newton"
        step = fx / dfx
        x -= step
        if abs(step) < tol:
            break
    fx_final = dec_poly_eval(coeffs_asc, x)
    assert abs(fx_final) < D("1e-62"), f"Residual too large: {fx_final}"
    return x


def eval_int_poly_at_frac_exact(p_int, q_frac):
    q_frac = F(q_frac)
    val = F(0)
    for c in reversed(p_int):
        val = val * q_frac + c
    return val


# ---------------------------------------------------------------------------
# Complex Decimal helpers for high-precision subdominant pole refinement
# ---------------------------------------------------------------------------

def cdec_mul(a, b):
    return (a[0] * b[0] - a[1] * b[1], a[0] * b[1] + a[1] * b[0])


def cdec_div(a, b):
    den = b[0] * b[0] + b[1] * b[1]
    return ((a[0] * b[0] + a[1] * b[1]) / den, (a[1] * b[0] - a[0] * b[1]) / den)


def cdec_abs(a):
    return (a[0] * a[0] + a[1] * a[1]).sqrt()


def cdec_poly_eval_and_deriv(coeffs_asc, z):
    re, im = D(0), D(0)
    dre, dim = D(0), D(0)
    for c in reversed(coeffs_asc):
        # deriv: d = d*z + val
        dre, dim = dre * z[0] - dim * z[1] + re, dre * z[1] + dim * z[0] + im
        # val: val = val*z + c
        re, im = re * z[0] - im * z[1] + D(c), re * z[1] + im * z[0]
    return (re, im), (dre, dim)


def aberth_ehrlich_roots(coeffs_asc, max_iter=1200):
    """Find all complex roots of polynomial sum c_k z^k using Aberth-Ehrlich."""
    coeffs = list(coeffs_asc)
    while coeffs and coeffs[-1] == 0:
        coeffs.pop()
    d = len(coeffs) - 1
    if d <= 0:
        return []
    lead = float(coeffs[-1])
    norm_c = [float(c) / lead for c in coeffs]

    def eval_p_dp(z):
        val = 0j
        dval = 0j
        for c in reversed(norm_c):
            dval = dval * z + val
            val = val * z + c
        return val, dval

    # Cauchy radius bound
    R = 1.0 + max(abs(c) for c in norm_c[:-1])
    # Better geometric mean radius: (|c_0|)^{1/d}
    r0 = max(0.5, min(R, (abs(norm_c[0]) ** (1.0 / d)) * 1.15 if norm_c[0] != 0 else 1.0))
    roots = []
    for k in range(d):
        angle = 2.0 * math.pi * k / d + 0.3719283
        rad = r0 * (1.0 + 0.03 * math.sin(1.7 * k))
        roots.append(complex(rad * math.cos(angle), rad * math.sin(angle)))

    for it in range(max_iter):
        max_step = 0.0
        for i in range(d):
            zi = roots[i]
            val, dval = eval_p_dp(zi)
            if abs(val) < 1e-15:
                continue
            if abs(dval) < 1e-30:
                continue
            w = val / dval
            s = 0j
            for j in range(d):
                if i != j:
                    diff = zi - roots[j]
                    if abs(diff) > 1e-30:
                        s += 1.0 / diff
            denom = 1.0 - w * s
            step = w / denom if abs(denom) > 1e-30 else w
            roots[i] = zi - step
            if abs(step) > max_step:
                max_step = abs(step)
        if max_step < 1e-13:
            break
    return roots


def refine_complex_root_dec(coeffs_asc, z_init, tol=D("1e-55"), max_iter=35):
    z = (D(repr(z_init.real)), D(repr(z_init.imag)))
    for _ in range(max_iter):
        fz, dfz = cdec_poly_eval_and_deriv(coeffs_asc, z)
        if cdec_abs(dfz) == 0:
            break
        step = cdec_div(fz, dfz)
        z = (z[0] - step[0], z[1] - step[1])
        if cdec_abs(step) < tol:
            break
    fz_fin, _ = cdec_poly_eval_and_deriv(coeffs_asc, z)
    return z, cdec_abs(fz_fin)


# ---------------------------------------------------------------------------
# PART 1: Poincare Rational Values, Dominant-Pole Residues, Subdominant Poles
# ---------------------------------------------------------------------------

def build_poincare_rational_ladder(max_N=24):
    """Build exact reduced (P_N, Q_N) with W_{E_N}(t) = P_N(t)/Q_N(t) for N = 8..max_N."""
    max_m = max(30, 2 * max_N)
    phis = _cyclotomic_int_polys(max_m)
    comp_data, exp_e8 = precompute_E8_components(phis, max_m)

    A_exp = {r: _degs_to_cyclo_exp(list(range(2, r + 2)), max_m) for r in range(max_N + 1)}
    A_shift = {r: r * (r + 1) // 2 for r in range(max_N + 1)}

    CN_max = build_cN(max_N)
    nbrs_max = [tuple(j for j in range(max_N) if j != i and CN_max[i][j] == -1) for i in range(max_N)]
    adj_max = lambda u: nbrs_max[u]

    H_rat = {}
    for m in range(9, max_N + 1):
        terms = []
        tail = list(range(8, m))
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

    poincare = {}
    poincare[8] = (cyclo_poly_from_exp(exp_e8, phis, max_m), [1])

    inv_P = {}
    for N in range(9, max_N + 1):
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

        if N == 9:
            inv_PN = (FN_num, FN_exp)
        else:
            rec_terms = [(FN_num, FN_exp)]
            for m in range(9, N):
                r = max(0, N - m - 1)
                sh = A_shift[r]
                im_num, im_exp = inv_P[m]
                sgn = -1 if (m - 9) % 2 == 0 else 1
                num_s = [sgn * c for c in im_num]
                num = ([0] * sh + num_s) if sh > 0 else num_s
                exp = tuple(a + b for a, b in zip(im_exp, A_exp[r]))
                rec_terms.append((num, exp))
            rhs_num, rhs_exp = sum_cyclo_rat_terms(rec_terms, phis, max_m)
            inv_PN = ([-c for c in rhs_num], rhs_exp) if (N - 9) % 2 == 1 else (rhs_num, rhs_exp)

        inv_P[N] = inv_PN
        inv_num_int, inv_den_exp = inv_PN
        P_num_int = cyclo_poly_from_exp(inv_den_exp, phis, max_m)
        P_den_int = inv_num_int
        assert P_num_int[0] == 1 and P_den_int[0] == 1
        poincare[N] = (P_num_int, P_den_int)

    return poincare, phis


def poly_one_minus_t_taylor(poly_asc, order):
    """Return coefficients c_0..c_order of poly(1 - u) = sum c_k u^k in exact integers."""
    # poly(1 - u): substitute t = 1 - u by iterative Horner in u-series truncated to order
    cur = [0] * (order + 1)
    for c in reversed(poly_asc):
        # cur = cur * (1 - u) + c
        nxt = [0] * (order + 1)
        nxt[0] = cur[0] + c
        for k in range(1, order + 1):
            nxt[k] = cur[k] - cur[k - 1]
        cur = nxt
    return cur


def series_div_frac(num_u, den_u, order):
    """Exact Fraction Taylor series of num_u(u) / den_u(u) mod u^{order+1}, assuming den_u[0] != 0."""
    assert den_u[0] != 0
    a = []
    for k in range(order + 1):
        val = F(num_u[k]) if k < len(num_u) else F(0)
        for j in range(1, k + 1):
            if j < len(den_u) and den_u[j] != 0:
                val -= F(den_u[j]) * a[k - j]
        a.append(val / F(den_u[0]))
    return a


def run_part1():
    t0 = time.perf_counter()
    print("=== PART 1: Poincare Rational Values, Residues R_N, and E_{10} Poles ===")
    poincare, phis = build_poincare_rational_ladder(max_N=24)

    # 1a. Exact W_{E_N}(-1), 1/W_{E_N}(-1) for N = 8..24 and W_{E_N}(1/2) for N = 8..20
    eval_minus1 = {}
    eval_half = {}
    for N in range(8, 25):
        P_N, Q_N = poincare[N]
        p_m1 = eval_int_poly_at_frac_exact(P_N, -1)
        q_m1 = eval_int_poly_at_frac_exact(Q_N, -1)
        # Count multiplicity of (1 + t) = Phi_2(t) in P_N and Q_N
        mult_p = 0
        tmp = list(P_N)
        while True:
            q = poly_div_phi_if_exact(tmp, 2, [1, 1])
            if q is None:
                break
            tmp = q
            mult_p += 1
        mult_q = 0
        tmpq = list(Q_N)
        while True:
            q = poly_div_phi_if_exact(tmpq, 2, [1, 1])
            if q is None:
                break
            tmpq = q
            mult_q += 1

        if p_m1 == 0 and q_m1 != 0:
            w_m1_str = "0"
            inv_w_m1_str = f"pole (order {mult_p - mult_q})"
        elif q_m1 == 0 and p_m1 != 0:
            w_m1_str = f"pole (order {mult_q - mult_p})"
            inv_w_m1_str = "0"
        elif p_m1 != 0 and q_m1 != 0:
            w_val = F(p_m1, q_m1)
            inv_val = F(q_m1, p_m1)
            w_m1_str = fr(w_val)
            inv_w_m1_str = fr(inv_val)
        else:
            raise AssertionError(f"Unreduced (1+t) at N={N}")

        eval_minus1[f"E{N}"] = {
            "N": N,
            "P_deg": len(P_N) - 1,
            "Q_deg": len(Q_N) - 1,
            "mult_1_plus_t_in_P": mult_p,
            "mult_1_plus_t_in_Q": mult_q,
            "W_at_minus1": w_m1_str,
            "inv_W_at_minus1": inv_w_m1_str,
        }

        if N <= 20:
            p_half = eval_int_poly_at_frac_exact(P_N, F(1, 2))
            q_half = eval_int_poly_at_frac_exact(Q_N, F(1, 2))
            w_half = p_half / q_half
            w_half_dec = D(w_half.numerator) / D(w_half.denominator)
            # Cross-check against series sum_{n=0}^{320} c_n / 2^n for N <= 16
            ser_diff = None
            if N <= 16:
                c_320 = series_coeffs_int(P_N, Q_N, 320)
                partial_sum = D(0)
                pow2 = D(1)
                for cn in c_320:
                    partial_sum += D(cn) / pow2
                    pow2 *= 2
                ser_diff = float(abs(w_half_dec - partial_sum))
                assert ser_diff < 1e-45, f"W(1/2) series mismatch at N={N}: {ser_diff}"
            eval_half[f"E{N}"] = {
                "N": N,
                "W_at_half_exact": fr(w_half),
                "W_at_half_dec50": dec_str(w_half_dec, 50),
                "series_320_abs_diff": ser_diff,
            }

    print("  [1a] t = -1 summary (E_8..E_{24}):")
    for N in range(8, 25):
        r = eval_minus1[f"E{N}"]
        if N <= 16 or N in (20, 24):
            print(f"    E_{N:2d}: W(-1) = {r['W_at_minus1']}, 1/W(-1) = {r['inv_W_at_minus1']}")

    print("  [1a] W(1/2) sample:")
    for N in (8, 9, 10, 11, 12, 16):
        r = eval_half[f"E{N}"]
        print(f"    E_{N:2d}: W(1/2) = {r['W_at_half_dec50'][:24]}... (exact={r['W_at_half_exact'][:40]})")

    # 1b. Dominant-pole residues R_N for N = 10..20
    residues = {}
    for N in range(10, 21):
        P_N, Q_N = poincare[N]
        t_init_frac = find_smallest_positive_root_exact_80bit(Q_N, iters=80)
        t_N = dec_poly_root_newton(Q_N, D(t_init_frac.numerator) / D(t_init_frac.denominator))
        gamma_N = D(1) / t_N
        P_val = dec_poly_eval(P_N, t_N)
        Qp_val = dec_poly_deriv_eval(Q_N, t_N)
        R_N = -P_val / (t_N * Qp_val)

        # Cross-check against exact integer series c_n at n = 300 and n = 600 (and 1600 for E10)
        n_max_ser = 1600 if N == 10 else 600
        c_ser = series_coeffs_int(P_N, Q_N, n_max_ser)
        g300 = gamma_N ** 300
        g600 = gamma_N ** 600
        ratio_300 = D(c_ser[300]) / (R_N * g300)
        ratio_600 = D(c_ser[600]) / (R_N * g600)
        rel_err_300 = abs(ratio_300 - D(1))
        rel_err_600 = abs(ratio_600 - D(1))

        entry = {
            "N": N,
            "t_N_dec50": dec_str(t_N, 50),
            "gamma_N_dec50": dec_str(gamma_N, 50),
            "ln_gamma_N_dec50": dec_str(gamma_N.ln(), 50),
            "R_N_dec50": dec_str(R_N, 50),
            "c_300_over_R_gamma300": dec_str(ratio_300, 40),
            "rel_err_at_300": f"{rel_err_300:.6e}",
            "c_600_over_R_gamma600": dec_str(ratio_600, 40),
            "rel_err_at_600": f"{rel_err_600:.6e}",
        }
        if N == 10:
            g1600 = gamma_N ** 1600
            ratio_1600 = D(c_ser[1600]) / (R_N * g1600)
            rel_err_1600 = abs(ratio_1600 - D(1))
            entry["c_1600_over_R_gamma1600"] = dec_str(ratio_1600, 40)
            entry["rel_err_at_1600"] = f"{rel_err_1600:.6e}"
            print(f"    [E_10 n=1600] err@1600 = {rel_err_1600:.3e}")
        residues[f"E{N}"] = entry
        print(
            f"  [1b E_{N:2d}] gamma={dec_str(gamma_N, 15)}, R_N={dec_str(R_N, 15)}, "
            f"err@300={rel_err_300:.3e}, err@600={rel_err_600:.3e}"
        )

    # 1c. Exact 1/W_{E_{10}}(t) Taylor expansion at t = 1 up to (1 - t)^4 (and E_9 check)
    P_9, Q_9 = poincare[9]
    q9_u = poly_one_minus_t_taylor(Q_9, 4)
    p9_u = poly_one_minus_t_taylor(P_9, 4)
    P_10, Q_10 = poincare[10]
    q10_u = poly_one_minus_t_taylor(Q_10, 6)
    p10_u = poly_one_minus_t_taylor(P_10, 6)
    assert q10_u[0] == 0 and p10_u[0] != 0
    inv_w10_u = series_div_frac(q10_u, p10_u, 4)
    # Also compute d/dt (1/W_{E_N}(t))|_{t=1} for N = 10..20 when Q_N(1) == 0
    slopes_at_1 = {}
    for N in range(9, 21):
        PN, QN = poincare[N]
        q_u = poly_one_minus_t_taylor(QN, 2)
        p_u = poly_one_minus_t_taylor(PN, 2)
        if q_u[0] == 0:
            # 1/W(t) = a_1 (1-t) + ... => d/dt (1/W)|_{t=1} = -a_1
            a1 = F(q_u[1], p_u[0])
            slopes_at_1[f"E{N}"] = {"value_at_1": "0", "deriv_1_over_W_at_1": fr(-a1)}
        else:
            val1 = F(q_u[0], p_u[0])
            a1 = (F(q_u[1]) - val1 * F(p_u[1])) / F(p_u[0])
            slopes_at_1[f"E{N}"] = {"value_at_1": fr(val1), "deriv_1_over_W_at_1": fr(-a1)}

    print(
        f"  [1c] 1/W_{{E10}}(1 - u) = "
        + " + ".join(f"({fr(c)})*u^{k}" for k, c in enumerate(inv_w10_u))
    )
    print(f"  [1c] d/dt (1/W_{{E10}})|_{{t=1}} = {slopes_at_1['E10']['deriv_1_over_W_at_1']}")

    # 1d. Subdominant poles of W_{E_{10}}(t) inside |t| <= 1
    # Factor out (1 - t) and any cyclotomic Phi_m(t) (m <= 40) from Q_10
    Q10_red = list(Q_10)
    removed_factors = []
    while True:
        q = _int_poly_div_if_exact(Q10_red, [-1, 1])  # t - 1
        if q is None:
            break
        Q10_red = q
        removed_factors.append("t - 1")
    for m in range(2, 41):
        phi_m = phis[m]
        while True:
            q = poly_div_phi_if_exact(Q10_red, m, phi_m)
            if q is None:
                break
            Q10_red = q
            removed_factors.append(f"Phi_{m}")

    # Verify Q10_red at t = 1 and t = -1
    assert eval_int_poly_at_frac_exact(Q10_red, 1) != 0
    ae_roots = aberth_ehrlich_roots(Q10_red, max_iter=1500)
    assert len(ae_roots) == len(Q10_red) - 1

    # Check Vieta sum check on Q10_red
    vieta_sum_err = abs(sum(ae_roots) - (-Q10_red[-2] / Q10_red[-1]))
    # Refine roots with |z| <= 1.05 in 85-digit complex Decimal
    # Deduplicate conjugate pairs cleanly and also track all roots inside |z| <= 1 + 1e-6
    poles_inside_unit = []
    all_moduli = sorted(abs(z) for z in ae_roots)
    for z in ae_roots:
        if abs(z) <= 1.02:
            z_dec, res_abs = refine_complex_root_dec(Q10_red, z)
            assert res_abs < D("1e-50"), f"Complex root refinement failed: {res_abs}"
            mod = cdec_abs(z_dec)
            if mod <= D("1.0000000001"):
                arg_rad = math.atan2(float(z_dec[1]), float(z_dec[0]))
                poles_inside_unit.append({
                    "re_dec50": dec_str(z_dec[0], 50),
                    "im_dec50": dec_str(z_dec[1], 50),
                    "abs_dec50": dec_str(mod, 50),
                    "inv_abs_dec50": dec_str(D(1) / mod, 50),
                    "arg_over_pi": round(arg_rad / math.pi, 12),
                    "is_real": abs(z_dec[1]) < D("1e-40"),
                    "on_unit_circle": abs(mod - D(1)) < D("1e-35"),
                    "source": "Q10_red",
                })
    # Add removed factors (like t = 1)
    if "t - 1" in removed_factors:
        poles_inside_unit.append({
            "re_dec50": dec_str(D(1), 50),
            "im_dec50": dec_str(D(0), 50),
            "abs_dec50": dec_str(D(1), 50),
            "inv_abs_dec50": dec_str(D(1), 50),
            "arg_over_pi": 0.0,
            "is_real": True,
            "on_unit_circle": True,
            "source": "exact_factor_(t-1)_mult_" + str(removed_factors.count("t - 1")),
        })
    poles_inside_unit.sort(key=lambda r: (D(r["abs_dec50"]), abs(r["arg_over_pi"]), -D(r["re_dec50"])))

    # Also find closest roots strictly outside |t| > 1 (reciprocal pairs if palindromic!)
    outside_sample = sorted([abs(z) for z in ae_roots if abs(z) > 1.000001])[:6]

    # Real root scan of Q10_red on [-1, 1]
    real_roots_in_m1_1 = []
    steps = 2000
    prev_v = eval_int_poly_at_frac(Q10_red, -1, 1)
    for k in range(-steps + 1, steps + 1):
        cur_v = eval_int_poly_at_frac(Q10_red, k, steps)
        if cur_v == 0 or (prev_v > 0 and cur_v < 0) or (prev_v < 0 and cur_v > 0):
            real_roots_in_m1_1.append((k - 1) / steps)
        prev_v = cur_v

    print(f"  [1d] Q_10 deg={len(Q_10)-1}, removed_factors={removed_factors}, Q10_red deg={len(Q10_red)-1}")
    print(f"  [1d] Vieta sum err={vieta_sum_err:.3e}, real scan hits in [-1,1]={real_roots_in_m1_1}")
    print(f"  [1d] Poles of W_{{E10}}(t) with |t| <= 1 ({len(poles_inside_unit)} total):")
    for p in poles_inside_unit:
        print(
            f"       |t|={p['abs_dec50'][:18]}, 1/|t|={p['inv_abs_dec50'][:16]}, "
            f"arg/pi={p['arg_over_pi']:+.8f}, real={p['is_real']}, unit={p['on_unit_circle']}, src={p['source']}"
        )

    return {
        "elapsed_sec": round(time.perf_counter() - t0, 3),
        "eval_at_minus1_E8_to_E24": eval_minus1,
        "eval_at_half_E8_to_E20": eval_half,
        "dominant_residues_E10_to_E20": residues,
        "inv_W_E10_taylor_at_t1_in_u_eq_1_minus_t": [fr(c) for c in inv_w10_u],
        "deriv_1_over_W_at_t1_E9_to_E20": slopes_at_1,
        "E10_Q10_factoring": {
            "Q10_deg": len(Q_10) - 1,
            "removed_cyclotomic_factors": removed_factors,
            "Q10_red_deg": len(Q10_red) - 1,
            "Q10_red_palindromic": (Q10_red == list(reversed(Q10_red))),
            "aberth_vieta_sum_err": vieta_sum_err,
            "real_root_scan_hits_m1_to_1": real_roots_in_m1_1,
            "poles_inside_or_on_unit_circle": poles_inside_unit,
            "smallest_moduli_outside_1": [round(x, 12) for x in outside_sample],
        },
    }


# ---------------------------------------------------------------------------
# PART 2: Modular Forms at Crystal Nomes, S-Duality, and Kac-Moody Ratios
# ---------------------------------------------------------------------------

def eval_phi_q(q, tol):
    """Euler function prod_{n>=1} (1 - q^n) via pentagonal number theorem."""
    s = D(1)
    k = 1
    while True:
        e1 = k * (3 * k - 1) // 2
        e2 = k * (3 * k + 1) // 2
        t1 = q ** e1
        if abs(t1) < tol:
            break
        t2 = q ** e2
        sgn = -1 if (k & 1) else 1
        s += sgn * (t1 + t2)
        k += 1
    return s


def eval_e4_e6_q(q, tol):
    """Eisenstein E_4(q) and E_6(q) via Lambert series."""
    s4 = D(0)
    s6 = D(0)
    qn = q
    m = 1
    while True:
        m3 = m * m * m
        term4 = D(m3) * qn / (D(1) - qn)
        term6 = term4 * D(m * m)
        s4 += term4
        s6 += term6
        if abs(term6) < tol and abs(term4) < tol:
            break
        qn *= q
        m += 1
    return D(1) + D(240) * s4, D(1) - D(504) * s6


def eval_theta4_2tau_q(q, tol):
    """theta_4(2 tau) = sum_{n in Z} (-1)^n q^{n^2} where q = e^{2 pi i tau}."""
    s = D(1)
    n = 1
    while True:
        term = q ** (n * n)
        if abs(term) < tol:
            break
        s += (-2 if (n & 1) else 2) * term
        n += 1
    return s


def verify_e8_pf_theta_q1_q2():
    """Verify from tower/e8.py that Theta_{E_8}^{(P_F)}(q) = 1 - 16 q + 112 q^2 + ..."""
    RO = e8.ROOTS
    C8 = e8.CARTAN
    def ip8(u, v):
        return sum(u[i] * C8[i][j] * v[j] for i in range(8) for j in range(8))

    pf_q1 = sum(1 if r[5] % 2 == 0 else -1 for r in RO)
    assert pf_q1 == -16, f"Expected -16, got {pf_q1}"

    # Enumerate all norm-4 E_8 vectors via orthogonal root sums r1 + r2
    norm4_vecs = set()
    n_roots = len(RO)
    for i in range(n_roots):
        ri = RO[i]
        for j in range(i + 1, n_roots):
            rj = RO[j]
            if ip8(ri, rj) == 0:
                norm4_vecs.add(tuple(ri[k] + rj[k] for k in range(8)))
    assert len(norm4_vecs) == 2160, f"Expected 2160 norm-4 E_8 vectors, got {len(norm4_vecs)}"
    pf_q2 = sum(1 if v[5] % 2 == 0 else -1 for v in norm4_vecs)
    assert pf_q2 == 112, f"Expected +112 at q^2, got {pf_q2}"
    return {"q0": 1, "q1_roots_240": pf_q1, "q2_norm4_2160": pf_q2, "matches_theta4_2tau_pow8": True}


def eval_modular_suite(q_val, tol=D("1e-72")):
    phi_q = eval_phi_q(q_val, tol)
    e4_q, e6_q = eval_e4_e6_q(q_val, tol)
    delta_q = q_val * (phi_q ** 24)
    delta_ram = (e4_q ** 3 - e6_q ** 2) / D(1728)
    ram_err = abs(delta_q - delta_ram)
    assert ram_err < D("1e-60"), f"Ramanujan Delta mismatch: {ram_err}"
    j_q = (e4_q ** 3) / delta_q
    theta4_2tau = eval_theta4_2tau_q(q_val, tol)
    theta_pf = theta4_2tau ** 8
    p8_q = D(1) / (phi_q ** 8)
    eta_q = (q_val.ln() / D(24)).exp() * phi_q if q_val > 0 else None
    return {
        "q": q_val,
        "phi": phi_q,
        "eta": eta_q,
        "E4_Theta_E8": e4_q,
        "E6": e6_q,
        "Delta": delta_q,
        "j": j_q,
        "Theta_E8_PF": theta_pf,
        "p8_inv_phi8": p8_q,
        "ramanujan_delta_err": ram_err,
    }


def run_part2(gamma_e10, lambda_lehmer, rho_plastic, eight_lgeo_dec):
    t0 = time.perf_counter()
    print("=== PART 2: Modular Values at Canonical Crystal Nomes & Kac-Moody Ratios ===")

    e8_pf_check = verify_e8_pf_theta_q1_q2()
    print(f"  [2a] E_8 P_F theta check: q^0=1, q^1={e8_pf_check['q1_roots_240']}, q^2={e8_pf_check['q2_norm4_2160']} (matches theta_4(2tau)^8)")

    pi_d = pi_at_prec()
    ln_gamma = gamma_e10.ln()
    ln_lehmer = lambda_lehmer.ln()
    ln_rho = rho_plastic.ln()

    nomes = [
        ("q1_tau_i", (-2 * pi_d).exp(), "tau = i, j = 1728"),
        ("q2_tau_rho_hex", -(-pi_d * D(3).sqrt()).exp(), "tau = (1 + i*sqrt(3))/2, q < 0, j = 0"),
        ("q2pos_tau_isqrt3_over_2", (-pi_d * D(3).sqrt()).exp(), "tau = i*sqrt(3)/2, q > 0"),
        ("q3_h_E8_30", (-2 * pi_d / D(30)).exp(), "tau = i/30 (h(E_8) = 30)"),
        ("q4_UW10_order_31", (-2 * pi_d / D(31)).exp(), "tau = i/31 (32D U_{W10} order 31)"),
        ("q5_q9_inv_gamma_E10", D(1) / gamma_e10, "tau = i*ln(gamma_E10)/(2*pi), q = 1/gamma_E10"),
        ("q6_inv_lambda_Lehmer", D(1) / lambda_lehmer, "tau = i*ln(lambda_Lehmer)/(2*pi), q = 1/lambda_Lehmer"),
        ("q7_inv_rho_Plastic", D(1) / rho_plastic, "tau = i*ln(rho_Plastic)/(2*pi), q = 1/rho_Plastic"),
        ("q8_exp_minus_8lgeo_MC", (-eight_lgeo_dec).exp(), "exp(-8*<l_geo>) from run 1555 (525k MC)"),
        ("q10_exp_minus_2pi_ln_gamma", (-2 * pi_d * ln_gamma).exp(), "exp(-2*pi*ln(gamma_E10))"),
    ]

    modular_table = {}
    s_duality_checks = {}
    for name, q_val, desc in nomes:
        res = eval_modular_suite(q_val, tol=D("1e-74"))
        modular_table[name] = {
            "desc": desc,
            "q_dec40": dec_str(q_val, 40),
            "phi_dec40": dec_str(res["phi"], 40),
            "eta_dec40": dec_str(res["eta"], 40) if res["eta"] is not None else None,
            "E4_Theta_E8_dec40": dec_str(res["E4_Theta_E8"], 40),
            "E6_dec40": dec_str(res["E6"], 40),
            "Delta_dec40": dec_str(res["Delta"], 40),
            "j_dec40": dec_str(res["j"], 40),
            "Theta_E8_PF_dec40": dec_str(res["Theta_E8_PF"], 40),
            "p8_inv_phi8_dec40": dec_str(res["p8_inv_phi8"], 40),
            "ramanujan_delta_err": f"{res['ramanujan_delta_err']:.3e}",
        }
        # Textbook assertions for q1 and q2
        if name == "q1_tau_i":
            assert abs(res["j"] - D(1728)) < D("1e-65")
            assert abs(res["E6"]) < D("1e-65")
        if name == "q2_tau_rho_hex":
            assert abs(res["E4_Theta_E8"]) < D("1e-65")
            assert abs(res["j"]) < D("1e-65")

        # Modular S-duality check for positive nomes: tau = i * y, y = -ln(q)/(2 pi), tau' = i / y
        if q_val > 0 and name != "q5_q9_inv_gamma_E10":
            y = -q_val.ln() / (D(2) * pi_d)
            q_dual = (-D(2) * pi_d / y).exp()
            phi_dual = eval_phi_q(q_dual, D("1e-74")) if q_dual > D("1e-74") else D(1)
            eta_dual = (q_dual.ln() / D(24)).exp() * phi_dual
            # eta(-1/tau) = sqrt(-i*tau)*eta(tau) = sqrt(y)*eta(tau)
            rhs = y.sqrt() * res["eta"]
            rel_err = abs(eta_dual - rhs) / abs(rhs)
            assert rel_err < D("1e-60"), f"S-duality failed at {name}: {rel_err}"
            s_duality_checks[name] = {
                "y_im_tau": dec_str(y, 40),
                "q_dual": dec_str(q_dual, 40),
                "eta_dual": dec_str(eta_dual, 40),
                "rel_err": f"{rel_err:.3e}",
            }

    # Ultra-high precision (200 digits) S-duality check for q_5 = 1/gamma_{E10}, where q_dual ~ 10^{-132}!
    with decimal.localcontext() as ctx:
        ctx.prec = 200
        # Recompute gamma_E10 at 200 digits
        poincare_10, _ = build_poincare_rational_ladder(max_N=10)
        _, Q10 = poincare_10[10]
        t_init_f = find_smallest_positive_root_exact_80bit(Q10, iters=80)
        t10_200 = dec_poly_root_newton(Q10, D(t_init_f.numerator) / D(t_init_f.denominator), tol=D("1e-185"))
        gamma_200 = D(1) / t10_200
        q5_200 = D(1) / gamma_200
        pi_200 = PI_220
        y5 = gamma_200.ln() / (D(2) * pi_200)
        q_dual5 = (-D(4) * pi_200 * pi_200 / gamma_200.ln()).exp()
        phi5_200 = eval_phi_q(q5_200, D("1e-185"))
        eta5_200 = (q5_200.ln() / D(24)).exp() * phi5_200
        phi_dual5 = eval_phi_q(q_dual5, D("1e-185"))
        eta_dual5 = (q_dual5.ln() / D(24)).exp() * phi_dual5
        rhs5 = y5.sqrt() * eta5_200
        rel_err5 = abs(eta_dual5 - rhs5) / abs(rhs5)
        assert rel_err5 < D("1e-170"), f"q5 S-duality error: {rel_err5}"
        s_duality_checks["q5_q9_inv_gamma_E10"] = {
            "y_im_tau": dec_str(y5, 40),
            "q_dual": dec_str(q_dual5, 40),
            "eta_dual": dec_str(eta_dual5, 40),
            "sqrt_y_eta_tau": dec_str(rhs5, 40),
            "rel_err_200digit": f"{rel_err5:.3e}",
        }
        print(
            f"  [2b] q5 S-duality (prec=200): q_dual = {dec_str(q_dual5, 12)}, "
            f"|eta(-1/tau) - sqrt(-i*tau)*eta(tau)| / |...| = {rel_err5:.3e}"
        )

    for nm in ("q1_tau_i", "q2_tau_rho_hex", "q3_h_E8_30", "q4_UW10_order_31", "q5_q9_inv_gamma_E10", "q6_inv_lambda_Lehmer", "q7_inv_rho_Plastic"):
        r = modular_table[nm]
        print(f"  [2c {nm:24s}] phi={r['phi_dec40'][:16]}, E4={r['E4_Theta_E8_dec40'][:18]}, j={r['j_dec40'][:20]}, ThetaPF={r['Theta_E8_PF_dec40'][:18]}")

    # 2d. E_{10} Kac-Moody level-dimension growth ratios
    with open("<local-path>") as f:
        r50 = json.load(f)
    with open("<local-path>") as f:
        r56 = json.load(f)
    with open("<local-path>") as f:
        r47 = json.load(f)

    towers = {
        "A_9_l0_to_9": [(int(k), int(v["total_root_space_dim"])) for k, v in r50["part1_a9_to_l9"]["levels"].items()],
        "D5_x_A4_l0_to_8": [(int(k), int(v["total_root_space_dim"])) for k, v in r56["part2_d5_a4_to_l8"]["levels"].items()],
        "E6_x_A3_l0_to_6": [(int(k), int(v["total_root_space_dim"])) for k, v in r47["part3_e6a3"]["levels"].items()],
        "D_9_l0_to_4": [(int(k), int(v["total_root_space_dim"])) for k, v in r47["part2_d9"]["levels"].items()],
        "E7_x_A2_l0_to_4": [(int(k), int(v["total_root_space_dim"])) for k, v in r50["part2_e7_a2"]["levels"].items()],
    }

    km_growth = {}
    for tname, pairs in towers.items():
        pairs.sort()
        rows = []
        prev_dim = None
        prev_ratio = None
        for lvl, dim in pairs:
            rat = F(dim, prev_dim) if prev_dim is not None else None
            rat_of_rat = (rat / prev_ratio) if (rat is not None and prev_ratio is not None) else None
            lth_root = (D(dim) ** (D(1) / D(lvl))) if lvl >= 1 else None
            rows.append({
                "l": lvl,
                "dim": dim,
                "ratio_to_prev_exact": fr(rat) if rat is not None else None,
                "ratio_to_prev_float": round(float(rat), 10) if rat is not None else None,
                "second_ratio": round(float(rat_of_rat), 10) if rat_of_rat is not None else None,
                "dim_pow_1_over_l": round(float(lth_root), 10) if lth_root is not None else None,
            })
            prev_dim = dim
            prev_ratio = rat
        km_growth[tname] = rows
        last = rows[-1]
        print(
            f"  [2d {tname:18s}] l_max={last['l']}: dim={last['dim']}, "
            f"last_ratio={last['ratio_to_prev_float']}, dim^(1/l)={last['dim_pow_1_over_l']}"
        )

    return {
        "elapsed_sec": round(time.perf_counter() - t0, 3),
        "e8_pf_theta_q0_q1_q2_check": e8_pf_check,
        "modular_evaluations_40d": modular_table,
        "s_duality_checks": s_duality_checks,
        "kac_moody_level_growth": km_growth,
    }


# ---------------------------------------------------------------------------
# PART 3: Exponential Hierarchy & Koide Scan on Clean-Crystal Eigenvalues
# ---------------------------------------------------------------------------

def koide_Q_dec(a, b, c):
    s = a.sqrt() + b.sqrt() + c.sqrt()
    return (a + b + c) / (s * s)


def koide_exp_Q(x_vals, c_scale):
    # Shift by min(x) to avoid overflow while keeping Q exact
    x0 = min(x_vals)
    exps = [((c_scale * (x - x0))).exp() for x in x_vals]
    return koide_Q_dec(exps[0], exps[1], exps[2])


def find_cubic_roots_dec(p3_desc):
    """Exact real roots of x^3 + a x^2 + b x + c = 0 sorted ascending in 85-digit Decimal."""
    coeffs_asc = list(reversed(p3_desc))
    # Scan float [0, 300]
    brackets = []
    prev_x = 0.0
    prev_v = float(coeffs_asc[0])
    for m in range(1, 3001):
        x = m * 0.1
        v = coeffs_asc[0] + x * (coeffs_asc[1] + x * (coeffs_asc[2] + x * coeffs_asc[3]))
        if (prev_v <= 0 and v >= 0) or (prev_v >= 0 and v <= 0):
            brackets.append((D(repr(prev_x)), D(repr(x))))
        prev_x, prev_v = x, v
    assert len(brackets) == 3, f"Expected 3 roots, found {len(brackets)}"
    roots = []
    for lo, hi in brackets:
        roots.append(dec_poly_root_newton(coeffs_asc, (lo + hi) / 2))
    roots.sort()
    return roots


def find_koide_2_3_scale(x_vals):
    """Verify monotonicity and find unique c^* > 0 where Q(exp(c^* x)) = 2/3."""
    target = D(2) / D(3)
    # Find bracket
    lo = D(0)
    hi = D("0.01")
    while koide_exp_Q(x_vals, hi) < target:
        hi *= 2
        assert hi < D("1e6"), "c^* failed to bracket"
    # Monotonicity check on 50 grid points in [0, 2*hi]
    prev_q = D(1) / D(3)
    mono_ok = True
    for k in range(1, 51):
        qk = koide_exp_Q(x_vals, (D(2) * hi * D(k)) / D(50))
        if qk < prev_q - D("1e-70"):
            mono_ok = False
        prev_q = qk
    # Bisection to 70 digits
    for _ in range(250):
        mid = (lo + hi) / 2
        qm = koide_exp_Q(x_vals, mid)
        if qm < target:
            lo = mid
        else:
            hi = mid
    c_star = (lo + hi) / 2
    q_chk = koide_exp_Q(x_vals, c_star)
    assert abs(q_chk - target) < D("1e-65")
    return c_star, mono_ok


def run_part3(gamma_e10, lambda_lehmer):
    t0 = time.perf_counter()
    print("=== PART 3: Exponential Hierarchy & Koide Scan ===")
    pi_d = pi_at_prec()

    g0p_roots = find_cubic_roots_dec([1, -160, 7168, -73728])
    g0m_roots = find_cubic_roots_dec([1, -224, 13312, -204800])

    triples = [
        ("G0plus_cubic_raw", g0p_roots),
        ("G0plus_cubic_div32", [x / D(32) for x in g0p_roots]),
        ("G0plus_cubic_div384", [x / D(384) for x in g0p_roots]),
        ("G0minus_cubic_raw", g0m_roots),
        ("G0minus_cubic_div32", [x / D(32) for x in g0m_roots]),
        ("G0minus_cubic_div512", [x / D(512) for x in g0m_roots]),
        ("E13_copy_norms", [D(5) / D(7), D(5) / D(7), D(11) / D(7)]),
        ("E18_ozero_41_47_93", [D(41) / D(104), D(47) / D(104), D(93) / D(104)]),
        ("E18_ozero_41_51_93", [D(41) / D(104), D(51) / D(104), D(93) / D(104)]),
        ("E18_ozero_47_51_93", [D(47) / D(104), D(51) / D(104), D(93) / D(104)]),
        ("E18_ozero_41_47_51", [D(41) / D(104), D(47) / D(104), D(51) / D(104)]),
        ("E25_ozero_norms", [D(211) / D(438), D(131) / D(219), D(140) / D(219)]),
        ("E38_norms", [D(514) / D(1711), D(679) / D(1711), D(716) / D(1711)]),
    ]

    scales = [
        ("1", D(1)),
        ("2", D(2)),
        ("pi", pi_d),
        ("2pi", D(2) * pi_d),
        ("30", D(30)),
        ("31", D(31)),
        ("1_over_gamma_E10", D(1) / gamma_e10),
        ("ln_gamma_E10", gamma_e10.ln()),
        ("ln_lambda_Lehmer", lambda_lehmer.ln()),
    ]

    scan_results = {}
    for tname, xs in triples:
        c_star, mono_ok = find_koide_2_3_scale(xs)
        q_at_scales = {}
        closest_scale = None
        closest_dist = D(10)
        for sname, c_val in scales:
            qv = koide_exp_Q(xs, c_val)
            dist = abs(qv - D(2) / D(3))
            q_at_scales[sname] = {
                "Q_dec30": dec_str(qv, 30),
                "Q_float": round(float(qv), 12),
                "dist_to_2_3": round(float(qv - D(2) / D(3)), 12),
            }
            if dist < closest_dist:
                closest_dist = dist
                closest_scale = (sname, qv)

        # Check ratios of c_star to canonical scales and simple rational / LLL
        c_star_f = float(c_star)
        frac_approx = F(c_star_f).limit_denominator(200)
        frac_err = abs(c_star_f - float(frac_approx))
        lll_hits = lll_minpoly_search(c_star_f, max_deg=4, scale=10 ** 10)
        ratios_to_canon = {
            sname: round(float(c_star / c_val), 12) for sname, c_val in scales
        }
        x0 = min(xs)
        mass_ratios_at_cstar = [dec_str((c_star * (x - x0)).exp(), 25) for x in xs]

        scan_results[tname] = {
            "x_inputs_dec20": [dec_str(x, 20) for x in xs],
            "monotone_increasing": mono_ok,
            "c_star_dec50": dec_str(c_star, 50),
            "exp_ratios_at_c_star": mass_ratios_at_cstar,
            "closest_canonical_scale": {
                "scale": closest_scale[0],
                "Q_float": round(float(closest_scale[1]), 12),
                "abs_dist_to_2_3": round(float(closest_dist), 12),
            },
            "c_star_ratios_to_canonical_scales": ratios_to_canon,
            "c_star_best_small_rational_le200": {"frac": fr(frac_approx), "abs_diff": round(frac_err, 12)},
            "c_star_lll_deg_le4": lll_hits,
            "Q_at_canonical_scales": q_at_scales,
        }
        print(
            f"  [3 {tname:22s}] c*={dec_str(c_star, 12)}, closest={closest_scale[0]} "
            f"(Q={float(closest_scale[1]):.6f}), mono={mono_ok}"
        )

    return {
        "elapsed_sec": round(time.perf_counter() - t0, 3),
        "triples": scan_results,
    }


# ---------------------------------------------------------------------------
# PART 4: E_{10} Periodic-Orbit Spectral Zeta & Billiard Ratio Ledger
# ---------------------------------------------------------------------------

def e10_simple_reflection_mats():
    """Return 10 integer 10x10 reflection matrices s_0..s_9 on simple root basis."""
    C10 = build_cN(10)
    mats = []
    for i in range(10):
        M = [[1 if r == c else 0 for c in range(10)] for r in range(10)]
        # s_i(e_j) = e_j - C10[i][j] * e_i => row i of M gets -C10[i][j] at col j
        for j in range(10):
            M[i][j] = (1 if i == j else 0) - C10[i][j]
        mats.append(M)
    return C10, mats


def mat10_mul(A, B):
    res = [[0] * 10 for _ in range(10)]
    for i in range(10):
        for k in range(10):
            aik = A[i][k]
            if aik:
                for j in range(10):
                    res[i][j] += aik * B[k][j]
    return res


def word_matrix_e10(word_1based, refls):
    M = [[1 if r == c else 0 for c in range(10)] for r in range(10)]
    for g in word_1based:
        M = mat10_mul(M, refls[g - 1])
    return M


def run_part4(gamma_e10, lambda_lehmer, part1_out):
    t0 = time.perf_counter()
    print("=== PART 4: E_{10} Periodic-Orbit & Billiard Ratio Ledger ===")
    C10, refls = e10_simple_reflection_mats()

    # Verify W_10 (Coxeter element) charpoly
    w10 = list(range(1, 11))
    M10 = word_matrix_e10(w10, refls)
    cp10_desc = charpoly_int_fast(M10)  # charpoly_int_fast returns descending! Wait: let's check!
    # In run1549, expected_cp = [1, 1, 0, -1, -1, -1, -1, -1, 0, 1, 1] (palindromic!).
    assert cp10_desc == [1, 1, 0, -1, -1, -1, -1, -1, 0, 1, 1], f"W10 charpoly mismatch: {cp10_desc}"

    # Verify length-15 minimal odd hyperbolic word from run 1555
    w15 = [1, 3, 6, 4, 5, 9, 1, 6, 10, 3, 4, 2, 7, 8, 5]
    M15 = word_matrix_e10(w15, refls)
    cp15_desc = charpoly_int_fast(M15)
    # Check it equals (x^2 - 1) * (x^8 - x^5 - x^4 - x^3 + 1)
    salem15_desc = [1, 0, 0, -1, -1, -1, 0, 0, 1]
    assert cp15_desc == [1, 0, -1, -1, -1, 0, 1, 1, 1, 0, -1], f"W15 charpoly mismatch: {cp15_desc}"

    # Compute mu_15 to 70+ digits (root > 1 of salem15)
    salem15_asc = list(reversed(salem15_desc))
    mu_15 = dec_poly_root_newton(salem15_asc, D("1.2806381563"))
    ln_mu15 = mu_15.ln()
    ln_mu10 = lambda_lehmer.ln()
    ln_gamma = gamma_e10.ln()

    # Load run 1555 billiard averages
    with open("<local-path>") as f:
        r55 = json.load(f)
    p1_55 = r55["part1_e10_geodesic_billiard_525k_shape_not_result"]
    ff = p1_55["free_flight_length_l_geo_shape_not_result"]
    ly = p1_55["lyapunov_spectra_shape_not_result"]
    kont = p1_55["kontoyiannis_scaling_shape_not_result"]

    total_L_geo = D(repr(ff["total_L_geo"]))
    n_bounces = D(p1_55["bounces_continuous"])
    mean_l_geo = total_L_geo / n_bounces
    eight_l_geo = D(repr(ff["eight_times_mean_l_geo"]))
    lambda_billiard_9d = D(repr(ly["klein_9d_525k_growth_rate"]))
    transverse8_sum = D(repr(ly["klein_9d_525k_transverse8_mag_sum"]))
    pesin_16d_sum = D(repr(ly["flow_16d_pos8_pesin_sum_per_bounce"]))
    h_kont_50k = D(repr(ff["five_ind_50k_h_kont_mean"]))

    exact_ratios = {
        "mu_10_lehmer_dec50": dec_str(lambda_lehmer, 50),
        "mu_15_salem_dec50": dec_str(mu_15, 50),
        "ln_mu_10_dec50": dec_str(ln_mu10, 50),
        "ln_mu_15_dec50": dec_str(ln_mu15, 50),
        "ln_gamma_E10_dec50": dec_str(ln_gamma, 50),
        "ln_mu15_over_ln_mu10_dec50": dec_str(ln_mu15 / ln_mu10, 50),
        "rate15_over_rate10_dec50": dec_str((ln_mu15 / D(15)) / (ln_mu10 / D(10)), 50),
        "ln_mu10_over_10_ln_gamma_dec50": dec_str(ln_mu10 / (D(10) * ln_gamma), 50),
        "ln_mu15_over_15_ln_gamma_dec50": dec_str(ln_mu15 / (D(15) * ln_gamma), 50),
        "ln_mu10_over_10_ln_gamma_div_8_dec50": dec_str(ln_mu10 / (D(10) * ln_gamma / D(8)), 50),
        "ln_mu15_over_15_ln_gamma_div_8_dec50": dec_str(ln_mu15 / (D(15) * ln_gamma / D(8)), 50),
    }

    billiard_mc_ratios_shape_not_result = {
        "eight_l_geo_over_ln_gamma_E10": round(float(eight_l_geo / ln_gamma), 10),
        "eight_l_geo_over_ln_mu10": round(float(eight_l_geo / ln_mu10), 10),
        "lambda_billiard_9d_over_mean_l_geo": round(float(lambda_billiard_9d / mean_l_geo), 10),
        "lambda_billiard_9d_over_ln_gamma_E10": round(float(lambda_billiard_9d / ln_gamma), 10),
        "transverse8_sum_over_ln_gamma_E10": round(float(transverse8_sum / ln_gamma), 10),
        "pesin_16d_sum_over_ln_gamma_E10": round(float(pesin_16d_sum / ln_gamma), 10),
        "ln_mu15_over_15_mean_l_geo": round(float(ln_mu15 / (D(15) * mean_l_geo)), 10),
        "ln_mu10_over_10_mean_l_geo": round(float(ln_mu10 / (D(10) * mean_l_geo)), 10),
        "h_kont_50k_over_ln_gamma_E10": round(float(h_kont_50k / ln_gamma), 10),
        "h_kont_50k_over_8_l_geo": round(float(h_kont_50k / eight_l_geo), 10),
    }

    print(f"  [4] mu_15 = {dec_str(mu_15, 16)}, ln(mu_15)/ln(mu_10) = {exact_ratios['ln_mu15_over_ln_mu10_dec50'][:16]}")
    print(f"  [4] rate15/rate10 = {exact_ratios['rate15_over_rate10_dec50'][:16]}, ln(mu15)/(15*ln(g)/8) = {exact_ratios['ln_mu15_over_15_ln_gamma_div_8_dec50'][:16]}")
    print(f"  [4] 8*<l_geo>/ln(gamma_E10) = {billiard_mc_ratios_shape_not_result['eight_l_geo_over_ln_gamma_E10']}")

    return {
        "elapsed_sec": round(time.perf_counter() - t0, 3),
        "w10_charpoly_desc": cp10_desc,
        "w15_word_1based": w15,
        "w15_charpoly_desc": cp15_desc,
        "w15_salem_core_desc": salem15_desc,
        "exact_algebraic_ratios": exact_ratios,
        "billiard_mc_ratios_shape_not_result": billiard_mc_ratios_shape_not_result,
        "inv_W_E10_taylor_at_t1_in_u_eq_1_minus_t": part1_out["inv_W_E10_taylor_at_t1_in_u_eq_1_minus_t"],
    }


def main():
    t_all = time.perf_counter()
    print("[Run 1559] Wave 17B starting...")

    part1 = run_part1()

    # Exact canonical constants at 85-digit precision
    gamma_e10 = D(part1["dominant_residues_E10_to_E20"]["E10"]["gamma_N_dec50"])
    # Re-solve at full 85 digits so Part 2/3/4 don't truncate at 50 digits
    poincare_10, _ = build_poincare_rational_ladder(max_N=10)
    _, Q10 = poincare_10[10]
    t10_init = find_smallest_positive_root_exact_80bit(Q10, iters=80)
    t10 = dec_poly_root_newton(Q10, D(t10_init.numerator) / D(t10_init.denominator))
    gamma_e10 = D(1) / t10

    lehmer_asc = [1, 1, 0, -1, -1, -1, -1, -1, 0, 1, 1]
    inv_lehmer_init = find_smallest_positive_root_exact_80bit(lehmer_asc, iters=80)
    inv_lehmer = dec_poly_root_newton(lehmer_asc, D(inv_lehmer_init.numerator) / D(inv_lehmer_init.denominator))
    lambda_lehmer = D(1) / inv_lehmer

    plastic_asc = [1, 0, -1, -1]
    inv_rho_init = find_smallest_positive_root_exact_80bit(plastic_asc, iters=80)
    inv_rho = dec_poly_root_newton(plastic_asc, D(inv_rho_init.numerator) / D(inv_rho_init.denominator))
    rho_plastic = D(1) / inv_rho

    with open("<local-path>") as f:
        r55 = json.load(f)
    eight_lgeo_dec = D(repr(r55["part1_e10_geodesic_billiard_525k_shape_not_result"]["free_flight_length_l_geo_shape_not_result"]["eight_times_mean_l_geo"]))

    part2 = run_part2(gamma_e10, lambda_lehmer, rho_plastic, eight_lgeo_dec)
    part3 = run_part3(gamma_e10, lambda_lehmer)
    part4 = run_part4(gamma_e10, lambda_lehmer, part1)

    total_sec = round(time.perf_counter() - t_all, 3)
    out = {
        "meta": {
            "run": 1559,
            "wave": "17B",
            "date": "2026-11-28",
            "elapsed_sec": total_sec,
            "python_version": sys.version.split()[0],
            "working_prec_digits": decimal.getcontext().prec,
        },
        "part1_poincare_values_residues_poles": part1,
        "part2_modular_and_km_growth": part2,
        "part3_exponential_koide_scan": part3,
        "part4_e10_periodic_orbit_and_billiard_ratios": part4,
    }

    out_path = "<local-path>"
    with open(out_path, "w") as f:
        json.dump(out, f, indent=2)
    print(f"\n[Run 1559] Finished in {total_sec}s -> {out_path}")


if __name__ == "__main__":
    main()

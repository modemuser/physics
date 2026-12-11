"""Run 1571 (Wave 20C): Clean-Crystal Higher-Order EGFs, Universal Residue R_inf,
E_{13} (m=3) & E_{14} (det = -5, 13D) Siegel Mass, and Expanded 30-Digit Mahler / BZ Census.

1. Exact closed-form EGFs E_1(z), E_2(z) for a_1(N), a_2(N) in 1/W_{E_N}(1 - u),
   sign flips N = 8..300, universal N -> inf residue R_inf = -1/(t_inf * F_inf'(t_inf)),
   50-digit LLL algebraicity test on t_inf, gamma_inf, R_inf, and F_inf(t) modular t -> 1^- check.
2. E_{13} K_{13} saturation at m = 3, plus E_{14} (II_{9,1} (+) A_4, det = -5) exact
   13D odd-rank Siegel-Minkowski mass (B_2..B_{12}, C_{13} with 691) for m = 1..12,
   K_{14}^+ vs full K_{14} saturation (m = 1, 2), and M(E_{14}) / M(E_{13}), M(E_{10}) ratios.
3. Expanded 30-digit LLL on m(E_{E6xA3}) & m(E_{D5xA4}) with L(3, chi_{-3}), L(3, chi_{-4})
   and weight-3 CM forms C in {7, 8, 12, 16, 24, 27, 36, 48}, plus exact BZ moments,
   kurtosis, 30-digit G_0 & m(E) for E_7 x A_2 (2D) and D_4 (4D, E_8 -> D_4 x D_4).

Clean crystal only. Pure Python 3.9.6 stdlib only (no .venv, no numpy/sympy).
Zero experimental comparisons. Zero long dashes.
"""
import decimal
import json
import math
import sys
import time
from collections import Counter, defaultdict
from fractions import Fraction as F

sys.path.insert(0, "<local-path>")

from tower import e8, stack  # noqa: E402
from sims.run1525.run import (  # noqa: E402
    cartan_N,
    invert_matrix_exact,
    pair_N,
    pairing_vec_N,
    stabilizer_info_N,
)
from sims.run1540.run import kernel_basis_int, kernel_basis_row  # noqa: E402
from sims.run1544.run import (  # noqa: E402
    enumerate_K10_orbits_fast,
    enumerate_vectors_of_norm,
    find_simple_roots,
    jordan_at_2,
    kronecker_symbol,
    prime_factorization,
)
from sims.run1549.run import (  # noqa: E402
    _lll_reduce,
    ade_degrees_if_finite,
    build_cN,
    cyclo_poly_from_exp,
    find_smallest_positive_root_exact_80bit,
)
from sims.run1551.run import analyze_EN_Lv_fast, sigma_k  # noqa: E402
from sims.run1557.run import (  # noqa: E402
    glue_choices_div1,
    glue_choices_div2_sqfree,
    siegel_mass_10d_div1_fixed,
)
from sims.run1551.run import siegel_mass_10d_div2  # noqa: E402
from sims.run1559.run import (  # noqa: E402
    dec_poly_deriv_eval,
    dec_poly_eval,
    dec_poly_root_newton,
    dec_str,
    eval_int_poly_at_frac_exact,
    fr,
    poly_one_minus_t_taylor,
    series_div_frac,
)
from sims.run1563.run import (  # noqa: E402
    BERNOULLI_EXACT,
    PI_D,
    WE8,
    are_nD_Op_equivalent,
    are_nD_isometric,
    compute_W5_2m_exact,
    dec_agm,
    dec_catalan,
    dec_cl2_pi3,
    dec_gamma_rat,
    dec_sin_cos,
    dec_zeta_int,
    eval_G_fcc_s,
    find_W5_holonomic_recurrence,
    glue_choices_e10,
    glue_choices_e12_div1,
    glue_choices_e12_div3,
    odd_p_mass_factor,
    richardson_general_dec,
    siegel_mass_11d_e12,
    siegel_mass_9d_e10,
    tanh_sinh_nodes_weights,
)
from sims.run1567.run import (  # noqa: E402
    build_nonrecursive_inv_W,
    compute_Lprime_E_C_0,
    conway_sloane_m2_e13_and_all,
    dec_E1,
    dec_euler_gamma,
    dec_euler_phi_and_deriv,
    eta_product_q_coeffs,
    eval_F_inf_and_deriv,
    find_fcc_holonomic_recurrence,
    glue_choices_e13_div1,
    glue_choices_e13_div2,
    glue_choices_e13_div4,
    lll_relation_dec,
    p_mom_fcc_exact,
    siegel_mass_12d_e13,
)

D = decimal.Decimal
decimal.getcontext().prec = 95


# ===========================================================================
# PART 1: Higher-Order EGFs (a_1, a_2), R_inf, LLL Algebraicity & Modularity
# ===========================================================================

def polyN_add(a, b):
    n = max(len(a), len(b))
    out = [F(0)] * n
    for i, x in enumerate(a):
        out[i] += x
    for i, x in enumerate(b):
        out[i] += x
    while len(out) > 1 and out[-1] == 0:
        out.pop()
    return out


def polyN_mul(a, b):
    out = [F(0)] * (len(a) + len(b) - 1)
    for i, x in enumerate(a):
        if x == 0:
            continue
        for j, y in enumerate(b):
            out[i + j] += x * y
    while len(out) > 1 and out[-1] == 0:
        out.pop()
    return out


def polyN_scale(a, c):
    if c == 0:
        return [F(0)]
    return [x * c for x in a]


def polyN_eval(a, n_val):
    acc = F(0)
    for c in reversed(a):
        acc = acc * n_val + c
    return acc


def falling_factorial_polyN(shift):
    """Return polynomial N*(N-1)*...*(N-shift+1) in N (ascending powers)."""
    res = [F(1)]
    for k in range(shift):
        res = polyN_mul(res, [F(-k), F(1)])
    return res


def polyN_to_falling_coeffs(poly_asc, shift_base=0):
    """Express poly_asc(N) as sum_j c_j * (N - shift_base)^{falling j}."""
    # First substitute N = M + shift_base -> poly in M
    # M^k via iterative Horner on M + shift_base
    pM = [F(0)]
    for c in reversed(poly_asc):
        pM = polyN_add(polyN_mul(pM, [F(shift_base), F(1)]), [c])
    # Convert pM(M) to falling factorials M^{\underline{j}} by greedy division / top-down extraction
    cur = list(pM)
    d = len(cur) - 1
    falling = [F(0)] * (d + 1)
    for j in range(d, -1, -1):
        if len(cur) - 1 >= j:
            coef = cur[j]
            falling[j] = coef
            ff = falling_factorial_polyN(j)
            cur = polyN_add(cur, polyN_scale(ff, -coef))
    assert all(x == 0 for x in cur)
    return falling


def series_1_over_WA_in_N(n_poly):
    """Return exact [u^0, u^1, u^2] polynomials in N for n_A! / W_{A_{n_A - 1}}(1 - u),
    given n_A = n_poly(N).
    """
    # S_1(n) = n(n - 1)/4
    n_m1 = polyN_add(n_poly, [F(-1)])
    S1 = polyN_scale(polyN_mul(n_poly, n_m1), F(1, 4))
    # S_2(n) = sum_{k=1}^{n-1} k(4 - k)/24 = [4*(n-1)n/2 - (n-1)n(2n-1)/6] / 24
    #        = (n - 1)*n*(12 - (2n - 1)) / 144 = n*(n - 1)*(13 - 2n) / 144
    thirteen_m2n = polyN_add([F(13)], polyN_scale(n_poly, F(-2)))
    S2 = polyN_scale(polyN_mul(polyN_mul(n_poly, n_m1), thirteen_m2n), F(1, 144))
    u2 = polyN_add(S2, polyN_scale(polyN_mul(S1, S1), F(1, 2)))
    return ([F(1)], S1, u2)


def series_1_over_WD_in_N():
    """Return exact [u^0, u^1, u^2] polynomials in N for 2^{N-2} (N-1)! / W_{D_{N-1}}(1 - u)."""
    # r = N - 1
    r_poly = [F(-1), F(1)]
    r_m1 = [F(-2), F(1)]
    # D1(N) = r(r - 1)/2 = (N - 1)(N - 2)/2
    D1 = polyN_scale(polyN_mul(r_poly, r_m1), F(1, 2))
    # Exponent u^2 term: (r-1)(5-r)/24 + sum_{j=1}^{r-1} (2j-1)(5-2j)/24
    # Let S_even(r) = sum_{j=1}^{r-1} (2j-1)(5-2j) = sum (-4 j^2 + 12 j - 5)
    # Using sum_{j=1}^m j = m(m+1)/2, sum_{j=1}^m j^2 = m(m+1)(2m+1)/6 with m = r - 1:
    # S_even(r) = -4*(r-1)*r*(2r-1)/6 + 12*(r-1)*r/2 - 5*(r-1)
    #           = (r-1) * [ -2*r*(2r-1)/3 + 6*r - 5 ]
    #           = (r-1) * ( -4r^2 + 2r + 18r - 15 ) / 3 = (r-1)(-4r^2 + 20r - 15) / 3
    # Add (r-1)(5-r) = (r-1)(15 - 3r)/3:
    # Total numerator = (r-1)(-4r^2 + 17r) / 3 = r*(r-1)*(17 - 4r) / 3, divided by 24 => r(r-1)(17-4r)/72!
    sev_m_4r = polyN_add([F(17)], polyN_scale(r_poly, F(-4)))
    D2_exp = polyN_scale(polyN_mul(polyN_mul(r_poly, r_m1), sev_m_4r), F(1, 72))
    u2 = polyN_add(D2_exp, polyN_scale(polyN_mul(D1, D1), F(1, 2)))
    return ([F(1)], D1, u2)


def verify_symbolic_WA_WD():
    """Verify exact symbolic u^0..u^2 polynomials for A_r and D_r directly against t = 1 - u."""
    for r in range(0, 14):
        n_A = r + 1
        # Direct W_{A_r}(1 - u) mod u^3
        wj = [F(1), F(0), F(0)]
        for d in range(2, r + 2):
            fac = [F(math.comb(d, j + 1) * ((-1) ** j)) for j in range(min(d, 3))]
            nxt = [F(0), F(0), F(0)]
            for a in range(3):
                for b in range(min(len(fac), 3 - a)):
                    nxt[a + b] += wj[a] * fac[b]
            wj = nxt
        inv_dir = series_div_frac([F(1), F(0), F(0)], wj, 2)
        p0, p1, p2 = series_1_over_WA_in_N([F(n_A)])
        fact_nA = math.factorial(n_A)
        assert [inv_dir[0] * fact_nA, inv_dir[1] * fact_nA, inv_dir[2] * fact_nA] == [p0[0], p1[0], p2[0]]

    d0_p, d1_p, d2_p = series_1_over_WD_in_N()
    for N in range(4, 15):
        r = N - 1
        degs = [2 * j for j in range(1, r)] + [r]
        wj = [F(1), F(0), F(0)]
        for d in degs:
            fac = [F(math.comb(d, j + 1) * ((-1) ** j)) for j in range(min(d, 3))]
            nxt = [F(0), F(0), F(0)]
            for a in range(3):
                for b in range(min(len(fac), 3 - a)):
                    nxt[a + b] += wj[a] * fac[b]
            wj = nxt
        inv_dir = series_div_frac([F(1), F(0), F(0)], wj, 2)
        sc = (1 << (N - 2)) * math.factorial(N - 1)
        assert [inv_dir[0] * sc, inv_dir[1] * sc, inv_dir[2] * sc] == [
            polyN_eval(d0_p, N), polyN_eval(d1_p, N), polyN_eval(d2_p, N)
        ]


def derive_exact_higher_egfs(poincare_nonrec, comp_data, exp_e8, phis, max_m):
    """Symbolically derive E_0(z), E_1(z), E_2(z) and verify against N = 8..30."""
    verify_symbolic_WA_WD()
    e8_den_poly = cyclo_poly_from_exp(exp_e8, phis, max_m)

    # Term 0 prefactor: (1 - u)^{120} / W_{E_8}(1 - u) mod u^3
    num0_u = [F(1), F(-120), F(120 * 119 // 2)]
    den0_u = [F(x) for x in poly_one_minus_t_taylor(e8_den_poly, 2)]
    pref0_u = series_div_frac(num0_u, den0_u, 2)

    # Accumulate P_A(N) (multiplies 1/N!) and P_D(N) (multiplies 1/(2^{N-2} (N-1)!)) for u^0, u^1, u^2
    PA_by_u = [[F(0)], [F(0)], [F(0)]]
    PD_by_u = [[F(0)], [F(0)], [F(0)]]

    # Contribution from Term 0: A_{N-9} => n_A = N - 8, shift = 8
    n0_poly = [F(-8), F(1)]
    wa0 = series_1_over_WA_in_N(n0_poly)
    ff8 = falling_factorial_polyN(8)
    for k in range(3):
        # coeff of u^k in pref0(u) * wa0(u)
        poly_k = [F(0)]
        for j in range(k + 1):
            poly_k = polyN_add(poly_k, polyN_scale(wa0[j], pref0_u[k - j]))
        PA_by_u[k] = polyN_add(PA_by_u[k], polyN_mul(ff8, poly_k))

    # Contributions from the 10 components C
    wd_series = series_1_over_WD_in_N()
    for C, g_num, g_exp in comp_data:
        g_den = cyclo_poly_from_exp(g_exp, phis, max_m)
        sgn = F(-1 if len(C) % 2 == 0 else 1)  # -(-1)^{|C|}
        gn_u = [F(x) for x in poly_one_minus_t_taylor(g_num, 2)]
        gd_u = [F(x) for x in poly_one_minus_t_taylor(g_den, 2)]
        gc_u = [sgn * x for x in series_div_frac(gn_u, gd_u, 2)]
        if C == (1, 2, 3, 4, 5, 6, 7):
            # Type D_{N-1}
            for k in range(3):
                poly_k = [F(0)]
                for j in range(k + 1):
                    poly_k = polyN_add(poly_k, polyN_scale(wd_series[j], gc_u[k - j]))
                PD_by_u[k] = polyN_add(PD_by_u[k], poly_k)
        else:
            # Type A_{N - 8 + |C|} => n_A = N - (7 - |C|)
            sh = 7 - len(C)
            nC_poly = [F(-sh), F(1)]
            waC = series_1_over_WA_in_N(nC_poly)
            ff_sh = falling_factorial_polyN(sh)
            for k in range(3):
                poly_k = [F(0)]
                for j in range(k + 1):
                    poly_k = polyN_add(poly_k, polyN_scale(waC[j], gc_u[k - j]))
                PA_by_u[k] = polyN_add(PA_by_u[k], polyN_mul(ff_sh, poly_k))

    # Direct N=8 values a_0(8), a_1(8), a_2(8)
    P_8, Q_8 = poincare_nonrec[8]
    a_at_8 = series_div_frac(
        [F(x) for x in poly_one_minus_t_taylor(Q_8, 2)],
        [F(x) for x in poly_one_minus_t_taylor(P_8, 2)],
        2,
    )

    # Convert PA_by_u[k](N) and PD_by_u[k](N) into EGF polynomials:
    # E_k(z) = P_{E_k}(z) e^z + R_{E_k}(z) e^{z/2} + Q_{8,k}(z)
    egf_formulas = {}
    for k in range(3):
        P_E_asc = polyN_to_falling_coeffs(PA_by_u[k], shift_base=0)
        # PD_by_u[k](N) / (2^{N-2} (N-1)!) => express PD_by_u[k](N) in (N-1)^{\underline{j}}
        d_fall = polyN_to_falling_coeffs(PD_by_u[k], shift_base=1)
        # R_{E_k}(z) = 2 * z * sum_j d_fall[j] * (z/2)^j
        R_E_asc = [F(0)] + [d_fall[j] * F(2, 1 << j) for j in range(len(d_fall))]

        # Tail Q_{8,k}(z) of degree <= 8 matching target_n at n = 0..8
        Q8_asc = [F(0)] * 9
        for n in range(9):
            c_ez = sum(
                P_E_asc[j] / F(math.factorial(n - j))
                for j in range(min(n + 1, len(P_E_asc)))
            )
            c_e2 = sum(
                R_E_asc[j] / (F(1 << (n - j)) * F(math.factorial(n - j)))
                for j in range(min(n + 1, len(R_E_asc)))
            )
            target = a_at_8[k] if n == 8 else F(0)
            Q8_asc[n] = target - (c_ez + c_e2)
        while len(Q8_asc) > 1 and Q8_asc[-1] == 0:
            Q8_asc.pop()

        def eval_ak(N_val, pA=PA_by_u[k], pD=PD_by_u[k], a8_val=a_at_8[k]):
            if N_val < 8:
                return F(0)
            if N_val == 8:
                return a8_val
            return (
                polyN_eval(pA, N_val) / F(math.factorial(N_val))
                + polyN_eval(pD, N_val) / F((1 << (N_val - 2)) * math.factorial(N_val - 1))
            )

        # Verify against direct 1/W_{E_N}(1 - u) for ALL N = 8..30!
        for N in range(8, 31):
            P_N, Q_N = poincare_nonrec[N]
            inv_w_u = series_div_frac(
                [F(x) for x in poly_one_minus_t_taylor(Q_N, 2)],
                [F(x) for x in poly_one_minus_t_taylor(P_N, 2)],
                2,
            )
            assert inv_w_u[k] == eval_ak(N), f"EGF mismatch at k={k}, N={N}"

        # Also verify EGF Taylor expansion [z^N] (P_E e^z + R_E e^{z/2} + Q_8) == eval_ak(N) for N = 0..20
        for N in range(0, 21):
            c_ez = sum(P_E_asc[j] / F(math.factorial(N - j)) for j in range(min(N + 1, len(P_E_asc))))
            c_e2 = sum(R_E_asc[j] / (F(1 << (N - j)) * F(math.factorial(N - j))) for j in range(min(N + 1, len(R_E_asc))))
            c_q = Q8_asc[N] if N < len(Q8_asc) else F(0)
            assert c_ez + c_e2 + c_q == eval_ak(N), f"Series check mismatch k={k}, N={N}"

        # Sign flips for N = 8..300
        flips = []
        prev_sgn = None
        for N in range(8, 301):
            val = eval_ak(N)
            sgn = 0 if val == 0 else (1 if val > 0 else -1)
            if sgn != 0:
                if prev_sgn is not None and sgn != prev_sgn:
                    flips.append({
                        "N": N,
                        "new_sign": "+" if sgn > 0 else "-",
                        "Nfact_ak_approx": round(float(val * math.factorial(N)), 8),
                    })
                prev_sgn = sgn

        egf_formulas[f"a_{k}"] = {
            "PA_poly_in_N_asc": [fr(x) for x in PA_by_u[k]],
            "PD_poly_in_N_asc": [fr(x) for x in PD_by_u[k]],
            "P_E_coeffs_asc": [fr(x) for x in P_E_asc],
            "R_E_coeffs_asc": [fr(x) for x in R_E_asc],
            "Q_8_coeffs_asc": [fr(x) for x in Q8_asc],
            "deg_P_E": len(P_E_asc) - 1,
            "deg_R_E": len(R_E_asc) - 1,
            "deg_Q_8": len(Q8_asc) - 1,
            "asymptotic_lead_coeff_WE8_times_Nfact": fr(PA_by_u[k][-1] * WE8),
            "asymptotic_power_of_N": len(PA_by_u[k]) - 1,
            "sign_flips_N8_to_300": flips,
            "N_8_to_20_exact": {str(N): fr(eval_ak(N)) for N in range(8, 21)},
        }

    return egf_formulas


def lll_reduce_exact_frac(basis):
    """Exact-integer LLL basis reduction (delta = 3/4) using 130-digit Decimal Gram-Schmidt."""
    n = len(basis)
    B = [[int(x) for x in r] for r in basis]
    m = len(B[0])

    with decimal.localcontext() as ctx:
        ctx.prec = 130
        delta = D("0.75")

        def dot_d(u, v):
            return sum(a * b for a, b in zip(u, v))

        def gram_schmidt():
            ortho = []
            mu = [[D(0)] * n for _ in range(n)]
            norm2 = [D(0)] * n
            for i in range(n):
                bi = [D(x) for x in B[i]]
                v = list(bi)
                for j in range(i):
                    if norm2[j] == 0:
                        continue
                    mu[i][j] = dot_d(bi, ortho[j]) / norm2[j]
                    mij = mu[i][j]
                    v = [v[c] - mij * ortho[j][c] for c in range(m)]
                ortho.append(v)
                norm2[i] = dot_d(v, v)
            return mu, norm2

        mu, norm2 = gram_schmidt()
        k = 1
        while k < n:
            for j in range(k - 1, -1, -1):
                q = int(mu[k][j].to_integral_value(rounding=decimal.ROUND_HALF_EVEN))
                if q != 0:
                    qd = D(q)
                    B[k] = [B[k][c] - q * B[j][c] for c in range(m)]
                    mu[k][j] -= qd
                    for i in range(j):
                        mu[k][i] -= qd * mu[j][i]
            if norm2[k] >= (delta - mu[k][k - 1] * mu[k][k - 1]) * norm2[k - 1]:
                k += 1
            else:
                B[k], B[k - 1] = B[k - 1], B[k]
                mu, norm2 = gram_schmidt()
                k = max(k - 1, 1)
    return B


def dec_lll_algebraic_test(x_val, label, max_d=10, digits=50):
    """Run 50-digit exact-Fraction LLL on {1, x, ..., x^d} for d = 2..max_d and report shortest vector norm."""
    results = []
    pows = [D(1)]
    for j in range(1, max_d + 1):
        pows.append(pows[-1] * x_val)

    scale = D(10) ** digits
    for d in range(2, max_d + 1):
        rows = []
        for i in range(d + 1):
            row = [0] * (d + 2)
            row[i] = 1
            row[d + 1] = int((pows[i] * scale).to_integral_value())
            rows.append(row)
        red = lll_reduce_exact_frac(rows)
        # Shortest nonzero vector in coefficient coordinates (first d+1 entries)
        nonzero_rows = [r for r in red if any(r[: d + 1])]
        best_r = min(nonzero_rows, key=lambda r: sum(c * c for c in r[: d + 1]))
        c_vec = best_r[: d + 1]
        norm2_sq = sum(c * c for c in c_vec)
        max_abs = max(abs(c) for c in c_vec)
        res_full = sum(D(c_vec[i]) * pows[i] for i in range(d + 1))
        small_hits = []
        for r in nonzero_rows:
            cv = r[: d + 1]
            if max(abs(c) for c in cv) <= 10000:
                rf = sum(D(cv[i]) * pows[i] for i in range(d + 1))
                if abs(rf) < D("1e-44"):
                    small_hits.append({"coeffs": cv, "res_full": f"{abs(rf):.3e}"})
        results.append({
            "deg": d,
            "shortest_coef_l2": round(math.sqrt(norm2_sq), 4),
            "shortest_coef_linf": max_abs,
            "shortest_res_75d": f"{abs(res_full):.3e}",
            "small_algebraic_hits": small_hits,
        })
    return results


def eval_F_inf_modular(tau, comp_info_polys, e8_den_poly):
    """Evaluate F_inf(t) at t = exp(-2*pi*tau) using Dedekind eta S-transformation
    phi(e^{-2*pi*y}) = y^{-1/2} * exp(pi*y/12 - pi/(12*y)) * phi(e^{-2*pi/y}),
    and return (F_inf, asymp_pred, ratio_to_asymp, phi_rel_err_if_checked).
    """
    pi = +PI_D
    two_pi = D(2) * pi
    t = (-two_pi * tau).exp()
    one_m_t = D(1) - t

    def phi_via_S(y):
        qp = (-two_pi / y).exp()
        phi_qp, _ = dec_euler_phi_and_deriv(qp, max_k=40)
        pref = (D(1) / y.sqrt()) * (pi * y / D(12) - pi / (D(12) * y)).exp()
        return pref * phi_qp

    phi_t = phi_via_S(tau)
    phi_t2 = phi_via_S(D(2) * tau)

    p_e8 = dec_poly_eval(e8_den_poly, t)
    bracket = (t ** 120) / ((one_m_t ** 8) * p_e8)
    for item in comp_info_polys:
        if item["type"] == "D":
            continue
        sgn = D(-1 if item["lenC"] % 2 == 0 else 1)
        g_num = dec_poly_eval(item["g_num"], t)
        g_den = dec_poly_eval(item["g_den"], t)
        pw = 7 - item["lenC"]
        den_c = g_den if pw == 0 else g_den * (one_m_t ** pw)
        bracket += sgn * g_num / den_c

    f_val = bracket / phi_t + D(1) / (one_m_t * phi_t2)
    asymp = (tau.sqrt() * (pi / (D(12) * tau)).exp()) / (D(WE8) * ((two_pi * tau) ** 8))
    return t, f_val, asymp, f_val / asymp, phi_t


def run_part1():
    t0 = time.perf_counter()
    print("=== PART 1: Higher-Order EGFs (a_1, a_2), R_inf, LLL & Modularity ===")

    poincare_nonrec, comp_data, exp_e8, phis, max_m = build_nonrecursive_inv_W(max_N=50)
    e8_den_poly = cyclo_poly_from_exp(exp_e8, phis, max_m)
    comp_info_polys = []
    for C, g_num, g_exp in comp_data:
        g_den = cyclo_poly_from_exp(g_exp, phis, max_m)
        typ = "D" if C == (1, 2, 3, 4, 5, 6, 7) else "A"
        comp_info_polys.append({"C": C, "lenC": len(C), "type": typ, "g_num": g_num, "g_den": g_den})

    # 1a. Exact higher-order EGFs a_0, a_1, a_2
    egfs = derive_exact_higher_egfs(poincare_nonrec, comp_data, exp_e8, phis, max_m)
    for k in (0, 1, 2):
        info = egfs[f"a_{k}"]
        fl = [(f["N"], f["new_sign"]) for f in info["sign_flips_N8_to_300"]]
        print(
            f"  [1a] E_{k}(z): deg(P_E)={info['deg_P_E']}, deg(R_E)={info['deg_R_E']}, "
            f"lead={info['asymptotic_lead_coeff_WE8_times_Nfact']}*N^{info['asymptotic_power_of_N']}/(WE8*N!), "
            f"flips={fl}"
        )

    # 1b. Universal N -> inf residue R_inf & comparison for N = 10..50
    with decimal.localcontext() as ctx:
        ctx.prec = 95
        t_cur = D("0.785759662313637638")
        for _ in range(25):
            fv, dfv = eval_F_inf_and_deriv(t_cur, comp_info_polys, e8_den_poly)
            step = fv / dfv
            t_cur -= step
            if abs(step) < D("1e-80"):
                break
        fv_fin, dfv_fin = eval_F_inf_and_deriv(t_cur, comp_info_polys, e8_den_poly)
        assert abs(fv_fin) < D("1e-76")
        t_inf = +t_cur
        gamma_inf = D(1) / t_inf
        F_inf_deriv_at_tinf = +dfv_fin
        R_inf = -D(1) / (t_inf * F_inf_deriv_at_tinf)

        print(f"  [1b] F_inf'(t_inf) = {dec_str(F_inf_deriv_at_tinf, 50)}")
        print(f"  [1b] R_inf         = {dec_str(R_inf, 50)}")

        N_res_list = [10, 15, 20, 24, 32, 40, 50]
        res_conv = []
        one_m_tinf = D(1) - t_inf
        for N in N_res_list:
            P_N, Q_N = poincare_nonrec[N]
            t_init = find_smallest_positive_root_exact_80bit(Q_N, iters=80)
            t_N = dec_poly_root_newton(Q_N, D(t_init.numerator) / D(t_init.denominator))
            P_val = dec_poly_eval(P_N, t_N)
            Qp_val = dec_poly_deriv_eval(Q_N, t_N)
            R_N = -P_val / (t_N * Qp_val)
            scaled_tinf = R_N * (one_m_tinf ** N)
            scaled_tN = R_N * ((D(1) - t_N) ** N)
            err_tinf = scaled_tinf - R_inf
            err_tN = scaled_tN - R_inf
            res_conv.append({
                "N": N,
                "R_N_dec50": dec_str(R_N, 50),
                "R_N_times_1_m_tinf_N_dec50": dec_str(scaled_tinf, 50),
                "R_N_times_1_m_t1_N_dec50": dec_str(scaled_tN, 50),
                "diff_vs_R_inf_tinf": f"{err_tinf:.6e}",
                "diff_vs_R_inf_t1": f"{err_tN:.6e}",
                "diff_over_N_tinfN": dec_str(err_tinf / (D(N) * (t_inf ** N)), 10),
            })
            print(
                f"    N={N:2d}: R_N*(1-t_inf)^N={dec_str(scaled_tinf, 16)} "
                f"(diff={err_tinf:+.3e}, diff/(N*t_inf^N)={dec_str(err_tinf/(D(N)*(t_inf**N)), 6)})"
            )

        # 1c. 50-digit LLL algebraicity test on t_inf, gamma_inf, R_inf
        lll_alg = {}
        for nm, xv in (("t_inf", t_inf), ("gamma_inf", gamma_inf), ("R_inf", R_inf)):
            lll_alg[nm] = dec_lll_algebraic_test(xv, nm, max_d=10, digits=50)
            assert all(len(row["small_algebraic_hits"]) == 0 for row in lll_alg[nm])
            print(
                f"  [1c] 50d LLL {nm:9s}: 0 small hits across d=2..10; "
                f"d=2 min_l2={lll_alg[nm][0]['shortest_coef_l2']}, "
                f"d=10 min_l2={lll_alg[nm][-1]['shortest_coef_l2']}"
            )

        # 1d. Modular t -> 1^- behavior via q' = exp(-2 pi / tau), plus scan all positive zeros in (0.79, 0.999)
        mod_rows = []
        for tau_s in ("0.3", "0.2", "0.1", "0.05", "0.025", "0.01", "0.002", "0.001", "0.0005", "0.0002"):
            tau = D(tau_s)
            t_v, f_v, asymp_v, rat_v, phi_s = eval_F_inf_modular(tau, comp_info_polys, e8_den_poly)
            pent_err = None
            if tau >= D("0.1"):
                phi_pent, _ = dec_euler_phi_and_deriv(t_v, max_k=90)
                pent_err = f"{abs(phi_s - phi_pent):.3e}"
            mod_rows.append({
                "tau": tau_s,
                "t_dec25": dec_str(t_v, 25),
                "F_inf_sci": f"{f_v:.18e}",
                "asymp_sci": f"{asymp_v:.18e}",
                "F_inf_over_asymp": dec_str(rat_v, 14),
                "phi_S_vs_pentagonal_diff": pent_err,
            })

        # Scan zeros of F_inf(t) across t in [0.79, 0.999] using modular S-transform
        two_pi = D(2) * (+PI_D)
        def eval_f_via_tau(t_val):
            tau_v = -t_val.ln() / two_pi
            return eval_F_inf_modular(tau_v, comp_info_polys, e8_den_poly)[1]

        extra_zeros = []
        scan_ts = [D("0.79") + D(i) * D("0.002") for i in range(105)]  # 0.790 .. 0.998
        prev_t = scan_ts[0]
        prev_f = eval_f_via_tau(prev_t)
        for cur_t in scan_ts[1:]:
            cur_f = eval_f_via_tau(cur_t)
            if (prev_f < 0 and cur_f > 0) or (prev_f > 0 and cur_f < 0):
                lo, hi = prev_t, cur_t
                flo = prev_f
                for _ in range(180):
                    mid = (lo + hi) / 2
                    fmid = eval_f_via_tau(mid)
                    if (fmid > 0) == (flo > 0):
                        lo, flo = mid, fmid
                    else:
                        hi = mid
                extra_zeros.append(dec_str((lo + hi) / 2, 50))
            prev_t, prev_f = cur_t, cur_f
        print(f"  [1d] Modular t->1^-: tau=0.0002 F/asymp={mod_rows[-1]['F_inf_over_asymp']}, zeros in (0.79,0.998)={[z[:20] for z in extra_zeros]}")

    return {
        "elapsed_sec": round(time.perf_counter() - t0, 3),
        "higher_order_egfs": egfs,
        "F_inf_deriv_at_tinf_dec50": dec_str(F_inf_deriv_at_tinf, 50),
        "R_inf_dec50": dec_str(R_inf, 50),
        "residue_convergence_N10_to_50": res_conv,
        "lll_50digit_algebraicity": lll_alg,
        "modular_t_to_1_minus": mod_rows,
        "extra_positive_zeros_079_to_0998_dec50": extra_zeros,
    }


# ===========================================================================
# PART 2: E_{13} (m=3) Saturation & E_{14} (det = -5, 13D) Siegel Mass
# ===========================================================================

def conway_sloane_m2_e14_and_all(G):
    """Exact Conway-Sloane (1988) 2-adic mass 2*m_2(G) extending to E_{14} (II_{12} + I_1)."""
    return conway_sloane_m2_e13_and_all(G)


def siegel_mass_13d_e14(mw, C_13, prod6_inv, div_v=1):
    """Exact 13D odd-rank Siegel-Minkowski mass of L_v in E_{14} (div_v in {1, 5})."""
    G13 = [[0] * 13 for _ in range(13)]
    for i in range(8):
        for j in range(8):
            G13[i][j] = e8.CARTAN[i][j]
    if div_v == 1:
        # E_8 (+) A_4 (+) <2*mw>, det = 10*mw
        for idx in range(4):
            G13[8 + idx][8 + idx] = 2
        for idx in range(3):
            G13[8 + idx][8 + idx + 1] = G13[8 + idx + 1][8 + idx] = -1
        G13[12][12] = 2 * mw
        det13 = 10 * mw
    else:
        assert div_v == 5 and (mw % 25 in (10, 15))
        # Exact 5D complement v^perp cap (U (+) A_4)
        UA4 = [[0] * 6 for _ in range(6)]
        UA4[0][1] = UA4[1][0] = 1
        for a in range(4):
            UA4[2 + a][2 + a] = 2
        for a in range(3):
            UA4[2 + a][2 + a + 1] = UA4[2 + a + 1][2 + a] = -1
        if mw % 25 == 15:
            # w = (4, 3, 2, 1) has w^2 = 20; v = 5(e - (t+1)f) + w has v^2 = -50(t+1)+20 = -2(25t+15)
            t = (mw - 15) // 25
            v6 = [5, -5 * (t + 1), 4, 3, 2, 1]
        else:
            # mw % 25 == 10: w' = (3, 6, 4, 2) has w'^2 = 30; v = 5(e - (t+1)f) + w' has v^2 = -50(t+1)+30 = -2(25t+10)
            t = (mw - 10) // 25
            v6 = [5, -5 * (t + 1), 3, 6, 4, 2]
        assert sum(v6[i] * UA4[i][j] * v6[j] for i in range(6) for j in range(6)) == -2 * mw
        p6 = [sum(UA4[i][j] * v6[j] for j in range(6)) for i in range(6)]
        B5, _, dv = kernel_basis_row(p6)
        assert dv == 5
        G5 = [[sum(B5[a][i] * UA4[i][j] * B5[b][j] for i in range(6) for j in range(6)) for b in range(5)] for a in range(5)]
        for a in range(5):
            for b in range(5):
                G13[8 + a][8 + b] = G5[a][b]
        det13 = (2 * mw) // 5
        assert int(e8.det(G13)) == det13

    odd_corr = F(1)
    sq_acc = F(1)
    for p, _ in prime_factorization(det13):
        if p == 2:
            continue
        fac_p, sq_p = odd_p_mass_factor(G13, p, s_std=6, D0_even=None)
        odd_corr *= fac_p
        sq_acc *= sq_p

    two_m2, cross2, p2_shift = conway_sloane_m2_e14_and_all(G13)
    if cross2 % 2 == 1:
        sq_acc *= 2
        cross2 -= 1
    assert sq_acc == 1, f"Odd-rank 13D mass had non-square sq_acc={sq_acc}"
    m2_ratio = (two_m2 / prod6_inv) * (F(2) ** (cross2 // 2 + p2_shift))
    return C_13 * odd_corr * m2_ratio


def glue_choices_e14_div1(mw):
    """Valid O^+(L_{E_{14}}) glue choices for div_v = 1 in D(E_8 (+) A_4 (+) <2m>) = Z/(2m)Z x Z/5Z."""
    mod2m = 2 * mw
    mod20m = 20 * mw
    valid = []
    for a in range(mod2m):
        ord_a = mod2m // math.gcd(a, mod2m)
        for b in range(5):
            ord_b = 1 if b == 0 else 5
            ord_ab = (ord_a * ord_b) // math.gcd(ord_a, ord_b)
            if ord_ab != mod2m:
                continue
            # q(a, b) = a^2/(2m) + 4*b^2/5 == 1/(2m) mod 2Z <=> 5*a^2 + 8*m*b^2 == 5 (mod 20*m)
            if (5 * a * a + 8 * mw * b * b - 5) % mod20m != 0:
                continue
            # Check <(a,b)>^perp / <(a,b)> contains generator of order 5 with q == 4/5 (mod 2Z)
            sub_ab = {((k * a) % mod2m, (k * b) % 5) for k in range(mod2m)}
            found_gen = False
            for ap in range(mod2m):
                for bp in range(5):
                    if (ap, bp) in sub_ab:
                        continue
                    if ((5 * ap) % mod2m, (5 * bp) % 5) not in sub_ab:
                        continue
                    # Bilinear pairing: a*ap/(2m) + 4*b*bp/5 == 0 (mod Z) <=> 5*a*ap + 8*m*b*bp == 0 (mod 10m)
                    if (5 * a * ap + 8 * mw * b * bp) % (10 * mw) != 0:
                        continue
                    if (5 * ap * ap + 8 * mw * bp * bp - 8 * mw) % mod20m == 0:
                        found_gen = True
                        break
                if found_gen:
                    break
            if found_gen:
                valid.append((a, b))
    return valid


def glue_choices_e14_div5(mw):
    """Valid O^+(L_{E_{14}}) glue choices for div_v = 5 (mw == 10 or 15 mod 25)."""
    assert mw % 25 in (10, 15)
    k = mw // 5
    mod2k = 2 * k
    return [g for g in range(mod2k) if math.gcd(g, mod2k) == 1 and (5 * g * g - 5) % (4 * k) == 0]


def cheap_Lv_fingerprint(CN, y, div_v):
    """Cheap invariant (div_v, R_dynkin, det_M, glue_sig) for L_v = v^perp cap L_{E_N}."""
    dim_amb = len(CN)
    rk_L = dim_amb - 1
    p_row = [sum(CN[i][j] * y[j] for j in range(dim_amb)) for i in range(dim_amb)]
    B, _, dv_c = kernel_basis_row(p_row)
    assert dv_c == div_v
    G = [[sum(B[a][i] * CN[i][j] * B[b][j] for i in range(dim_amb) for j in range(dim_amb)) for b in range(rk_L)] for a in range(rk_L)]
    roots = enumerate_vectors_of_norm(G, [2])[2]
    S_R = find_simple_roots(G, roots)
    rkR = len(S_R)
    subC_R = [[sum(S_R[a][i] * G[i][j] * S_R[b][j] for i in range(rk_L) for j in range(rk_L)) for b in range(rkR)] for a in range(rkR)]
    st_R = stabilizer_info_N(subC_R, list(range(rkR)), verify_small_bfs=False)
    if rkR > 0:
        RG = [[sum(S_R[r][k] * G[k][c] for k in range(rk_L)) for c in range(rk_L)] for r in range(rkR)]
        M_b = kernel_basis_int(RG)
        GM = [[sum(M_b[a][i] * G[i][j] * M_b[b][j] for i in range(rk_L) for j in range(rk_L)) for b in range(rk_L - rkR)] for a in range(rk_L - rkR)]
        det_M = int(e8.det(GM)) if len(GM) > 0 else 1
        subC_inv, _ = invert_matrix_exact(subC_R)
        glue_sig = tuple(sorted(
            sum(1 for a in range(rkR) if sum(subC_inv[a][b] * RG[b][c] for b in range(rkR)).denominator != 1)
            for c in range(rk_L)
        ))
    else:
        det_M = int(e8.det(G))
        glue_sig = ()
    return (div_v, st_R["dynkin_type"], det_M, glue_sig)


def enumerate_E14_positive_cone(orbits_by_m2_E10, C14, max_m=2):
    """Enumerate all positive-cone E_{14} orbits (a >= 0, y >= 0) for m = 1..max_m."""
    max_m2_10 = max(orbits_by_m2_E10.keys())
    max_L10 = max((e["L"] for ents in orbits_by_m2_E10.values() for e in ents), default=0)
    max_k1 = (4 * max_L10) // 5 + 2
    valid_k = []
    for k1 in range(0, max_k1 + 1):
        for k4 in range(0, k1 // 2 + 1):
            for k3 in range(2 * k4, k1 + 1):
                for k2 in range(max(0, 2 * k3 - k4), (k1 + k3) // 2 + 1):
                    q = 2 * (k1 * k1 - k1 * k2 + k2 * k2 - k2 * k3 + k3 * k3 - k3 * k4 + k4 * k4)
                    if 2 + q <= max_m2_10:
                        valid_k.append((k1, k2, k3, k4, q))

    stab_cache_14 = {}
    e14_by_m2 = {2 * m: [] for m in range(1, max_m + 1)}
    for k1, k2, k3, k4, q in valid_k:
        req = 2 * k1 - k2
        for mw in range(1, max_m + 1):
            m2_14 = 2 * mw
            m2_10 = m2_14 + q
            if m2_10 not in orbits_by_m2_E10:
                continue
            for e in orbits_by_m2_E10[m2_10]:
                if req > e["L"]:
                    continue
                v10 = e["v10"]
                y14 = tuple(v10[r] - k1 * stack.DELTA10[r] for r in range(10)) + (k1, k2, k3, k4)
                assert all(c >= 0 for c in y14)
                a14 = tuple(-p for p in pairing_vec_N(C14, y14))
                assert all(ai >= 0 for ai in a14)
                assert -pair_N(C14, y14, y14) == m2_14
                g = math.gcd(*y14)
                div_v = math.gcd(*a14)
                zkey = tuple(i for i in range(14) if a14[i] == 0)
                if zkey not in stab_cache_14:
                    stab_cache_14[zkey] = stabilizer_info_N(C14, list(zkey), verify_small_bfs=False)
                st = stab_cache_14[zkey]
                assert st["is_finite"]
                e14_by_m2[m2_14].append({
                    "a": list(a14), "y": list(y14), "k": [k1, k2, k3, k4],
                    "v10_orbit": e["orbit_id"], "L10": e["L"], "gcd": g,
                    "div_v": div_v, "dynkin": st["dynkin_type"], "stab_order": st["weyl_order"],
                })
    for m2_14, ents in e14_by_m2.items():
        ents.sort(key=lambda d: (d["k"], d["v10_orbit"], d["a"]))
        for idx, d in enumerate(ents):
            d["orbit_id"] = f"E14_M{m2_14}_{idx + 1}"
    return e14_by_m2


def run_part2():
    t0 = time.perf_counter()
    print("\n=== PART 2: E_{13} (m=3) Saturation & E_{14} (det=-5, 13D) Siegel Mass ===")

    omega10_1 = F(1, 2 * WE8)
    C_9 = F(16, WE8)
    C_11 = F(4, 33 * WE8)
    B12 = BERNOULLI_EXACT[12]
    assert B12 == F(-691, 2730)
    # C_13 / C_11 = Gamma(6) * (Gamma(13/2)/sqrt(pi)) * 2^11 * |B_12| / 12!
    C13_ratio = F(120 * 10395, 64) * F(2048, math.factorial(12)) * abs(B12)
    assert C13_ratio == F(691, 32760)
    C_13 = C_11 * C13_ratio
    assert C_13 == F(691, 270270 * WE8)

    prod4_inv = F(1)
    for j in range(1, 5):
        prod4_inv /= (1 - F(1, 2 ** (2 * j)))
    prod6_inv = F(1)
    for j in range(1, 7):
        prod6_inv /= (1 - F(1, 2 ** (2 * j)))

    # 2a. Verify E_{14} div_v=5 at m=10 (det = 4) against exact 3-class 13D det=4 genus!
    #     Classes in genus(E_8 + D_5): E_8 (+) D_5, D_{13}, and (D_{12} (+) <4>)^+ (glue (s_{12}, v/2))!
    m14_div5_m10 = siegel_mass_13d_e14(10, C_13, prod6_inv, div_v=5)
    o_e8_d5 = WE8 * (2 ** 5) * math.factorial(5)
    o_d13 = (2 ** 13) * math.factorial(13)
    o_d12_p4 = (2 ** 12) * math.factorial(12)
    expected_m10_div5 = F(1, o_e8_d5) + F(1, o_d13) + F(1, o_d12_p4)
    assert m14_div5_m10 == expected_m10_div5, f"E14 m=10 div5 mismatch: {m14_div5_m10} vs {expected_m10_div5}"
    print(f"  [2a] Verified E_14 div_v=5 at m=10 (det=4): {fr(m14_div5_m10 * WE8)}/WE8 == 1/O(E8+D5) + 1/O(D13) + 1/O((D12+<4>)^+)!")

    # Build K_{10} census up to M^2 = 90
    C10 = stack.C10
    C10_inv_F, _ = invert_matrix_exact(C10)
    W10 = [[int(-C10_inv_F[i][j]) for j in range(10)] for i in range(10)]
    coweights10 = [tuple(W10[r][i] for r in range(10)) for i in range(10)]
    orbits_by_m2 = enumerate_K10_orbits_fast(W10, coweights10, 90)

    # 2b. E_{13} direct K_{13} saturation at m = 3 (extending run 1567's m = 1, 2)
    C13 = cartan_N(13)
    k_neg_13 = []
    for k1 in range(-6, 7):
        for k3 in range(-6, 7):
            for k2 in range(2 * k3, (k1 + k3) // 2 + 1):
                q = 2 * (k1 * k1 - k1 * k2 + k2 * k2 - k2 * k3 + k3 * k3)
                if q <= 70:
                    k_neg_13.append((q, k1, k2, k3, 2 * k1 - k2))
    k_neg_13.sort()

    mass_13_m3_exact = siegel_mass_12d_e13(3, C_11, prod4_inv, div_v=1)
    seen_13_m3 = []
    seen_zk_13 = set()
    seen_fp_13 = set()
    stab_cache_13 = {}
    cur_mass_13 = F(0)
    m2_13 = 6
    for q, k1, k2, k3, req in k_neg_13:
        m2_10 = m2_13 + q
        if m2_10 not in orbits_by_m2:
            continue
        for e in orbits_by_m2[m2_10]:
            if req > e["L"]:
                continue
            v10 = e["v10"]
            y13 = tuple(v10[r] - k1 * stack.DELTA10[r] for r in range(10)) + (k1, k2, k3)
            if math.gcd(*y13) != 1:
                continue
            a13 = tuple(-p for p in pairing_vec_N(C13, y13))
            assert all(x >= 0 for x in a13)
            div_v = math.gcd(*a13)
            zkey = tuple(i for i in range(13) if a13[i] == 0)
            if (div_v, zkey) in seen_zk_13:
                continue
            seen_zk_13.add((div_v, zkey))
            fp = cheap_Lv_fingerprint(C13, y13, div_v)
            if fp in seen_fp_13:
                continue
            seen_fp_13.add(fp)
            if zkey not in stab_cache_13:
                stab_cache_13[zkey] = stabilizer_info_N(C13, list(zkey), verify_small_bfs=False)
            st = stab_cache_13[zkey]
            ent = {
                "a": list(a13), "y": list(y13), "k": [k1, k2, k3],
                "v10_orbit": e["orbit_id"], "L10": e["L"], "gcd": 1,
                "div_v": div_v, "dynkin": st["dynkin_type"], "stab_order": st["weyl_order"],
                "orbit_id": f"K13_m3_{len(seen_fp_13)}",
            }
            pa = analyze_EN_Lv_fast(C13, ent, 3, expected_det_factor=4)
            if not any(are_nD_isometric(pa, ex, rk_L=12) for ex in seen_13_m3):
                seen_13_m3.append(pa)
                cur_mass_13 += F(1, pa["O_Lv_order"])
                if cur_mass_13 == mass_13_m3_exact:
                    break
        if cur_mass_13 == mass_13_m3_exact:
            break

    mass_13_m3_seen = cur_mass_13
    assert mass_13_m3_seen == mass_13_m3_exact, f"E13 m=3 mismatch: {mass_13_m3_seen} vs {mass_13_m3_exact}"
    e13_m3_classes = [
        {"R": p["R_Lv_dynkin"], "O_Lv_over_WE8": fr(F(p["O_Lv_order"], WE8)), "k": p.get("k1")}
        for p in seen_13_m3
    ]
    print(
        f"  [2b E13 m=3] 100% K13 SATURATED! {len(seen_13_m3)} classes, "
        f"mass = {fr(mass_13_m3_seen * WE8)}/WE8 (exact match!)"
    )

    # 2c. E_{14} K_{14}^+ (y >= 0) vs full K_{14} (a >= 0 with negative tail k) at m = 1, 2
    C14 = cartan_N(14)
    _, det14 = invert_matrix_exact(C14)
    assert det14 == F(-5)
    e14_pos = enumerate_E14_positive_cone(orbits_by_m2, C14, max_m=2)

    k14_pos_res = []
    for mw in (1, 2):
        ents = e14_pos[2 * mw]
        prim_list = [analyze_EN_Lv_fast(C14, e, mw, expected_det_factor=5) for e in ents if e["gcd"] == 1]
        iso_cls = []
        for pa in prim_list:
            if not any(are_nD_isometric(pa, ex, rk_L=13) for ex in iso_cls):
                iso_cls.append(pa)
        seen_pos = sum((F(1, c["O_Lv_order"]) for c in iso_cls), F(0))
        exact_13d = siegel_mass_13d_e14(mw, C_13, prod6_inv, div_v=1)
        k14_pos_res.append({
            "m": mw,
            "K14_plus_total": len(ents),
            "prim_count": len(prim_list),
            "distinct_13D_classes": len(iso_cls),
            "classes_R": [c["R_Lv_dynkin"] for c in iso_cls],
            "seen_mass_WE8": fr(seen_pos * WE8),
            "exact_mass_WE8": fr(exact_13d * WE8),
            "fraction_captured": fr(seen_pos / exact_13d),
            "saturated_100pct": (seen_pos == exact_13d),
        })
        print(
            f"  [2c E14 K14+ m={mw}] tot={len(ents)}, cls={len(iso_cls)}, "
            f"captured={fr(seen_pos / exact_13d)} ({fr(seen_pos*WE8)} vs {fr(exact_13d*WE8)})"
        )

    # Full K_{14} scan with negative tail k at m = 1, 2
    k_neg_14 = []
    for k4 in range(-4, 5):
        for k3 in range(2 * k4, 2 * k4 + 9):
            for k2 in range(2 * k3 - k4, 2 * k3 - k4 + 9):
                for k1 in range(2 * k2 - k3, 2 * k2 - k3 + 9):
                    q = 2 * (k1 * k1 - k1 * k2 + k2 * k2 - k2 * k3 + k3 * k3 - k3 * k4 + k4 * k4)
                    if q <= 34:
                        k_neg_14.append((q, k1, k2, k3, k4, 2 * k1 - k2))
    k_neg_14.sort()

    k14_full_sat = []
    stab_cache_14 = {}
    for mw in (1, 2):
        ex_full = siegel_mass_13d_e14(mw, C_13, prod6_inv, div_v=1)
        seen_cls = []
        seen_zk = set()
        seen_zk_mod2 = set()
        seen_fp = set()
        cur_mass_14 = F(0)
        m2_14 = 2 * mw

        def scan_k14_pass(use_mod2, min_zlen=0):
            nonlocal cur_mass_14
            for q, k1, k2, k3, k4, req in k_neg_14:
                if mw == 1 and q > 16:
                    break
                m2_10 = m2_14 + q
                if m2_10 not in orbits_by_m2:
                    continue
                for e in orbits_by_m2[m2_10]:
                    if req > e["L"]:
                        continue
                    v10 = e["v10"]
                    y14 = tuple(v10[r] - k1 * stack.DELTA10[r] for r in range(10)) + (k1, k2, k3, k4)
                    if math.gcd(*y14) != 1:
                        continue
                    a14 = tuple(-p for p in pairing_vec_N(C14, y14))
                    assert all(x >= 0 for x in a14)
                    div_v = math.gcd(*a14)
                    zkey = tuple(i for i in range(14) if a14[i] == 0)
                    if len(zkey) < min_zlen:
                        continue
                    zk2 = (div_v, zkey, tuple(c & 1 for c in a14))
                    if not use_mod2:
                        if (div_v, zkey) in seen_zk:
                            continue
                        seen_zk.add((div_v, zkey))
                        seen_zk_mod2.add(zk2)
                    else:
                        if zk2 in seen_zk_mod2:
                            continue
                        seen_zk_mod2.add(zk2)
                    fp = cheap_Lv_fingerprint(C14, y14, div_v)
                    if fp in seen_fp:
                        continue
                    seen_fp.add(fp)
                    if zkey not in stab_cache_14:
                        stab_cache_14[zkey] = stabilizer_info_N(C14, list(zkey), verify_small_bfs=False)
                    st = stab_cache_14[zkey]
                    ent = {
                        "a": list(a14), "y": list(y14), "k": [k1, k2, k3, k4],
                        "v10_orbit": e["orbit_id"], "L10": e["L"], "gcd": 1,
                        "div_v": div_v, "dynkin": st["dynkin_type"], "stab_order": st["weyl_order"],
                        "orbit_id": f"K14_m{mw}_{len(seen_fp)}",
                    }
                    pa = analyze_EN_Lv_fast(C14, ent, mw, expected_det_factor=5)
                    if not any(are_nD_isometric(pa, ex, rk_L=13) for ex in seen_cls):
                        seen_cls.append(pa)
                        cur_mass_14 += F(1, pa["O_Lv_order"])
                        if cur_mass_14 == ex_full:
                            return

        scan_k14_pass(use_mod2=False)
        if cur_mass_14 < ex_full:
            scan_k14_pass(use_mod2=True, min_zlen=11)
        if cur_mass_14 < ex_full:
            scan_k14_pass(use_mod2=True, min_zlen=0)

        s_full = cur_mass_14
        assert s_full == ex_full, f"K14 full saturation mismatch at m={mw}: {s_full} vs {ex_full}"
        k14_full_sat.append({
            "m": mw,
            "distinct_13D_classes": len(seen_cls),
            "classes": [{"R": p["R_Lv_dynkin"], "O_Lv_over_WE8": fr(F(p["O_Lv_order"], WE8)), "k": p["k1"]} for p in seen_cls],
            "seen_mass_WE8": fr(s_full * WE8),
            "exact_mass_WE8": fr(ex_full * WE8),
            "saturated_100pct": True,
        })
        print(f"  [2c E14 K14 full m={mw}] 100% SATURATED! {len(seen_cls)} classes, mass={fr(s_full*WE8)}/WE8")

    # Infinite K_{14} m=1 family witness: y^{(n)} with k = (-n, -2n, -2n, -n)
    inf_fam_14 = []
    for n_inf in range(4):
        f_inf = 2 * n_inf * n_inf + 1
        v10_inf = [(f_inf + 1) * stack.DELTA[i] for i in range(9)] + [1]
        y14_inf = tuple(v10_inf[r] + n_inf * stack.DELTA10[r] for r in range(10)) + (-n_inf, -2 * n_inf, -2 * n_inf, -n_inf)
        a14_inf = tuple(-p for p in pairing_vec_N(C14, y14_inf))
        assert all(x >= 0 for x in a14_inf) and -pair_N(C14, y14_inf, y14_inf) == 2
        inf_fam_14.append({"n": n_inf, "a": list(a14_inf), "y": list(y14_inf)})

    # 2d. Exact 13D Siegel masses for m = 1..12 and ratios vs E_{13} & E_{10}
    masses_14_table = []
    for mw in range(1, 13):
        m10_prim = siegel_mass_9d_e10(mw, C_9) * glue_choices_e10(mw)

        m13_div1 = siegel_mass_12d_e13(mw, C_11, prod4_inv, div_v=1)
        m13_div2 = siegel_mass_12d_e13(mw, C_11, prod4_inv, div_v=2) if mw % 4 == 2 else F(0)
        m13_div4 = siegel_mass_12d_e13(mw, C_11, prod4_inv, div_v=4) if mw % 16 == 10 else F(0)
        m13_prim = (
            len(glue_choices_e13_div1(mw)) * m13_div1
            + (glue_choices_e13_div2(mw) * m13_div2 if mw % 4 == 2 else F(0))
            + (glue_choices_e13_div4(mw) * m13_div4 if mw % 16 == 10 else F(0))
        )

        m14_div1 = siegel_mass_13d_e14(mw, C_13, prod6_inv, div_v=1)
        m14_div5 = siegel_mass_13d_e14(mw, C_13, prod6_inv, div_v=5) if (mw % 25 in (10, 15)) else F(0)
        g14_1 = len(glue_choices_e14_div1(mw))
        g14_5 = len(glue_choices_e14_div5(mw)) if (mw % 25 in (10, 15)) else 0
        m14_prim = g14_1 * m14_div1 + g14_5 * m14_div5

        r_14_13 = float(m14_prim / m13_prim) / math.sqrt(mw)
        r_14_10 = float(m14_prim / m10_prim) / (mw ** 2)
        masses_14_table.append({
            "m": mw,
            "has_div5": (mw % 25 in (10, 15)),
            "glue_div1": g14_1,
            "glue_div5": g14_5,
            "M14_div1_over_E10_1": fr(m14_div1 / omega10_1),
            "M14_div5_over_E10_1": fr(m14_div5 / omega10_1),
            "M14_prim_over_E10_1": fr(m14_prim / omega10_1),
            "M14_over_mHalf_M13_prim": round(r_14_13, 10),
            "M14_over_mSq_M10_prim": round(r_14_10, 10),
        })
        print(
            f"  [2d E14 m={mw:2d}] g1={g14_1:3d}, g5={g14_5}, M14/E10(1)={fr(m14_prim / omega10_1):>18s} | "
            f"M14/(m^.5 M13)={r_14_13:.6f} | M14/(m^2 M10)={r_14_10:.6f}"
        )

    return {
        "elapsed_sec": round(time.perf_counter() - t0, 3),
        "C_13_times_WE8": fr(C_13 * WE8),
        "e13_K13_full_sat_m3": {
            "m": 3,
            "distinct_12D_classes": len(seen_13_m3),
            "classes": e13_m3_classes,
            "seen_WE8": fr(mass_13_m3_seen * WE8),
            "exact_WE8": fr(mass_13_m3_exact * WE8),
            "saturated_100pct": True,
        },
        "e14_K14_plus_m1_m2": k14_pos_res,
        "e14_K14_full_sat_m1_m2": k14_full_sat,
        "e14_infinite_K14_family_m1": inf_fam_14,
        "e14_siegel_13d_m1_to_12": masses_14_table,
    }


# ===========================================================================
# PART 3: Expanded 30-Digit LLL & E_7 x A_2 (2D) + D_4 (4D) BZ Census
# ===========================================================================

def dec_tetragamma_shift(a_num, q_den, prec=75):
    """Compute sum_{m>=0} 1 / (m + a/q)^3 = -(1/2) psi_2(a/q) via Euler-Maclaurin."""
    with decimal.localcontext() as ctx:
        ctx.prec = prec + 20
        x0 = D(a_num) / D(q_den)
        shift = 150
        x = x0 + D(shift)
        inv_x = D(1) / x
        inv_x2 = inv_x * inv_x
        # sum_{k>=0} 1/(x+k)^3 = 1/(2 x^2) + 1/(2 x^3) + sum_{k=1..14} B_{2k} * (2k+1)/2 * x^{-(2k+2)}
        # Wait: -1/2 * psi_2(x), where psi_2(x) ~ -1/x^2 - 1/x^3 - sum_{k>=1} B_{2k} (2k+1) / x^{2k+2}
        tail = D("0.5") * inv_x2 + D("0.5") * inv_x2 * inv_x
        pow_x = inv_x2 * inv_x2
        for k in range(1, 16):
            b2k = D(BERNOULLI_EXACT[2 * k].numerator) / D(BERNOULLI_EXACT[2 * k].denominator)
            tail += b2k * D(2 * k + 1) / D(2) * pow_x
            pow_x *= inv_x2
        head = sum(D(1) / ((x0 + D(j)) ** 3) for j in range(shift))
        return +(head + tail)


def cm_wt3_coeffs_24(sgn23, max_q):
    ac = [0] * (max_q + 1)
    lim_x = math.isqrt(max_q) + 2
    lim_y = math.isqrt(max_q // 3) + 2
    for x in range(-lim_x, lim_x + 1):
        for y in range(-lim_y, lim_y + 1):
            n1 = x * x + 6 * y * y
            if 1 <= n1 <= max_q:
                ac[n1] += x * x - 6 * y * y
            n2 = 2 * x * x + 3 * y * y
            if 1 <= n2 <= max_q:
                ac[n2] += sgn23 * (2 * x * x - 3 * y * y)
    return [c // 2 for c in ac]


def cm_wt3_coeffs_27(max_q):
    ac = [0] * (max_q + 1)
    lim = math.isqrt((4 * max_q) // 3) + 3
    for x in range(-lim, lim + 1):
        for y in range(-lim, lim + 1):
            if y % 3 != 0:
                continue
            n = x * x - x * y + y * y
            if 1 <= n <= max_q and n % 3 != 0:
                ac[n] += 2 * x * x - 2 * x * y - y * y
    return [c // 4 for c in ac]


def cm_wt3_coeffs_36(max_q):
    ac = [0] * (max_q + 1)
    pows_g = {}
    cx, cy = 1, 0
    for k in range(8):
        pows_g[(cx % 3, cy % 3)] = k
        cx, cy = (cx - cy) % 3, (cx + cy) % 3
    lim = math.isqrt(max_q) + 2
    for x in range(-lim, lim + 1):
        for y in range(-lim, lim + 1):
            n = x * x + y * y
            if 1 <= n <= max_q and n % 3 != 0:
                k = pows_g[(x % 3, y % 3)]
                ik = [(1, 0), (0, 1), (-1, 0), (0, -1)][k % 4]
                zr, zi = x * x - y * y, 2 * x * y
                ac[n] += ik[0] * zr - ik[1] * zi
    return [c // 4 for c in ac]


def eval_wt3_Lprime_and_split(C, ac, euler_gamma, prec=60):
    with decimal.localcontext() as ctx:
        ctx.prec = prec + 20
        pi = +PI_D
        sqrtC = D(C).sqrt()
        alpha = D(2) * pi / sqrtC

        def eval_wt3(A_val, w_sgn):
            s1 = D(0)
            s2 = D(0)
            for n in range(1, len(ac)):
                an = ac[n]
                if an == 0:
                    continue
                xn = alpha * D(n)
                xa = xn * A_val
                s1 += D(an) * ((D(2) + D(2) * xa + xa * xa) / (xn ** 3)) * (-xa).exp()
                s2 += D(an) * dec_E1(xn / A_val, euler_gamma, prec=prec + 10)
            return s1 + D(w_sgn) * s2

        vp10, vp13 = eval_wt3(D("1.0"), +1), eval_wt3(D("1.3"), +1)
        vm10, vm13 = eval_wt3(D("1.0"), -1), eval_wt3(D("1.3"), -1)
        if abs(vp10 - vp13) < abs(vm10 - vm13):
            w_s, lp, s_diff = +1, vp10, abs(vp10 - vp13)
        else:
            w_s, lp, s_diff = -1, vm10, abs(vm10 - vm13)
        assert s_diff < D("1e-40"), f"Weight-3 Fricke split failed for C={C}: {s_diff}"
        return +lp, w_s, s_diff


def exact_moments_A2_and_D4(n_max=8):
    """Exact rational moments M_{2n} (n=1..n_max) for 2D A_2 and 4D D_4 Dirac dispersions."""
    # A_2: D(k)^2 = sum_{r in A_2^+} sin^2(k.r) = (1/2)*(3 - P_2), P_2 = cos x + cos y + cos(x+y)
    # <P_2^m> = sum_{a+b+c=m, a=b=c mod 2} m!/(a!b!c!) * ... wait:
    # cos x = (z1 + z1^-1)/2, cos y = (z2 + z2^-1)/2, cos(x+y) = (z1 z2 + (z1 z2)^-1)/2
    # Let's compute exact Laurent powers of P_2 in (z1, z2)!
    def mul_laurent_2d(p, q):
        out = defaultdict(F)
        for (a1, b1), v1 in p.items():
            for (a2, b2), v2 in q.items():
                out[(a1 + a2, b1 + b2)] += v1 * v2
        return {k: v for k, v in out.items() if v != 0}

    P2_poly = {
        (1, 0): F(1, 2), (-1, 0): F(1, 2),
        (0, 1): F(1, 2), (0, -1): F(1, 2),
        (1, 1): F(1, 2), (-1, -1): F(1, 2),
    }
    P2_moms = [F(1)]
    cur2 = {(0, 0): F(1)}
    for n in range(1, n_max + 1):
        cur2 = mul_laurent_2d(cur2, P2_poly)
        P2_moms.append(cur2.get((0, 0), F(0)))
    # Verify P2_moms[n]: <P2^2> = 3/2, <P2^3> = 3/2
    assert P2_moms[1] == F(0) and P2_moms[2] == F(3, 2) and P2_moms[3] == F(3, 2)

    # M_{2n}(D_{A2}^2) = <((3 - P2)/2)^n>
    M_A2 = []
    # Also honeycomb M_{2n}(3 + 2 P2)
    M_A2_hc = []
    for n in range(1, n_max + 1):
        s_d = sum(((-1) ** k) * math.comb(n, k) * (3 ** (n - k)) * P2_moms[k] for k in range(n + 1))
        M_A2.append(s_d / (2 ** n))
        s_hc = sum(math.comb(n, k) * (3 ** (n - k)) * (2 ** k) * P2_moms[k] for k in range(n + 1))
        M_A2_hc.append(s_hc)

    # D_4: D(k)^2 = sum_{r in D_4^+} sin^2(k.r) = 6 - P_4
    max_n = 60
    cmom = [F(0)] * (2 * max_n + 1)
    for k in range(max_n + 1):
        cmom[2 * k] = F(math.comb(2 * k, k), 1 << (2 * k))
    M_pair = [[F(0)] * (max_n + 1) for _ in range(max_n + 1)]
    for j in range(max_n + 1):
        for k in range(max_n + 1 - j):
            s = F(0)
            for r in range(j + 1):
                if ((r + k) & 1) == 0 and ((j - r + k) & 1) == 0:
                    s += math.comb(j, r) * cmom[r + k] * cmom[j - r + k]
            M_pair[j][k] = s
    P4_moms = []
    for n in range(max_n + 1):
        fn = math.factorial(n)
        tot = F(0)
        for j in range(n + 1):
            fj = math.factorial(j)
            for k in range(n - j + 1):
                l = n - j - k
                if M_pair[j][k] != 0 and M_pair[j][l] != 0:
                    tot += F(fn, fj * math.factorial(k) * math.factorial(l)) * M_pair[j][k] * M_pair[j][l]
        P4_moms.append(tot)

    # Cross-check P4_moms[0..3] via direct 4D Laurent polynomial of P_4!
    P4_laurent = {}
    for i in range(4):
        for j in range(i + 1, 4):
            for si in (-1, 1):
                for sj in (-1, 1):
                    t = [0, 0, 0, 0]
                    t[i] = si
                    t[j] = sj
                    P4_laurent[tuple(t)] = F(1, 4)
    cur4 = {(0, 0, 0, 0): F(1)}
    for n in range(1, 4):
        nxt4 = defaultdict(F)
        for k1, v1 in cur4.items():
            for k2, v2 in P4_laurent.items():
                nxt4[(k1[0] + k2[0], k1[1] + k2[1], k1[2] + k2[2], k1[3] + k2[3])] += v1 * v2
        cur4 = nxt4
        assert cur4.get((0, 0, 0, 0), F(0)) == P4_moms[n]

    M_D4 = []
    for n in range(1, n_max + 1):
        s_d4 = sum(((-1) ** k) * math.comb(n, k) * (6 ** (n - k)) * P4_moms[k] for k in range(n + 1))
        M_D4.append(s_d4)

    return M_A2, M_A2_hc, P2_moms, M_D4, P4_moms


def find_P4_holonomic_recurrence(P4_moms):
    """Find exact polynomial recurrence for <P_4^n> on 4D D_4."""
    max_n = len(P4_moms) - 1
    for R in (3, 4, 5, 6):
        for deg in (3, 4, 5, 6):
            nvars = (R + 1) * (deg + 1)
            if nvars + 6 > max_n - R:
                continue
            rows = []
            for m in range(nvars + 5):
                row = []
                for r in range(R + 1):
                    w_val = P4_moms[m + r]
                    mp = F(1)
                    for _ in range(deg + 1):
                        row.append(mp * w_val)
                        mp *= m
                rows.append(row)
            nrows = len(rows)
            mat = [list(r) for r in rows]
            piv_cols = []
            r_idx = 0
            for c_idx in range(nvars):
                piv = next((rr for rr in range(r_idx, nrows) if mat[rr][c_idx] != 0), None)
                if piv is None:
                    continue
                mat[r_idx], mat[piv] = mat[piv], mat[r_idx]
                pv = mat[r_idx][c_idx]
                mat[r_idx] = [x / pv for x in mat[r_idx]]
                for rr in range(nrows):
                    if rr != r_idx and mat[rr][c_idx] != 0:
                        fac = mat[rr][c_idx]
                        mat[rr] = [mat[rr][j] - fac * mat[r_idx][j] for j in range(nvars)]
                piv_cols.append(c_idx)
                r_idx += 1
            if len(piv_cols) < nvars:
                free_c = [c for c in range(nvars) if c not in piv_cols]
                fc = free_c[0]
                vec = [F(0)] * nvars
                vec[fc] = F(1)
                for row_i, pc in enumerate(piv_cols):
                    vec[pc] = -mat[row_i][fc]
                lcm_d = 1
                for x in vec:
                    lcm_d = (lcm_d * x.denominator) // math.gcd(lcm_d, x.denominator)
                int_vec = [int(x * lcm_d) for x in vec]
                polys = [int_vec[r * (deg + 1) : (r + 1) * (deg + 1)] for r in range(R + 1)]
                if any(polys[R]):
                    ok = True
                    for m in range(max_n + 1 - R):
                        sv = sum(
                            sum(polys[r][d] * (m ** d) for d in range(deg + 1)) * P4_moms[m + r]
                            for r in range(R + 1)
                        )
                        if sv != 0:
                            ok = False
                            break
                    if ok:
                        return R, deg, polys
    raise RuntimeError("No holonomic recurrence found for D_4 moments")


def run_part3():
    t0 = time.perf_counter()
    print("\n=== PART 3: Expanded 30-Digit LLL & E_7 x A_2 (2D) + D_4 (4D) BZ Census ===")

    with decimal.localcontext() as ctx:
        ctx.prec = 85
        pi = +PI_D
        euler_gamma = dec_euler_gamma(75)
        ln2 = D(2).ln()
        ln3 = D(3).ln()
        ln5 = D(5).ln()
        sqrt3 = D(3).sqrt()
        z3 = dec_zeta_int(3, 70)
        cat_G = dec_catalan(70)
        cl2_pi3 = dec_cl2_pi3(70)
        L2_chi_m3 = D(4) * cl2_pi3 / (D(3) * sqrt3)

        # 3a. Exact L(3, chi_{-3}) and L(3, chi_{-4}) via tetragamma + closed-form check
        L3_chi_m3 = (dec_tetragamma_shift(1, 3, 70) - dec_tetragamma_shift(2, 3, 70)) / D(27)
        L3_chi_m3_closed = D(4) * (pi ** 3) * sqrt3 / D(243)
        assert abs(L3_chi_m3 - L3_chi_m3_closed) < D("1e-62")

        L3_chi_m4 = (dec_tetragamma_shift(1, 4, 70) - dec_tetragamma_shift(3, 4, 70)) / D(64)
        L3_chi_m4_closed = (pi ** 3) / D(32)
        assert abs(L3_chi_m4 - L3_chi_m4_closed) < D("1e-62")
        print(
            f"  [3a] L(3,chi_-3)={dec_str(L3_chi_m3, 25)} (err={abs(L3_chi_m3-L3_chi_m3_closed):.2e}), "
            f"L(3,chi_-4)={dec_str(L3_chi_m4, 25)} (== pi^3/32, err={abs(L3_chi_m4-L3_chi_m4_closed):.2e})"
        )

        # 3b. Compute 42-digit E6xA3 and 34+-digit D5xA4 Mahler measures via holonomic recurrences
        R_fcc, deg_fcc, polys_fcc, a_fcc_small = find_fcc_holonomic_recurrence(60)
        M_max_fcc = 30000
        r_fcc = [D(0)] * (M_max_fcc + 1)
        for m in range(R_fcc):
            r_fcc[m] = D(a_fcc_small[m].numerator) / (D(a_fcc_small[m].denominator) * (D(3) ** m))
        lead_fcc = polys_fcc[R_fcc]
        for m in range(0, M_max_fcc - R_fcc + 1):
            lhs = D(0)
            pow_3 = D(1)
            for r in range(R_fcc):
                p_val = sum(polys_fcc[r][d] * (m ** d) for d in range(deg_fcc + 1))
                lhs += D(p_val) * r_fcc[m + r] * pow_3
                pow_3 *= 3
            lead_val = sum(lead_fcc[d] * (m ** d) for d in range(deg_fcc + 1))
            r_fcc[m + R_fcc] = -lhs / (D(lead_val) * pow_3)
        N_list_fcc = [4000, 6000, 9000, 12000, 15000, 18000, 22000, 26000, 30000]
        ps_fcc = []
        acc_fcc = D(0)
        n_idx = 0
        for n in range(1, M_max_fcc + 1):
            acc_fcc += r_fcc[n] / D(n)
            if n_idx < len(N_list_fcc) and n == N_list_fcc[n_idx]:
                ps_fcc.append((n, ln3 - acc_fcc))
                n_idx += 1
        mahler_fcc = richardson_general_dec(ps_fcc, [1.5 + k for k in range(14)])
        mahler_fcc_diff = abs(mahler_fcc - richardson_general_dec(ps_fcc[2:], [1.5 + k for k in range(14)]))

        R_ord, R_deg, R_polys, W5_check = find_W5_holonomic_recurrence()
        M_max_w5 = 6000
        w5_scaled = [D(0)] * (M_max_w5 + 1)
        for m in range(R_ord):
            w5_scaled[m] = D(W5_check[m]) / (D(25) ** m)
        lead_poly = R_polys[R_ord]
        for m in range(0, M_max_w5 - R_ord + 1):
            lhs = D(0)
            pow_25 = D(1)
            for r in range(R_ord):
                p_val = sum(R_polys[r][d] * (m ** d) for d in range(R_deg + 1))
                lhs += D(p_val) * w5_scaled[m + r] * pow_25
                pow_25 *= 25
            lead_val = sum(lead_poly[d] * (m ** d) for d in range(R_deg + 1))
            w5_scaled[m + R_ord] = -lhs / (D(lead_val) * pow_25)
        N_list_a4 = [1000, 1500, 2000, 2600, 3200, 3900, 4600, 5300, 6000]
        ps_a4 = []
        acc_a4 = D(0)
        ln25_4 = (D(25) / D(4)).ln()
        n_idx = 0
        for m in range(1, M_max_w5 + 1):
            acc_a4 += w5_scaled[m] / D(m)
            if n_idx < len(N_list_a4) and m == N_list_a4[n_idx]:
                ps_a4.append((m, ln25_4 - acc_a4))
                n_idx += 1
        mahler_a4 = richardson_general_dec(ps_a4, list(range(2, 16)))

        # 3c. Weight-2 (11..48) and expanded Weight-3 CM forms (7, 8, 12, 16, 24+, 24-, 27, 36, 48)
        eta_specs = {
            11: [(1, 2), (11, 2)],
            14: [(1, 1), (2, 1), (7, 1), (14, 1)],
            15: [(1, 1), (3, 1), (5, 1), (15, 1)],
            20: [(2, 2), (10, 2)],
            24: [(2, 1), (4, 1), (6, 1), (12, 1)],
            32: [(4, 2), (8, 2)],
            36: [(6, 4)],
        }
        q_w2 = {C: eta_product_q_coeffs(sp, 220) for C, sp in eta_specs.items()}
        q_w2[48] = [(q_w2[24][n] * kronecker_symbol(-4, n)) if n >= 1 else 0 for n in range(221)]
        Lprime_w2 = {}
        for C, ac in q_w2.items():
            Lprime_w2[C], _, _ = compute_Lprime_E_C_0(C, ac, euler_gamma, prec=60)

        wt3_forms = [
            ("7", 7, eta_product_q_coeffs([(1, 3), (7, 3)], 200), "eta(t)^3 eta(7t)^3"),
            ("8", 8, eta_product_q_coeffs([(1, 2), (2, 1), (4, 1), (8, 2)], 200), "eta(t)^2 eta(2t) eta(4t) eta(8t)^2"),
            ("12", 12, eta_product_q_coeffs([(2, 3), (6, 3)], 360), "eta(2t)^3 eta(6t)^3"),
            ("16", 16, eta_product_q_coeffs([(4, 6)], 200), "eta(4t)^6"),
            ("24+", 24, cm_wt3_coeffs_24(+1, 220), "Hecke Q(sqrt(-6)) sgn=+1"),
            ("24-", 24, cm_wt3_coeffs_24(-1, 220), "Hecke Q(sqrt(-6)) sgn=-1 (chi_-3 twist)"),
            ("27", 27, cm_wt3_coeffs_27(240), "Hecke Q(sqrt(-3)) cond=(3)"),
            ("36", 36, cm_wt3_coeffs_36(240), "Hecke Q(i) cond=(3)"),
            ("48", 48, [(eta_product_q_coeffs([(2, 3), (6, 3)], 240)[n] * kronecker_symbol(-4, n)) if n >= 1 else 0 for n in range(241)], "twist chi_-4(f12)"),
        ]
        wt3_table = []
        wt3_vals = {}
        for tag, C3, ac3, desc3 in wt3_forms:
            lp3, w3_s, s3_diff = eval_wt3_Lprime_and_split(C3, ac3, euler_gamma, prec=60)
            L3_val = lp3 * D(4) * (pi ** 3) / (D(C3) * D(C3).sqrt())
            wt3_vals[tag] = (C3, lp3, L3_val)
            wt3_table.append({
                "tag": tag, "C": C3, "form": desc3, "a_1_to_10": ac3[1:11],
                "fricke_w": w3_s, "split_diff": f"{s3_diff:.3e}",
                "Lambda_3_dec35": dec_str(lp3, 35),
                "L_f3_3_dec35": dec_str(L3_val, 35),
            })
            print(f"  [3c wt3] C={tag:3s} (w={w3_s:+d}, diff={s3_diff:.1e}): Lambda3={dec_str(lp3, 28)}")

        # 3d. E_7 x A_2 (2D) & D_4 (4D) exact moments, kurtosis, 30+ digit G_0 & m(E)
        M_A2, M_A2_hc, P2_moms, M_D4, P4_moms = exact_moments_A2_and_D4(8)

        def mom_summary(M_list):
            M2, M4, M6, M8 = M_list[0], M_list[1], M_list[2], M_list[3]
            return {
                "M_2_to_16_exact": [fr(x) for x in M_list],
                "M_2_to_16_float": [round(float(x), 10) for x in M_list],
                "kurtosis_M4_over_M2sq": fr(M4 / (M2 ** 2)),
                "kurtosis_float": round(float(M4 / (M2 ** 2)), 12),
                "M6_over_M2cu": fr(M6 / (M2 ** 3)),
                "M8_over_M2qu": fr(M8 / (M2 ** 4)),
            }

        stats_A2 = mom_summary(M_A2)
        stats_A2_hc = mom_summary(M_A2_hc)
        stats_D4 = mom_summary(M_D4)
        print(f"  [3d A2 Dirac] M2..M8={[fr(x) for x in M_A2[:4]]}, kurt={stats_A2['kurtosis_M4_over_M2sq']} ({stats_A2['kurtosis_float']})")
        print(f"  [3d D4 Dirac] M2..M8={[fr(x) for x in M_D4[:4]]}, kurt={stats_D4['kurtosis_M4_over_M2sq']} ({stats_D4['kurtosis_float']})")

        # A_2 integrals (exact 1D reductions via tanh-sinh with two grid sizes for error estimate!)
        # 1) m(3 - (cos x + cos y + cos(x+y))) = (1/pi) int_0^pi ln((3-cos x + sqrt((1-cos x)(7-cos x)))/2) dx
        #    Note at x -> 0, sqrt(1-cos x) ~ x/sqrt(2); tanh-sinh handles endpoint x^1 / sqrt(x) cleanly!
        xn1, xw1 = tanh_sinh_nodes_weights(D(0), pi, D("0.05"), 85, prec=55)
        xn2, xw2 = tanh_sinh_nodes_weights(D(0), pi, D("0.065"), 65, prec=55)

        def eval_m_a2_minus(xn, xw):
            s = D(0)
            for xv, w in zip(xn, xw):
                _, cx = dec_sin_cos(xv, prec=55)
                a = D(3) - cx
                rad = ((D(1) - cx) * (D(7) - cx)).sqrt()
                s += w * ((a + rad) / D(2)).ln()
            return s / pi

        m_a2_3minus_1 = eval_m_a2_minus(xn1, xw1)
        m_a2_3minus_2 = eval_m_a2_minus(xn2, xw2)
        m_a2_3minus_diff = abs(m_a2_3minus_1 - m_a2_3minus_2)
        m_a2_dirac = m_a2_3minus_1 - ln2  # <(3 - P_2)/2>

        # 2) Honeycomb calibration: m(3 + 2(cos x + cos y + cos(x+y))) = (4/pi) int_0^{pi/3} ln(2 cos u) du
        un1, uw1 = tanh_sinh_nodes_weights(D(0), pi / D(3), D("0.035"), 120, prec=55)
        m_a2_hc = D(0)
        for uv, w in zip(un1, uw1):
            _, cu = dec_sin_cos(uv, prec=55)
            m_a2_hc += w * (D(2) * cu).ln()
        m_a2_hc = D(4) * m_a2_hc / pi
        m_a2_hc_closed = D(2) * cl2_pi3 / pi
        hc_cal_diff = abs(m_a2_hc - m_a2_hc_closed)
        assert hc_cal_diff < D("1e-35"), f"A2 honeycomb calibration diff={hc_cal_diff}"

        # 3) <1 / D_{A2}(k)> where D_{A2}^2 = (3 - P_2)/2:
        #    For fixed x in [0, pi], <1 / sqrt(3 - cos x - 2 cos(x/2) cos u)>_u = (2 / (pi * sqrt(a + b))) * K(2b / (a + b))?
        #    Wait: int_0^pi du / (pi * sqrt(a - b cos u)) where a = 3 - cos x, b = 2 cos(x/2) >= 0:
        #    Let u = pi - 2t (du = -2 dt): a - b cos(pi - 2t) = a + b(1 - 2 sin^2 t) = (a + b)(1 - k^2 sin^2 t),
        #    k^2 = 2b / (a + b), kp^2 = (a - b)/(a + b)!
        #    So <1 / sqrt(a - b cos u)>_u = (2 / (pi * sqrt(a + b))) * K(k)!
        #    And since D_{A2}^2 = (a - b cos u) / 2, <1 / D_{A2}> = sqrt(2) * <1 / sqrt(a - b cos u)>!
        def eval_invE_a2(xn, xw):
            acc = D(0)
            tol = D("1e-50")
            for xv, w in zip(xn, xw):
                _, cx = dec_sin_cos(xv, prec=55)
                _, cx2 = dec_sin_cos(xv / D(2), prec=55)
                a = D(3) - cx
                b = D(2) * abs(cx2)
                kp2 = (a - b) / (a + b)
                if kp2 <= 0:
                    continue
                K_val = pi / (D(2) * dec_agm(D(1), kp2.sqrt(), tol=tol))
                acc += w * (D(2) / (pi * (a + b).sqrt())) * K_val
            return D(2).sqrt() * acc / pi

        invE_a2_1 = eval_invE_a2(xn1, xw1)
        invE_a2_2 = eval_invE_a2(xn2, xw2)
        invE_a2_diff = abs(invE_a2_1 - invE_a2_2)
        print(
            f"  [3d A2] hc_cal_diff={hc_cal_diff:.2e}, m(D_A2^2)={dec_str(m_a2_dirac, 32)} "
            f"(diff={m_a2_3minus_diff:.2e}), <1/D_A2>={dec_str(invE_a2_1, 32)} (diff={invE_a2_diff:.2e})"
        )

        # D_4 holonomic recurrence -> 32+ digit G_0(D_4), m(D_4), and <1/D_4>
        R_d4, deg_d4, polys_d4 = find_P4_holonomic_recurrence(P4_moms)
        M_max_d4 = 5500
        r_d4 = [D(0)] * (M_max_d4 + 1)
        for m in range(R_d4):
            r_d4[m] = D(P4_moms[m].numerator) / (D(P4_moms[m].denominator) * (D(6) ** m))
        lead_d4 = polys_d4[R_d4]
        for m in range(0, M_max_d4 - R_d4 + 1):
            lhs = D(0)
            p6 = D(1)
            for r in range(R_d4):
                pv = sum(polys_d4[r][d] * (m ** d) for d in range(deg_d4 + 1))
                lhs += D(pv) * r_d4[m + r] * p6
                p6 *= 6
            lv = sum(lead_d4[d] * (m ** d) for d in range(deg_d4 + 1))
            r_d4[m + R_d4] = -lhs / (D(lv) * p6)
        assert abs(r_d4[60] - D(P4_moms[60].numerator) / (D(P4_moms[60].denominator) * (D(6) ** 60))) < D("1e-70")

        N_list_d4 = [900, 1400, 1900, 2500, 3100, 3700, 4300, 4900, 5500]
        ps_g_d4, ps_m_d4, ps_invE_d4 = [], [], []
        ag_d4, am_d4, ainv_d4 = D(0), D(0), D(0)
        binom_h = D(1)
        ln6 = D(6).ln()
        n_idx = 0
        for m in range(M_max_d4 + 1):
            rm = r_d4[m]
            ag_d4 += rm
            if m >= 1:
                am_d4 += rm / D(m)
                binom_h *= D(2 * m - 1) / D(2 * m)
            ainv_d4 += binom_h * rm
            if n_idx < len(N_list_d4) and m == N_list_d4[n_idx]:
                ps_g_d4.append((m, ag_d4 / D(6)))
                ps_m_d4.append((m, ln6 - am_d4))
                ps_invE_d4.append((m, ainv_d4 / D(6).sqrt()))
                n_idx += 1

        g0_d4 = richardson_general_dec(ps_g_d4, list(range(1, 15)))
        g0_d4_diff = abs(g0_d4 - richardson_general_dec(ps_g_d4[2:], list(range(1, 15))))
        mahler_d4 = richardson_general_dec(ps_m_d4, list(range(2, 16)))
        mahler_d4_diff = abs(mahler_d4 - richardson_general_dec(ps_m_d4[2:], list(range(2, 16))))
        invE_d4 = richardson_general_dec(ps_invE_d4, [1.5 + k for k in range(14)])
        invE_d4_diff = abs(invE_d4 - richardson_general_dec(ps_invE_d4[2:], [1.5 + k for k in range(14)]))
        print(
            f"  [3d D4] rec=({R_d4},{deg_d4}): G_0={dec_str(g0_d4, 32)} (diff={g0_d4_diff:.2e}), "
            f"m(E)={dec_str(mahler_d4, 32)} (diff={mahler_d4_diff:.2e}), <1/E>={dec_str(invE_d4, 30)} (diff={invE_d4_diff:.2e})"
        )

        # 3e. Expanded 30-digit LLL searches on m(E6xA3), m(D5xA4), m(A2_Dirac), m(D4), G0(D4)
        expanded_classical = {
            "1": D(1),
            "ln2": ln2,
            "ln3": ln3,
            "ln5": ln5,
            "pi": pi,
            "z3/pi^2": z3 / (pi * pi),
            "G/pi": cat_G / pi,
            "L(2,chi_-3)/pi": L2_chi_m3 / pi,
            "L(3,chi_-3)/pi^3": L3_chi_m3 / (pi ** 3),
            "z3": z3,
            "L(3,chi_-3)": L3_chi_m3,
            "L(3,chi_-4)": L3_chi_m4,  # = pi^3 / 32 (independent of above!)
        }
        basis_w2_and_cl = dict(expanded_classical)
        for C, v in Lprime_w2.items():
            basis_w2_and_cl[f"L'(E_{C},0)"] = v

        basis_wt3_exp = {
            "1": D(1), "ln2": ln2, "ln3": ln3, "ln5": ln5,
            "z3/pi^2": z3 / (pi * pi), "L(3,chi_-3)/pi^3": L3_chi_m3 / (pi ** 3),
        }
        for tag, (C3, lp3, l3v) in wt3_vals.items():
            basis_wt3_exp[f"Lambda3({tag})"] = lp3
            basis_wt3_exp[f"L(f_{tag},3)/pi^3"] = l3v / (pi ** 3)

        g13 = dec_gamma_rat(1, 3, 70)
        g14 = dec_gamma_rat(1, 4, 70)
        basis_g0 = {
            "1": D(1),
            "1/pi": D(1) / pi,
            "1/pi^2": D(1) / (pi * pi),
            "G(1/3)^6/pi^4": (g13 ** 6) / (pi ** 4),
            "2^(1/3)*G(1/3)^6/pi^4": (D(2) ** (D(1) / D(3))) * (g13 ** 6) / (pi ** 4),
            "G(1/4)^4/pi^3": (g14 ** 4) / (pi ** 3),
            "G(1/4)^8/pi^6": (g14 ** 8) / (pi ** 6),
        }

        def lll_rel_exact(target_dec, basis_dict, digits_used=32, max_coef_norm=500, res_tol=D("1e-31")):
            names = ["target"] + list(basis_dict.keys())
            vals = [target_dec] + list(basis_dict.values())
            scale = D(10) ** digits_used
            n = len(vals)
            rows = []
            for i in range(n):
                row = [0] * (n + 1)
                row[i] = 1
                row[n] = int((vals[i] * scale).to_integral_value())
                rows.append(row)
            red = lll_reduce_exact_frac(rows)
            hits = []
            for r in red:
                c_vec = r[:n]
                if c_vec[0] != 0 and max(abs(x) for x in c_vec) <= max_coef_norm:
                    res = sum(D(c_vec[i]) * vals[i] for i in range(n))
                    if abs(res) < res_tol:
                        hits.append({
                            "coeffs": {names[i]: c_vec[i] for i in range(n) if c_vec[i] != 0},
                            "abs_residual": f"{abs(res):.3e}",
                        })
            return hits

        e6xa3_lam12_rhs = D(8) * wt3_vals["12"][1] - D(2) * ln2
        e6xa3_lam12_diff = abs(mahler_fcc - e6xa3_lam12_rhs)
        assert e6xa3_lam12_diff < D("1e-40")
        print(f"  [3e DISCOVERY] m(E6xA3) == 8*Lambda3(f_12) - 2*ln2! 42-digit diff = {e6xa3_lam12_diff:.3e}")

        lll_out = {}
        for label, tgt in (
            ("E6xA3_FCC_mE", mahler_fcc),
            ("D5xA4_mE", mahler_a4),
            ("A2_Dirac_mE", m_a2_dirac),
            ("D4_mE", mahler_d4),
        ):
            h_cl = lll_rel_exact(tgt, expanded_classical, digits_used=32, max_coef_norm=300, res_tol=D("1e-31"))
            h_w2 = lll_rel_exact(tgt, basis_w2_and_cl, digits_used=32, max_coef_norm=200, res_tol=D("1e-31"))
            h_w3 = lll_rel_exact(tgt, basis_wt3_exp, digits_used=32, max_coef_norm=200, res_tol=D("1e-31"))
            # Also single weight-3 CM form + {1, ln2, ln3} at 30 digits
            h_w3_single = {}
            for tag, (_, lp3, l3v) in wt3_vals.items():
                hs = lll_rel_exact(tgt, {"1": D(1), "ln2": ln2, "ln3": ln3, f"Lambda3({tag})": lp3, f"L(f_{tag},3)/pi^3": l3v / (pi ** 3)}, digits_used=30, max_coef_norm=800, res_tol=D("1e-28"))
                if hs:
                    h_w3_single[tag] = hs
            lll_out[label] = {
                "expanded_classical_hits_32d": h_cl,
                "expanded_w2_plus_cl_hits_32d": h_w2,
                "expanded_wt3_hits_32d": h_w3,
                "single_wt3_hits_30d": h_w3_single,
            }
            print(f"  [3e LLL] {label:13s}: cl={len(h_cl)}, w2+cl={len(h_w2)}, wt3={len(h_w3)}, single_wt3={len(h_w3_single)}")

        lll_g0_d4 = lll_rel_exact(g0_d4, basis_g0, digits_used=30, max_coef_norm=400, res_tol=D("1e-28"))
        print(f"  [3e LLL] G0(D4) gamma-basis hits: {len(lll_g0_d4)}")

    return {
        "elapsed_sec": round(time.perf_counter() - t0, 3),
        "dirichlet_L3_checks": {
            "L3_chi_m3_dec35": dec_str(L3_chi_m3, 35),
            "L3_chi_m3_closed_diff": f"{abs(L3_chi_m3 - L3_chi_m3_closed):.3e}",
            "L3_chi_m4_dec35": dec_str(L3_chi_m4, 35),
            "L3_chi_m4_closed_diff": f"{abs(L3_chi_m4 - L3_chi_m4_closed):.3e}",
        },
        "e6xa3_exact_identity": {
            "formula": "m(E_{E6xA3}) = 8 * Lambda(f_12, 3) - 2 * ln 2 = (48 * sqrt(3) / pi^3) * L(f_12, 3) - 2 * ln 2",
            "m_E6xA3_dec45": dec_str(mahler_fcc, 45),
            "m_E6xA3_rich_diff": f"{mahler_fcc_diff:.3e}",
            "rhs_8Lam12_minus_2ln2_dec45": dec_str(e6xa3_lam12_rhs, 45),
            "abs_diff_42d": f"{e6xa3_lam12_diff:.3e}",
            "m_D5xA4_dec35": dec_str(mahler_a4, 35),
        },
        "weight3_CM_expanded": wt3_table,
        "e7xa2_2d": {
            "D_moments_2n_n1_to_8": stats_A2,
            "honeycomb_moments_2n_n1_to_8": stats_A2_hc,
            "honeycomb_mahler_dec35": dec_str(m_a2_hc, 35),
            "honeycomb_2_over_pi_Cl2_diff": f"{hc_cal_diff:.3e}",
            "m_3_minus_P2_dec35": dec_str(m_a2_3minus_1, 35),
            "m_D_A2_sq_dec35": dec_str(m_a2_dirac, 35),
            "m_D_A2_sq_quad_diff": f"{m_a2_3minus_diff:.3e}",
            "inv_D_A2_dec35": dec_str(invE_a2_1, 35),
            "inv_D_A2_quad_diff": f"{invE_a2_diff:.3e}",
            "G0_1_over_E2": "DIVERGENT (2D logarithmic at k = 0)",
        },
        "d4_4d": {
            "D_moments_2n_n1_to_8": stats_D4,
            "P4_recurrence_order": R_d4,
            "P4_recurrence_deg": deg_d4,
            "P4_recurrence_polys": polys_d4,
            "G_0_dec35": dec_str(g0_d4, 35),
            "G_0_rich_diff": f"{g0_d4_diff:.3e}",
            "mahler_log_E2_dec35": dec_str(mahler_d4, 35),
            "mahler_rich_diff": f"{mahler_d4_diff:.3e}",
            "exp_mahler_dec35": dec_str(mahler_d4.exp(), 35),
            "inv_E_dec32": dec_str(invE_d4, 32),
            "inv_E_rich_diff": f"{invE_d4_diff:.3e}",
        },
        "lll_30digit_expanded": lll_out,
        "lll_30digit_G0_D4": lll_g0_d4,
    }


def main():
    t_all = time.perf_counter()
    p1 = run_part1()
    p2 = run_part2()
    p3 = run_part3()
    total_sec = round(time.perf_counter() - t_all, 3)

    out = {
        "meta": {
            "run": 1571,
            "wave": "20C",
            "date": "2026-11-28",
            "python": sys.version.split()[0],
            "elapsed_sec": total_sec,
            "clean_crystal_only": True,
            "zero_experimental_comparisons": True,
        },
        "part1_higher_egfs_and_R_inf": p1,
        "part2_e13_m3_and_e14_13d_siegel": p2,
        "part3_expanded_lll_and_a2_d4_bz": p3,
    }
    out_path = "<local-path>"
    with open(out_path, "w") as fp:
        json.dump(out, fp, indent=2)
    print(f"\n[Run 1571] Finished in {total_sec}s -> {out_path}")


if __name__ == "__main__":
    main()

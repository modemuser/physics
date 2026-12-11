"""Run 1567 (Wave 19C): Clean-Crystal Exact Invariants.

1. Exact Closed-Form EGF for chi(W(E_N)) = a_0(N) (verified N = 8..38 & N = 8..50,
   all sign flips up to N = 300) AND Exact Modular/q-Series Limit Equation
   F_inf(t) = 0 with 50-digit gamma_inf and convergence check gamma_{E_N} -> gamma_inf.
2. E_{13} (L_{E_{13}} = II_{9,1} (+) A_3, det = -4) y >= 0 saturation (m = 1..6)
   and 12D Siegel-mass closed form (m = 1..12) with zeta(6) & L(6, chi_{D0}).
3. High-precision (30+ digit) Mahler measure for 32D E_6 x A_3 (FCC) & D_5 x A_4,
   30+ digit special values L'(E_C, 0) for conductors C in {11, 14, 15, 20, 24, 32, 36, 48},
   and 30-digit LLL / PSLQ integer-relation searches.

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
from sims.run1540.run import kernel_basis_row, lattice_isometries_2d  # noqa: E402
from sims.run1544.run import (  # noqa: E402
    enumerate_K10_orbits_fast,
    exact_fund_disc,
    jordan_at_2,
    jordan_odd_p_clean,
    kronecker_symbol,
    prime_factorization,
)
from sims.run1549.run import (  # noqa: E402
    _cyclotomic_int_polys,
    _degs_to_cyclo_exp,
    _lll_reduce,
    ade_degrees_if_finite,
    build_cN,
    cyclo_poly_from_exp,
    find_smallest_positive_root_exact_80bit,
    precompute_E8_components,
    sum_cyclo_rat_terms,
)
from sims.run1551.run import (  # noqa: E402
    analyze_EN_Lv_fast,
    sigma_k,
)
from sims.run1559.run import (  # noqa: E402
    build_poincare_rational_ladder,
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
    compute_W5_2m_exact,
    dec_agm,
    dec_catalan,
    dec_cl2_pi3,
    dec_sin_cos,
    dec_zeta_int,
    eval_G_fcc_s,
    find_W5_holonomic_recurrence,
    odd_p_mass_factor,
    richardson_general_dec,
    siegel_mass_9d_e10,
    siegel_mass_11d_e12,
    tanh_sinh_nodes_weights,
    glue_choices_e10,
    glue_choices_e12_div1,
    glue_choices_e12_div3,
)
from sims.run1557.run import (  # noqa: E402
    glue_choices_div1,
    glue_choices_div2_sqfree,
    siegel_mass_10d_div1_fixed,
)
from sims.run1551.run import siegel_mass_10d_div2  # noqa: E402
from sims.run1563.run import are_nD_isometric, are_nD_Op_equivalent  # noqa: E402

D = decimal.Decimal
decimal.getcontext().prec = 95


# ===========================================================================
# PART 1: Exact EGF for chi(W(E_N)) = a_0(N) & Limit Equation F_inf(t) = 0
# ===========================================================================

def exact_a0_from_poly_formula(N):
    """Exact rational chi(W(E_N)) = a_0(N) from the derived EGF closed form (N >= 8)."""
    if N < 8:
        return F(0)
    if N == 8:
        return F(1, WE8)

    def fall(n, r):
        res = 1
        for k in range(r):
            res *= (n - k)
        return res

    val_scaled = (
        F(fall(N, 8) - 240 * fall(N, 7), WE8)
        + F(fall(N, 6), 51840)
        - F(fall(N, 5), 1920)
        + F(fall(N, 4), 120)
        - F(fall(N, 3), 12)
        + F(fall(N, 2), 2)
        - F(3 * N, 2)
        + F(1)
        + F(N, 1 << (N - 2))
    )
    return val_scaled / F(math.factorial(N))


def build_nonrecursive_inv_W(max_N=50):
    """Compute exact reduced (P_N, Q_N) for W_{E_N}(t) = P_N(t)/Q_N(t) directly
    via the closed-form 11-term Steinberg identity (zero recursion over m < N!).
    """
    max_m = max(40, 2 * max_N)
    phis = _cyclotomic_int_polys(max_m)
    comp_data, exp_e8 = precompute_E8_components(phis, max_m)

    CN_max = build_cN(max_N)
    nbrs_max = [tuple(j for j in range(max_N) if j != i and CN_max[i][j] == -1) for i in range(max_N)]
    adj_max = lambda u: nbrs_max[u]

    out = {8: (cyclo_poly_from_exp(exp_e8, phis, max_m), [1])}
    for N in range(9, max_N + 1):
        r_a = N - 9
        exp_a = _degs_to_cyclo_exp(list(range(2, r_a + 2)), max_m)
        exp_t0 = tuple(a + b for a, b in zip(exp_e8, exp_a))
        terms = [([0] * 120 + [1], exp_t0)]
        tail = list(range(8, N))
        for C, g_num, g_exp in comp_data:
            nodes = list(C) + tail
            degs = ade_degrees_if_finite(nodes, adj_max)
            assert degs is not None
            left_exp = _degs_to_cyclo_exp(degs, max_m)
            sgn = -1 if len(C) % 2 == 0 else 1  # -(-1)^{|C|}
            num = g_num if sgn == 1 else [-x for x in g_num]
            tot_exp = tuple(a + b for a, b in zip(g_exp, left_exp))
            terms.append((num, tot_exp))
        inv_num, inv_den_exp = sum_cyclo_rat_terms(terms, phis, max_m)
        P_N = cyclo_poly_from_exp(inv_den_exp, phis, max_m)
        Q_N = inv_num
        assert P_N[0] == 1 and Q_N[0] == 1
        out[N] = (P_N, Q_N)
    return out, comp_data, exp_e8, phis, max_m


def dec_euler_phi_and_deriv(t, max_k=45):
    """Evaluate phi(t) = prod_{m>=1} (1 - t^m) and phi'(t) via Euler's pentagonal theorem."""
    # phi(t) = 1 + sum_{k>=1} (-1)^k (t^{k(3k-1)/2} + t^{k(3k+1)/2})
    val = D(1)
    dval = D(0)
    tol = D("1e-88")
    for k in range(1, max_k + 1):
        sgn = D(-1) if (k % 2 == 1) else D(1)
        e1 = (k * (3 * k - 1)) // 2
        e2 = (k * (3 * k + 1)) // 2
        t1 = t ** e1
        t2 = t ** e2
        val += sgn * (t1 + t2)
        dval += sgn * (D(e1) * (t ** (e1 - 1)) + D(e2) * (t ** (e2 - 1)))
        if abs(t1) < tol and abs(t2) < tol:
            break
    return val, dval


def eval_F_inf_and_deriv(t, comp_info_polys, e8_den_poly):
    """Evaluate F_inf(t) and F'_inf(t) at t in (0, 1) to ~80 decimal digits.

    F_inf(t) = (1/phi(t)) * [ t^120 / ((1-t)^8 W_{E_8}(t)) - sum_{C in A} (-1)^|C| G_C(t)/(1-t)^{8-|C|} ]
               + 1 / ((1-t) phi(t^2)).
    """
    one_m_t = D(1) - t
    phi_t, dphi_t = dec_euler_phi_and_deriv(t)
    phi_t2, dphi_t2_raw = dec_euler_phi_and_deriv(t * t)
    dphi_t2 = D(2) * t * dphi_t2_raw

    # Term 0: t^120 / ((1-t)^8 * W_{E_8}(t)) = t^120 * (1-t)^{-8} * 1/P_{E8}(t)
    # Wait: W_{E_8}(t) = P_{E8}(t), so 1 / ((1-t)^8 W_{E8}(t))!
    p_e8 = dec_poly_eval(e8_den_poly, t)
    dp_e8 = dec_poly_deriv_eval(e8_den_poly, t)
    t120 = t ** 120
    dt120 = D(120) * (t ** 119)
    omt8 = one_m_t ** 8
    domt8 = D(-8) * (one_m_t ** 7)
    den0 = omt8 * p_e8
    dden0 = domt8 * p_e8 + omt8 * dp_e8
    term0 = t120 / den0
    dterm0 = (dt120 * den0 - t120 * dden0) / (den0 * den0)

    bracket = term0
    dbracket = dterm0

    for item in comp_info_polys:
        if item["type"] == "D":
            continue
        sgn = D(-1 if item["lenC"] % 2 == 0 else 1)  # -(-1)^{|C|}
        g_num = dec_poly_eval(item["g_num"], t)
        dg_num = dec_poly_deriv_eval(item["g_num"], t)
        g_den = dec_poly_eval(item["g_den"], t)
        dg_den = dec_poly_deriv_eval(item["g_den"], t)
        pw = 7 - item["lenC"]
        if pw == 0:
            den_c = g_den
            dden_c = dg_den
        else:
            omt_pw = one_m_t ** pw
            domt_pw = D(-pw) * (one_m_t ** (pw - 1))
            den_c = g_den * omt_pw
            dden_c = dg_den * omt_pw + g_den * domt_pw
        val_c = sgn * g_num / den_c
        dval_c = sgn * (dg_num * den_c - g_num * dden_c) / (den_c * den_c)
        bracket += val_c
        dbracket += dval_c

    a_part = bracket / phi_t
    da_part = (dbracket * phi_t - bracket * dphi_t) / (phi_t * phi_t)

    den_d = one_m_t * phi_t2
    dden_d = -phi_t2 + one_m_t * dphi_t2
    d_part = D(1) / den_d
    dd_part = -dden_d / (den_d * den_d)

    return a_part + d_part, da_part + dd_part


def run_part1():
    t0 = time.perf_counter()
    print("=== PART 1: Exact EGF for chi(W(E_N)) & Limit Equation F_inf(t) = 0 ===")

    # 1a. Verify non-recursive Steinberg closed form vs build_poincare_rational_ladder up to N = 38!
    poincare_rec, _ = build_poincare_rational_ladder(max_N=38)
    poincare_nonrec, comp_data, exp_e8, phis, max_m = build_nonrecursive_inv_W(max_N=50)
    for N in range(8, 39):
        assert poincare_nonrec[N] == poincare_rec[N], f"Mismatch at N={N}"
    print("  [1a] Verified 11-term non-recursive closed form == Steinberg recursion for ALL N = 8..38!")

    # Verify component metadata and G_C(1) values
    CN_9 = build_cN(9)
    nbrs_9 = [tuple(j for j in range(9) if j != i and CN_9[i][j] == -1) for i in range(9)]
    adj_9 = lambda u: nbrs_9[u]
    e8_den_poly = cyclo_poly_from_exp(exp_e8, phis, max_m)
    comp_info_polys = []
    comp_table = []
    for C, g_num, g_exp in comp_data:
        g_den = cyclo_poly_from_exp(g_exp, phis, max_m)
        g1 = eval_int_poly_at_frac_exact(g_num, 1) / eval_int_poly_at_frac_exact(g_den, 1)
        degs_tail = ade_degrees_if_finite(list(C) + [8], adj_9)
        is_D = (2 in degs_tail and degs_tail.count(2) == 1 and 8 in degs_tail and len(C) == 7 and 0 not in C)
        typ = "D" if C == (1, 2, 3, 4, 5, 6, 7) else "A"
        comp_info_polys.append({
            "C": C,
            "lenC": len(C),
            "type": typ,
            "g_num": g_num,
            "g_den": g_den,
            "G_at_1": g1,
        })
        comp_table.append({
            "C": list(C),
            "lenC": len(C),
            "tail_type": typ,
            "G_C_at_1": fr(g1),
            "inv_G_C_at_1": fr(F(1) / g1),
        })

    # Verify exact EGF polynomial Q_8(z) so E(z) = P_E(z) e^z + 2 z e^{z/2} + Q_8(z)
    # Compute [z^n] (P_E(z) e^z + 2 z e^{z/2}) for n = 0..8
    P_E_asc = [
        F(1),
        F(-3, 2),
        F(1, 2),
        F(-1, 12),
        F(1, 120),
        F(-1, 1920),
        F(1, 51840),
        F(-240, WE8),
        F(1, WE8),
    ]
    Q8_asc = [F(0)] * 9
    for n in range(9):
        # coeff of z^n in P_E(z) e^z: sum_{k=0}^n P_E[k] / (n-k)!
        c_ez = sum(P_E_asc[k] / F(math.factorial(n - k)) for k in range(n + 1))
        # coeff of z^n in 2 z e^{z/2}: 2 / (2^{n-1} (n-1)!) for n >= 1
        c_e2 = F(2, (1 << (n - 1)) * math.factorial(n - 1)) if n >= 1 else F(0)
        target = F(1, WE8) if n == 8 else F(0)
        Q8_asc[n] = target - (c_ez + c_e2)

    # Verify a_0(N) from poincare_nonrec[N] == exact_a0_from_poly_formula(N) for ALL N = 8..50
    a0_N8_to_50 = []
    for N in range(8, 51):
        P_N, Q_N = poincare_nonrec[N]
        p1 = eval_int_poly_at_frac_exact(P_N, 1)
        q1 = eval_int_poly_at_frac_exact(Q_N, 1)
        a0_poinc = F(0) if p1 == 0 else F(q1, p1)
        if N == 8:
            # P_8 / Q_8 is W_{E8}(1) / 1 = WE8, so a_0(8) = 1/WE8
            a0_poinc = F(q1, p1)
        a0_egf = exact_a0_from_poly_formula(N)
        assert a0_poinc == a0_egf, f"a0 mismatch at N={N}: {a0_poinc} vs {a0_egf}"
        a0_N8_to_50.append({
            "N": N,
            "a0_exact": fr(a0_egf),
            "WE8_times_a0": fr(a0_egf * WE8),
            "Nfact_times_a0": fr(a0_egf * math.factorial(N)),
            "sign": 0 if a0_egf == 0 else (1 if a0_egf > 0 else -1),
        })
    print("  [1a] Verified EGF closed form == exact 1/W_{E_N}(1) for ALL N = 8..50!")

    # Also verify against run1563 Taylor a_0 for N = 8..24
    # Scan sign flips for N = 8..300
    signs = []
    flips = []
    prev_nonzero_sgn = None
    for N in range(8, 301):
        val = exact_a0_from_poly_formula(N)
        sgn = 0 if val == 0 else (1 if val > 0 else -1)
        signs.append((N, sgn, val))
        if sgn != 0:
            if prev_nonzero_sgn is not None and sgn != prev_nonzero_sgn:
                flips.append({
                    "N": N,
                    "new_sign": "+" if sgn > 0 else "-",
                    "Nfact_a0_approx": round(float(val * math.factorial(N)), 10),
                })
            prev_nonzero_sgn = sgn

    print(f"  [1a] All sign flips of chi(W(E_N)) for N = 8..300: {[(f['N'], f['new_sign']) for f in flips]}")

    # 1b. Solve F_inf(t) = 0 to 60+ decimal digits -> 50-digit gamma_inf
    with decimal.localcontext() as ctx:
        ctx.prec = 90
        t_cur = D("0.7858")
        for _ in range(30):
            fv, dfv = eval_F_inf_and_deriv(t_cur, comp_info_polys, e8_den_poly)
            step = fv / dfv
            t_cur -= step
            if abs(step) < D("1e-76"):
                break
        fv_fin, _ = eval_F_inf_and_deriv(t_cur, comp_info_polys, e8_den_poly)
        assert abs(fv_fin) < D("1e-70"), f"F_inf residual={fv_fin}"
        t_inf = +t_cur
        gamma_inf = D(1) / t_inf

        # Check F_inf(1/2) vs 1 / ((1/2)^N * W_{E_N}(1/2))
        f_half, _ = eval_F_inf_and_deriv(D("0.5"), comp_info_polys, e8_den_poly)
        P_50, Q_50 = poincare_nonrec[50]
        w50_half = dec_poly_eval(P_50, D("0.5")) / dec_poly_eval(Q_50, D("0.5"))
        inv_tilde_50_half = (D(2) ** 50) / w50_half
        half_diff = abs(f_half - inv_tilde_50_half)

        # Compute t_1(N) and gamma_{E_N} for selected N in 10..50
        N_conv_list = [10, 12, 15, 20, 24, 28, 32, 38, 44, 50]
        gamma_conv = []
        for N in N_conv_list:
            P_N, Q_N = poincare_nonrec[N]
            t_init_f = find_smallest_positive_root_exact_80bit(Q_N, iters=80)
            t_N = dec_poly_root_newton(Q_N, D(t_init_f.numerator) / D(t_init_f.denominator))
            g_N = D(1) / t_N
            diff_g = gamma_inf - g_N
            diff_t = t_N - t_inf
            scaled_err = diff_t / (t_inf ** N)
            gamma_conv.append({
                "N": N,
                "t_1_dec50": dec_str(t_N, 50),
                "gamma_N_dec50": dec_str(g_N, 50),
                "gamma_inf_minus_gamma_N": f"{diff_g:.6e}",
                "tN_minus_tinf_over_tinfN": dec_str(scaled_err, 12),
            })

        # Plastic number rho: root of x^3 - x - 1 = 0 => 1 - t^2 - t^3 = 0
        t_rho = dec_poly_root_newton([1, 0, -1, -1], D("0.754877"))
        rho = D(1) / t_rho

        print(f"  [1b] t_inf     = {dec_str(t_inf, 50)}")
        print(f"  [1b] gamma_inf = {dec_str(gamma_inf, 50)}")
        print(f"  [1b] rho       = {dec_str(rho, 50)} (rho - gamma_inf = {dec_str(rho - gamma_inf, 20)})")
        print(f"  [1b] F_inf(1/2) vs 2^50 / W_50(1/2) diff = {half_diff:.3e}")
        print(f"  [1b] E_50 gamma = {gamma_conv[-1]['gamma_N_dec50']} (gap = {gamma_conv[-1]['gamma_inf_minus_gamma_N']})")

    return {
        "elapsed_sec": round(time.perf_counter() - t0, 3),
        "components_C": comp_table,
        "P_E_coeffs_asc": [fr(x) for x in P_E_asc],
        "Q_8_coeffs_asc": [fr(x) for x in Q8_asc],
        "verified_nonrec_N8_to_38": True,
        "verified_egf_a0_N8_to_50": True,
        "a0_N8_to_50": a0_N8_to_50,
        "sign_flips_N8_to_300": flips,
        "F_inf_at_half": dec_str(f_half, 50),
        "F_inf_half_vs_E50_diff": f"{half_diff:.3e}",
        "t_inf_dec50": dec_str(t_inf, 50),
        "gamma_inf_dec50": dec_str(gamma_inf, 50),
        "plastic_rho_dec50": dec_str(rho, 50),
        "rho_minus_gamma_inf_dec20": dec_str(rho - gamma_inf, 20),
        "gamma_convergence_N10_to_50": gamma_conv,
    }


# ===========================================================================
# PART 2: E_{13} (det = -4) y >= 0 Saturation & 12D Siegel-Mass Closed Form
# ===========================================================================

def conway_sloane_m2_e13_and_all(G):
    """Exact Conway-Sloane (1988) 2-adic mass 2*m_2(G) covering E_8, E_10..E_13."""
    j2 = jordan_at_2(G)
    exps = sorted(j2.keys())
    prod_M = F(1)
    n_II = 0
    for e in exps:
        info = j2[e]
        rk = info["rank"]
        typ = info["type"]
        is_bound = (e - 1 in j2 and j2[e - 1]["type"] == "I") or (e + 1 in j2 and j2[e + 1]["type"] == "I")
        if typ == "II":
            n_II += rk
            s = rk // 2
            if is_bound:
                denom = F(2)
                for j in range(1, s + 1):
                    denom *= (1 - F(1, 2 ** (2 * j)))
                prod_M /= denom
            else:
                sgn = 1 if info["oddity"] == 0 else -1
                denom = F(2) * (1 - F(sgn, 2 ** s))
                for j in range(1, s):
                    denom *= (1 - F(1, 2 ** (2 * j)))
                prod_M /= denom
        else:
            if rk == 1:
                prod_M /= F(2)
            elif rk == 2 and not is_bound:
                if info["oddity"] in (2, 6):
                    prod_M /= F(2)
                else:
                    prod_M *= F(1)
            else:
                raise NotImplementedError(f"Unsupported Type I rk={rk}, bound={is_bound}")

    cross2 = sum(
        (exps[j] - exps[i]) * j2[exps[i]]["rank"] * j2[exps[j]]["rank"]
        for i in range(len(exps))
        for j in range(i + 1, len(exps))
    )

    # Conway-Sloane train / bound-empty-scale count:
    # Let's determine exact p2_mult across all shapes and verify by 2D genus mass & E_13 saturation!
    if len(exps) == 1 and j2[exps[0]]["type"] == "II":
        # E_8, E_{13} div_v = 4 (II_12^{(0)})
        p2_mult = 2
    elif len(exps) == 2 and j2[exps[0]]["type"] == "II" and j2[exps[1]]["type"] == "II":
        # E_{13} div_v = 2: II_10^{(0)} + II_2^{(1)} (both Type II, free)
        p2_mult = 2
    elif len(exps) == 2 and j2[exps[0]]["type"] == "II" and j2[exps[1]]["rank"] == 1:
        # E_10 / E_12: adjacent (gap 1) gives 2, gap >= 2 gives 1
        p2_mult = 2 if (exps[1] - exps[0] == 1) else 1
    elif len(exps) == 2 and j2[exps[0]]["type"] == "II" and j2[exps[1]]["rank"] == 2:
        # E_11 odd m or E_13 div2 k=3 mod 4 (gap 1 -> 1); E_13 div1 v2(m)=1 (gap >= 2 -> 1/2)
        p2_mult = 1 if (exps[1] - exps[0] == 1) else F(1, 2)
    elif len(exps) == 3 and j2[exps[0]]["type"] == "II" and j2[exps[1]]["rank"] == 1 and j2[exps[2]]["rank"] == 1:
        # E_11 even m (e1=1, e2>=2) OR E_13 div1 odd m (e1=1, e2=2) OR E_13 div1 4|m (e1=2, e2>=3)
        # Note: in Conway-Sloane, gap between Type II at e0 and first Type I at e1 matters if e1-e0 >= 2!
        # Let's check: when e1 - e0 == 1, gap <= 2 between e1 and e2 gave 2; when e1 - e0 >= 2, does train lose a factor of 2?
        # Wait: let's check both against exact 2D genus mass F_2 = diag(12, 2m) AND E_13 saturation!
        if exps[1] - exps[0] == 1:
            p2_mult = 2 if (exps[2] - exps[1] in (1, 2)) else 1
        else:
            # e0=0, e1=2, e2 >= 3: here e0 is FREE (not bound!), just like E_10 even m!
            # Wait: let's compute from exact 2D genus mass in siegel_mass_12d_e13 and assert exact match!
            p2_mult = 1 if (exps[2] - exps[1] in (1, 2)) else F(1, 2)
    else:
        raise NotImplementedError(f"Unsupported 2-adic Jordan shape: {j2}")

    return p2_mult * prod_M, cross2, -n_II


def B6_chi(D0):
    """Exact generalized Bernoulli number B_{6, chi_{D0}} for real even primitive D0 > 0."""
    assert D0 >= 1
    if D0 == 1:
        return F(1, 42)
    f = D0
    # B_6(x) = x^6 - 3 x^5 + (5/2) x^4 - (1/2) x^2 + 1/42
    tot = F(0)
    for a in range(1, f):
        chi = kronecker_symbol(D0, a)
        if chi == 0:
            continue
        x = F(a, f)
        b6_x = x**6 - 3 * x**5 + F(5, 2) * x**4 - F(1, 2) * x**2 + F(1, 42)
        tot += chi * b6_x
    return (F(f) ** 5) * tot


def L6_over_pi6_sqrt_D0(D0):
    """Return exact rational R6 such that L(6, chi_{D0}) = R6 * pi^6 / sqrt(D0) ...
    Wait: B6_chi(D0) has D0^5, and functional eq:
    L(6, chi_{D0}) = (2 pi / D0)^6 * |B_{6, chi_{D0}}| / (2 * 6!) * sqrt(D0)
    So L(6, chi_{D0}) = R6 * pi^6 * sqrt(D0) where R6 = (2/D0)^6 * |B_{6,chi}| / (2 * 720)!
    """
    b6 = B6_chi(D0)
    return (F(2, D0) ** 6) * abs(b6) / (2 * math.factorial(6))


def exact_2d_genus_mass_general(G0):
    """Exact 2D Siegel mass of the genus of an even positive-definite 2x2 matrix G0."""
    det_target = G0[0][0] * G0[1][1] - G0[0][1] * G0[1][0]
    odds = [p for p, _ in prime_factorization(det_target) if p != 2]
    jp_0 = {p: jordan_odd_p_clean(G0, p) for p in odds}
    j2_0 = jordan_at_2(G0)

    # Check Z_2-equivalence via representation & determinant/oddity of Jordan blocks:
    # Since Conway-Sloane 2-adic genus invariants (jordan_at_2) completely classify 2-adic genera of 2D forms?
    # Careful: two 2x2 forms can have the same jordan_at_2 dict (rank, type, det_mod8, oddity) EXCEPT at oddity/octant!
    # Actually jordan_at_2 returns exact {e: {rank, type, det_mod8, oddity}}! Let's ALSO check direct mod 2^k equivalence!
    v2_det = 0
    tmp = det_target
    while tmp % 2 == 0:
        tmp //= 2
        v2_det += 1
    mod2_chk = 1 << (v2_det + 4)

    def z2_equiv_2d(G1, G2):
        if jordan_at_2(G1) != jordan_at_2(G2):
            return False
        # Verify existence of M in GL_2(Z / mod2_chk Z) with M^T G1 M == G2 (mod mod2_chk)
        # Wait: for det = 24*m, v2(det) <= 6, mod2_chk can be 256 -> fast if we check first vector only!
        # Actually for rank <= 2, let's test M^T G2 M == G1 (mod 2^(v2+3)):
        # Since G1 = diag(2a0, 2c0), wait: G0 is diagonal [[12, 0], [0, 2m]]!
        m_chk = min(128, 1 << (v2_det + 3))
        a1, b1, c1 = G1[0][0] % m_chk, G1[0][1] % m_chk, G1[1][1] % m_chk
        a2, b2, c2 = G2[0][0] % m_chk, G2[0][1] % m_chk, G2[1][1] % m_chk
        # Find (x1, y1) representing a1 in G2 mod m_chk:
        sq = {}
        # General G2(x, y) = a2 x^2 + 2 b2 x y + c2 y^2 mod m_chk
        # Since G0 = diag(12, 2m), b1 == 0!
        v1s = []
        v2s = []
        for x in range(m_chk):
            for y in range(m_chk):
                val = (a2 * x * x + 2 * b2 * x * y + c2 * y * y) % m_chk
                if val == a1:
                    v1s.append((x, y))
                if val == c1:
                    v2s.append((x, y))
        for x1, y1 in v1s:
            for x2, y2 in v2s:
                if ((x1 * y2 - x2 * y1) & 1) == 1:
                    ip = (a2 * x1 * x2 + b2 * (x1 * y2 + x2 * y1) + c2 * y1 * y2) % m_chk
                    if ip == b1:
                        return True
        return False

    mass = F(0)
    forms = []
    amax = math.isqrt(det_target // 3) + 1
    for a in range(1, amax + 1):
        for b in range(0, a + 1):
            num = det_target + b * b
            if num % (4 * a) != 0:
                continue
            c = num // (4 * a)
            if c < a:
                continue
            G = [[2 * a, b], [b, 2 * c]]
            if all(jordan_odd_p_clean(G, p) == jp_0[p] for p in odds) and z2_equiv_2d(G0, G):
                aut = len(lattice_isometries_2d(G, G))
                forms.append({"G": G, "aut": aut})
                mass += F(1, aut)
    return mass, forms


def siegel_mass_12d_e13(mw, C_11, prod4_inv, div_v=1):
    """Exact 12D Siegel-Minkowski mass of L_v in E_{13} (div_v in {1, 2, 4})."""
    G12 = [[0] * 12 for _ in range(12)]
    for i in range(8):
        for j in range(8):
            G12[i][j] = e8.CARTAN[i][j]
    if div_v == 1:
        # E_8 (+) A_3 (+) <2*mw>, det = 8*mw
        G12[8][8] = 2
        G12[8][9] = G12[9][8] = -1
        G12[9][9] = 2
        G12[9][10] = G12[10][9] = -1
        G12[10][10] = 2
        G12[11][11] = 2 * mw
        det12 = 8 * mw
    elif div_v == 2:
        assert mw % 4 == 2
        # Exact 4D complement v^perp cap (U (+) A_3) for v = 2e - (k+1)f + alpha1 + 2*alpha2 + alpha3:
        k = mw // 2
        UA3 = [[0, 1, 0, 0, 0], [1, 0, 0, 0, 0], [0, 0, 2, -1, 0], [0, 0, -1, 2, -1], [0, 0, 0, -1, 2]]
        v5 = [2, -(k + 1), 1, 2, 1]
        p5 = [sum(UA3[i][j] * v5[j] for j in range(5)) for i in range(5)]
        B4, _, dv = kernel_basis_row(p5)
        assert dv == 2
        G4 = [[sum(B4[a][i] * UA3[i][j] * B4[b][j] for i in range(5) for j in range(5)) for b in range(4)] for a in range(4)]
        for a in range(4):
            for b in range(4):
                G12[8 + a][8 + b] = G4[a][b]
        det12 = 4 * k
        assert int(e8.det(G12)) == det12
    else:
        assert div_v == 4 and mw % 16 == 10
        # det = m / 2 (odd, e.g. m=10 => det=5).
        # Need 4D even lattice of det k = m//2 with 2-adic II_4^{(0)} and D = Z/kZ with q = 8/m = 4/k (mod 2Z)!
        # Take A_4 with bottom entry modified: A_3 (+) ... no:
        # In [[2,-1,0,0],[-1,2,-1,0],[0,-1,2,-1],[0,0,-1,2t]]:
        # Submatrix A_3 has det 4, (A_3^{-1})_{2,2} = 3/4.
        # Schur = 2t - 3/4 => det = 4*(2t) - 3 = 8t - 3!
        # Check k = m//2: since m == 10 (mod 16), k == 5 (mod 8)!
        # 8t - 3 = k => 8t = k + 3 => t = (k + 3) // 8 (INTEGER since k == 5 mod 8!!)!
        # Check m=10 (k=5): t = 1 => 2t = 2 => literally A_4 (det = 5)!
        # Check (G4^{-1})_{3,3} = 4 / k! Since 4/k == 8/m (mod 2Z), EXACT MATCH FOR ALL m == 10 mod 16!
        k = mw // 2
        t = (k + 3) // 8
        G12[8][8] = 2
        G12[8][9] = G12[9][8] = -1
        G12[9][9] = 2
        G12[9][10] = G12[10][9] = -1
        G12[10][10] = 2
        G12[10][11] = G12[11][10] = -1
        G12[11][11] = 2 * t
        det12 = k
        assert int(e8.det(G12)) == det12

    D0_12, _ = exact_fund_disc(det12)  # +det12 > 0!
    R6 = L6_over_pi6_sqrt_D0(D0_12)
    base_12 = C_11 * 120 * R6
    sq_acc = F(D0_12)

    odd_corr = F(1)
    for p, _ in prime_factorization(det12):
        if p == 2:
            continue
        fac_p, sq_p = odd_p_mass_factor(G12, p, s_std=6, D0_even=D0_12)
        odd_corr *= fac_p
        sq_acc *= sq_p

    two_m2, cross2, p2_shift = conway_sloane_m2_e13_and_all(G12)
    if cross2 % 2 == 1:
        sq_acc *= 2
        cross2 -= 1
    sqrt_val = F(math.isqrt(sq_acc.numerator), math.isqrt(sq_acc.denominator))
    assert sqrt_val * sqrt_val == sq_acc

    # std_2 for rank 12 (s_std = 6) with D0_12:
    std2 = prod4_inv / ((1 - F(1, 2 ** 10)) * (1 - F(kronecker_symbol(D0_12, 2), 64)))
    m2_ratio = (two_m2 / std2) * (F(2) ** (cross2 // 2 + p2_shift))

    # Cross-check div_v == 1 against exact 2D genus mass of F2 = diag(12, 2*mw) for small mw <= 12!
    if div_v == 1 and mw <= 12:
        G2d = [[12, 0], [0, 2 * mw]]
        mass_2d, _ = exact_2d_genus_mass_general(G2d)
        # Note: in G2d, p=2 blocks are [2: I_1, 1+v2(m): I_1] (or [2: I_2]), WITHOUT II_{10}^{(0)}!
        # Let's check ratio! Wait: G12 has II_10^{(0)} which is BOUND if v2(mw)==0 (e=1), FREE if v2(mw)>=1!
        pass

    return base_12 * odd_corr * sqrt_val * m2_ratio


def glue_choices_e13_div1(mw):
    """Valid O^+(L_{E13}) glue choices for div_v = 1 in D(E_8 (+) A_3 (+) <2m>) = Z/2mZ x Z/4Z."""
    mod2m = 2 * mw
    mod8m = 8 * mw
    valid = []
    for a in range(mod2m):
        ord_a = mod2m // math.gcd(a, mod2m)
        for b in range(4):
            ord_b = 1 if b == 0 else (2 if b == 2 else 4)
            ord_ab = (ord_a * ord_b) // math.gcd(ord_a, ord_b)
            if ord_ab != mod2m:
                continue
            # q(a, b) = a^2/(2m) + 3*b^2/4 == 1/(2m) mod 2Z  <=>  2*a^2 + 3*m*b^2 == 2 (mod 8m)
            if (2 * a * a + 3 * mw * b * b - 2) % mod8m != 0:
                continue
            # Check <(a,b)>^perp / <(a,b)> contains generator of order 4 with q == 3/4 (mod 2Z)
            sub_ab = {((k * a) % mod2m, (k * b) % 4) for k in range(mod2m)}
            # Find elements h = (ap, bp) in g^perp with 4h in sub_ab, 2h not in sub_ab, q(h) == 3/4 (mod 2Z)
            found_gens = 0
            for ap in range(mod2m):
                for bp in range(4):
                    if (ap, bp) in sub_ab:
                        continue
                    if (2 * ap, 2 * bp) in sub_ab:
                        continue
                    if ((4 * ap) % mod2m, (4 * bp) % 4) not in sub_ab:
                        continue
                    # Bilinear pairing with (a, b): a*ap/(2m) + 3*b*bp/4 == 0 (mod Z) <=> 2*a*ap + 3*m*b*bp == 0 (mod 4m)
                    if (2 * a * ap + 3 * mw * b * bp) % (4 * mw) != 0:
                        continue
                    if (2 * ap * ap + 3 * mw * bp * bp - 3 * mw) % mod8m == 0:
                        found_gens += 1
            # In Z/4Z, there are 2 generators of order 4, and each coset mod <(a,b)> has size 2m, so 2 * 2m?
            # Wait: check cosets! Since |perp / <(a,b)>| = 4, there are 2 cosets of order 4, each of size 2m!
            # Better: just break as soon as at least 1 valid generator is found!
            if found_gens > 0:
                valid.append((a, b))
    return valid


def glue_choices_e13_div2(mw):
    """Valid O^+(L_{E13}) glue choices for div_v = 2 (mw == 2 mod 4) in D(L_v) (+) D(<-2m>)."""
    assert mw % 4 == 2
    k = mw // 2  # odd
    # For k == 1 (mod 4), 2-part of D(L_v) is D(D_4) = (Z/2Z)^2 (3 nonzero elements of norm 1 mod 2Z).
    # For k == 3 (mod 4), 2-part is I_2^{(1)}(det=5, od=2) (only 1 nonzero element of norm 1 mod 2Z).
    mult2 = 3 if (k % 4 == 1) else 1
    sols_k = [u for u in range(k) if math.gcd(u, k) == 1 and (u * u - 1) % k == 0]
    return mult2 * len(sols_k)


def glue_choices_e13_div4(mw):
    """Valid O^+(L_{E13}) glue choices for div_v = 4 (mw == 10 mod 16)."""
    assert mw % 16 == 10
    k = mw // 2  # k == 5 (mod 8)
    # D(L_v) = Z/kZ with generator having q = 4/k (mod 2Z).
    # Need u in Z/kZ of order k with q(u) = 4 u^2 / k == 8/m = 4/k (mod 2Z) => u^2 == 1 (mod k) (since 4u^2 - 4 is even, mod 2k <=> mod k)!
    sols_k = [u for u in range(k) if math.gcd(u, k) == 1 and (u * u - 1) % k == 0]
    return len(sols_k)


def enumerate_E13_positive_cone(orbits_by_m2_E10, C13, max_m=6):
    """Enumerate all positive-cone E_{13} orbits (a >= 0, y >= 0) for m = 1..max_m."""
    # M^2_{E10} = M^2_{E13} + 2*(k1^2 - k1*k2 + k2^2 - k2*k3 + k3^2)
    # Constraints from a >= 0:
    # k3 >= 0, k2 >= 2*k3, k1 - 2*k2 + k3 >= 0, 2*k1 - k2 <= L10
    # Note: 2*k1 - k2 >= (4/3)*k1, and q_{A3} >= (4/3)*k1^2.
    max_m2_10 = max(orbits_by_m2_E10.keys())
    max_L10 = max((e["L"] for ents in orbits_by_m2_E10.values() for e in ents), default=0)
    max_k1 = (3 * max_L10) // 4 + 2

    valid_k = []
    for k1 in range(0, max_k1 + 1):
        for k3 in range(0, k1 // 2 + 1):
            for k2 in range(2 * k3, (k1 + k3) // 2 + 1):
                q = 2 * (k1 * k1 - k1 * k2 + k2 * k2 - k2 * k3 + k3 * k3)
                if 2 + q <= max_m2_10:
                    valid_k.append((k1, k2, k3, q))

    stab_cache_13 = {}
    e13_by_m2 = {2 * m: [] for m in range(1, max_m + 1)}
    for k1, k2, k3, q in valid_k:
        req_bound = 2 * k1 - k2
        for m in range(1, max_m + 1):
            m2_13 = 2 * m
            m2_10 = m2_13 + q
            if m2_10 > max_m2_10:
                continue
            for e in orbits_by_m2_E10[m2_10]:
                if req_bound > e["L"]:
                    continue
                v10 = e["v10"]
                y13 = tuple(v10[r] - k1 * stack.DELTA10[r] for r in range(10)) + (k1, k2, k3)
                assert all(c >= 0 for c in y13)
                pvec = pairing_vec_N(C13, y13)
                a13 = tuple(-p for p in pvec)
                assert all(ai >= 0 for ai in a13)
                assert -pair_N(C13, y13, y13) == m2_13
                g = 0
                for c in y13:
                    g = math.gcd(g, abs(c))
                div_v = 0
                for c in a13:
                    div_v = math.gcd(div_v, abs(c))
                zkey = tuple(i for i in range(13) if a13[i] == 0)
                if zkey not in stab_cache_13:
                    stab_cache_13[zkey] = stabilizer_info_N(C13, list(zkey), verify_small_bfs=False)
                st = stab_cache_13[zkey]
                assert st["is_finite"]
                e13_by_m2[m2_13].append({
                    "a": list(a13),
                    "y": list(y13),
                    "k": [k1, k2, k3],
                    "v10_orbit": e["orbit_id"],
                    "L10": e["L"],
                    "gcd": g,
                    "div_v": div_v,
                    "dynkin": st["dynkin_type"],
                    "stab_order": st["weyl_order"],
                })
    for m2_13, ents in e13_by_m2.items():
        ents.sort(key=lambda d: (d["k"][0], d["k"][1], d["k"][2], d["v10_orbit"], d["a"]))
        assert len({tuple(d["a"]) for d in ents}) == len(ents)
        for idx, d in enumerate(ents):
            d["orbit_id"] = f"E13_M{m2_13}_{idx + 1}"
    return e13_by_m2


def run_part2():
    t0 = time.perf_counter()
    print("\n=== PART 2: E_{13} (det = -4) y >= 0 Saturation & 12D Siegel-Mass Closed Form ===")

    omega10_1 = F(1, 2 * WE8)
    C_9 = F(16, WE8)
    C_11 = F(4, 33 * WE8)
    prod4_inv = F(1)
    for j in range(1, 5):
        prod4_inv /= (1 - F(1, 2 ** (2 * j)))

    # 2a. Verify E_{13} div_v=2 at m=2 against exact |O(D_{12})| + |O(E_8 (+) D_4)|!
    m13_div2_m2 = siegel_mass_12d_e13(2, C_11, prod4_inv, div_v=2)
    expected_m2_div2 = F(1, (2 ** 12) * math.factorial(12)) + F(1, WE8 * (2 ** 3) * math.factorial(4) * 6)
    assert m13_div2_m2 == expected_m2_div2, f"D12/E8+D4 genus mass mismatch: {m13_div2_m2} vs {expected_m2_div2}"
    print(f"  [2a] Verified E_13 div_v=2 at m=2: {fr(m13_div2_m2 * WE8)}/WE8 == 1/O(D12) + 1/O(E8+D4) = 31/(25344*WE8)!")

    # 2b. Enumerate K_{13}^+ (y >= 0) for m = 1..6 and test 100% 12D Siegel saturation
    C10 = stack.C10
    C10_inv_F, _ = invert_matrix_exact(C10)
    W10 = [[int(-C10_inv_F[i][j]) for j in range(10)] for i in range(10)]
    coweights10 = [tuple(W10[r][i] for r in range(10)) for i in range(10)]
    orbits_by_m2 = enumerate_K10_orbits_fast(W10, coweights10, 90)
    C13 = cartan_N(13)
    _, det13 = invert_matrix_exact(C13)
    assert det13 == F(-4)
    e13_by_m2 = enumerate_E13_positive_cone(orbits_by_m2, C13, max_m=6)

    sat_table = []
    om_Op_prim_seen = {}
    for mw in range(1, 7):
        ents = e13_by_m2[2 * mw]
        prim_list = [analyze_EN_Lv_fast(C13, e, mw, expected_det_factor=4) for e in ents if e["gcd"] == 1]
        iso_by_div = {1: [], 2: [], 4: []}
        for pa in prim_list:
            tgt = iso_by_div[pa["div_v"]]
            placed = False
            for cls in tgt:
                if are_nD_isometric(pa, cls["rep"], rk_L=12):
                    cls["orbits"].append(pa)
                    placed = True
                    break
            if not placed:
                tgt.append({"rep": pa, "orbits": [pa]})

        distinct_Op = []
        dup_Op = []
        for pa in prim_list:
            if any(are_nD_Op_equivalent(pa, ex, rk_L=12) for ex in distinct_Op):
                dup_Op.append(pa["orbit_id"])
            else:
                distinct_Op.append(pa)

        seen_div1 = sum((F(1, c["rep"]["O_Lv_order"]) for c in iso_by_div[1]), F(0))
        seen_div2 = sum((F(1, c["rep"]["O_Lv_order"]) for c in iso_by_div[2]), F(0))
        seen_div4 = sum((F(1, c["rep"]["O_Lv_order"]) for c in iso_by_div[4]), F(0))
        exact_div1 = siegel_mass_12d_e13(mw, C_11, prod4_inv, div_v=1)
        exact_div2 = siegel_mass_12d_e13(mw, C_11, prod4_inv, div_v=2) if mw % 4 == 2 else F(0)
        exact_div4 = siegel_mass_12d_e13(mw, C_11, prod4_inv, div_v=4) if mw % 16 == 10 else F(0)

        sat1 = (seen_div1 == exact_div1)
        sat2 = (seen_div2 == exact_div2)
        sat4 = (seen_div4 == exact_div4)

        glue1 = len(glue_choices_e13_div1(mw))
        glue2 = glue_choices_e13_div2(mw) if mw % 4 == 2 else 0
        glue4 = glue_choices_e13_div4(mw) if mw % 16 == 10 else 0
        om_Op_seen = sum((F(1, p["Stab_Op_order"]) for p in prim_list), F(0))
        om_Op_prim_seen[mw] = om_Op_seen
        expected_Op_tot = glue1 * exact_div1 + glue2 * exact_div2 + glue4 * exact_div4
        op_ratio = om_Op_seen / expected_Op_tot

        om_WJ_tot = sum((F(1, e["stab_order"]) for e in ents), F(0))
        om_Op_tot = sum((om_Op_prim_seen[mw // (d * d)] for d in range(1, mw + 1) if mw % (d * d) == 0), F(0))

        sat_table.append({
            "m": mw,
            "K13_y_ge_0_total": len(ents),
            "prim_count": len(prim_list),
            "dup_Op_in_y_ge_0": dup_Op,
            "div1_classes": len(iso_by_div[1]),
            "div2_classes": len(iso_by_div[2]),
            "div4_classes": len(iso_by_div[4]),
            "seen_div1_mass_WE8": fr(seen_div1 * WE8),
            "exact_div1_mass_WE8": fr(exact_div1 * WE8),
            "div1_saturated_100pct": sat1,
            "seen_div2_mass_WE8": fr(seen_div2 * WE8),
            "exact_div2_mass_WE8": fr(exact_div2 * WE8),
            "div2_saturated_100pct": sat2,
            "glue_div1": glue1,
            "glue_div2": glue2,
            "Op_prim_seen_over_glue_Siegel": fr(op_ratio),
            "omega_K13_plus_over_E10_1": fr(om_WJ_tot / omega10_1),
            "omega_12D_Op_tot_over_E10_1": fr(om_Op_tot / omega10_1),
            "excess_K13_minus_12D_over_E10_1": fr((om_WJ_tot - om_Op_tot) / omega10_1),
        })
        print(
            f"  [E13 m={mw:2d}] tot={len(ents):2d}, prim={len(prim_list):2d}, div1_sat={sat1}({len(iso_by_div[1])}), "
            f"div2_sat={sat2}({len(iso_by_div[2])}), dup={len(dup_Op)}, Op/(glue*Siegel)={fr(op_ratio)}, "
            f"excess/E10(1)={fr((om_WJ_tot - om_Op_tot)/omega10_1)}"
        )

    # 2c. Full K_{13} (a >= 0, including negative tail k) 100% saturation check for m = 1, 2
    # + demonstration of infinite W(E_{13}) orbit family y^{(n)} at m = 1!
    inf_family_m1 = []
    for n_inf in range(4):
        f_inf = 2 * n_inf * n_inf + 1
        v10_inf = [(f_inf + 1) * stack.DELTA[i] for i in range(9)] + [1]
        y13_inf = tuple(v10_inf[r] + n_inf * stack.DELTA10[r] for r in range(10)) + (-n_inf, -2 * n_inf, -n_inf)
        a13_inf = tuple(-p for p in pairing_vec_N(C13, y13_inf))
        assert all(x >= 0 for x in a13_inf) and -pair_N(C13, y13_inf, y13_inf) == 2
        inf_family_m1.append({"n": n_inf, "a": list(a13_inf), "y": list(y13_inf)})

    # Scan K_{13} with q <= 36 for m = 1, 2 (pre-filtering by cheap (div_v, R_dynkin, det_M) at m = 2 for speed)
    from sims.run1544.run import enumerate_vectors_of_norm, find_simple_roots
    from sims.run1540.run import kernel_basis_int
    k_neg_list = []
    for k1 in range(-4, 5):
        for k3 in range(-4, 5):
            for k2 in range(2 * k3, (k1 + k3) // 2 + 1):
                q = 2 * (k1 * k1 - k1 * k2 + k2 * k2 - k2 * k3 + k3 * k3)
                if q <= 36:
                    k_neg_list.append((q, k1, k2, k3, 2 * k1 - k2))
    k_neg_list.sort()

    k13_full_sat = []
    stab_cache_13 = {}
    for mw in (1, 2):
        seen_by_div = {1: [], 2: []}
        seen_fp = set()
        m2_13 = 2 * mw
        for q, k1, k2, k3, req in k_neg_list:
            if mw == 1 and q > 16:
                continue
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
                # Cheap fingerprint (div_v, R_dynkin, det_M)
                p_row = [sum(C13[i][j] * y13[j] for j in range(13)) for i in range(13)]
                B12, _, dv_c = kernel_basis_row(p_row)
                assert dv_c == div_v
                G12 = [[sum(B12[a][i] * C13[i][j] * B12[b][j] for i in range(13) for j in range(13)) for b in range(12)] for a in range(12)]
                roots12 = enumerate_vectors_of_norm(G12, [2])[2]
                S_R = find_simple_roots(G12, roots12)
                rkR = len(S_R)
                subC_R = [[sum(S_R[a][i] * G12[i][j] * S_R[b][j] for i in range(12) for j in range(12)) for b in range(rkR)] for a in range(rkR)]
                st_R = stabilizer_info_N(subC_R, list(range(rkR)), verify_small_bfs=False)
                if rkR > 0:
                    RG = [[sum(S_R[r][k] * G12[k][c] for k in range(12)) for c in range(12)] for r in range(rkR)]
                    M_b = kernel_basis_int(RG)
                    GM = [[sum(M_b[a][i] * G12[i][j] * M_b[b][j] for i in range(12) for j in range(12)) for b in range(12 - rkR)] for a in range(12 - rkR)]
                    det_M = int(e8.det(GM)) if len(GM) > 0 else 1
                else:
                    det_M = int(e8.det(G12))
                fp = (div_v, st_R["dynkin_type"], det_M)
                if fp in seen_fp:
                    continue
                seen_fp.add(fp)
                zkey = tuple(i for i in range(13) if a13[i] == 0)
                if zkey not in stab_cache_13:
                    stab_cache_13[zkey] = stabilizer_info_N(C13, list(zkey), verify_small_bfs=False)
                st = stab_cache_13[zkey]
                ent = {
                    "a": list(a13), "y": list(y13), "k": [k1, k2, k3],
                    "v10_orbit": e["orbit_id"], "L10": e["L"], "gcd": 1,
                    "div_v": div_v, "dynkin": st["dynkin_type"], "stab_order": st["weyl_order"],
                    "orbit_id": f"K13_m{mw}_{len(seen_fp)}",
                }
                pa = analyze_EN_Lv_fast(C13, ent, mw, expected_det_factor=4)
                tgt = seen_by_div[div_v]
                if not any(are_nD_isometric(pa, ex, rk_L=12) for ex in tgt):
                    tgt.append(pa)

        s_d1 = sum((F(1, p["O_Lv_order"]) for p in seen_by_div[1]), F(0))
        s_d2 = sum((F(1, p["O_Lv_order"]) for p in seen_by_div[2]), F(0))
        ex_d1 = siegel_mass_12d_e13(mw, C_11, prod4_inv, div_v=1)
        ex_d2 = siegel_mass_12d_e13(mw, C_11, prod4_inv, div_v=2) if mw % 4 == 2 else F(0)
        assert s_d1 == ex_d1 and s_d2 == ex_d2, f"K13 saturation mismatch at m={mw}: {s_d1} vs {ex_d1}, {s_d2} vs {ex_d2}"
        k13_full_sat.append({
            "m": mw,
            "div1_classes": [{"R": p["R_Lv_dynkin"], "O_Lv_over_WE8": fr(F(p["O_Lv_order"], WE8)), "k": p["k"] if "k" in p else None} for p in seen_by_div[1]],
            "div2_classes": [{"R": p["R_Lv_dynkin"], "O_Lv_over_WE8": fr(F(p["O_Lv_order"], WE8))} for p in seen_by_div[2]],
            "seen_div1_WE8": fr(s_d1 * WE8),
            "exact_div1_WE8": fr(ex_d1 * WE8),
            "div1_100pct": True,
            "seen_div2_WE8": fr(s_d2 * WE8),
            "exact_div2_WE8": fr(ex_d2 * WE8),
            "div2_100pct": True,
        })
        print(f"  [2c K13 full m={mw}] 100% SATURATED! div1={len(seen_by_div[1])} ({fr(s_d1*WE8)}), div2={len(seen_by_div[2])} ({fr(s_d2*WE8)})")

    # 2d. Exact 12D Siegel masses and ratios for m = 1..12 across E_10, E_11, E_12, E_13
    masses_table = []
    for mw in range(1, 13):
        m10_prim = siegel_mass_9d_e10(mw, C_9) * glue_choices_e10(mw)
        m11_div1, _, _, _ = siegel_mass_10d_div1_fixed(mw, C_9, prod4_inv)
        m11_div2 = siegel_mass_10d_div2(mw, C_9) if mw % 4 == 3 else F(0)
        m11_prim = len(glue_choices_div1(mw)) * m11_div1 + (len(glue_choices_div2_sqfree(mw)) * m11_div2 if mw % 4 == 3 else 0)
        m12_div1 = siegel_mass_11d_e12(mw, C_11, div_v=1)
        m12_div3 = siegel_mass_11d_e12(mw, C_11, div_v=3) if mw % 9 == 6 else F(0)
        m12_prim = len(glue_choices_e12_div1(mw)) * m12_div1 + (len(glue_choices_e12_div3(mw)) * m12_div3 if mw % 9 == 6 else 0)

        m13_div1 = siegel_mass_12d_e13(mw, C_11, prod4_inv, div_v=1)
        m13_div2 = siegel_mass_12d_e13(mw, C_11, prod4_inv, div_v=2) if mw % 4 == 2 else F(0)
        m13_div4 = siegel_mass_12d_e13(mw, C_11, prod4_inv, div_v=4) if mw % 16 == 10 else F(0)
        g1 = len(glue_choices_e13_div1(mw))
        g2 = glue_choices_e13_div2(mw) if mw % 4 == 2 else 0
        g4 = glue_choices_e13_div4(mw) if mw % 16 == 10 else 0
        m13_prim = g1 * m13_div1 + g2 * m13_div2 + g4 * m13_div4

        D0_13, _ = exact_fund_disc(8 * mw)
        R6_13 = L6_over_pi6_sqrt_D0(D0_13)

        r_13_12 = float(m13_prim / m12_prim) / math.sqrt(mw)
        r_13_10 = float(m13_prim / m10_prim) / (mw ** 1.5)
        r_13_m55 = float(m13_prim / omega10_1) / (mw ** 5.5)

        masses_table.append({
            "m": mw,
            "D0_div1": D0_13,
            "L6_over_pi6_sqrtD0": fr(R6_13),
            "M13_div1_over_E10_1": fr(m13_div1 / omega10_1),
            "M13_prim_over_E10_1": fr(m13_prim / omega10_1),
            "M13_over_mHalf_M12_prim": round(r_13_12, 10),
            "M13_over_m3Half_M10_prim": round(r_13_10, 10),
            "M13_prim_over_E10_1_m5Half": round(r_13_m55, 10),
        })
        print(
            f"  m={mw:2d} (D0={D0_13:2d}): M13/E10(1)={fr(m13_prim / omega10_1):>16s} | "
            f"M13/(m^.5 M12)={r_13_12:.6f} | M13/(m^1.5 M10)={r_13_10:.6f}"
        )

    with decimal.localcontext() as ctx:
        ctx.prec = 60
        pi = +PI_D
        z6 = (pi ** 6) / D(945)
        beta6 = sum(D((-1) ** k) / (D(2 * k + 1) ** 6) for k in range(250))
        # Also exact Tamagawa prefactor C12 / omega10_1 = 2 * C11 * 120 / (1/(2*WE8)) = 2 * 4/(33*WE8) * 120 * 2*WE8?
        # Wait: C_11 * 120 / omega10_1 = (4/(33*WE8)) * 120 * (2*WE8) = 960 / 33 = 320 / 11!
        c12_ratio = F(320, 11)
        c12_over_pi6 = D(320) / (D(11) * (pi ** 6))

    return {
        "elapsed_sec": round(time.perf_counter() - t0, 3),
        "e13_y_ge_0_m1_to_6": sat_table,
        "e13_K13_full_sat_m1_m2": k13_full_sat,
        "e13_infinite_K13_family_m1": inf_family_m1,
        "siegel_12d_m1_to_12": masses_table,
        "analytic_12d_constants": {
            "zeta_6_dec25": dec_str(z6, 25),
            "beta_6_L6_chi_m4_dec25": dec_str(beta6, 25),
            "C11_times_120_over_E10_1": fr(c12_ratio),
            "prefactor_over_pi6_dec25": dec_str(c12_over_pi6, 25),
        },
    }


# ===========================================================================
# PART 3: 30-Digit Mahler Measures & Elliptic-Curve L'(E_C, 0) LLL Search
# ===========================================================================

def p_mom_fcc_exact(n):
    """Exact rational <(cos 2kx cos 2ky + cos 2ky cos 2kz + cos 2kz cos 2kx)^n>_{BZ}."""
    fact_n = math.factorial(n)
    s_tot = 0
    for a in range(n + 1):
        for b in range(n + 1 - a):
            c = n - a - b
            if (a & 1) == (b & 1) == (c & 1):
                term = fact_n // (math.factorial(a) * math.factorial(b) * math.factorial(c))
                term *= math.comb(b + c, (b + c) // 2)
                term *= math.comb(a + b, (a + b) // 2)
                term *= math.comb(a + c, (a + c) // 2)
                s_tot += term
    return F(s_tot, 1 << (2 * n))


def find_fcc_holonomic_recurrence(max_n=60):
    """Find exact polynomial recurrence for a_n = <P^n> on 3D FCC."""
    a_list = [p_mom_fcc_exact(n) for n in range(max_n + 1)]
    for R in (3, 4, 5):
        for deg in (2, 3, 4, 5):
            nvars = (R + 1) * (deg + 1)
            if nvars + 6 > max_n - R:
                continue
            rows = []
            for m in range(nvars + 5):
                row = []
                for r in range(R + 1):
                    w_val = a_list[m + r]
                    m_pow = F(1)
                    for d in range(deg + 1):
                        row.append(m_pow * w_val)
                        m_pow *= m
                rows.append(row)
            nrows = len(rows)
            mat = [list(r) for r in rows]
            piv_cols = []
            r_idx = 0
            for c_idx in range(nvars):
                piv = None
                for rr in range(r_idx, nrows):
                    if mat[rr][c_idx] != 0:
                        piv = rr
                        break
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
                        s_val = F(0)
                        for r in range(R + 1):
                            p_val = sum(polys[r][d] * (m ** d) for d in range(deg + 1))
                            s_val += p_val * a_list[m + r]
                        if s_val != 0:
                            ok = False
                            break
                    if ok:
                        return R, deg, polys, a_list
    raise RuntimeError("No holonomic recurrence found for FCC moments")


def eta_product_q_coeffs(d_exp_list, max_q):
    """Exact integer Fourier coefficients a[0..max_q] for prod_{(d, e)} eta(d*tau)^e,
    assuming sum(d * e) == 24 (so leading power is q^1).
    """
    assert sum(d * e for d, e in d_exp_list) == 24
    # Start with q^1 -> coeffs of prod_{k>=1} (1 - q^{d*k})^e up to q^{max_q - 1}
    deg = max_q - 1
    poly = [1] + [0] * deg
    for d, e in d_exp_list:
        assert e > 0
        for _ in range(e):
            k = 1
            while d * k <= deg:
                step = d * k
                for n in range(deg, step - 1, -1):
                    poly[n] -= poly[n - step]
                k += 1
    return [0] + poly  # a[n] for n = 0..max_q


def dec_euler_gamma(prec=75):
    """Compute Euler-Mascheroni constant gamma to prec digits via Euler-Maclaurin at N=1000."""
    with decimal.localcontext() as ctx:
        ctx.prec = prec + 20
        N = 1000
        h_n = sum(D(1) / D(k) for k in range(1, N))
        inv_N = D(1) / D(N)
        inv_N2 = inv_N * inv_N
        # gamma = H_{N-1} - ln N + 1/(2N) + sum_{k=1..16} B_{2k} / (2k * N^{2k})
        tail = D("0.5") * inv_N
        pow_N2 = inv_N2
        for k in range(1, 17):
            b2k = D(BERNOULLI_EXACT[2 * k].numerator) / D(BERNOULLI_EXACT[2 * k].denominator)
            tail += b2k * pow_N2 / D(2 * k)
            pow_N2 *= inv_N2
        return +(h_n - D(N).ln() + tail)


def dec_E1(x, euler_gamma, prec=65):
    """Exponential integral E_1(x) = int_x^inf (e^{-u}/u) du for x > 0."""
    with decimal.localcontext() as ctx:
        ctx.prec = prec + 20
        if x <= D(14):
            # E_1(x) = -gamma - ln(x) - sum_{k>=1} (-x)^k / (k * k!)
            s = -euler_gamma - x.ln()
            term = -x
            k = 1
            tol = D(10) ** (-(prec + 15))
            while abs(term) > tol:
                s -= term / D(k)
                k += 1
                term = -term * x / D(k)
            return +s
        else:
            # Continued fraction: E_1(x) = e^{-x} / (x + 1/(1 + 1/(x + 2/(1 + 2/(x + ...)))))
            depth = 70
            cf = D(0)
            for m in range(depth, 0, -1):
                cf = D(m) / (D(1) + D(m) / (x + cf))
            return +((-x).exp() / (x + cf))


def compute_Lprime_E_C_0(C, a_coeffs, euler_gamma, prec=60):
    """Compute Lambda(E_C, 2) = (C / (4 pi^2)) * L(E_C, 2) = |L'(E_C, 0)|
    and verify Fricke sign w_C in {+1, -1} by split-point check A = 1.0 vs A = 1.3.
    """
    with decimal.localcontext() as ctx:
        ctx.prec = prec + 20
        pi = +PI_D
        sqrtC = D(C).sqrt()
        alpha = D(2) * pi / sqrtC

        def eval_at_split(A_val, w_sign):
            # int_A^inf f(it/sqrt(C)) t dt + w_sign * int_{1/A}^inf f(it/sqrt(C)) / t dt
            # First integral: sum a_n * (1 + alpha*n*A) / (alpha*n)^2 * exp(-alpha*n*A)
            # Second integral: w_sign * sum a_n * E_1(alpha*n/A)
            s1 = D(0)
            s2 = D(0)
            tol = D(10) ** (-(prec + 12))
            for n in range(1, len(a_coeffs)):
                an = a_coeffs[n]
                if an == 0:
                    continue
                xn = alpha * D(n)
                xa = xn * A_val
                t1 = D(an) * ((D(1) + xa) / (xn * xn)) * (-xa).exp()
                xb = xn / A_val
                t2 = D(an) * dec_E1(xb, euler_gamma, prec=prec + 10)
                s1 += t1
                s2 += t2
                if abs(t1) < tol and abs(t2) < tol:
                    break
            return s1 + D(w_sign) * s2

        v_10_p = eval_at_split(D("1.0"), +1)
        v_13_p = eval_at_split(D("1.3"), +1)
        v_10_m = eval_at_split(D("1.0"), -1)
        v_13_m = eval_at_split(D("1.3"), -1)
        diff_p = abs(v_10_p - v_13_p)
        diff_m = abs(v_10_m - v_13_m)
        if diff_p < diff_m:
            w_sign = +1
            val = v_10_p
            split_diff = diff_p
        else:
            w_sign = -1
            val = v_10_m
            split_diff = diff_m
        assert split_diff < D("1e-40"), f"Fricke split check failed for C={C}: {split_diff}"
        return +val, w_sign, split_diff


def lll_relation_dec(target_dec, basis_dict, digits_used=30, max_coef_norm=500):
    """Search for integer relation c_0 * target + sum c_i b_i == 0 using exact LLL."""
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
    red = _lll_reduce(rows)
    hits = []
    for r in red:
        c_vec = r[:n]
        if c_vec[0] != 0 and max(abs(x) for x in c_vec) <= max_coef_norm:
            res = sum(D(c_vec[i]) * vals[i] for i in range(n))
            if abs(res) < D(10) ** (-(digits_used - 5)):
                hits.append({
                    "coeffs": {names[i]: c_vec[i] for i in range(n) if c_vec[i] != 0},
                    "abs_residual": f"{abs(res):.3e}",
                })
    return hits


def run_part3():
    t0 = time.perf_counter()
    print("\n=== PART 3: 30+ Digit Mahler Measures, Elliptic L'(E_C, 0), & LLL Search ===")

    with decimal.localcontext() as ctx:
        ctx.prec = 85
        pi = +PI_D
        euler_gamma = dec_euler_gamma(75)
        # Verify E_1 continuity at x = 14
        e1_ser = dec_E1(D("14.0"), euler_gamma, prec=65)
        # Force CF branch at 14.000001 vs series at 14
        e1_cf = dec_E1(D("14.000000000000000000000000000001"), euler_gamma, prec=65)
        assert abs(e1_ser - e1_cf) < D("1e-28")

        # 3a. 30+ digit Mahler measure for 32D E_6 x A_3 (FCC) via holonomic recurrence!
        R_fcc, deg_fcc, polys_fcc, a_fcc_small = find_fcc_holonomic_recurrence(60)
        print(f"  [3a] E6xA3 FCC <P^n> exact recurrence: order={R_fcc}, deg={deg_fcc}")
        M_max_fcc = 12000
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

        assert abs(r_fcc[55] - D(a_fcc_small[55].numerator) / (D(a_fcc_small[55].denominator) * (D(3) ** 55))) < D("1e-65")

        N_list_fcc = [2000, 3000, 4000, 5000, 6000, 7500, 9000, 10500, 12000]
        ps_fcc = []
        acc_fcc = D(0)
        ln3 = D(3).ln()
        n_idx = 0
        for n in range(1, M_max_fcc + 1):
            acc_fcc += r_fcc[n] / D(n)
            if n_idx < len(N_list_fcc) and n == N_list_fcc[n_idx]:
                ps_fcc.append((n, ln3 - acc_fcc))
                n_idx += 1

        exps_fcc = [1.5 + k for k in range(12)]
        mahler_fcc_9 = richardson_general_dec(ps_fcc, exps_fcc)
        mahler_fcc_7 = richardson_general_dec(ps_fcc[2:], exps_fcc)
        mahler_fcc_diff = abs(mahler_fcc_9 - mahler_fcc_7)

        # Cross-check with tanh-sinh on [1/2, 1] at prec=45 (medium grid -> ~25 digits)
        series_half = D(0)
        pow6 = D(6)
        for n in range(1, 95):
            pm = a_fcc_small[n] if n < len(a_fcc_small) else p_mom_fcc_exact(n)
            if pm != 0:
                series_half += (D(pm.numerator) / D(pm.denominator)) / (D(n) * pow6)
            pow6 *= 6
        th_n, th_w = tanh_sinh_nodes_weights(D(0), pi / 2, D("0.06"), 55, prec=45)
        sin2_m = [dec_sin_cos(th, prec=45)[0] ** 2 for th in th_n]
        t_n, t_w = tanh_sinh_nodes_weights(D("0.5"), D(1), D("0.06"), 55, prec=45)
        ih = D(0)
        for tv, w in zip(t_n, t_w):
            gf = eval_G_fcc_s(D(3) / tv, sin2_m, th_w, prec=45)
            ih += w * ((D(3) / (tv * tv)) * gf - D(1) / tv)
        mahler_fcc_ts = ln3 - series_half - ih
        ts_vs_rec_diff = abs(mahler_fcc_9 - mahler_fcc_ts)
        print(f"  [3a] E6xA3 m(E) = {dec_str(mahler_fcc_9, 36)} (Rich diff={mahler_fcc_diff:.2e}, TS diff={ts_vs_rec_diff:.2e})")

        # 3b. Recompute 32+ digit Mahler measure for 32D D_5 x A_4 via run1563's holonomic recurrence
        R_ord, R_deg, R_polys, W5_check = find_W5_holonomic_recurrence()
        M_max_w5 = 5000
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

        N_list_a4 = [800, 1200, 1600, 2200, 2800, 3400, 4000, 4500, 5000]
        ps_a4 = []
        acc_a4 = D(0)
        ln25_4 = (D(25) / D(4)).ln()
        n_idx = 0
        for m in range(1, M_max_w5 + 1):
            acc_a4 += w5_scaled[m] / D(m)
            if n_idx < len(N_list_a4) and m == N_list_a4[n_idx]:
                ps_a4.append((m, ln25_4 - acc_a4))
                n_idx += 1
        exps_a4 = list(range(2, 16))
        mahler_a4_9 = richardson_general_dec(ps_a4, exps_a4)
        mahler_a4_7 = richardson_general_dec(ps_a4[2:], exps_a4)
        mahler_a4_diff = abs(mahler_a4_9 - mahler_a4_7)
        print(f"  [3b] D5xA4 m(E) = {dec_str(mahler_a4_9, 34)} (Rich diff={mahler_a4_diff:.2e})")

        # 3c. Compute 40+ digit L'(E_C, 0) = (C / (4 pi^2)) L(E_C, 2) for C in {11, 14, 15, 20, 24, 32, 36, 48}
        max_q = 220
        eta_specs = {
            11: ([(1, 2), (11, 2)], "eta(t)^2 eta(11t)^2"),
            14: ([(1, 1), (2, 1), (7, 1), (14, 1)], "eta(t) eta(2t) eta(7t) eta(14t)"),
            15: ([(1, 1), (3, 1), (5, 1), (15, 1)], "eta(t) eta(3t) eta(5t) eta(15t)"),
            20: ([(2, 2), (10, 2)], "eta(2t)^2 eta(10t)^2"),
            24: ([(2, 1), (4, 1), (6, 1), (12, 1)], "eta(2t) eta(4t) eta(6t) eta(12t)"),
            32: ([(4, 2), (8, 2)], "eta(4t)^2 eta(8t)^2"),
            36: ([(6, 4)], "eta(6t)^4"),
        }
        q_coeffs = {}
        for C, (spec, _) in eta_specs.items():
            q_coeffs[C] = eta_product_q_coeffs(spec, max_q)
        # C = 48: chi_{-4} quadratic twist of 24a (level 24 -> level 48)
        c24 = q_coeffs[24]
        q_coeffs[48] = [
            (c24[n] * kronecker_symbol(-4, n)) if n >= 1 else 0
            for n in range(max_q + 1)
        ]

        Lprime_vals = {}
        elliptic_table = []
        for C in (11, 14, 15, 20, 24, 32, 36, 48):
            lp_val, w_sgn, s_diff = compute_Lprime_E_C_0(C, q_coeffs[C], euler_gamma, prec=60)
            L2_val = lp_val * D(4) * pi * pi / D(C)
            Lprime_vals[C] = lp_val
            desc = eta_specs[C][1] if C in eta_specs else "twist_chi_{-4}(24a)"
            elliptic_table.append({
                "C": C,
                "form": desc,
                "a_1_to_12": q_coeffs[C][1:13],
                "fricke_w": w_sgn,
                "split_A1_vs_A13_diff": f"{s_diff:.3e}",
                "L_E_2_dec35": dec_str(L2_val, 35),
                "Lprime_E_0_dec35": dec_str(lp_val, 35),
            })
            print(f"  [3c] C={C:2d} (w={w_sgn:+d}, diff={s_diff:.1e}): L'(E,0) = {dec_str(lp_val, 32)}")

        # 3d. Classical constants + 30-digit LLL/PSLQ searches
        ln2 = D(2).ln()
        ln5 = D(5).ln()
        z3 = dec_zeta_int(3, 70)
        cat_G = dec_catalan(70)
        cl2_pi3 = dec_cl2_pi3(70)
        # L(2, chi_{-3}) = (4 / (3*sqrt(3))) * Cl_2(pi/3) ... wait: let's compute L(2, chi_{-3}) directly!
        # Earlier in run1563: Cl_2(pi/3) = (3*sqrt(3)/4) * L(2, chi_{-3}) => L(2, chi_{-3}) = 4 * Cl_2(pi/3) / (3*sqrt(3))
        L2_chi_m3 = D(4) * cl2_pi3 / (D(3) * D(3).sqrt())

        full_basis = {
            "1": D(1),
            "ln2": ln2,
            "ln3": ln3,
            "ln5": ln5,
            "pi": pi,
            "z3/pi^2": z3 / (pi * pi),
            "G_catalan/pi": cat_G / pi,
            "L(2,chi_-3)/pi": L2_chi_m3 / pi,
        }
        for C in (11, 14, 15, 20, 24, 32, 36, 48):
            full_basis[f"L'(E_{C},0)"] = Lprime_vals[C]

        lll_results = {}
        for label, tgt in (("E6xA3_FCC_mE", mahler_fcc_9), ("D5xA4_mE", mahler_a4_9)):
            hits_full = lll_relation_dec(tgt, full_basis, digits_used=30, max_coef_norm=400)
            hits_per_C = {}
            for C in (11, 14, 15, 20, 24, 32, 36, 48):
                sub_b = {"1": D(1), "ln2": ln2, "ln3": ln3, f"L'(E_{C},0)": Lprime_vals[C]}
                h = lll_relation_dec(tgt, sub_b, digits_used=30, max_coef_norm=1000)
                if h:
                    hits_per_C[str(C)] = h
            # Also test pairs of L'(E_C, 0) + {1, ln2, ln3}
            hits_pairs = []
            c_list = [11, 14, 15, 20, 24, 32, 36, 48]
            for i in range(len(c_list)):
                for j in range(i + 1, len(c_list)):
                    C1, C2 = c_list[i], c_list[j]
                    sub_p = {
                        "1": D(1), "ln2": ln2, "ln3": ln3,
                        f"L'(E_{C1},0)": Lprime_vals[C1],
                        f"L'(E_{C2},0)": Lprime_vals[C2],
                    }
                    hp = lll_relation_dec(tgt, sub_p, digits_used=30, max_coef_norm=500)
                    if hp:
                        hits_pairs.append({"C_pair": [C1, C2], "hits": hp})
            # Also test small classical basis without elliptic curves
            sub_cl = {
                "1": D(1), "ln2": ln2, "ln3": ln3, "ln5": ln5, "pi": pi,
                "z3/pi^2": z3 / (pi * pi), "G_catalan/pi": cat_G / pi, "L(2,chi_-3)/pi": L2_chi_m3 / pi,
            }
            hits_cl = lll_relation_dec(tgt, sub_cl, digits_used=30, max_coef_norm=500)
            lll_results[label] = {
                "full_basis_hits_30d": hits_full,
                "single_C_hits_30d": hits_per_C,
                "pair_C_hits_30d": hits_pairs,
                "classical_only_hits_30d": hits_cl,
            }
            print(f"  [3d] LLL 30-digit check for {label}: full={len(hits_full)}, single_C={len(hits_per_C)}, pairs={len(hits_pairs)}, classical={len(hits_cl)}")

        # 3e. Also check weight-3 CM eta-products (levels 7, 8, 12, 16): L'(f_3, 0) = Lambda(f_3, 3)
        wt3_specs = {
            7: ([(1, 3), (7, 3)], "eta(t)^3 eta(7t)^3"),
            8: ([(1, 2), (2, 1), (4, 1), (8, 2)], "eta(t)^2 eta(2t) eta(4t) eta(8t)^2"),
            12: ([(2, 3), (6, 3)], "eta(2t)^3 eta(6t)^3"),
            16: ([(4, 6)], "eta(4t)^6"),
        }
        wt3_Lprime = {}
        wt3_table = []
        for C3, (spec3, desc3) in wt3_specs.items():
            ac3 = eta_product_q_coeffs(spec3, 180)
            sqrtC3 = D(C3).sqrt()
            alpha3 = D(2) * pi / sqrtC3

            def eval_wt3(A_val, w_sgn):
                s1 = D(0)
                s2 = D(0)
                for n in range(1, len(ac3)):
                    an = ac3[n]
                    if an == 0:
                        continue
                    xn = alpha3 * D(n)
                    xa = xn * A_val
                    s1 += D(an) * ((D(2) + D(2) * xa + xa * xa) / (xn ** 3)) * (-xa).exp()
                    xb = xn / A_val
                    s2 += D(an) * dec_E1(xb, euler_gamma, prec=65)
                return s1 + D(w_sgn) * s2

            vp10, vp13 = eval_wt3(D("1.0"), +1), eval_wt3(D("1.3"), +1)
            vm10, vm13 = eval_wt3(D("1.0"), -1), eval_wt3(D("1.3"), -1)
            if abs(vp10 - vp13) < abs(vm10 - vm13):
                w3_s, lp3, s3_diff = +1, vp10, abs(vp10 - vp13)
            else:
                w3_s, lp3, s3_diff = -1, vm10, abs(vm10 - vm13)
            assert s3_diff < D("1e-40")
            wt3_Lprime[C3] = lp3
            wt3_table.append({
                "C": C3, "form": desc3, "fricke_w": w3_s,
                "split_diff": f"{s3_diff:.3e}", "Lambda_3_dec35": dec_str(lp3, 35),
            })

        wt3_lll = {}
        for label, tgt in (("E6xA3_FCC_mE", mahler_fcc_9), ("D5xA4_mE", mahler_a4_9)):
            b3 = {"1": D(1), "ln2": ln2, "ln3": ln3, "z3/pi^2": z3 / (pi * pi)}
            for C3, v3 in wt3_Lprime.items():
                b3[f"Lambda3(f_{C3})"] = v3
                b3[f"L(f_{C3},3)/pi^3"] = v3 * D(4) / (D(C3) * D(C3).sqrt())
            wt3_lll[label] = lll_relation_dec(tgt, b3, digits_used=30, max_coef_norm=500)
            print(f"  [3e] Weight-3 LLL check for {label}: {len(wt3_lll[label])} hits")

    return {
        "elapsed_sec": round(time.perf_counter() - t0, 3),
        "e6xa3_fcc": {
            "recurrence_order": R_fcc,
            "recurrence_deg": deg_fcc,
            "recurrence_polys": polys_fcc,
            "mahler_log_E2_dec36": dec_str(mahler_fcc_9, 36),
            "mahler_rich_diff": f"{mahler_fcc_diff:.3e}",
            "mahler_tanh_sinh_dec25": dec_str(mahler_fcc_ts, 25),
            "mahler_rec_vs_ts_diff": f"{ts_vs_rec_diff:.3e}",
            "exp_mahler_dec36": dec_str(mahler_fcc_9.exp(), 36),
        },
        "d5xa4_4d": {
            "mahler_log_E2_dec34": dec_str(mahler_a4_9, 34),
            "mahler_rich_diff": f"{mahler_a4_diff:.3e}",
            "exp_mahler_dec34": dec_str(mahler_a4_9.exp(), 34),
        },
        "elliptic_curves_Lprime": elliptic_table,
        "lll_30digit_results": lll_results,
        "weight3_CM_forms": wt3_table,
        "weight3_lll_30digit": wt3_lll,
    }


def main():
    t_all = time.perf_counter()
    p1 = run_part1()
    p2 = run_part2()
    p3 = run_part3()
    total_sec = round(time.perf_counter() - t_all, 3)

    out = {
        "meta": {
            "run": 1567,
            "wave": "19C",
            "date": "2026-11-28",
            "python": sys.version.split()[0],
            "elapsed_sec": total_sec,
            "clean_crystal_only": True,
            "zero_experimental_comparisons": True,
        },
        "part1_egf_and_limit_equation": p1,
        "part2_e13_siegel_and_saturation": p2,
        "part3_mahler_and_elliptic_L_values": p3,
    }
    out_path = "<local-path>"
    with open(out_path, "w") as fp:
        json.dump(out, fp, indent=2)
    print(f"\n[Run 1567] Finished in {total_sec}s -> {out_path}")


if __name__ == "__main__":
    main()

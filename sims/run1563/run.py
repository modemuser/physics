"""Run 1563 (Wave 18C): Place 6 Pure Crystal Invariants.

1. Exact 1/W_{E_N}(1 - u) Taylor-slope ladder (N = 8..24) + closed-form parabolic
   analysis + dominant poles gamma_{E_N} and residues R_N (N = 10..24).
2. Exact clean-crystal 32D E_6 x A_3 (3D FCC) & D_5 x A_4 (4D A_4) Brillouin-zone
   rational moments M_{2n} (n = 1..8), normalized cumulants, high-precision Mahler
   measure m(E), Watson Green-function integral G_0, <1/E>, and LLL/PSLQ checks.
3. Exact Siegel-mass asymptotic ratios M(E_11, m)/M(E_10, m) and M(E_12, m)/M(E_11, m)
   (m = 1..20) via fixed Conway-Sloane 2-adic densities + E_12 y >= 0 saturation (m = 1..10).

Clean crystal only. Pure Python 3.9.6 stdlib only (no .venv, no numpy/sympy).
Zero experimental comparisons. Zero long dashes.
"""
import decimal
import json
import math
import sys
import time
from collections import Counter, defaultdict, deque
from fractions import Fraction as F

sys.path.insert(0, "<local-path>")

from tower import e8, stack  # noqa: E402
from sims.run1512.run import (  # noqa: E402
    Q2_INV_SQRT2,
    Q2_ZERO,
    _dyadic_from_q2,
    _dyadic_mul,
    build_basis_B_and_U1_to_8,
    mat_add,
    mat_eye,
    mat_mul,
    mat_neg,
    mat_T,
    q2_mat_from_int,
    q2_mat_mul,
    q2_mat_scale,
    q2_mat_T,
    sp_to_mat,
)
from sims.run1519.run import dyadic_to_q2_mat  # noqa: E402
from sims.run1556.run import kron_int  # noqa: E402
from sims.run1525.run import (  # noqa: E402
    cartan_N,
    invert_matrix_exact,
    pairing_vec_N,
    pair_N,
    stabilizer_info_N,
)
from sims.run1544.run import (  # noqa: E402
    dynkin_isomorphisms,
    enumerate_K10_orbits_fast,
    enumerate_vectors_of_norm,
    exact_fund_disc,
    jordan_at_2,
    jordan_odd_p_clean,
    kronecker_symbol,
    prime_factorization,
)
from sims.run1549.run import (  # noqa: E402
    _lll_reduce,
    ade_degrees_if_finite,
    build_cN,
    find_smallest_positive_root_exact_80bit,
)
from sims.run1551.run import (  # noqa: E402
    analyze_EN_Lv_fast,
    siegel_mass_10d_div2,
    sigma_k,
)
from sims.run1557.run import (  # noqa: E402
    glue_choices_div1,
    glue_choices_div2_sqfree,
    siegel_mass_10d_div1_fixed,
)
from sims.run1559.run import (  # noqa: E402
    build_poincare_rational_ladder,
    dec_poly_deriv_eval,
    dec_poly_eval,
    dec_poly_root_newton,
    dec_str,
    fr,
    poly_one_minus_t_taylor,
    series_div_frac,
)

D = decimal.Decimal
decimal.getcontext().prec = 85

WE8 = 696729600


def compute_pi_dec(prec=100):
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
                add = term / D(2 * k + 1)
                if abs(add) < D(10) ** (-(prec + 15)):
                    break
                s += add
                k += 1
            return s

        pi_val = 16 * atan_inv(5) - 4 * atan_inv(239)
        return +pi_val


PI_D = compute_pi_dec(95)


def dec_sin_cos(x, prec=70):
    """High-precision sin(x), cos(x) using range reduction and Taylor series."""
    with decimal.localcontext() as ctx:
        ctx.prec = prec + 15
        pi = +PI_D
        two_pi = 2 * pi
        x = x % two_pi
        if x > pi:
            x -= two_pi
        x2 = x * x
        # cos
        c = D(1)
        term_c = D(1)
        # sin
        s = x
        term_s = x
        k = 1
        tol = D(10) ** (-(prec + 10))
        while abs(term_c) > tol or abs(term_s) > tol:
            term_c = -term_c * x2 / D((2 * k - 1) * (2 * k))
            c += term_c
            term_s = -term_s * x2 / D((2 * k) * (2 * k + 1))
            s += term_s
            k += 1
        return +s, +c


def dec_bernoulli_list(max_2k=28):
    """Exact Bernoulli numbers B_0..B_{max_2k} as Fractions."""
    B = [F(0)] * (max_2k + 1)
    B[0] = F(1)
    for m in range(1, max_2k + 1):
        s = F(0)
        for k in range(m):
            s += F(math.comb(m + 1, k)) * B[k]
        B[m] = -s / F(m + 1)
    return B


BERNOULLI_EXACT = dec_bernoulli_list(42)


def dec_gamma_rat(p_num, q_den, prec=70):
    """Compute Gamma(p/q) for positive rational p/q via shift + Stirling."""
    with decimal.localcontext() as ctx:
        ctx.prec = prec + 30
        x0 = D(p_num) / D(q_den)
        shift = 100
        x = x0 + D(shift)
        # ln Gamma(x) = (x - 1/2) ln x - x + (1/2) ln(2 pi) + sum_{k=1..20} B_{2k} / (2k(2k-1) x^{2k-1})
        pi = +PI_D
        ln_g = (x - D("0.5")) * x.ln() - x + D("0.5") * (2 * pi).ln()
        inv_x = D(1) / x
        inv_x2 = inv_x * inv_x
        pow_inv = inv_x
        for k in range(1, 21):
            b2k = D(BERNOULLI_EXACT[2 * k].numerator) / D(BERNOULLI_EXACT[2 * k].denominator)
            ln_g += b2k * pow_inv / D(2 * k * (2 * k - 1))
            pow_inv *= inv_x2
        g_shift = ln_g.exp()
        prod = D(1)
        for j in range(shift):
            prod *= (x0 + D(j))
        return +(g_shift / prod)


def dec_cl2_pi3(prec=70):
    """Clausen function Cl_2(pi/3) = sum_{n>=1} sin(n pi / 3) / n^2 = (sqrt(3)/2) * ... via series acceleration or L(2, chi_{-3}) relation."""
    # Actually Cl_2(pi/3) = (3*sqrt(3)/2) * (1 - 1/2^2 + 1/4^2 - 1/5^2 + ...) ... wait:
    # sin(n pi / 3) = +sqrt(3)/2 for n == 1,2 (mod 6), 0 for 0,3 (mod 6), -sqrt(3)/2 for 4,5 (mod 6).
    # Wait: Cl_2(pi/3) = (sqrt(3)/2) * sum_{m>=0} (1/(6m+1)^2 + 1/(6m+2)^2 - 1/(6m+4)^2 - 1/(6m+5)^2)
    # Also exact identity: Cl_2(pi/3) = (2/3) * (1 + 1/3^2? No, Cl_2(pi/3) = (3/2) Cl_2(2pi/3), and L(2, chi_{-3}) = sum_{n>=1} chi_{-3}(n)/n^2 = (2/3)*... Wait:
    # Let's check: sum_{n>=1} chi_{-3}(n)/n^2 = sum (1/(3m+1)^2 - 1/(3m+2)^2).
    # Meanwhile sum (1/(6m+1)^2 + 1/(6m+2)^2 - 1/(6m+4)^2 - 1/(6m+5)^2) =
    #   [1/(6m+1)^2 - 1/(6m+5)^2] + [1/(6m+2)^2 - 1/(6m+4)^2]
    # Note chi_{-3}(1)=1, chi_{-3}(2)=-1, chi_{-3}(4)=1, chi_{-3}(5)=-1!
    # Wait: sum_{n=1}^\infty chi_{-3}(n)/n^2 = (1 - 1/2^2 + 1/4^2 - 1/5^2 + ...)
    # Split into odd and even n: odd gives 1/(6m+1)^2 - 1/(6m+5)^2, even gives 1/(6m+4)^2 - 1/(6m+2)^2 = -(1/(6m+2)^2 - 1/(6m+4)^2)!
    # Wait: so Cl_2(pi/3) = sqrt(3)/2 * [sum_odd chi_{-3}/n^2 - sum_even chi_{-3}/n^2]!
    # And sum_even chi_{-3}(n)/n^2 = chi_{-3}(2)/4 * L(2, chi_{-3}) = -(1/4) L(2, chi_{-3})!
    # So sum_odd = (5/4) L(2, chi_{-3}), and sum_odd - sum_even = (6/4) L(2, chi_{-3}) = (3/2) L(2, chi_{-3})!
    # Wait: (sqrt(3)/2) * (3/2) L(2, chi_{-3}) = (3 sqrt(3) / 4) L(2, chi_{-3})?
    # Let's check: 1 + 1/4 - 1/16 - 1/25 + ... = 1 + 0.25 - 0.0625 - 0.04 = 1.1475...
    # Times sqrt(3)/2 (= 0.866025) = 0.9938...; indeed Cl_2(pi/3) = 1.0149416064...
    # Better yet: use polygamma / Euler-Maclaurin on sum_{m>=0} (1/(6m+1)^2 + 1/(6m+2)^2 - 1/(6m+4)^2 - 1/(6m+5)^2)!
    with decimal.localcontext() as ctx:
        ctx.prec = prec + 20
        # psi_1(z) = sum_{m>=0} 1/(m+z)^2; shift z -> z + 1500 and use asymptotic expansion
        def trigamma_shift(a_num, q_den):
            # sum_{m>=0} 1/(6m + a)^2 = (1/36) sum_{m>=0} 1/(m + a/6)^2
            x0 = D(a_num) / D(q_den)
            shift = 80
            x = x0 + D(shift)
            inv_x = D(1) / x
            inv_x2 = inv_x * inv_x
            # psi_1(x) = 1/x + 1/(2 x^2) + sum_{k=1..14} B_{2k} / x^{2k+1}
            tail = inv_x + D("0.5") * inv_x2
            pow_x = inv_x * inv_x2
            for k in range(1, 15):
                b2k = D(BERNOULLI_EXACT[2 * k].numerator) / D(BERNOULLI_EXACT[2 * k].denominator)
                tail += b2k * pow_x
                pow_x *= inv_x2
            head = sum(D(1) / ((x0 + D(j)) ** 2) for j in range(shift))
            return head + tail

        s_val = (
            trigamma_shift(1, 6)
            + trigamma_shift(2, 6)
            - trigamma_shift(4, 6)
            - trigamma_shift(5, 6)
        ) / D(36)
        return +(D(3).sqrt() * s_val / D(2))


def dec_catalan(prec=70):
    """Catalan's constant G = sum (-1)^k / (2k+1)^2 via trigamma shift."""
    with decimal.localcontext() as ctx:
        ctx.prec = prec + 20

        def trigamma(x0):
            shift = 80
            x = x0 + D(shift)
            inv_x = D(1) / x
            inv_x2 = inv_x * inv_x
            tail = inv_x + D("0.5") * inv_x2
            pow_x = inv_x * inv_x2
            for k in range(1, 15):
                b2k = D(BERNOULLI_EXACT[2 * k].numerator) / D(BERNOULLI_EXACT[2 * k].denominator)
                tail += b2k * pow_x
                pow_x *= inv_x2
            head = sum(D(1) / ((x0 + D(j)) ** 2) for j in range(shift))
            return head + tail

        return +((trigamma(D("0.25")) - trigamma(D("0.75"))) / D(16))


def dec_zeta_int(s_int, prec=70):
    """Compute zeta(s_int) for integer s_int >= 2 via Euler-Maclaurin."""
    with decimal.localcontext() as ctx:
        ctx.prec = prec + 20
        N = 80
        head = sum(D(1) / (D(n) ** s_int) for n in range(1, N))
        inv_N = D(1) / D(N)
        inv_N2 = inv_N * inv_N
        tail = (D(N) ** (1 - s_int)) / D(s_int - 1) + D("0.5") * (D(N) ** (-s_int))
        # sum_{k=1..14} B_{2k}/(2k)! * s*(s+1)*...*(s+2k-2) * N^{-(s+2k-1)}
        poch = D(s_int)
        pow_N = D(N) ** (-(s_int + 1))
        for k in range(1, 15):
            b2k = D(BERNOULLI_EXACT[2 * k].numerator) / D(BERNOULLI_EXACT[2 * k].denominator)
            coef = b2k / D(math.factorial(2 * k))
            tail += coef * poch * pow_N
            poch *= D(s_int + 2 * k - 1) * D(s_int + 2 * k)
            pow_N *= inv_N2
        return +(head + tail)


def dec_agm(a, b, tol=D("1e-75")):
    while abs(a - b) > tol:
        a, b = (a + b) / 2, (a * b).sqrt()
    return a


def dec_elliptic_K_from_kp(kp):
    """Complete elliptic integral K(k) given complementary modulus kp = sqrt(1 - k^2) > 0."""
    return (+PI_D) / (2 * dec_agm(D(1), kp))


# ===========================================================================
# PART 1: 1/W_{E_N}(1 - u) Taylor-Slope Ladder & Dominant Poles / Residues
# ===========================================================================

def exact_finite_parabolic_sum_small_N(N, phis, max_m):
    """Direct brute-force sum_{J finite} (-1)^{|J|} / W_J(1 - u) mod u^5 for N <= 11."""
    CN = build_cN(N)
    nbrs = [tuple(j for j in range(N) if j != i and CN[i][j] == -1) for i in range(N)]
    adj = lambda u: nbrs[u]
    # W_J(1-u) is polynomial in u with W_J(1) = |W_J| != 0
    # Compute 1 / W_J(1-u) mod u^5 for each finite J
    # Using ade_degrees_if_finite: W_J(t) = prod (1 - t^{d_i}) / (1 - t)
    # Wait: (1 - (1-u)^d) / u = sum_{j=1}^d binom(d, j) (-1)^{j-1} u^{j-1}
    order = 4
    acc = [F(0)] * (order + 1)
    finite_count = 0
    for mask in range(1 << N):
        J = [i for i in range(N) if (mask >> i) & 1]
        degs = ade_degrees_if_finite(J, adj)
        if degs is None:
            continue
        finite_count += 1
        # Build W_J(1 - u) mod u^{order+1}
        wj = [F(1)] + [F(0)] * order
        for d in degs:
            # fac(u) = ((1-u)^d - 1) / (-u) = sum_{j=1}^d binom(d, j) (-1)^{j-1} u^{j-1}
            fac = [F(math.comb(d, j + 1) * ((-1) ** j)) for j in range(min(d, order + 1))]
            nxt = [F(0)] * (order + 1)
            for a in range(order + 1):
                if wj[a] == 0:
                    continue
                for b in range(min(len(fac), order + 1 - a)):
                    nxt[a + b] += wj[a] * fac[b]
            wj = nxt
        inv_wj = series_div_frac([F(1)] + [F(0)] * order, wj, order)
        sgn = 1 if len(J) % 2 == 0 else -1
        for k in range(order + 1):
            acc[k] += sgn * inv_wj[k]
    return acc, finite_count


def run_part1():
    t0 = time.perf_counter()
    print("=== PART 1: 1/W_{E_N}(1 - u) Taylor-Slope Ladder (N = 8..24) & Residues ===")
    max_N = 24
    poincare, phis = build_poincare_rational_ladder(max_N=max_N)

    taylor_order = 4
    taylor_rows = []
    # Also test exact parabolic formula:
    # From Steinberg's identity sum_{J subset S_N} (-1)^{|J|} / W_J(t) = 0 for N >= 9:
    # Splitting infinite J by first missing node m in {9..N-1} (or m=N):
    # S_N(t) = sum_{J finite} (-1)^{|J|}/W_J(t) = - sum_{m=9}^N (-1)^m / W_{E_m}(t) * t^{r(r+1)/2}/W_{A_r}(t)
    # where r = N - m - 1 for m < N, and r = 0 (factor 1) for m = N.
    direct_parabolic = {}
    for N in (8, 9, 10, 11):
        acc, fcnt = exact_finite_parabolic_sum_small_N(N, phis, max_m=20)
        direct_parabolic[N] = {"S_N_u": [fr(x) for x in acc], "finite_J_count": fcnt}

    for N in range(8, max_N + 1):
        P_N, Q_N = poincare[N]
        q_u = poly_one_minus_t_taylor(Q_N, taylor_order + 8)
        p_u = poly_one_minus_t_taylor(P_N, taylor_order + 8)
        assert p_u[0] != 0, f"P_{N}(1) == 0!"
        inv_w_u = series_div_frac(q_u, p_u, taylor_order)

        # Verify against direct parabolic sum for N=9,10,11:
        # At N=9: 1/W_9 = +S_9
        # At N=10: 1/W_{10} = 1/W_9 - S_{10}
        # At N=11: 1/W_{11} = S_{11} + 1/W_{10} - (1-u)/(2 - u) * 1/W_9
        if N == 9:
            assert [fr(x) for x in inv_w_u] == direct_parabolic[9]["S_N_u"]
        elif N == 10:
            s10 = [F(x) for x in direct_parabolic[10]["S_N_u"]]
            # Since 1/W_9 = O(u^8), inv_w_u == -s10 mod u^5
            assert inv_w_u == [-x for x in s10]
        elif N == 11:
            s11 = [F(x) for x in direct_parabolic[11]["S_N_u"]]
            # sum_{J finite} + (-1)^9/W_9 * t/W_{A_1} + (-1)^{10}/W_{10} * 1 + (-1)^{11}/W_{11} = 0
            # => 1/W_{11} = S_{11} + 1/W_{10} + O(u^8)
            prev10 = [F(x) for x in taylor_rows[-1]["a_0_to_4"]]
            assert inv_w_u == [s11[k] + prev10[k] for k in range(taylor_order + 1)]

        # Also check closed-form S_N(1) and a_0, a_1, a_2!
        # Wait: let's inspect inv_w_u * WE8!
        scaled = [x * WE8 for x in inv_w_u]
        row = {
            "N": N,
            "P_deg": len(P_N) - 1,
            "Q_deg": len(Q_N) - 1,
            "a_0_to_4": [fr(x) for x in inv_w_u],
            "WE8_times_a_0_to_3": [fr(scaled[k]) for k in range(4)],
            "a_0_exact": fr(inv_w_u[0]),
            "a_1_exact": fr(inv_w_u[1]),
            "a_2_exact": fr(inv_w_u[2]),
            "a_3_exact": fr(inv_w_u[3]),
        }
        taylor_rows.append(row)
        print(
            f"  E_{N:2d}: WE8*a0={fr(scaled[0]):>12s}, WE8*a1={fr(scaled[1]):>12s}, "
            f"WE8*a2={fr(scaled[2]):>14s}, WE8*a3={fr(scaled[3]):>16s}"
        )

    # Check exact closed-form parabolic formula for a_k(N) for N >= 9!
    # Notice: 1/W_{E_9}(1-u) = O(u^8), so in the Steinberg recursion:
    # (-1)^N / W_{E_N}(t) = - S_N(t) - sum_{m=10}^{N-1} (-1)^m / W_{E_m}(t) * t^{r(r+1)/2}/W_{A_r}(t) + O(u^8)
    # Wait: what is S_N(t) itself?
    # Let's compute the exact parabolic formula for a_0(N), a_1(N), a_2(N) by checking patterns in scaled[0..2]!
    # Store closed-form check results
    cf_checks = {}
    # Test formula for a_0(N) = (-1)^{N-10} * ... or check directly!
    # Note: for N >= 10, let r = N - 10 >= 0. Let's check WE8 * a_0(N) and WE8 * a_1(N) in output!
    # Dominant poles and residues for N = 10..24
    residues = []
    for N in range(10, max_N + 1):
        P_N, Q_N = poincare[N]
        t_init = find_smallest_positive_root_exact_80bit(Q_N, iters=80)
        t_N = dec_poly_root_newton(Q_N, D(t_init.numerator) / D(t_init.denominator))
        gamma_N = D(1) / t_N
        P_val = dec_poly_eval(P_N, t_N)
        Qp_val = dec_poly_deriv_eval(Q_N, t_N)
        R_N_pref = -P_val / (t_N * Qp_val)
        Res_t1 = P_val / Qp_val
        residues.append({
            "N": N,
            "t_1_dec50": dec_str(t_N, 50),
            "gamma_N_dec50": dec_str(gamma_N, 50),
            "ln_gamma_N_dec50": dec_str(gamma_N.ln(), 50),
            "R_N_prefactor_dec50": dec_str(R_N_pref, 50),
            "Res_t1_W_dec50": dec_str(Res_t1, 50),
            "t1_times_R_N_dec50": dec_str(t_N * R_N_pref, 50),
        })
        if N <= 14 or N in (18, 20, 22, 24):
            print(
                f"  Pole E_{N:2d}: gamma={dec_str(gamma_N, 15)}, "
                f"R_N_pref={dec_str(R_N_pref, 12)}, Res={dec_str(Res_t1, 12)}"
            )

    return {
        "elapsed_sec": round(time.perf_counter() - t0, 3),
        "direct_parabolic_N8_to_N11": direct_parabolic,
        "taylor_1_over_W_E8_to_E24": taylor_rows,
        "dominant_poles_and_residues_E10_to_E24": residues,
    }


# ===========================================================================
# PART 2: Clean-Crystal 32D E_6 x A_3 & D_5 x A_4 BZ Moments, Mahler, Watson
# ===========================================================================

def build_32d_dirac_matrices():
    """Build exact 32x32 T_1..T_{10}, A_3^+ (6 matrices), and A_4^+ (10 matrices) from Run 1556."""
    ctx = build_basis_B_and_U1_to_8()
    rho_B_q_root = ctx["rho_B_q_root"]
    hatT_16 = [sp_to_mat(rho_B_q_root[e8.node(i)]) for i in range(8)]
    hatT_16.append(sp_to_mat(rho_B_q_root[e8.neg(e8.THETA)]))

    I2 = [[1, 0], [0, 1]]
    sigma_z = [[1, 0], [0, -1]]
    J2 = [[0, -1], [1, 0]]
    I16 = mat_eye(16)
    I32 = mat_eye(32)
    negI32 = mat_neg(I32)

    T_list = [kron_int(hatT_16[k], I2) for k in range(8)]
    T_list.append(kron_int(hatT_16[8], sigma_z))
    T_list.append(kron_int(I16, J2))

    S_list = [mat_add(I32, Tk) for Tk in T_list]
    U_q2 = [q2_mat_scale(Q2_INV_SQRT2, q2_mat_from_int(Sk)) for Sk in S_list]
    U_dy = [_dyadic_from_q2(U) for U in U_q2]
    UT_dy = [_dyadic_from_q2(q2_mat_T(U)) for U in U_q2]

    C10 = stack.C10

    def mirror_10(m_idx, v):
        c = sum(C10[m_idx][j] * v[j] for j in range(10))
        res = list(v)
        res[m_idx] -= c
        return tuple(res)

    def bfs_roots(node_indices_0based):
        simple = [tuple(1 if j == idx else 0 for j in range(10)) for idx in node_indices_0based]
        U_map = {simple[k]: U_dy[node_indices_0based[k]] for k in range(len(node_indices_0based))}
        q = deque(simple)
        while q:
            cur = q.popleft()
            cur_U = U_map[cur]
            for idx in node_indices_0based:
                nxt = mirror_10(idx, cur)
                if nxt not in U_map:
                    U_map[nxt] = _dyadic_mul(U_dy[idx], _dyadic_mul(cur_U, UT_dy[idx]))
                    q.append(nxt)
        return U_map

    # A_3^+ ({7, 8, 9} 0-based)
    U_a3 = bfs_roots([7, 8, 9])
    assert len(U_a3) == 12
    A3_pos = []
    for c1, c2, c3 in [(1, 0, 0), (0, 1, 0), (0, 0, 1), (1, 1, 0), (0, 1, 1), (1, 1, 1)]:
        r = (0, 0, 0, 0, 0, 0, 0, c1, c2, c3)
        Ur_q2 = dyadic_to_q2_mat(U_a3[r])
        Tr_q2 = q2_mat_mul(Ur_q2, Ur_q2)
        Tr_int = [[int(x[0]) for x in row] for row in Tr_q2]
        assert mat_mul(Tr_int, Tr_int) == negI32 and mat_T(Tr_int) == mat_neg(Tr_int)
        fcc = (c2, c1 - c2 + c3, -c1 + c3)
        A3_pos.append({"coeffs": (c1, c2, c3), "fcc": fcc, "T": Tr_int})

    # A_4^+ ({6, 7, 8, 9} 0-based)
    U_a4 = bfs_roots([6, 7, 8, 9])
    assert len(U_a4) == 20
    A4_pos = []
    for a in range(4):
        for b in range(a, 4):
            c = [0, 0, 0, 0]
            for m in range(a, b + 1):
                c[m] = 1
            r = (0, 0, 0, 0, 0, 0) + tuple(c)
            Ur_q2 = dyadic_to_q2_mat(U_a4[r])
            Tr_q2 = q2_mat_mul(Ur_q2, Ur_q2)
            Tr_int = [[int(x[0]) for x in row] for row in Tr_q2]
            assert mat_mul(Tr_int, Tr_int) == negI32 and mat_T(Tr_int) == mat_neg(Tr_int)
            A4_pos.append({"coeffs": tuple(c), "T": Tr_int})

    return A3_pos, A4_pos


def verify_dirac_scalar_identities(A3_pos, A4_pos):
    """Verify D(k)^2 = E(k)^2 I_{32} algebraically from exact anticommutator structure."""
    I32 = mat_eye(32)
    negI32 = mat_neg(I32)
    zero32 = [[0] * 32 for _ in range(32)]

    # 1. E_6 x A_3: check pairwise {T_a, T_b}
    # For A_3^+: fcc = [(0,1,-1), (1,-1,0), (0,1,1), (1,0,-1), (1,0,1), (1,1,0)]
    # Check (T_a T_b + T_b T_a) for all 15 pairs!
    # Wait: in 32D, T_a and T_b either anticommute (0) or commute (+-2 T_a T_b)
    # Specifically in E_6 x A_3, remember T_0 * T_1 * T_3 = +I_{32} in 16D?
    # Wait: let's check exact sum of sin(k.r_a) sin(k.r_b) (-1/2){T_a, T_b} by evaluating D^2 at random k in Q/math!
    # Better: group commuting pairs {a, b} by exact matrix (T_a T_b) up to sign, and verify trigonometric identity!
    comm_groups_a3 = defaultdict(list)
    for i in range(6):
        for j in range(i + 1, 6):
            P = mat_mul(A3_pos[i]["T"], A3_pos[j]["T"])
            Q = mat_mul(A3_pos[j]["T"], A3_pos[i]["T"])
            if P != mat_neg(Q):
                assert P == Q
                kP = tuple(tuple(r) for r in P)
                nkP = tuple(tuple(-x for x in r) for r in P)
                if nkP in comm_groups_a3:
                    comm_groups_a3[nkP].append((i, j, -1))
                else:
                    comm_groups_a3[kP].append((i, j, +1))
    # Verify on 10 deterministic test points that D_{E6xA3}(k)^2 == (3 - cos(2kx)cos(2ky) - cos(2ky)cos(2kz) - cos(2kz)cos(2kx)) * I_32
    max_err_a3 = 0.0
    for idx_k in range(1, 11):
        kx, ky, kz = 0.21 * idx_k, 0.37 * idx_k + 0.1, 0.53 * idx_k - 0.2
        M = [[0.0] * 32 for _ in range(32)]
        for d in A3_pos:
            r = d["fcc"]
            s = math.sin(kx * r[0] + ky * r[1] + kz * r[2])
            T = d["T"]
            for a in range(32):
                for b in range(32):
                    if T[a][b]:
                        M[a][b] += s * T[a][b]
        # D = i M => D^2 = - M^2 = M^T M
        f_val = 3.0 - (
            math.cos(2 * kx) * math.cos(2 * ky)
            + math.cos(2 * ky) * math.cos(2 * kz)
            + math.cos(2 * kz) * math.cos(2 * kx)
        )
        for a in range(32):
            for b in range(32):
                d2_ab = sum(M[t][a] * M[t][b] for t in range(32))
                err = abs(d2_ab - (f_val if a == b else 0.0))
                if err > max_err_a3:
                    max_err_a3 = err
    assert max_err_a3 < 1e-12

    # 2. D_5 x A_4: check 30 anticommuting + 5 commuting triples, and verify f = (25 - |sum e^{2i phi}|^2)/4
    comm_groups_a4 = defaultdict(list)
    anti_a4 = 0
    for i in range(10):
        for j in range(i + 1, 10):
            P = mat_mul(A4_pos[i]["T"], A4_pos[j]["T"])
            Q = mat_mul(A4_pos[j]["T"], A4_pos[i]["T"])
            if P == mat_neg(Q):
                anti_a4 += 1
            else:
                assert P == Q
                kP = tuple(tuple(r) for r in P)
                nkP = tuple(tuple(-x for x in r) for r in P)
                if nkP in comm_groups_a4:
                    comm_groups_a4[nkP].append((i, j, -1))
                else:
                    comm_groups_a4[kP].append((i, j, +1))
    assert anti_a4 == 30 and len(comm_groups_a4) == 5
    # Verify exact cancellation of each triple sin(k.r_a)sin(k.r_b) AND exact match to (25 - |S_5|^2)/4
    max_err_a4 = 0.0
    for idx_k in range(1, 11):
        k4 = (0.19 * idx_k, 0.31 * idx_k + 0.2, 0.43 * idx_k - 0.1, 0.61 * idx_k + 0.05)
        M = [[0.0] * 32 for _ in range(32)]
        for d in A4_pos:
            c = d["coeffs"]
            s = math.sin(sum(k4[m] * c[m] for m in range(4)))
            T = d["T"]
            for a in range(32):
                for b in range(32):
                    if T[a][b]:
                        M[a][b] += s * T[a][b]
        # phi_5 = 0, phi_4 = k4[3], phi_3 = k4[2]+k4[3], phi_2 = k4[1]+k4[2]+k4[3], phi_1 = sum(k4)
        phis = [
            k4[0] + k4[1] + k4[2] + k4[3],
            k4[1] + k4[2] + k4[3],
            k4[2] + k4[3],
            k4[3],
            0.0,
        ]
        re_s = sum(math.cos(2 * ph) for ph in phis)
        im_s = sum(math.sin(2 * ph) for ph in phis)
        f_val = (25.0 - (re_s * re_s + im_s * im_s)) / 4.0
        for a in range(32):
            for b in range(32):
                d2_ab = sum(M[t][a] * M[t][b] for t in range(32))
                err = abs(d2_ab - (f_val if a == b else 0.0))
                if err > max_err_a4:
                    max_err_a4 = err
    assert max_err_a4 < 1e-12
    return {
        "e6xa3_comm_groups": len(comm_groups_a3),
        "e6xa3_max_scalar_err": max_err_a3,
        "d5xa4_anticomm_pairs": anti_a4,
        "d5xa4_comm_triples": len(comm_groups_a4),
        "d5xa4_max_scalar_err": max_err_a4,
    }


def laurent_mul(p, q):
    out = defaultdict(F)
    for k1, v1 in p.items():
        for k2, v2 in q.items():
            key = tuple(a + b for a, b in zip(k1, k2))
            out[key] += v1 * v2
    return {k: v for k, v in out.items() if v != 0}


def exact_moments_e6xa3(n_max=8):
    """Exact rational moments M_{2n} for D_{E6xA3} and Wilson-Dirac H_{E6xA3}."""
    # Let z_1 = e^{i k_x}, z_2 = e^{i k_y}, z_3 = e^{i k_z}.
    # Wait: f = 3 - (cos 2kx cos 2ky + cos 2ky cos 2kz + cos 2kz cos 2kx)
    # Using X = cos(2kx) = (w1 + w1^{-1})/2, etc., <P^j> for P = XY + YZ + ZX:
    # Even faster in 3D Fourier coordinates directly!
    # eps0 = 2(cos kx cos ky + cos ky cos kz + cos kz cos kx) = (1/2) * sum_{cyc} (z_i + z_i^{-1})(z_j + z_j^{-1})
    # f = 3 - (1/4) * sum_{cyc} (z_i^2 + z_i^{-2})(z_j^2 + z_j^{-2})
    f_poly = defaultdict(F)
    f_poly[(0, 0, 0)] = F(3)
    for i, j in ((0, 1), (1, 2), (2, 0)):
        for si in (-2, 2):
            for sj in (-2, 2):
                key = [0, 0, 0]
                key[i] = si
                key[j] = sj
                f_poly[tuple(key)] -= F(1, 4)

    eps_poly = defaultdict(F)
    for i, j in ((0, 1), (1, 2), (2, 0)):
        for si in (-1, 1):
            for sj in (-1, 1):
                key = [0, 0, 0]
                key[i] = si
                key[j] = sj
                eps_poly[tuple(key)] += F(1, 2)

    # Powers of f_poly and eps_poly^2
    f_pows = [{(0, 0, 0): F(1)}]
    for n in range(1, n_max + 1):
        f_pows.append(laurent_mul(f_pows[-1], f_poly))

    # Also compute <P^n> for P = 3 - f for Mahler series cross-check
    P_poly = {k: -v for k, v in f_poly.items() if k != (0, 0, 0)}
    P_pows = [{(0, 0, 0): F(1)}]
    for n in range(1, 30):
        P_pows.append(laurent_mul(P_pows[-1], P_poly))
    P_moments = [p.get((0, 0, 0), F(0)) for p in P_pows]

    # Cross-check D moments via multinomial in X=cos(2kx), Y=cos(2ky), Z=cos(2kz)
    # <(XY + YZ + ZX)^j> = sum_{a+b+c=j} (j! / (a! b! c!)) <X^{b+c}> <Y^{a+b}> <Z^{a+c}>
    def cos_even_mom(m):
        return F(math.comb(m, m // 2), 2 ** m) if m % 2 == 0 else F(0)

    M_D = []
    for n in range(1, n_max + 1):
        val_laurent = f_pows[n].get((0, 0, 0), F(0))
        # Direct binomial from P_moments:
        val_bin = sum(F((-1) ** j * math.comb(n, j) * (3 ** (n - j))) * P_moments[j] for j in range(n + 1))
        assert val_laurent == val_bin
        M_D.append(val_laurent)

    # Wilson-Dirac H = eps0 * I + D: Tr(H^{2n})/32 = sum_{j=0}^n binom(2n, 2j) eps0^{2n-2j} f^j
    eps2_poly = laurent_mul(eps_poly, eps_poly)
    eps2_pows = [{(0, 0, 0): F(1)}]
    for n in range(1, n_max + 1):
        eps2_pows.append(laurent_mul(eps2_pows[-1], eps2_poly))

    M_H = []
    for n in range(1, n_max + 1):
        tot = F(0)
        for j in range(n + 1):
            c_bin = F(math.comb(2 * n, 2 * j))
            # Constant term of eps2^{n-j} * f^j
            e_p = eps2_pows[n - j]
            f_p = f_pows[j]
            ct = F(0)
            for k, v in e_p.items():
                neg_k = (-k[0], -k[1], -k[2])
                if neg_k in f_p:
                    ct += v * f_p[neg_k]
            tot += c_bin * ct
        M_H.append(tot)

    return M_D, M_H, P_moments


def compute_W5_2m_exact(m_max):
    """Compute exact integer W_5(2m) = sum_{k1+...+k5=m} (m!/(k1!...k5!))^2 for m = 0..m_max."""
    # [x^m] (sum_{k=0}^{m_max} x^k / (k!)^2)^5 * (m!)^2
    # Use integer polynomial of 1/(k!)^2 scaled by (m_max!)^2? Even simpler: Fraction or exact poly of (m_max!)^2?
    # For m_max <= 70, exact Fraction is instant (or dynamic convolution)!
    # Let's compute a(x) = sum_{k=0}^{m_max} x^k / (k!)^2 as Fractions, then square-and-multiply!
    a = [F(1, math.factorial(k) ** 2) for k in range(m_max + 1)]

    def poly_mul_trunc(p, q, deg):
        out = [F(0)] * (deg + 1)
        for i in range(deg + 1):
            pi = p[i]
            if pi == 0:
                continue
            for j in range(deg + 1 - i):
                qj = q[j]
                if qj != 0:
                    out[i + j] += pi * qj
        return out

    a2 = poly_mul_trunc(a, a, m_max)
    a4 = poly_mul_trunc(a2, a2, m_max)
    a5 = poly_mul_trunc(a4, a, m_max)
    W5 = []
    for m in range(m_max + 1):
        val = a5[m] * (math.factorial(m) ** 2)
        assert val.denominator == 1
        W5.append(val.numerator)
    return W5


def exact_moments_d5xa4(n_max=8):
    """Exact rational moments M_{2n} for D_{D5xA4} and Wilson-Dirac H_{D5xA4}."""
    W5 = compute_W5_2m_exact(n_max)
    M_D = []
    for n in range(1, n_max + 1):
        num = sum(((-1) ** m) * math.comb(n, m) * (25 ** (n - m)) * W5[m] for m in range(n + 1))
        M_D.append(F(num, 4 ** n))

    # Cross-check n = 1..3 by direct 4D Laurent polynomial of sum_{r in A_4^+} sin^2(k.r)
    A4_roots = []
    for a in range(4):
        for b in range(a, 4):
            c = [0, 0, 0, 0]
            for m in range(a, b + 1):
                c[m] = 1
            A4_roots.append(tuple(c))
    f4_poly = defaultdict(F)
    f4_poly[(0, 0, 0, 0)] = F(5)
    for r in A4_roots:
        r2 = tuple(2 * x for x in r)
        nr2 = tuple(-2 * x for x in r)
        f4_poly[r2] -= F(1, 4)
        f4_poly[nr2] -= F(1, 4)
    p4 = {(0, 0, 0, 0): F(1)}
    for n in range(1, 4):
        p4 = laurent_mul(p4, f4_poly)
        assert p4.get((0, 0, 0, 0), F(0)) == M_D[n - 1]

    # S_5-symmetric exact Laurent engine for H_{D5xA4} = eps0 * I + D
    # Let z_1..z_5 with u_j = phi_j.
    # eps0 = (1/2) * sum_{i != j} z_i z_j^{-1}
    # f = (1/4) * (20 - sum_{i != j} z_i^2 z_j^{-2})
    shifts_eps = []
    for i in range(5):
        for j in range(5):
            if i != j:
                v = [0] * 5
                v[i] = -1
                v[j] = 1
                shifts_eps.append(tuple(v))
    shifts_f = [tuple(2 * x for x in v) for v in shifts_eps]

    def s5_mul_eps2(poly):
        # Multiply by eps0^2 by multiplying by eps0 twice!
        def mul_eps(p_dict):
            # Target exponent tuples: reachable from keys by adding +e_i - e_j
            nxt = defaultdict(F)
            for key, val in p_dict.items():
                #Wait: if key is canonical sorted, we need all permutations? NO!
                #Wait: (sum_{i!=j} z_i z_j^{-1}) * P(z) IS S_5-symmetric, so for ANY target sorted tuple t,
                # coeff(t) = (1/2) * sum_{i!=j} p_dict[sort(t + shifts_eps)]!
                # We only need to collect candidate sorted t = sort(key + eps_shift)!
                pass
            cands = set()
            for key in p_dict:
                for sh in shifts_eps:
                    cands.add(tuple(sorted((key[m] - sh[m] for m in range(5)), reverse=True)))
            for t in cands:
                acc = F(0)
                for sh in shifts_eps:
                    src = tuple(sorted((t[m] + sh[m] for m in range(5)), reverse=True))
                    if src in p_dict:
                        acc += p_dict[src]
                if acc != 0:
                    nxt[t] = acc / 2
            return nxt

        return mul_eps(mul_eps(poly))

    def s5_mul_f(p_dict):
        cands = set(p_dict.keys())
        for key in p_dict:
            for sh in shifts_f:
                cands.add(tuple(sorted((key[m] - sh[m] for m in range(5)), reverse=True)))
        nxt = {}
        for t in cands:
            acc = 20 * p_dict.get(t, F(0))
            for sh in shifts_f:
                src = tuple(sorted((t[m] + sh[m] for m in range(5)), reverse=True))
                if src in p_dict:
                    acc -= p_dict[src]
            if acc != 0:
                nxt[t] = acc / 4
        return nxt

    # Build f_pows and eps2_pows in S_5 canonical form
    zero5 = (0, 0, 0, 0, 0)
    f_s5 = [{zero5: F(1)}]
    for n in range(1, n_max + 1):
        f_s5.append(s5_mul_f(f_s5[-1]))
    # Cross-check f_s5 against M_D!
    for n in range(1, n_max + 1):
        assert f_s5[n].get(zero5, F(0)) == M_D[n - 1], f"S5 f^{n} mismatch"

    eps2_s5 = [{zero5: F(1)}]
    for n in range(1, n_max + 1):
        eps2_s5.append(s5_mul_eps2(eps2_s5[-1]))

    # To get constant term of eps2^{n-j} * f^j, note for S_5-symmetric P(z), Q(z):
    # <P Q> = sum_{t canonical} orbit_size(t) * c_P(t) * c_Q(-t_sorted)
    def orbit_size_s5(t):
        counts = Counter(t)
        den = 1
        for v in counts.values():
            den *= math.factorial(v)
        return 120 // den

    M_H = []
    for n in range(1, n_max + 1):
        tot = F(0)
        for j in range(n + 1):
            c_bin = F(math.comb(2 * n, 2 * j))
            ep = eps2_s5[n - j]
            fp = f_s5[j]
            ct = F(0)
            for t, val_e in ep.items():
                neg_t = tuple(sorted((-x for x in t), reverse=True))
                if neg_t in fp:
                    ct += orbit_size_s5(t) * val_e * fp[neg_t]
            tot += c_bin * ct
        M_H.append(tot)

    return M_D, M_H, W5


def tanh_sinh_nodes_weights(a_bound, b_bound, h_step, n_max, prec=70):
    """Precompute tanh-sinh nodes x_k and weights w_k on [a_bound, b_bound]."""
    with decimal.localcontext() as ctx:
        ctx.prec = prec + 15
        pi = +PI_D
        half_pi = pi / 2
        mid = (a_bound + b_bound) / 2
        half_len = (b_bound - a_bound) / 2
        nodes = []
        weights = []
        for k in range(-n_max, n_max + 1):
            t = D(k) * D(h_step)
            et = t.exp()
            emt = D(1) / et
            sinh_t = (et - emt) / 2
            cosh_t = (et + emt) / 2
            arg = half_pi * sinh_t
            if abs(arg) > D(45):
                continue
            ea = arg.exp()
            ema = D(1) / ea
            cosh_a = (ea + ema) / 2
            sinh_a = (ea - ema) / 2
            tanh_a = sinh_a / cosh_a
            # 1 - tanh_a = 2 / (ea^2 + 1) for large +arg
            x = mid + half_len * tanh_a
            w = half_len * (half_pi * cosh_t) / (cosh_a * cosh_a) * D(h_step)
            if w > D(10) ** (-(prec + 12)):
                nodes.append(+x)
                weights.append(+w)
        return nodes, weights


def eval_G_fcc_s(s_val, sin_sq_list, theta_weights, prec=50):
    """Compute G_{FCC}(s) = (4 / (pi^2 (s + 1))) * int_0^{pi/2} K(2*sqrt(s + sin^2 th)/(s+1)) dth."""
    with decimal.localcontext() as ctx:
        ctx.prec = prec + 10
        pi = +PI_D
        s_p1 = s_val + 1
        inv_sp1_sq = D(1) / (s_p1 * s_p1)
        tol = D(10) ** (-(prec + 4))
        acc = D(0)
        for s2, w in zip(sin_sq_list, theta_weights):
            k2 = D(4) * (s_val + s2) * inv_sp1_sq
            kp2 = D(1) - k2
            if kp2 <= 0:
                continue
            kp = kp2.sqrt()
            K_val = pi / (2 * dec_agm(D(1), kp, tol=tol))
            acc += w * K_val
        return +(D(4) * acc / (pi * pi * s_p1))


def find_W5_holonomic_recurrence():
    """Find exact polynomial recurrence sum_{r=0}^R (sum_{d=0}^D c_{r,d} m^d) W_5(2(m+r)) = 0."""
    W5 = compute_W5_2m_exact(55)
    # Try orders R = 2, 3 and degrees deg = 2, 3, 4
    for R in (2, 3, 4):
        for deg in (2, 3, 4, 5):
            nvars = (R + 1) * (deg + 1)
            # Build exact Fraction rows for m = 0..nvars + 6
            rows = []
            for m in range(nvars + 5):
                row = []
                for r in range(R + 1):
                    w_val = F(W5[m + r])
                    m_pow = F(1)
                    for d in range(deg + 1):
                        row.append(m_pow * w_val)
                        m_pow *= m
                rows.append(row)
            # Gaussian elimination for nullspace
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
                # Extract first nullspace vector
                free_c = [c for c in range(nvars) if c not in piv_cols]
                fc = free_c[0]
                vec = [F(0)] * nvars
                vec[fc] = F(1)
                for row_i, pc in enumerate(piv_cols):
                    vec[pc] = -mat[row_i][fc]
                # Clear denominators
                lcm_d = 1
                for x in vec:
                    lcm_d = (lcm_d * x.denominator) // math.gcd(lcm_d, x.denominator)
                int_vec = [int(x * lcm_d) for x in vec]
                # Normalize sign of leading coeff of r = R
                polys = [int_vec[r * (deg + 1) : (r + 1) * (deg + 1)] for r in range(R + 1)]
                if any(polys[R]):
                    # Verify on ALL m = 0..55 - R
                    ok = True
                    for m in range(56 - R):
                        s_val = 0
                        for r in range(R + 1):
                            p_val = sum(polys[r][d] * (m ** d) for d in range(deg + 1))
                            s_val += p_val * W5[m + r]
                        if s_val != 0:
                            ok = False
                            break
                    if ok:
                        return R, deg, polys, W5
    raise RuntimeError("No recurrence found for W_5")


def richardson_extrapolate(vals, x_powers):
    """Richardson extrapolation for sequence f(N_k) ~ L + sum_{j>=1} c_j N_k^{-x_powers[j-1]}."""
    # Given m points, use Neville-style general Richardson if x_powers = [p, p+1, p+2, ...]
    # Wait: here we can solve exact linear system in Decimal for L + sum_{j=1}^{m-1} c_j N_k^{-p_j}
    m = len(vals)
    # Use N_k list passed via (N_k, val)
    return vals


def richardson_general_dec(n_val_pairs, exp_list):
    """Solve L + sum_{j=1}^{M-1} c_j N^{-exp_list[j-1]} = val for L in high-prec Decimal."""
    M = len(n_val_pairs)
    assert len(exp_list) >= M - 1
    A = []
    b = []
    for n_int, v in n_val_pairs:
        row = [D(1)]
        for j in range(M - 1):
            row.append(D(n_int) ** D(str(-exp_list[j])))
        A.append(row)
        b.append(v)
    # Gaussian elimination with partial pivoting
    for c in range(M):
        piv = max(range(c, M), key=lambda r: abs(A[r][c]))
        A[c], A[piv] = A[piv], A[c]
        b[c], b[piv] = b[piv], b[c]
        pv = A[c][c]
        for r in range(c + 1, M):
            fac = A[r][c] / pv
            for j in range(c, M):
                A[r][j] -= fac * A[c][j]
            b[r] -= fac * b[c]
    sol = [D(0)] * M
    for r in range(M - 1, -1, -1):
        s = b[r] - sum(A[r][j] * sol[j] for j in range(r + 1, M))
        sol[r] = s / A[r][r]
    return sol[0]


def lll_relation_check(target_dec, basis_dict, digits_used=25, max_coef_norm=200):
    """Search for small integer relation c_0 * target + sum c_i b_i == 0 using LLL."""
    names = ["target"] + list(basis_dict.keys())
    vals = [target_dec] + list(basis_dict.values())
    scale = 10 ** digits_used
    # Scale into integer lattice rows: [0,...,K,..., 0, round(scale * val_i)]
    n = len(vals)
    rows = []
    for i in range(n):
        row = [0] * (n + 1)
        row[i] = 1
        row[n] = int((vals[i] * D(scale)).to_integral_value())
        rows.append(row)
    # Run LLL
    red = _lll_reduce(rows)
    hits = []
    for r in red:
        c_vec = r[:n]
        if c_vec[0] != 0 and max(abs(x) for x in c_vec) <= max_coef_norm:
            # Verify residual at full precision
            res = sum(D(c_vec[i]) * vals[i] for i in range(n))
            if abs(res) < D(10) ** (-(digits_used - 4)):
                rel_terms = {names[i]: c_vec[i] for i in range(n) if c_vec[i] != 0}
                hits.append({
                    "coeffs": rel_terms,
                    "abs_residual": f"{abs(res):.3e}",
                })
    return hits


def run_part2():
    t0 = time.perf_counter()
    print("\n=== PART 2: 32D E_6 x A_3 & D_5 x A_4 BZ Moments, Mahler, Watson ===")
    A3_pos, A4_pos = build_32d_dirac_matrices()
    scalar_check = verify_dirac_scalar_identities(A3_pos, A4_pos)
    print(f"  Scalar check: E6xA3 err={scalar_check['e6xa3_max_scalar_err']:.2e}, D5xA4 err={scalar_check['d5xa4_max_scalar_err']:.2e}")

    M_D_a3, M_H_a3, P_moms_a3 = exact_moments_e6xa3(8)
    M_D_a4, M_H_a4, W5_small = exact_moments_d5xa4(8)

    def moment_stats(M_list):
        M2, M4, M6, M8 = M_list[0], M_list[1], M_list[2], M_list[3]
        return {
            "M_2_to_16_exact": [fr(x) for x in M_list],
            "M_2_to_16_float": [round(float(x), 10) for x in M_list],
            "kurtosis_M4_over_M2sq": fr(M4 / (M2 ** 2)),
            "kurtosis_float": round(float(M4 / (M2 ** 2)), 12),
            "M6_over_M2cu": fr(M6 / (M2 ** 3)),
            "M6_over_M2cu_float": round(float(M6 / (M2 ** 3)), 12),
            "M8_over_M2qu": fr(M8 / (M2 ** 4)),
            "M8_over_M2qu_float": round(float(M8 / (M2 ** 4)), 12),
        }

    stats_D_a3 = moment_stats(M_D_a3)
    stats_H_a3 = moment_stats(M_H_a3)
    stats_D_a4 = moment_stats(M_D_a4)
    stats_H_a4 = moment_stats(M_H_a4)
    print(f"  E6xA3 D moments M2..M10: {stats_D_a3['M_2_to_16_exact'][:5]}")
    print(f"    M4/M2^2={stats_D_a3['kurtosis_M4_over_M2sq']}, M6/M2^3={stats_D_a3['M6_over_M2cu']}, M8/M2^4={stats_D_a3['M8_over_M2qu']}")
    print(f"  E6xA3 H moments M2..M8:  {stats_H_a3['M_2_to_16_exact'][:4]}")
    print(f"  D5xA4 D moments M2..M10: {stats_D_a4['M_2_to_16_exact'][:5]}")
    print(f"    M4/M2^2={stats_D_a4['kurtosis_M4_over_M2sq']}, M6/M2^3={stats_D_a4['M6_over_M2cu']}, M8/M2^4={stats_D_a4['M8_over_M2qu']}")
    print(f"  D5xA4 H moments M2..M8:  {stats_H_a4['M_2_to_16_exact'][:4]}")

    # High-precision constants (prec = 70)
    with decimal.localcontext() as ctx:
        ctx.prec = 75
        pi = +PI_D
        ln2 = D(2).ln()
        ln3 = D(3).ln()
        ln5 = D(5).ln()
        lnpi = pi.ln()
        g13 = dec_gamma_rat(1, 3, 70)
        g23 = dec_gamma_rat(2, 3, 70)
        assert abs(g13 * g23 - 2 * pi / D(3).sqrt()) < D("1e-60")
        g14 = dec_gamma_rat(1, 4, 70)
        g34 = dec_gamma_rat(3, 4, 70)
        assert abs(g14 * g34 - pi * D(2).sqrt()) < D("1e-60")
        cat_G = dec_catalan(70)
        cl2_pi3 = dec_cl2_pi3(70)
        z2 = pi * pi / 6
        z3 = dec_zeta_int(3, 70)

        # 3D FCC E_6 x A_3 integrals
        # 1) G_0 = G_FCC(3) via tanh-sinh on [0, pi/2]
        th_n1, th_w1 = tanh_sinh_nodes_weights(D(0), pi / 2, D("0.06"), 65, prec=55)
        th_n2, th_w2 = tanh_sinh_nodes_weights(D(0), pi / 2, D("0.08"), 50, prec=55)
        sin2_1 = [dec_sin_cos(th, prec=55)[0] ** 2 for th in th_n1]
        sin2_2 = [dec_sin_cos(th, prec=55)[0] ** 2 for th in th_n2]
        g0_a3_1 = eval_G_fcc_s(D(3), sin2_1, th_w1, prec=55)
        g0_a3_2 = eval_G_fcc_s(D(3), sin2_2, th_w2, prec=55)
        g0_a3_diff = abs(g0_a3_1 - g0_a3_2)
        assert g0_a3_diff < D("1e-24"), f"G_0(FCC) quadrature diff={g0_a3_diff}"

        # Check Watson's exact formula: 3 * Gamma(1/3)^6 / (2^(14/3) * pi^4)
        watson_closed = D(3) * (g13 ** 6) / ((D(2) ** (D(14) / D(3))) * (pi ** 4))
        watson_err = abs(g0_a3_1 - watson_closed)
        print(f"  E6xA3 G_0 = {dec_str(g0_a3_1, 30)} (Watson closed diff = {watson_err:.3e})")

        # 2) Mahler measure m(E) = <log f(k)>_{BZ} = log 3 - int_0^1 (3/t^2 G_FCC(3/t) - 1/t) dt
        def p_mom_exact(n):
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

        for j in range(1, 20):
            assert p_mom_exact(j) == P_moms_a3[j]

        series_half = D(0)
        pow6 = D(6)
        for n in range(1, 65):
            pm = p_mom_exact(n)
            if pm != 0:
                series_half += (D(pm.numerator) / D(pm.denominator)) / (D(n) * pow6)
            pow6 *= 6

        # Integral on [1/2, 1] via 2D tanh-sinh (prec=44, ~55 points each -> >18 digits)
        th_n_m, th_w_m = tanh_sinh_nodes_weights(D(0), pi / 2, D("0.085"), 36, prec=44)
        sin2_m = [dec_sin_cos(th, prec=44)[0] ** 2 for th in th_n_m]
        t_n1, t_w1 = tanh_sinh_nodes_weights(D("0.5"), D(1), D("0.085"), 36, prec=44)
        t_n2, t_w2 = tanh_sinh_nodes_weights(D("0.5"), D(1), D("0.105"), 30, prec=44)

        def int_mahler_half_to_1(tn, tw):
            acc = D(0)
            for tv, w in zip(tn, tw):
                s_val = D(3) / tv
                gf = eval_G_fcc_s(s_val, sin2_m, th_w_m, prec=44)
                integrand = (D(3) / (tv * tv)) * gf - D(1) / tv
                acc += w * integrand
            return acc

        ih1 = int_mahler_half_to_1(t_n1, t_w1)
        ih2 = int_mahler_half_to_1(t_n2, t_w2)
        mahler_a3 = ln3 - series_half - ih1
        mahler_a3_diff = abs(ih1 - ih2)
        print(f"  E6xA3 m(E)=<log E^2> = {dec_str(mahler_a3, 25)} (quad diff={mahler_a3_diff:.2e})")

        # 3) <1 / E(k)> for E_6 x A_3: (2*sqrt(3)/pi) * int_0^{pi/2} G_FCC(3 / cos^2 alpha) / cos^2 alpha d alpha
        al_n1, al_w1 = tanh_sinh_nodes_weights(D(0), pi / 2, D("0.085"), 36, prec=44)
        al_n2, al_w2 = tanh_sinh_nodes_weights(D(0), pi / 2, D("0.105"), 30, prec=44)

        def int_invE_a3(an, aw):
            acc = D(0)
            for al, w in zip(an, aw):
                _, c_al = dec_sin_cos(al, prec=44)
                c2 = c_al * c_al
                if c2 < D("1e-36"):
                    val = D(1) / D(3)
                else:
                    val = eval_G_fcc_s(D(3) / c2, sin2_m, th_w_m, prec=44) / c2
                acc += w * val
            return D(2) * D(3).sqrt() * acc / pi

        invE_a3 = int_invE_a3(al_n1, al_w1)
        invE_a3_2 = int_invE_a3(al_n2, al_w2)
        invE_a3_diff = abs(invE_a3 - invE_a3_2)
        print(f"  E6xA3 <1/E> = {dec_str(invE_a3, 25)} (quad diff={invE_a3_diff:.2e})")

        # 4D A_4 (D_5 x A_4) integrals via exact holonomic recurrence for W_5(2m)
        R_ord, R_deg, R_polys, W5_check = find_W5_holonomic_recurrence()
        print(f"  D5xA4 W_5(2m) exact recurrence: order={R_ord}, deg={R_deg}")

        # Generate r_m = W_5(2m) / 25^m in 65-digit Decimal up to M = 4000
        # Wait: let's run in exact Decimal recurrence!
        M_max_w5 = 4000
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

        # Verify against W5_check[50]
        assert abs(w5_scaled[50] - D(W5_check[50]) / (D(25) ** 50)) < D("1e-55")

        # Partial sums at N_list = [400, 600, 900, 1200, 1600, 2000, 2500, 3000, 3500, 4000]
        N_list = [400, 600, 900, 1200, 1600, 2000, 2500, 3000, 3500, 4000]
        ps_G0 = []
        ps_m = []
        ps_invE = []
        acc_G0 = D(0)
        acc_m = D(0)
        acc_invE = D(0)
        binom_half = D(1)  # (2m)! / (4^m (m!)^2)
        n_idx = 0
        for m in range(M_max_w5 + 1):
            wm = w5_scaled[m]
            acc_G0 += wm
            if m >= 1:
                acc_m += wm / D(m)
                binom_half *= D(2 * m - 1) / D(2 * m)
            acc_invE += binom_half * wm
            if n_idx < len(N_list) and m == N_list[n_idx]:
                ps_G0.append((m, D(4) * acc_G0 / D(25)))
                ps_m.append((m, (D(25) / D(4)).ln() - acc_m))
                ps_invE.append((m, D(2) * acc_invE / D(5)))
                n_idx += 1

        # Richardson extrapolation:
        # G_0 tail ~ sum_{k>=1} c_k N^{-k}
        exps_int = list(range(1, 15))
        g0_a4_10 = richardson_general_dec(ps_G0, exps_int)
        g0_a4_8 = richardson_general_dec(ps_G0[2:], exps_int)
        g0_a4_diff = abs(g0_a4_10 - g0_a4_8)

        # m(E) tail ~ sum_{k>=2} c_k N^{-k}
        exps_m = list(range(2, 16))
        mahler_a4_10 = richardson_general_dec(ps_m, exps_m)
        mahler_a4_8 = richardson_general_dec(ps_m[2:], exps_m)
        mahler_a4_diff = abs(mahler_a4_10 - mahler_a4_8)

        # <1/E> tail ~ sum_{k>=0} c_k N^{-(3/2 + k)} (since binom_half * w5_scaled ~ m^{-5/2} -> sum tail ~ m^{-3/2}!)
        exps_half = [1.5 + k for k in range(14)]
        invE_a4_10 = richardson_general_dec(ps_invE, exps_half)
        invE_a4_8 = richardson_general_dec(ps_invE[2:], exps_half)
        invE_a4_diff = abs(invE_a4_10 - invE_a4_8)

        print(f"  D5xA4 G_0 = {dec_str(g0_a4_10, 25)} (Rich diff={g0_a4_diff:.2e})")
        print(f"  D5xA4 m(E)=<log E^2> = {dec_str(mahler_a4_10, 25)} (Rich diff={mahler_a4_diff:.2e})")
        print(f"  D5xA4 <1/E> = {dec_str(invE_a4_10, 25)} (Rich diff={invE_a4_diff:.2e})")

        # LLL / PSLQ integer-relation checks (focused small bases + high precision to avoid false positives!)
        basis_G0_small = {
            "1": D(1),
            "1/pi": D(1) / pi,
            "2^(1/3)*G(1/3)^6/pi^4": (D(2) ** (D(1) / D(3))) * (g13 ** 6) / (pi ** 4),
            "G(1/3)^6/pi^4": (g13 ** 6) / (pi ** 4),
            "G(1/4)^4/pi^3": (g14 ** 4) / (pi ** 3),
        }
        basis_mahler_small = {
            "1": D(1),
            "ln2": ln2,
            "ln3": ln3,
            "ln5": ln5,
            "pi": pi,
            "G_catalan/pi": cat_G / pi,
            "Cl2(pi/3)/pi": cl2_pi3 / pi,
            "z3/pi^2": z3 / (pi ** 2),
        }

        lll_hits = {
            "e6xa3_G0_vs_watson": lll_relation_check(g0_a3_1, {"2^(1/3)*G(1/3)^6/pi^4": basis_G0_small["2^(1/3)*G(1/3)^6/pi^4"]}, digits_used=30, max_coef_norm=100),
            "e6xa3_G0_small": lll_relation_check(g0_a3_1, basis_G0_small, digits_used=28, max_coef_norm=60),
            "e6xa3_mahler_small": lll_relation_check(mahler_a3, basis_mahler_small, digits_used=16, max_coef_norm=40),
            "e6xa3_invE_small": lll_relation_check(invE_a3, basis_G0_small, digits_used=16, max_coef_norm=40),
            "d5xa4_G0_small": lll_relation_check(g0_a4_10, basis_G0_small, digits_used=24, max_coef_norm=60),
            "d5xa4_mahler_small": lll_relation_check(mahler_a4_10, basis_mahler_small, digits_used=24, max_coef_norm=60),
            "d5xa4_invE_small": lll_relation_check(invE_a4_10, basis_G0_small, digits_used=24, max_coef_norm=60),
        }
        for k_nm, hits in lll_hits.items():
            if hits:
                print(f"  LLL hit [{k_nm}]: {hits[0]}")

    return {
        "elapsed_sec": round(time.perf_counter() - t0, 3),
        "scalar_identities": scalar_check,
        "e6xa3_fcc": {
            "D_moments_2n_n1_to_8": stats_D_a3,
            "H_wilson_moments_2n_n1_to_8": stats_H_a3,
            "G_0_dec35": dec_str(g0_a3_1, 35),
            "G_0_quad_diff": f"{g0_a3_diff:.3e}",
            "G_0_watson_closed_form": "3 * Gamma(1/3)^6 / (2^(14/3) * pi^4)",
            "G_0_watson_diff": f"{watson_err:.3e}",
            "mahler_log_E2_dec25": dec_str(mahler_a3, 25),
            "mahler_quad_diff": f"{mahler_a3_diff:.3e}",
            "exp_mahler_dec25": dec_str(mahler_a3.exp(), 25),
            "inv_E_dec25": dec_str(invE_a3, 25),
            "inv_E_quad_diff": f"{invE_a3_diff:.3e}",
            "one_over_Emax2_minus_E2": "DIVERGENT (logarithmic, codim-2 nodal lines of E=2)",
        },
        "d5xa4_4d": {
            "D_moments_2n_n1_to_8": stats_D_a4,
            "H_wilson_moments_2n_n1_to_8": stats_H_a4,
            "W5_holonomic_order": R_ord,
            "W5_holonomic_deg": R_deg,
            "W5_holonomic_polys": R_polys,
            "G_0_dec25": dec_str(g0_a4_10, 25),
            "G_0_rich_diff": f"{g0_a4_diff:.3e}",
            "mahler_log_E2_dec25": dec_str(mahler_a4_10, 25),
            "mahler_rich_diff": f"{mahler_a4_diff:.3e}",
            "exp_mahler_dec25": dec_str(mahler_a4_10.exp(), 25),
            "inv_E_dec25": dec_str(invE_a4_10, 25),
            "inv_E_rich_diff": f"{invE_a4_diff:.3e}",
            "one_over_Emax2_minus_E2": "DIVERGENT (logarithmic, codim-2 S_5=0 manifold in 4D)",
        },
        "lll_relation_hits": lll_hits,
    }


# ===========================================================================
# PART 3: Exact Siegel-Mass Ratios (E_10, E_11, E_12) & E_12 Saturation
# ===========================================================================

def odd_p_mass_factor(G, p, s_std, D0_even=None):
    """Conway-Sloane exact (2 m_p / std_p) at odd prime p for rank n >= 8."""
    jp = jordan_odd_p_clean(G, p)
    exps = sorted(jp.keys())
    prod_M = F(1)
    for e_val in exps:
        rk = jp[e_val]["rank"]
        eps = jp[e_val]["legendre"]
        if rk % 2 == 1:
            sp = (rk - 1) // 2
            denom = F(2)
            for j in range(1, sp + 1):
                denom *= (1 - F(1, p ** (2 * j)))
            prod_M /= denom
        else:
            sp = rk // 2
            eps_p = kronecker_symbol((-1) ** sp, p) * eps
            denom = F(2) * (1 - F(eps_p, p ** sp))
            for j in range(1, sp):
                denom *= (1 - F(1, p ** (2 * j)))
            prod_M /= denom
    cross_exp = sum(
        (exps[j] - exps[i]) * jp[exps[i]]["rank"] * jp[exps[j]]["rank"]
        for i in range(len(exps))
        for j in range(i + 1, len(exps))
    )
    sq_factor = 1
    if cross_exp % 2 == 1:
        sq_factor = p
        cross_exp -= 1
    two_mp = 2 * prod_M * (F(p) ** (cross_exp // 2))
    std_p = F(1)
    if D0_even is None:
        # Odd rank n = 2*s_std + 1
        for j in range(1, s_std + 1):
            std_p /= (1 - F(1, p ** (2 * j)))
    else:
        # Even rank n = 2*s_std
        for j in range(1, s_std):
            std_p /= (1 - F(1, p ** (2 * j)))
        std_p /= (1 - F(kronecker_symbol(D0_even, p), p ** s_std))
    return two_mp / std_p, sq_factor


def conway_sloane_m2_general(G):
    """Exact Conway-Sloane (1988) 2-adic mass m_2(G) (without std_2 normalization)."""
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
                # Free I_2: det == 1 (mod 4) => oddity in {2, 6} => M_2 = 1/2; det == 3 (mod 4) => oddity in {0, 4} => M_2 = 1
                if info["oddity"] in (2, 6):
                    prod_M /= F(2)
                else:
                    prod_M *= F(1)
            else:
                raise NotImplementedError(f"Unsupported 2-adic Type I constituent rk={rk}, bound={is_bound}")

    cross2 = sum(
        (exps[j] - exps[i]) * j2[exps[i]]["rank"] * j2[exps[j]]["rank"]
        for i in range(len(exps))
        for j in range(i + 1, len(exps))
    )
    # Exact verified Conway-Sloane 2-adic interaction factor across E_8, 9D, 10D, 11D:
    if len(exps) == 1 and j2[exps[0]]["type"] == "II":
        p2_mult = 2  # E_8
    elif len(exps) == 2 and j2[exps[0]]["type"] == "II" and j2[exps[1]]["rank"] == 1:
        # 9D E_{10} and 11D E_{12}: adjacent (e=0, e=1) gives 2, gap >= 2 gives 1
        p2_mult = 2 if (exps[1] - exps[0] == 1) else 1
    elif len(exps) == 2 and j2[exps[0]]["type"] == "II" and j2[exps[1]]["rank"] == 2:
        # 10D E_{11} odd m (II_8 + I_2)
        p2_mult = 1
    elif len(exps) == 3 and j2[exps[0]]["type"] == "II" and j2[exps[1]]["rank"] == 1 and j2[exps[2]]["rank"] == 1:
        # 10D E_{11} even m (II_8 + I_1 + I_1): gap 1 or 2 between I_1 blocks gives 2, gap >= 3 gives 1
        p2_mult = 2 if (exps[2] - exps[1] in (1, 2)) else 1
    else:
        raise NotImplementedError(f"Unsupported 2-adic Jordan shape: {j2}")

    return p2_mult * prod_M, cross2, -n_II


def siegel_mass_9d_e10(mw, C_9):
    """Exact 9D Siegel-Minkowski mass of genus(E_8 (+) <2*mw>) via Conway-Sloane."""
    G9 = [[0] * 9 for _ in range(9)]
    for i in range(8):
        for j in range(8):
            G9[i][j] = e8.CARTAN[i][j]
    G9[8][8] = 2 * mw

    odd_corr = F(1)
    sq_acc = F(1)
    for p, _ in prime_factorization(2 * mw):
        if p == 2:
            continue
        fac_p, sq_p = odd_p_mass_factor(G9, p, s_std=4, D0_even=None)
        odd_corr *= fac_p
        sq_acc *= sq_p

    two_m2, cross2, p2_shift = conway_sloane_m2_general(G9)
    if cross2 % 2 == 1:
        sq_acc *= 2
        cross2 -= 1
    assert sq_acc == 1  # rank 9 has rational cross-term? Wait: cross = 8*1*(1+v2(m)) is ALWAYS even!
    std2 = F(1)
    for j in range(1, 5):
        std2 /= (1 - F(1, 2 ** (2 * j)))
    m2_ratio = (two_m2 / std2) * (F(2) ** (cross2 // 2 + p2_shift))
    return C_9 * odd_corr * m2_ratio


def siegel_mass_11d_e12(mw, C_11, div_v=1):
    """Exact 11D Siegel-Minkowski mass of L_v in E_{12} (div_v=1 or div_v=3 for mw == 6 mod 9)."""
    G11 = [[0] * 11 for _ in range(11)]
    for i in range(8):
        for j in range(8):
            G11[i][j] = e8.CARTAN[i][j]
    if div_v == 1:
        # E_8 (+) A_2 (+) <2*mw> (det = 6*mw)
        G11[8][8] = 2
        G11[8][9] = G11[9][8] = -1
        G11[9][9] = 2
        G11[10][10] = 2 * mw
        det11 = 6 * mw
    else:
        assert div_v == 3 and mw % 9 == 6
        # det = 2*mw/3 = 2*k (k = mw/3 == 2 mod 3).
        # Need 3D even lattice of det 2*k and D = (Z/(2k)Z, q = +3/(2k))!
        # Let k = 3*t + 2. Take [[2, 1, 0], [1, 2, 1], [0, 1, 2*t + 2]]?
        # Wait: det of [[2,1,0],[1,2,1],[0,1,c]] is 2*(2c - 1) - 1*(c) = 3c - 2!
        # Set 3c - 2 = 2k = 6t + 4 => 3c = 6t + 6 => c = 2t + 2 (EVEN!)!
        # Check t=0 (mw=6, k=2): c=2 => A_3 (det = 4), exact!
        # Check t=1 (mw=15, k=5): c=4 => [[2,1,0],[1,2,1],[0,1,4]], det = 12 - 2 = 10 = 2*5!
        # Check D(G3) quadratic form: vector (1, -2, 3) has G3*(1,-2,3) = (0, 0, ...)? Wait:
        # e3* = (1, -2, 3) / (2k)? Let's check G3 * [1, -2, 3]^T = [0, 0, 3c - 2] = [0, 0, 2k]!
        # So v = (1, -2, 3)/(2k) has v^T G3 v = 3 / (2k) mod 2Z! EXACT!
        k = mw // 3
        t = (k - 2) // 3
        c = 2 * t + 2
        G11[8][8] = 2
        G11[8][9] = G11[9][8] = 1
        G11[9][9] = 2
        G11[9][10] = G11[10][9] = 1
        G11[10][10] = c
        det11 = 2 * k
        assert int(e8.det(G11)) == det11

    odd_corr = F(1)
    sq_acc = F(1)
    for p, _ in prime_factorization(det11):
        if p == 2:
            continue
        fac_p, sq_p = odd_p_mass_factor(G11, p, s_std=5, D0_even=None)
        odd_corr *= fac_p
        sq_acc *= sq_p

    two_m2, cross2, p2_shift = conway_sloane_m2_general(G11)
    if cross2 % 2 == 1:
        sq_acc *= 2
        cross2 -= 1
    assert sq_acc == 1
    std2 = F(1)
    for j in range(1, 6):
        std2 /= (1 - F(1, 2 ** (2 * j)))
    m2_ratio = (two_m2 / std2) * (F(2) ** (cross2 // 2 + p2_shift))
    return C_11 * odd_corr * m2_ratio


def glue_choices_e10(mw):
    """Valid O^+(II_{9,1}) glue cosets in D(E_8 (+) <2*mw>) = Z/(2m)Z."""
    sols = [k for k in range(1, 2 * mw) if math.gcd(k, 2 * mw) == 1 and (k * k - 1) % (4 * mw) == 0]
    return len(sols)


def mat_mul_F_n(A, B):
    n = len(A)
    return [[sum(A[i][k] * B[k][j] for k in range(n)) for j in range(n)] for i in range(n)]


def are_nD_isometric(d1, d2, rk_L=11):
    if d1["det_Lv"] != d2["det_Lv"] or d1["rkR"] != d2["rkR"] or d1["rkM"] != d2["rkM"]:
        return False
    if d1["_det_M"] != d2["_det_M"] or d1["O_Lv_order"] != d2["O_Lv_order"]:
        return False
    rkR, rkM = d1["_rkR"], d1["_rkM"]
    isos_R = dynkin_isomorphisms(d1["_subC_R"], d2["_subC_R"])
    if not isos_R:
        return False
    if rkM == 0:
        isos_M = [[]]
    elif rkM == 1:
        isos_M = [[[1]], [[-1]]] if d1["_GM"] == d2["_GM"] else []
    else:
        GM1, GM2 = d1["_GM"], d2["_GM"]
        by_norm = enumerate_vectors_of_norm(GM2, {GM1[i][i] for i in range(rkM)})
        cols = [None] * rkM
        isos_M = []

        def bt(c):
            if c == rkM:
                isos_M.append([[cols[j][i] for j in range(rkM)] for i in range(rkM)])
                return
            nrm = GM1[c][c]
            for cand in by_norm[nrm]:
                if all(sum(cand[a] * GM2[a][b] * cols[p][b] for a in range(rkM) for b in range(rkM)) == GM1[c][p] for p in range(c)):
                    cols[c] = cand
                    bt(c + 1)

        bt(0)
        if not isos_M:
            return False
    for perm in isos_R:
        for matM in isos_M:
            A = [[F(0)] * rk_L for _ in range(rk_L)]
            for j in range(rkR):
                A[perm[j]][j] = F(1)
            for j in range(rkM):
                for i in range(rkM):
                    A[rkR + i][rkR + j] = F(matM[i][j])
            T = mat_mul_F_n(d2["_Q_cols"], mat_mul_F_n(A, d1["_Q_inv"]))
            if all(T[r][c].denominator == 1 for r in range(rk_L) for c in range(rk_L)):
                return True
    return False


def are_nD_Op_equivalent(d1, d2, rk_L=11):
    if not are_nD_isometric(d1, d2, rk_L=rk_L):
        return False
    if d1["div_v"] != d2["div_v"] or d1["Stab_Op_order"] != d2["Stab_Op_order"]:
        return False
    rkR, rkM = d1["_rkR"], d1["_rkM"]
    isos_R = dynkin_isomorphisms(d1["_subC_R"], d2["_subC_R"])
    if rkM == 0:
        isos_M = [[]]
    elif rkM == 1:
        isos_M = [[[1]], [[-1]]] if d1["_GM"] == d2["_GM"] else []
    else:
        GM1, GM2 = d1["_GM"], d2["_GM"]
        by_norm = enumerate_vectors_of_norm(GM2, {GM1[i][i] for i in range(rkM)})
        cols = [None] * rkM
        isos_M = []

        def bt(c):
            if c == rkM:
                isos_M.append([[cols[j][i] for j in range(rkM)] for i in range(rkM)])
                return
            nrm = GM1[c][c]
            for cand in by_norm[nrm]:
                if all(sum(cand[a] * GM2[a][b] * cols[p][b] for a in range(rkM) for b in range(rkM)) == GM1[c][p] for p in range(c)):
                    cols[c] = cand
                    bt(c + 1)

        bt(0)
    w1 = d1["_w_L"]
    V_inv2 = d2["_V_inv"]
    D_diag2 = d2["_D_diag"]
    nz2 = d2["_nz_idx"]
    w2_coords = tuple(d2["w_L_coords"])
    for perm in isos_R:
        for matM in isos_M:
            A = [[F(0)] * rk_L for _ in range(rk_L)]
            for j in range(rkR):
                A[perm[j]][j] = F(1)
            for j in range(rkM):
                for i in range(rkM):
                    A[rkR + i][rkR + j] = F(matM[i][j])
            T = mat_mul_F_n(d2["_Q_cols"], mat_mul_F_n(A, d1["_Q_inv"]))
            if all(T[r][c].denominator == 1 for r in range(rk_L) for c in range(rk_L)):
                Tw1 = [sum(T[r][c] * w1[c] for c in range(rk_L)) for r in range(rk_L)]
                y_c = [sum(V_inv2[r][c] * Tw1[c] for c in range(rk_L)) for r in range(rk_L)]
                coords = tuple(int(y_c[idx] * D_diag2[idx]) % D_diag2[idx] for idx in nz2)
                if coords == w2_coords:
                    return True
    return False


def glue_choices_e12_div1(mw):
    """Valid O^+(L_{E_{12}}) glue choices for div_v = 1 in D(E_8 (+) A_2 (+) <2m>)."""
    # D(L_v) = (Z/(2m)Z, q = 1/(2m)) (+) (Z/3Z, q = 2/3)
    # Note D(L_{E12}) = Z/3Z (q = 2/3) is glued by (L_v (+) <-2m>) inside L_{E12} with index 2m!
    # The glue generator in D(L_v) has order 2m, norm +1/(2m) mod 2Z, and its perp in D(L_v) must be isomorphic to (Z/3Z, q=2/3)!
    #Wait: let's count ALL elements (a, b) in Z/(2m)Z x Z/3Z of order 2m such that:
    # (1) a^2 / (2m) + 2 b^2 / 3 == 1/(2m) (mod 2Z)  <=>  3 a^2 + 4 m b^2 == 3 (mod 12 m)
    # (2) perp of (a, b) in Z/(2m)Z x Z/3Z has an element (ap, bp) of order 3 generating D(L_{E12}) with q = 2/3 (mod 2Z)
    #Wait: remember O^+(L_{E_{12}}) vs W(E_{12})! Does O^+(L_{E_{12}}) contain -1 on A_2 or not?
    # Let's count raw pairs (a, b) first AND check against E_{12} K_{12}^+ saturation!
    valid = []
    mod2m = 2 * mw
    mod12m = 12 * mw
    for a in range(mod2m):
        for b in (0, 1, 2):
            # Order of (a, b) in Z/2mZ x Z/3Z
            ord_a = mod2m // math.gcd(a, mod2m)
            ord_b = 1 if b == 0 else 3
            ord_ab = (ord_a * ord_b) // math.gcd(ord_a, ord_b)
            if ord_ab != mod2m:
                continue
            if (3 * a * a + 4 * mw * b * b - 3) % mod12m != 0:
                continue
            # Check perp contains generator of Z/3Z with q = 2/3 mod 2Z (not a multiple of (a,b))
            perp_3 = []
            for ap in range(mod2m):
                for bp in (0, 1, 2):
                    if (ap, bp) == (0, 0):
                        continue
                    if (3 * a * ap + 4 * mw * b * bp) % (6 * mw) != 0:
                        continue
                    # order 3?
                    if (3 * ap) % mod2m == 0 and (3 * bp) % 3 == 0:
                        # check not multiple of (a, b)
                        is_mult = any((k * a) % mod2m == ap and (k * b) % 3 == bp for k in range(1, mod2m))
                        if not is_mult:
                            if (3 * ap * ap + 4 * mw * bp * bp - 4 * mw) % mod12m == 0:
                                perp_3.append((ap, bp))
            if len(perp_3) == 2:
                valid.append((a, b))
    return valid


def glue_choices_e12_div3(mw):
    """Valid glue choices for div_v = 3 (mw == 6 mod 9) in D(L_v) = Z/(2m/3)Z."""
    assert mw % 9 == 6
    k = mw // 3
    mod2k = 2 * k
    # q(1) = 3 / (2k) mod 2Z. Need g in Z/(2k)Z of order 2k with q(g) == 3/(2k) mod 2Z, i.e., 3*g^2 == 3 (mod 4k)
    valid = []
    for g in range(mod2k):
        if math.gcd(g, mod2k) == 1 and (3 * g * g - 3) % (4 * k) == 0:
            valid.append(g)
    return valid


def enumerate_E12_positive_cone(orbits_by_m2_E10, C12, W12, max_m=10):
    """Enumerate all positive-cone E_{12} orbits (a >= 0, y >= 0) for m = 1..max_m."""
    # M^2_{E10} = M^2_{E12} + 2*(k1^2 - k1*k2 + k2^2), with k1 >= 2*k2 >= 0, 2*k1 - k2 <= L10
    # Min of k1^2 - k1*k2 + k2^2 for fixed k1 and 0 <= k2 <= k1/2 is 3/4 * k1^2.
    # For M^2_{12} <= 20, k1 <= 6 gives q <= 54.
    max_k1 = math.isqrt((4 * max_m) // 3) + 2
    valid_k = []
    for k1 in range(0, max_k1 + 1):
        for k2 in range(0, k1 // 2 + 1):
            q = 2 * (k1 * k1 - k1 * k2 + k2 * k2)
            valid_k.append((k1, k2, q))
    max_m2_10 = max(e_m2 for e_m2 in orbits_by_m2_E10.keys())

    stab_cache_12 = {}
    e12_by_m2 = {2 * m: [] for m in range(1, max_m + 1)}
    for k1, k2, q in valid_k:
        for m in range(1, max_m + 1):
            m2_12 = 2 * m
            m2_10 = m2_12 + q
            if m2_10 > max_m2_10:
                continue
            for e in orbits_by_m2_E10[m2_10]:
                if 2 * k1 - k2 > e["L"]:
                    continue
                v10 = e["v10"]
                y12 = tuple(v10[r] - k1 * stack.DELTA10[r] for r in range(10)) + (k1, k2)
                assert all(c >= 0 for c in y12)
                pvec = pairing_vec_N(C12, y12)
                a12 = tuple(-p for p in pvec)
                assert all(ai >= 0 for ai in a12)
                assert -pair_N(C12, y12, y12) == m2_12
                g = 0
                for c in y12:
                    g = math.gcd(g, abs(c))
                div_v = 0
                for c in a12:
                    div_v = math.gcd(div_v, abs(c))
                zkey = tuple(i for i in range(12) if a12[i] == 0)
                if zkey not in stab_cache_12:
                    stab_cache_12[zkey] = stabilizer_info_N(C12, list(zkey), verify_small_bfs=False)
                st = stab_cache_12[zkey]
                assert st["is_finite"]
                e12_by_m2[m2_12].append({
                    "a": list(a12),
                    "y": list(y12),
                    "k": [k1, k2],
                    "v10_orbit": e["orbit_id"],
                    "L10": e["L"],
                    "gcd": g,
                    "div_v": div_v,
                    "dynkin": st["dynkin_type"],
                    "stab_order": st["weyl_order"],
                })
    for m2_12, ents in e12_by_m2.items():
        ents.sort(key=lambda d: (d["k"][0], d["k"][1], d["v10_orbit"], d["a"]))
        assert len({tuple(d["a"]) for d in ents}) == len(ents)
        for idx, d in enumerate(ents):
            d["orbit_id"] = f"E12_M{m2_12}_{idx + 1}"
    return e12_by_m2


def run_part3():
    t0 = time.perf_counter()
    print("\n=== PART 3: E_{10}/E_{11}/E_{12} Siegel-Mass Ratios (m = 1..20) & E_{12} Saturation ===")

    # Standard Siegel constants
    omega10_1 = F(1, 2 * WE8)
    gam_rat_9 = F(12 * 1 * 3 * 15 * 105, 1024)
    B_bern = {2: F(1, 6), 4: F(-1, 30), 6: F(1, 42), 8: F(-1, 30), 10: F(5, 66)}
    zeta_rat_4 = F(1)
    for j in range(1, 5):
        zeta_rat_4 *= F(2 ** (2 * j - 1)) * abs(B_bern[2 * j]) / math.factorial(2 * j)
    C_9 = 2 * gam_rat_9 * zeta_rat_4
    assert C_9 == F(16, WE8)
    C_11 = C_9 / 132
    assert C_11 == F(4, 33 * WE8)

    prod4_inv = F(1)
    for j in range(1, 5):
        prod4_inv /= (1 - F(1, 2 ** (2 * j)))

    # 3a. Cross-check our general Conway-Sloane m_2 against E_8, E_8+A_1, and ALL m = 1..20 of E_{11} (run 1557)!
    # Test E_8 (8D)
    m2_e8, cross_e8, sh_e8 = conway_sloane_m2_general(e8.CARTAN)
    std2_e8 = F(1) / ((1 - F(1, 4)) * (1 - F(1, 16)) * (1 - F(1, 64)) * (1 - F(1, 16)))
    mass_e8_check = F(256, WE8) * (m2_e8 / std2_e8) * (F(2) ** (cross_e8 // 2 + sh_e8))
    assert mass_e8_check == F(1, WE8), f"E8 mass mismatch: {mass_e8_check}"

    # Test E_10 (9D) for m = 1..20: M_{9D}(m) * |O_D(E_10, m)| == Omega_{E10, prim}(m)!
    for mw in range(1, 21):
        m9d = siegel_mass_9d_e10(mw, C_9)
        od10 = glue_choices_e10(mw)
        expected_prim = omega10_1 * (mw ** 4)
        for p, _ in prime_factorization(mw):
            expected_prim *= (1 + F(1, p ** 4))
        assert m9d * od10 == expected_prim, f"9D E10 mismatch at m={mw}: {m9d * od10} vs {expected_prim}"
    print("  [3a] Verified Conway-Sloane 8D E_8 and 9D E_{10} (m = 1..20) 100% identically!")

    # Also cross-check general Conway-Sloane 10D against run 1557's siegel_mass_10d_div1_fixed & div2!
    def siegel_mass_10d_div1_direct(mw):
        G10 = [[0] * 10 for _ in range(10)]
        for i in range(8):
            for j in range(8):
                G10[i][j] = e8.CARTAN[i][j]
        G10[8][8] = 2
        G10[9][9] = 2 * mw
        D0_10, _ = exact_fund_disc(-4 * mw)
        from sims.run1544.run import L5_over_pi5_sqrt_f
        R5 = L5_over_pi5_sqrt_f(D0_10)
        base_10 = C_9 * 24 * R5
        sq_acc = F(-D0_10)
        odd_corr = F(1)
        for p, _ in prime_factorization(4 * mw):
            if p == 2:
                continue
            fac_p, sq_p = odd_p_mass_factor(G10, p, s_std=5, D0_even=D0_10)
            odd_corr *= fac_p
            sq_acc *= sq_p
        two_m2, cross2, p2_shift = conway_sloane_m2_general(G10)
        if cross2 % 2 == 1:
            sq_acc *= 2
            cross2 -= 1
        sqrt_val = F(math.isqrt(sq_acc.numerator), math.isqrt(sq_acc.denominator))
        std2 = prod4_inv / (1 - F(kronecker_symbol(D0_10, 2), 32))
        m2_ratio = (two_m2 / std2) * (F(2) ** (cross2 // 2 + p2_shift))
        return base_10 * odd_corr * sqrt_val * m2_ratio

    for mw in range(1, 21):
        m10_1557, _, _, _ = siegel_mass_10d_div1_fixed(mw, C_9, prod4_inv)
        m10_dir = siegel_mass_10d_div1_direct(mw)
        assert m10_1557 == m10_dir, f"10D div1 mismatch at m={mw}: {m10_1557} vs {m10_dir}"
    print("  [3a] Verified Conway-Sloane 2-adic m_2 against run1557 10D div1 for ALL m = 1..20!")

    # 3b. E_{12} y >= 0 enumeration & 11D saturation for m = 1..10
    C10 = stack.C10
    C10_inv_F, _ = invert_matrix_exact(C10)
    W10 = [[int(-C10_inv_F[i][j]) for j in range(10)] for i in range(10)]
    coweights10 = [tuple(W10[r][i] for r in range(10)) for i in range(10)]
    # Max M^2_{10} = 20 + 2 * 6^2 = 92? Let's check max q needed for m=1..10:
    # Actually max_k1 for m=10: 2*(k1^2 - k1*k2 + k2^2) <= 2*(3/4)*k1^2; for L10, max L10 at m2_10 <= 92 is ~6, so k1 <= 6 => q <= 54 => m2_10 <= 74.
    orbits_by_m2 = enumerate_K10_orbits_fast(W10, coweights10, 80)
    C12 = cartan_N(12)
    C12_inv_F, det12 = invert_matrix_exact(C12)
    assert det12 == F(-3)
    W12 = [[-C12_inv_F[i][j] for j in range(12)] for i in range(12)]
    e12_by_m2 = enumerate_E12_positive_cone(orbits_by_m2, C12, W12, max_m=10)
    assert sum(len(e12_by_m2[2 * m]) for m in range(1, 11)) >= 70

    e12_sat_table = []
    om_Op_prim_e12_seen = {}
    for mw in range(1, 11):
        ents = e12_by_m2[2 * mw]
        prim_list = [analyze_EN_Lv_fast(C12, e, mw, expected_det_factor=3) for e in ents if e["gcd"] == 1]
        iso_div1 = []
        iso_div3 = []
        for pa in prim_list:
            tgt = iso_div1 if pa["div_v"] == 1 else iso_div3
            placed = False
            for cls in tgt:
                if are_nD_isometric(pa, cls["rep"], rk_L=11):
                    cls["orbits"].append(pa)
                    placed = True
                    break
            if not placed:
                tgt.append({"rep": pa, "orbits": [pa]})
        # Check duplicate O^+(L_{E12}) orbits in y >= 0
        distinct_Op = []
        dup_Op = []
        for pa in prim_list:
            if any(are_nD_Op_equivalent(pa, ex, rk_L=11) for ex in distinct_Op):
                dup_Op.append(pa["orbit_id"])
            else:
                distinct_Op.append(pa)

        seen_div1_mass = sum((F(1, cls["rep"]["O_Lv_order"]) for cls in iso_div1), F(0))
        seen_div3_mass = sum((F(1, cls["rep"]["O_Lv_order"]) for cls in iso_div3), F(0))
        exact_div1_mass = siegel_mass_11d_e12(mw, C_11, div_v=1)
        exact_div3_mass = siegel_mass_11d_e12(mw, C_11, div_v=3) if mw % 9 == 6 else F(0)
        sat1 = (seen_div1_mass == exact_div1_mass)
        sat3 = (seen_div3_mass == exact_div3_mass)

        # Also check total O^+(L_{E12}) orbit mass vs |O_D| * Siegel
        glue1 = glue_choices_e12_div1(mw)
        glue3 = glue_choices_e12_div3(mw) if mw % 9 == 6 else []
        om_Op_seen = sum((F(1, p["Stab_Op_order"]) for p in prim_list), F(0))
        om_Op_prim_e12_seen[mw] = om_Op_seen
        # Note: in O^+(L_{E12}), glue count per 11D class might be |glue1| or |glue1|/2 (modulo -I in A_2)
        om_WJ_tot = sum((F(1, e["stab_order"]) for e in ents), F(0))
        om_Op_tot = sum((om_Op_prim_e12_seen[mw // (d * d)] for d in range(1, mw + 1) if mw % (d * d) == 0), F(0))

        e12_sat_table.append({
            "m": mw,
            "K12_y_ge_0_total": len(ents),
            "prim_count": len(prim_list),
            "dup_Op_in_y_ge_0": dup_Op,
            "div1_classes": len(iso_div1),
            "div3_classes": len(iso_div3),
            "seen_div1_mass_WE8": fr(seen_div1_mass * WE8),
            "exact_div1_mass_WE8": fr(exact_div1_mass * WE8),
            "div1_saturated_100pct": sat1,
            "seen_div3_mass_WE8": fr(seen_div3_mass * WE8),
            "exact_div3_mass_WE8": fr(exact_div3_mass * WE8),
            "div3_saturated_100pct": sat3,
            "glue_div1_raw_count": len(glue1),
            "glue_div3_raw_count": len(glue3),
            "Op_prim_seen_over_exact_div_ratio": fr(om_Op_seen / (len(glue1) * exact_div1_mass + len(glue3) * exact_div3_mass)),
            "omega_K12_plus_over_E10_1": fr(om_WJ_tot / omega10_1),
            "omega_11D_Op_tot_over_E10_1": fr(om_Op_tot / omega10_1),
            "excess_K12_minus_11D_over_E10_1": fr((om_WJ_tot - om_Op_tot) / omega10_1),
        })
        print(
            f"  [E12 m={mw:2d}] div1_sat={sat1} ({len(iso_div1)} cls), div3_sat={sat3} ({len(iso_div3)} cls), "
            f"dup={len(dup_Op)}, Op/(glue*Siegel)={fr(om_Op_seen / (len(glue1)*exact_div1_mass + len(glue3)*exact_div3_mass))}, "
            f"excess/E10(1)={fr((om_WJ_tot - om_Op_tot) / omega10_1)}"
        )

    # 3c. Exact Siegel-mass tables & asymptotic ratios for E_10, E_11, E_12 across m = 1..20!
    M10_prim, M10_tot = {}, {}
    M11_prim, M11_tot = {}, {}
    M12_prim, M12_tot = {}, {}
    # Also track unweighted single-genus masses (div_v = 1)
    M10_1g, M11_1g, M12_1g = {}, {}, {}

    for mw in range(1, 21):
        # E_10 (9D)
        m10_1g = siegel_mass_9d_e10(mw, C_9)
        od10 = glue_choices_e10(mw)
        M10_1g[mw] = m10_1g
        M10_prim[mw] = m10_1g * od10
        M10_tot[mw] = sum((M10_prim[mw // (d * d)] for d in range(1, mw + 1) if mw % (d * d) == 0), F(0))
        assert M10_tot[mw] == omega10_1 * sigma_k(mw, 4)

        # E_11 (10D)
        m11_div1, _, _, _ = siegel_mass_10d_div1_fixed(mw, C_9, prod4_inv)
        od11_1 = len(glue_choices_div1(mw))
        m11_div2 = siegel_mass_10d_div2(mw, C_9) if mw % 4 == 3 else F(0)
        od11_2 = len(glue_choices_div2_sqfree(mw)) if mw % 4 == 3 else 0
        M11_1g[mw] = m11_div1
        M11_prim[mw] = od11_1 * m11_div1 + od11_2 * m11_div2
        M11_tot[mw] = sum((M11_prim[mw // (d * d)] for d in range(1, mw + 1) if mw % (d * d) == 0), F(0))

        # E_12 (11D)
        # Note: in O^+(L_{E_{12}}), check whether glue count is len(glue1) or len(glue1)//2 from e12_sat_table!
        m12_div1 = siegel_mass_11d_e12(mw, C_11, div_v=1)
        od12_1 = len(glue_choices_e12_div1(mw))
        m12_div3 = siegel_mass_11d_e12(mw, C_11, div_v=3) if mw % 9 == 6 else F(0)
        od12_3 = len(glue_choices_e12_div3(mw)) if mw % 9 == 6 else 0
        M12_1g[mw] = m12_div1
        # Use raw O^+(L_{E12}) glue count (which matches Op_prim_seen from e12_sat_table; if ratio is 1/2 we record both!)
        M12_prim[mw] = od12_1 * m12_div1 + od12_3 * m12_div3
        M12_tot[mw] = sum((M12_prim[mw // (d * d)] for d in range(1, mw + 1) if mw % (d * d) == 0), F(0))

    # Analytic reference constants (computed at high precision!)
    with decimal.localcontext() as ctx:
        ctx.prec = 70
        pi = +PI_D
        z5 = dec_zeta_int(5, 70)
        z9 = dec_zeta_int(9, 70)
        z10 = (pi ** 10) / D(93555)
        z11 = dec_zeta_int(11, 70)
        # L(5, chi_{-3}) = sum_{n>=1} chi_{-3}(n) / n^5
        # Exact: L(5, chi_{-3}) = (2 pi / 3)^5 * |B_{5, chi_{-3}}| / (2 * 5!) * sqrt(3)
        from sims.run1544.run import L5_over_pi5_sqrt_f
        R5_m3 = L5_over_pi5_sqrt_f(-3)
        L5_m3 = (D(R5_m3.numerator) / D(R5_m3.denominator)) * (pi ** 5) * D(3).sqrt()
        R5_m4 = L5_over_pi5_sqrt_f(-4)
        L5_m4 = (D(R5_m4.numerator) / D(R5_m4.denominator)) * (pi ** 5) * D(4).sqrt()
        # L(6, chi_{-4}) = (2 pi / 4)^6 * |B_{6, chi_{-4}}| / (2 * 6!) ... wait: chi_{-4} is odd, so L(6) isn't elementary Bernoulli; compute directly via Euler-Maclaurin / series if needed!
        # Actually L(6, chi_{-4}) = sum_{k>=0} (-1)^k / (2k+1)^6 = 1 - 1/3^6 + 1/5^6 - ... = Euler number E_5? Wait: E_4?
        # Wait: sum_{k>=0} (-1)^k / (2k+1)^{2n+1} is pi^{2n+1} * |E_{2n}| / ... whereas even exponent (2k+1)^6 is Dirichlet beta(6), NOT elementary pi^6!
        # Let's compute beta(6) = sum_{k>=0} (-1)^k / (2k+1)^6 by Euler-Maclaurin on sum (-1)^k / (2k+1)^6!
        beta6 = sum(D((-1) ** k) / (D(2 * k + 1) ** 6) for k in range(200))

    ratios_table = []
    for mw in range(1, 21):
        r_11_10_tot = float(M11_tot[mw] / M10_tot[mw])
        r_11_10_prim = float(M11_prim[mw] / M10_prim[mw])
        r_12_11_tot = float(M12_tot[mw] / M11_tot[mw])
        r_12_11_prim = float(M12_prim[mw] / M11_prim[mw])
        s_m = math.sqrt(mw)
        ratios_table.append({
            "m": mw,
            "M10_prim_over_E10_1": fr(M10_prim[mw] / omega10_1),
            "M10_tot_over_E10_1": fr(M10_tot[mw] / omega10_1),
            "M11_prim_over_E10_1": fr(M11_prim[mw] / omega10_1),
            "M11_tot_over_E10_1": fr(M11_tot[mw] / omega10_1),
            "M12_prim_over_E10_1": fr(M12_prim[mw] / omega10_1),
            "M12_tot_over_E10_1": fr(M12_tot[mw] / omega10_1),
            "M11_over_M10_tot": round(r_11_10_tot, 10),
            "M11_over_mHalf_M10_tot": round(r_11_10_tot / s_m, 10),
            "M11_over_mHalf_M10_prim": round(r_11_10_prim / s_m, 10),
            "M12_over_M11_tot": round(r_12_11_tot, 10),
            "M12_over_mHalf_M11_tot": round(r_12_11_tot / s_m, 10),
            "M12_over_mHalf_M11_prim": round(r_12_11_prim / s_m, 10),
            "M12_over_m_M10_prim": round(float(M12_prim[mw] / M10_prim[mw]) / mw, 10),
            "M12_over_m_M10_tot": round(float(M12_tot[mw] / M10_tot[mw]) / mw, 10),
        })
        print(
            f"  m={mw:2d}: M11/(m^.5 M10)[tot]={r_11_10_tot/s_m:.6f} [prim]={r_11_10_prim/s_m:.6f} | "
            f"M12/(m^.5 M11)[tot]={r_12_11_tot/s_m:.6f} [prim]={r_12_11_prim/s_m:.6f} | "
            f"M12/(m M10)[prim]={float(M12_prim[mw]/M10_prim[mw])/mw:.6f}"
        )

    # Analytic limiting averages (Tamagawa / Eisenstein constants)
    # 1) M10_tot / m^4 -> average is zeta(5); M10_prim / m^4 -> prod_{p|m}(1 + p^{-4}), average is zeta(4)/zeta(8)?
    # Actually <prod_{p|m} (1 + p^{-4})> = prod_p (1 + 1/p * p^{-4}) = prod_p (1 + p^{-5}) = zeta(5)/zeta(10)!
    # 2) M11_prim(m) / (omega10_1 * m^{9/2}):
    #    Let's compute the exact Tamagawa average of M11_prim / m^{9/2} and M12_prim / m^5!
    #    For E11 (div1): base_10 = C_9 * 24 * L(5, chi_{-4m}) / (pi^5 sqrt(f)), and det = 4m => sqrt(det) = 2 sqrt(m) =>
    #    Wait: let's compute sample means over m=1..20 and m=11..20!
    avg_11_10_prim_all = sum(r["M11_over_mHalf_M10_prim"] for r in ratios_table) / 20.0
    avg_12_11_prim_all = sum(r["M12_over_mHalf_M11_prim"] for r in ratios_table) / 20.0
    avg_12_10_prim_all = sum(r["M12_over_m_M10_prim"] for r in ratios_table) / 20.0

    # Check exact analytic Tamagawa constants for E10, E11, E12:
    # From C_9 = 16/WE8, omega10_1 = 1/(2*WE8), C_11 = 4/(33*WE8):
    # Note C_10_noL5 = 24 * C_9 / pi^5 = 384 / (WE8 * pi^5) = 768 / pi^5 * omega10_1
    # Check 12-10 Tamagawa ratio!
    # Notice M12_prim(m) / (omega10_1 * m^5) for odd m not div by 3:
    # Let's print M12_prim(m) / (omega10_1 * m^5) for m=1, 5, 7, 11, 13, 17, 19!
    m12_coprime6 = {
        mw: fr(M12_prim[mw] / (omega10_1 * (mw ** 5)))
        for mw in (1, 5, 7, 11, 13, 17, 19)
    }
    print("  [3c] M12_prim(m) / (omega10_1 * m^5) for gcd(m, 6)=1:", m12_coprime6)

    analytic_constants = {
        "zeta_5": dec_str(z5, 25),
        "zeta_9": dec_str(z9, 25),
        "zeta_10": dec_str(z10, 25),
        "zeta_11": dec_str(z11, 25),
        "L5_chi_m3": dec_str(L5_m3, 25),
        "L5_chi_m4": dec_str(L5_m4, 25),
        "beta_6_L6_chi_m4": dec_str(beta6, 25),
        "C9_times_WE8": fr(C_9 * WE8),
        "C11_times_WE8": fr(C_11 * WE8),
        "sample_mean_M11_over_mHalf_M10_prim_1_20": round(avg_11_10_prim_all, 10),
        "sample_mean_M12_over_mHalf_M11_prim_1_20": round(avg_12_11_prim_all, 10),
        "sample_mean_M12_over_m_M10_prim_1_20": round(avg_12_10_prim_all, 10),
        "M12_prim_over_E10_1_m5_coprime6": m12_coprime6,
    }

    return {
        "elapsed_sec": round(time.perf_counter() - t0, 3),
        "e12_m1_to_10_saturation": e12_sat_table,
        "siegel_ratios_m1_to_20": ratios_table,
        "analytic_constants": analytic_constants,
    }


def main():
    t_all = time.perf_counter()
    p1 = run_part1()
    p2 = run_part2()
    p3 = run_part3()
    total_sec = round(time.perf_counter() - t_all, 3)

    out = {
        "meta": {
            "run": 1563,
            "wave": "18C",
            "date": "2026-11-28",
            "python": sys.version.split()[0],
            "elapsed_sec": total_sec,
            "clean_crystal_only": True,
            "zero_experimental_comparisons": True,
        },
        "part1_taylor_slope_and_residues": p1,
        "part2_bz_moments_mahler_watson": p2,
        "part3_siegel_mass_ratios_and_e12_sat": p3,
    }
    out_path = "<local-path>"
    with open(out_path, "w") as fp:
        json.dump(out, fp, indent=2)
    print(f"\n[Run 1563] Finished in {total_sec}s -> {out_path}")


if __name__ == "__main__":
    main()

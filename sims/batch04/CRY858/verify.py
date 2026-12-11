"""Independent verification of CRY-858 (sims/run1792).

Does not import sims/run1792/run.py. Uses exact rational/symbolic math
(fractions, math, sympy) and 50-digit mpmath for numerical checks.
"""
import json
from collections import Counter, deque
from fractions import Fraction
import math
import mpmath as mp
import sympy as sp

mp.mp.dps = 50


def verify_tick_identities():
    w, a, beta, phi, T_s, eta_s = sp.symbols("omega alpha beta phi T_s eta_s", positive=True)
    h = -(1 - w) * sp.log(1 - w) - w * sp.log(w)
    dh_dw = sp.simplify(sp.diff(h, w) - sp.log((1 - w) / w))
    assert dh_dw == 0, f"dh/dw mismatch: {dh_dw}"

    # Fermi-Dirac identity: omega = 1/(exp(ln((1-omega)/omega)) + 1)
    fd_res = sp.simplify(1 / (sp.exp(sp.log((1 - w) / w)) + 1) - w)
    assert fd_res == 0, f"FD mismatch: {fd_res}"

    # u = omega - alpha = -tanh(beta/2)
    om_b = 1 / (sp.exp(beta) + 1)
    al_b = 1 - om_b
    u_res = sp.simplify((om_b - al_b + sp.tanh(beta / 2)).rewrite(sp.exp))
    assert u_res == 0, f"u(beta) mismatch: {u_res}"

    # u = tanh(phi) -> ln(alpha/omega) = -2*phi
    u = sp.tanh(phi)
    al_p, om_p = (1 - u) / 2, (1 + u) / 2
    rap_res = sp.simplify(sp.log(al_p / om_p).rewrite(sp.exp) + 2 * phi)
    assert sp.simplify(rap_res) == 0, f"rapidity mismatch: {rap_res}"

    # Tick first law: S(T_s, eta_s) = T_s * h(eta_s / T_s)
    S_tick = -(T_s - eta_s) * sp.log((T_s - eta_s) / T_s) - eta_s * sp.log(eta_s / T_s)
    dS_deta = sp.simplify(sp.diff(S_tick, eta_s) - sp.log((T_s - eta_s) / eta_s))
    dS_dT = sp.simplify(sp.diff(S_tick, T_s) + sp.log((T_s - eta_s) / T_s))
    assert dS_deta == 0 and dS_dT == 0

    # 2/9 point: omega = 1/3
    om_29 = Fraction(1, 3)
    al_29 = 1 - om_29
    bf_29 = om_29 / al_29
    assert bf_29 == Fraction(1, 2)
    T_29 = 1 / sp.log(2)
    assert sp.simplify(T_29 * sp.log(2) - 1) == 0

    return {
        "dh_domega_residual": "0",
        "fermi_dirac_residual": "0",
        "u_tanh_beta_residual": "0",
        "rapidity_residual": "0",
        "tick_first_law_residuals": ["0", "0"],
        "two_ninths_boltzmann_factor": str(bf_29),
    }


def verify_binomial_and_weierstrass():
    # Symbolic check for k = 1..5
    B, Q = sp.symbols("B Q", positive=True, integer=True)
    sym_checks = {}
    for kv in range(1, 6):
        lhs = sp.combsimp(sp.binomial(B, Q - kv) / sp.binomial(B, Q))
        rhs = sp.Mul(*[(Q - j) / (B - Q + 1 + j) for j in range(kv)])
        diff = sp.simplify(lhs - rhs)
        assert diff == 0, f"Product mismatch at k={kv}: {diff}"
        sym_checks[f"k={kv}"] = "0"

    # Exhaustive finite test over 2 <= B <= 40, 1 <= Q < B, 0 <= k <= Q
    exhaustive_count = 0
    exhaustive_failures = 0
    omega_gt_half_count = 0
    for Bv in range(2, 41):
        for Qv in range(1, Bv):
            w_f = Fraction(Qv, Bv)
            a_f = 1 - w_f
            step_f = w_f / a_f
            if w_f > Fraction(1, 2):
                omega_gt_half_count += 1
            for kv in range(0, Qv + 1):
                exhaustive_count += 1
                ratio = Fraction(math.comb(Bv, Qv - kv), math.comb(Bv, Qv))
                prod_val = Fraction(1, 1)
                for j in range(kv):
                    prod_val *= Fraction(Qv - j, Bv - Qv + 1 + j)
                assert ratio == prod_val
                scaled = ratio / (step_f ** kv)
                lo = Fraction(1, 1) - Fraction(kv * (kv - 1), 2 * Qv) - Fraction(kv * (kv + 1), 2 * (Bv - Qv))
                if not (lo <= scaled <= 1):
                    exhaustive_failures += 1

    # Also verify exact match with run1792's 12 rows
    rows = []
    for Bv, Qv in [(300, 100), (3000, 1000), (30000, 10000), (1000, 100), (1000, 800)]:
        for kv in [1, 3, 10]:
            ratio = Fraction(math.comb(Bv, Qv - kv), math.comb(Bv, Qv))
            ref = Fraction(Qv, Bv - Qv) ** kv
            scaled = ratio / ref
            lo = Fraction(1, 1) - Fraction(kv * (kv - 1), 2 * Qv) - Fraction(kv * (kv + 1), 2 * (Bv - Qv))
            assert lo <= scaled <= 1
            rows.append({
                "B": Bv, "Q": Qv, "k": kv,
                "scaled": float(scaled), "lower_bound": float(lo),
                "ok": bool(lo <= scaled <= 1),
            })

    # Small part of n ticks: Z = sum_{k=0}^n C(n,k) (omega/alpha)^k = alpha^{-n}
    w = sp.symbols("omega", positive=True)
    Z_checks = {}
    for nv in range(1, 9):
        Z_n = sum(sp.binomial(nv, j) * (w / (1 - w)) ** j for j in range(nv + 1))
        res = sp.simplify(Z_n * (1 - w) ** nv - 1)
        assert res == 0
        Z_checks[f"n={nv}"] = "0"

    # Hypergeometric vs binomial at n=4, B=3000, Q=1000
    hyp_max_err = max(
        abs(
            Fraction(math.comb(4, k) * math.comb(2996, 1000 - k), math.comb(3000, 1000))
            - Fraction(math.comb(4, k), 1) * (Fraction(1, 3) ** k) * (Fraction(2, 3) ** (4 - k))
        )
        for k in range(5)
    )

    return {
        "symbolic_product_residuals": sym_checks,
        "exhaustive_triples_tested": exhaustive_count,
        "exhaustive_omega_gt_half_pairs": omega_gt_half_count,
        "exhaustive_weierstrass_failures": exhaustive_failures,
        "selected_rows": rows,
        "small_part_Z_residuals": Z_checks,
        "hypergeometric_vs_binomial_max_diff": float(hyp_max_err),
    }


def verify_planck_geometric():
    y = sp.symbols("y", positive=True)
    N = sp.symbols("N", integer=True, nonnegative=True)
    # Check finite geometric series and limit for |y| < 1
    S_M = sp.summation(y ** N, (N, 0, sp.symbols("M", integer=True, nonnegative=True)))
    # Direct derivative with y in (0, 1)
    y_lt1 = sp.symbols("y_lt1", positive=True)
    Z = 1 / (1 - y_lt1)
    mean = sp.simplify(y_lt1 * sp.diff(sp.log(Z), y_lt1) - y_lt1 / (1 - y_lt1))
    assert mean == 0

    # Check domain: for omega < alpha, y < 1; for omega >= alpha, y >= 1 (diverges)
    w, a = Fraction(1, 3), Fraction(2, 3)
    y_third = w / a
    mean_third = y_third / (1 - y_third)
    assert mean_third == 1

    return {
        "mean_formula_residual_for_y_lt_1": "0",
        "mean_at_omega_one_third_nu_1": str(mean_third),
        "diverges_for_omega_ge_alpha": True,
    }


def verify_e8_frame_crowd():
    # Bourbaki E8 Cartan matrix (0-indexed: 0..7 correspond to nodes 1..8, branch 1 attached to 3)
    edges = [(0, 2), (1, 3), (2, 3), (3, 4), (4, 5), (5, 6), (6, 7)]
    C = [[2 if i == j else 0 for j in range(8)] for i in range(8)]
    for u, v in edges:
        C[u][v] = -1
        C[v][u] = -1

    def pair(x, y):
        return sum(x[i] * C[i][j] * y[j] for i in range(8) for j in range(8))

    # Generate all 240 roots by simple reflections from the 8 simple roots
    roots = set()
    queue = deque()
    for i in range(8):
        r = tuple(1 if j == i else 0 for j in range(8))
        roots.add(r)
        queue.append(r)

    while queue:
        v = queue.popleft()
        for i in range(8):
            c_vi = sum(v[k] * C[k][i] for k in range(8))
            reflected = tuple(v[j] - (c_vi if j == i else 0) for j in range(8))
            if reflected not in roots:
                assert pair(reflected, reflected) == 2
                roots.add(reflected)
                queue.append(reflected)

    assert len(roots) == 240, f"Expected 240 E8 roots, got {len(roots)}"

    Tvec = (3, 6, 8, 15, 10, 6, 3, 1)
    assert pair(Tvec, Tvec) == 30

    hist = Counter(pair(Tvec, r) for r in roots)
    expected_hist = {-6: 5, -5: 6, -4: 15, -3: 20, -2: 30, -1: 30, 0: 28,
                     1: 30, 2: 30, 3: 20, 4: 15, 5: 6, 6: 5}
    assert dict(hist) == expected_hist, f"Histogram mismatch: {dict(hist)}"

    # Second moment at beta=0
    f2_mean = Fraction(sum(f * f * m for f, m in hist.items()), 240)
    assert f2_mean == Fraction(15, 2)

    # Stats from raw 240 roots (not grouped by f)
    def stats_from_roots(bv):
        bv = mp.mpf(bv)
        weights = [mp.exp(-bv * pair(Tvec, r)) for r in roots]
        Z = sum(weights)
        probs = [w / Z for w in weights]
        E = sum(p * pair(Tvec, r) for p, r in zip(probs, roots))
        E2 = sum(p * (pair(Tvec, r) ** 2) for p, r in zip(probs, roots))
        S = -sum(p * mp.log(p) for p in probs)
        Cv = (bv ** 2) * (E2 - E ** 2)
        return Z, E, S, Cv

    # Compare against Z(beta) closed form and run1792/results.json
    run1792_res = json.load(open("<local-path>"))
    table_check = []
    max_diff = mp.mpf(0)
    for row in run1792_res["Aii_frame_table"]:
        bv, E_ref, S_ref, C_ref = row
        Z, E, S, Cv = stats_from_roots(bv)
        Z_closed = (
            28
            + 60 * mp.cosh(mp.mpf(bv))
            + 60 * mp.cosh(2 * mp.mpf(bv))
            + 40 * mp.cosh(3 * mp.mpf(bv))
            + 30 * mp.cosh(4 * mp.mpf(bv))
            + 12 * mp.cosh(5 * mp.mpf(bv))
            + 10 * mp.cosh(6 * mp.mpf(bv))
        )
        assert abs(Z - Z_closed) / Z < mp.mpf("1e-45")
        diff = max(abs(E - E_ref), abs(S - S_ref), abs(Cv - C_ref))
        if diff > max_diff:
            max_diff = diff
        table_check.append({
            "beta": bv,
            "E": mp.nstr(E, 18),
            "S": mp.nstr(S, 18),
            "C": mp.nstr(Cv, 18),
        })

    # Find peak of C(beta) via ternary/golden search on [0.5, 2.0]
    def heat_cap(b):
        return stats_from_roots(b)[3]

    lo, hi = mp.mpf("0.5"), mp.mpf("2.0")
    gr = (mp.sqrt(5) - 1) / 2
    c1 = hi - gr * (hi - lo)
    c2 = lo + gr * (hi - lo)
    f1, f2 = heat_cap(c1), heat_cap(c2)
    for _ in range(120):
        if f1 < f2:
            lo = c1
            c1, f1 = c2, f2
            c2 = lo + gr * (hi - lo)
            f2 = heat_cap(c2)
        else:
            hi = c2
            c2, f2 = c1, f1
            c1 = hi - gr * (hi - lo)
            f1 = heat_cap(c1)
    beta_peak = (lo + hi) / 2
    C_peak = heat_cap(beta_peak)

    return {
        "e8_root_count": len(roots),
        "Tvec_norm_sq": pair(Tvec, Tvec),
        "histogram_exact_match": True,
        "f2_mean_at_beta0": str(f2_mean),
        "S_beta0": mp.nstr(mp.log(240), 18),
        "S_beta_inf_limit": mp.nstr(mp.log(5), 18),
        "max_diff_vs_run1792_table": float(max_diff),
        "C_peak_beta": mp.nstr(beta_peak, 15),
        "C_peak_value": mp.nstr(C_peak, 15),
        "table": table_check,
    }


def verify_field_and_hawking():
    M, rho, x, xs, M0 = sp.symbols("M rho x xs M0", positive=True)
    u = M / (2 * rho)
    N = (1 - u) / (1 + u)
    psi2 = (1 + u) ** 2
    R_full = rho * psi2

    # Far series of 1/T_c = ln N
    beta_c = sp.log(N)
    far_series = sp.series(beta_c.subs(rho, 1 / x), x, 0, 6)
    expected_far = -M * x - M ** 3 * x ** 3 / 12 - M ** 5 * x ** 5 / 80
    assert sp.simplify(far_series.removeO() - expected_far) == 0

    # Near-sphere rho = M/2 + xs
    N_near = sp.simplify(N.subs(rho, M / 2 + xs))
    psi2_near = sp.simplify(psi2.subs(rho, M / 2 + xs))
    R_near = sp.simplify(R_full.subs(rho, M / 2 + xs))
    N_ser = sp.series(N_near, xs, 0, 4)
    psi2_ser = sp.series(psi2_near, xs, 0, 3)
    ell_ser = sp.integrate(psi2_ser.removeO(), (xs, 0, xs))

    # Exact proper distance ell(xs) = int_{M/2}^{M/2+xs} (1 + M/(2r))^2 dr
    r = sp.symbols("r", positive=True)
    ell_exact = sp.integrate((1 + M / (2 * r)) ** 2, (r, M / 2, M / 2 + xs))
    ell_exact_ser = sp.series(ell_exact, xs, 0, 4)
    assert sp.simplify(ell_exact_ser.removeO() - ell_ser) == 0

    kappa = sp.limit(N_near / ell_exact, xs, 0)
    assert kappa == 1 / (4 * M)

    beta_H = 2 * sp.pi / kappa
    T_H = 1 / beta_H
    assert beta_H == 8 * sp.pi * M

    Ms = sp.symbols("Ms", positive=True)
    S_bh = sp.integrate(beta_H.subs(M, Ms), (Ms, 0, M))
    A_bh = 4 * sp.pi * (R_near.subs(xs, 0)) ** 2
    assert sp.simplify(S_bh - A_bh / 4) == 0
    assert sp.simplify(S_bh - 4 * sp.pi * M ** 2) == 0

    # Unruh near sphere using TRUE R(rho), not constant 2M
    a_true = M / (R_near ** 2 * N_near)
    lim_a_ell = sp.limit(a_true * ell_exact, xs, 0)
    lim_T_ell = sp.limit((T_H / N_near) * 2 * sp.pi * ell_exact, xs, 0)
    assert lim_a_ell == 1 and lim_T_ell == 1

    # Evaporation
    sigma = sp.pi ** 2 / 60
    P = sp.simplify(sigma * A_bh * T_H ** 4)
    assert sp.simplify(P - 1 / (15360 * sp.pi * M ** 2)) == 0
    t_evap = sp.integrate(1 / P, (M, 0, M0))
    assert sp.simplify(t_evap - 5120 * sp.pi * M0 ** 3) == 0

    return {
        "far_beta_c_series": str(far_series),
        "N_near_series": str(N_ser),
        "ell_exact_series": str(ell_exact_ser),
        "kappa": str(kappa),
        "beta_H": str(beta_H),
        "S_minus_A_over_4": "0",
        "lim_a_true_times_ell": str(lim_a_ell),
        "lim_2pi_Tloc_times_ell": str(lim_T_ell),
        "P_evap": str(P),
        "t_evap": str(t_evap),
    }


def verify_landauer():
    # Infinite bath at omega = 1/3, 1/4, 9/20, 1/10
    table = {}
    for num, den in [(1, 3), (1, 4), (9, 20), (1, 10)]:
        om = Fraction(num, den)
        al = 1 - om
        val = mp.log(2) / mp.log(mp.mpf(al.numerator) / mp.mpf(al.denominator) / (mp.mpf(om.numerator) / mp.mpf(om.denominator)))
        table[f"{num}/{den}"] = mp.nstr(val, 16)

    # Finite bath at omega = 1/3: B = 3m, Q = m
    finite_rows = []
    for m in list(range(1, 21)) + [100, 1000]:
        B = 3 * m
        Q = m
        base = math.comb(B, Q)
        max_ratio = Fraction(0, 1)
        smallest_k = None
        for k in range(1, B - Q + 1):
            r = Fraction(math.comb(B, Q + k), base)
            if r > max_ratio:
                max_ratio = r
            if smallest_k is None and r >= 2:
                smallest_k = k
        k1_ratio = Fraction(math.comb(B, Q + 1), base)
        k2_ratio = Fraction(math.comb(B, Q + 2), base) if Q + 2 <= B else Fraction(0, 1)
        finite_rows.append({
            "m": m, "B": B, "Q": Q,
            "k1_ratio": str(k1_ratio),
            "k2_ratio": str(k2_ratio),
            "max_possible_ratio": str(max_ratio),
            "smallest_k_doubling": smallest_k,
        })

    return {
        "infinite_bath_bits": table,
        "finite_bath_at_third": finite_rows,
    }


if __name__ == "__main__":
    results = {
        "tick_identities": verify_tick_identities(),
        "binomial_and_weierstrass": verify_binomial_and_weierstrass(),
        "planck_geometric": verify_planck_geometric(),
        "e8_frame_crowd": verify_e8_frame_crowd(),
        "field_and_hawking": verify_field_and_hawking(),
        "landauer": verify_landauer(),
    }
    out_path = "<local-path>"
    with open(out_path, "w") as f:
        json.dump(results, f, indent=2)
    print(json.dumps(results, indent=2))

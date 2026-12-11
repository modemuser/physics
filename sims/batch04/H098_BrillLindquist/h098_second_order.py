"""H-098 at second order: Brill-Lindquist (1963) vs all candidate definitions of own mass
on the tower's metric and net without throats (CRY-739, CRY-775, CRY-793, CRY-818, CRY-572).
Exact symbolic derivations in sympy."""

import json
import sympy as sp

M1, M2, d, R, th, rho = sp.symbols("M1 M2 d R theta rho", positive=True)
m1, m2, lam, eps = sp.symbols("m1 m2 lambda eps", positive=True)


def invert_two_body_relation(f1_expr, order=4):
    """Given m_i = f(M_i, M_j, lam) where lam = 1/d and f(M_i, M_j, 0) = M_i,
    invert perturbatively to find M_i(m_1, m_2, lam) up to O(lam^order),
    and compute E_int = M_1 + M_2 - (m_1 + m_2) through O(lam^order)."""
    a = sp.symbols(f"a1:{order+2}")
    b = sp.symbols(f"b1:{order+2}")
    M1_ser = m1 + sum(a[k] * lam ** (k + 1) for k in range(order + 1))
    M2_ser = m2 + sum(b[k] * lam ** (k + 1) for k in range(order + 1))

    f2_expr = f1_expr.subs({M1: M2, M2: M1}, simultaneous=True)
    eq1 = sp.expand(sp.series(f1_expr.subs({M1: M1_ser, M2: M2_ser}), lam, 0, order + 2).removeO() - m1)
    eq2 = sp.expand(sp.series(f2_expr.subs({M1: M1_ser, M2: M2_ser}), lam, 0, order + 2).removeO() - m2)

    sol = {}
    for k in range(1, order + 2):
        c1 = sp.expand(eq1.subs(sol)).coeff(lam, k)
        c2 = sp.expand(eq2.subs(sol)).coeff(lam, k)
        s = sp.solve([c1, c2], [a[k - 1], b[k - 1]], dict=True)[0]
        sol.update(s)

    M1_sol = sp.expand(M1_ser.subs(sol))
    M2_sol = sp.expand(M2_ser.subs(sol))
    M1_sol = sp.series(M1_sol, lam, 0, order + 1).removeO()
    M2_sol = sp.series(M2_sol, lam, 0, order + 1).removeO()
    E_int = sp.expand(M1_sol + M2_sol - m1 - m2)
    E_int = sp.series(E_int, lam, 0, order + 1).removeO()
    return M1_sol, M2_sol, sp.collect(E_int, lam)


def run():
    out = {}

    # 1. Brill-Lindquist (1963) two-body data: psi = 1 + M1/(2 r1) + M2/(2 r2)
    r2 = sp.sqrt(R**2 + d**2 - 2 * R * d * sp.cos(th))
    psi_bl = 1 + M1 / (2 * R) + M2 / (2 * r2)

    # ADM mass at infinity: monopole of psi - 1
    psi_inf = psi_bl.subs(R, 1 / eps)
    avg_inf = sp.integrate(sp.series(psi_inf, eps, 0, 3).removeO() * sp.sin(th), (th, 0, sp.pi)) / 2
    M_ADM = sp.simplify(2 * sp.diff(avg_inf, eps).subs(eps, 0))
    assert sp.simplify(M_ADM - (M1 + M2)) == 0

    # Throat-measured bare mass at body 1's own asymptotically flat end via inversion R = (M1/2)^2 / rho
    A1 = M1 / 2
    psi_end1 = sp.simplify(psi_bl.subs(R, A1**2 / rho) * A1 / rho)
    psi_end1_inf = psi_end1.subs(rho, 1 / eps)
    ser_end1 = sp.series(psi_end1_inf, eps, 0, 3).removeO()
    avg_end1 = sp.integrate(sp.expand(ser_end1) * sp.sin(th), (th, 0, sp.pi)) / 2
    assert sp.simplify(avg_end1.subs(eps, 0) - 1) == 0
    m1_end = sp.factor(sp.simplify(2 * sp.diff(avg_end1, eps).subs(eps, 0)))
    m2_end = m1_end.subs({M1: M2, M2: M1}, simultaneous=True)
    E_BL_exact_params = sp.simplify(M_ADM - m1_end - m2_end)
    assert sp.simplify(E_BL_exact_params + M1 * M2 / d) == 0

    # Expand BL interaction energy in throat masses (m1, m2) through O(1/d^3)
    M1_bl, M2_bl, E_BL_ser = invert_two_body_relation(M1 * (1 + M2 * lam / 2), order=3)
    # Cross-check directly from -M1*M2/d
    E_BL_direct = sp.series(sp.expand(-M1_bl * M2_bl * lam), lam, 0, 4).removeO()
    assert sp.simplify(E_BL_ser - E_BL_direct) == 0

    # Equal-mass closed form for BL
    mq, Mq = sp.symbols("m M", positive=True)
    M_eq_bl = [s for s in sp.solve(sp.Eq(mq, Mq * (1 + Mq / (2 * d))), Mq) if s.is_positive is not False][0]
    E_eq_bl = sp.simplify(2 * M_eq_bl - 2 * mq)
    assert sp.simplify(E_eq_bl - (2 * sp.sqrt(d * (d + 2 * mq)) - 2 * d - 2 * mq)) == 0

    out["brill_lindquist"] = {
        "M_ADM": str(M_ADM),
        "m1_end": str(m1_end),
        "m2_end": str(m2_end),
        "E_int_params": str(E_BL_exact_params),
        "E_int_m_series_O3": str(sp.factor_terms(E_BL_ser)),
        "E_int_equal_mass_closed": str(E_eq_bl),
    }

    # 2. Tower's static metric & buffer-zone checks (CRY-640, CRY-775, CRY-793)
    x, y, z = sp.symbols("x y z", real=True)
    uf = sp.Function("u")(x, y, z)
    N_gen = (1 - uf) / (1 + uf)
    psi_gen = 1 + uf
    komar_vec = [sp.simplify(psi_gen**2 * sp.diff(N_gen, xi)) for xi in (x, y, z)]
    assert komar_vec == [-2 * sp.diff(uf, xi) for xi in (x, y, z)]

    # Buffer zone around body 1: r1 << d, external field u1 = M2/(2*d)
    u_ext = M2 / (2 * d)
    psi_ext = 1 + u_ext
    N_ext = sp.simplify((1 - u_ext) / (1 + u_ext))
    r1, r1_prop = sp.symbols("r1 r1_prop", positive=True)
    # Substitute r1 = r1_prop / psi_ext^2
    u_buf = u_ext + M1 / (2 * r1)
    psi_buf = (1 + u_buf).subs(r1, r1_prop / psi_ext**2)
    N_buf = ((1 - u_buf) / (1 + u_buf)).subs(r1, r1_prop / psi_ext**2)

    psi_buf_ratio = sp.simplify(sp.series(psi_buf / psi_ext, r1_prop, sp.oo, 2).removeO())
    N_buf_ratio = sp.simplify(sp.series(N_buf / N_ext, r1_prop, sp.oo, 2).removeO())
    # Express cleanly in 1/r1_prop
    psi_c0 = sp.simplify(sp.limit(psi_buf_ratio, r1_prop, sp.oo))
    psi_c1 = sp.simplify(sp.limit(r1_prop * (psi_buf_ratio - 1), r1_prop, sp.oo))
    N_c0 = sp.simplify(sp.limit(N_buf_ratio, r1_prop, sp.oo))
    N_c1 = sp.simplify(sp.limit(r1_prop * (N_buf_ratio - 1), r1_prop, sp.oo))
    assert sp.simplify(psi_c0 - 1) == 0 and sp.simplify(N_c0 - 1) == 0
    m1_ruler_buf = sp.simplify(2 * psi_c1)
    m1_clock_buf = sp.simplify(-N_c1)

    assert sp.simplify(m1_ruler_buf - M1 * psi_ext) == 0
    assert sp.simplify(m1_clock_buf - M1 / N_ext) == 0

    out["tower_metric_identities"] = {
        "komar_integrand_psi2_gradN": str(komar_vec),
        "buffer_psi_ratio": f"1 + ({m1_ruler_buf})/(2*r1_prop) + O(1/r1_prop^2)",
        "buffer_N_ratio": f"1 - ({m1_clock_buf})/r1_prop + O(1/r1_prop^2)",
        "m1_ruler_buf": str(m1_ruler_buf),
        "m1_clock_buf": str(m1_clock_buf),
    }

    # 3. Candidate definitions of m_i on the tower without throats
    u1_lam = M2 * lam / 2
    psi1_lam = 1 + u1_lam
    N1_lam = (1 - u1_lam) / (1 + u1_lam)
    two_alpha1_lam = 1 - u1_lam

    candidates_functional = {
        "C1_source_param_Komar": M1,
        "C2_buffer_proper_ruler": M1 * psi1_lam,
        "C3_buffer_proper_clock": M1 / N1_lam,
        "C4_clock_weighted_Komar": N1_lam * M1,
        "C5_inv_psi_sq": M1 / psi1_lam**2,
        "C6_inv_psi": M1 / psi1_lam,
        "C7a_inv_sqrt_N": M1 / sp.sqrt(N1_lam),
        "C7b_sqrt_N": sp.sqrt(N1_lam) * M1,
        "C8_net_shielding_CRY572_STA049": M1 / two_alpha1_lam,
        "C9_own_rate_TwoBodiesOwnRate": M1 * psi1_lam**2,
    }

    cand_results = {}
    cand_E_exprs = {}
    for name, expr in candidates_functional.items():
        M1_s, M2_s, E_s = invert_two_body_relation(expr, order=3)
        cand_E_exprs[name] = E_s
        c1 = sp.simplify(E_s.coeff(lam, 1))
        c2 = sp.factor(E_s.coeff(lam, 2))
        c3 = sp.factor(E_s.coeff(lam, 3))
        diff_O3 = sp.collect(sp.expand(E_s - E_BL_ser), lam)
        # Extract dimensionless coefficients relative to (-m1*m2), (+m1*m2*(m1+m2))
        k1 = sp.simplify(c1 / (-m1 * m2))
        k2 = sp.simplify(c2 / (m1 * m2 * (m1 + m2)))
        cand_results[name] = {
            "m1_of_M": str(expr),
            "M1_series": str(sp.collect(M1_s, lam)),
            "E_int_O3": str(sp.factor_terms(E_s)),
            "O1_coeff_of_(-m1*m2/d)": str(k1),
            "O2_coeff_of_(m1*m2*(m1+m2)/d^2)": str(k2),
            "O3_term": str(c3),
            "diff_from_BL_O3": str(sp.factor_terms(diff_O3)),
            "matches_BL_O1": sp.simplify(k1 - 1) == 0,
            "matches_BL_O2": sp.simplify(k1 - 1) == 0 and sp.simplify(k2 - sp.Rational(1, 2)) == 0,
        }

    # Check exact closed-form for C8 (STA-049) and exact identity C11 == C8 to all orders
    M1_c8_exact = m1 * (1 - m2 * lam / 2) / (1 - m1 * m2 * lam**2 / 4)
    M2_c8_exact = m2 * (1 - m1 * lam / 2) / (1 - m1 * m2 * lam**2 / 4)
    Mtot_c8_exact = sp.simplify(M1_c8_exact + M2_c8_exact)
    E_sta_closed = sp.series(Mtot_c8_exact - m1 - m2, lam, 0, 4).removeO()
    assert sp.simplify(cand_E_exprs["C8_net_shielding_CRY572_STA049"] - E_sta_closed) == 0
    # Exact differential identity: d(M_tot)/d(lam) = - M1(lam) * M2(lam) to ALL orders
    dMtot_dlam = sp.simplify(sp.diff(Mtot_c8_exact, lam) + M1_c8_exact * M2_c8_exact)
    assert dMtot_dlam == 0
    out["C8_equals_C11_all_orders_residual"] = str(dMtot_dlam)

    # 4. Stress-work candidates (Group III)
    # E_work(d) = - integral_d^inf (M1(s) * M2(s) / s^2) ds = + integral_inf^d (M1(s) * M2(s) / s^2) ds
    # Under u = 1/s (du = -ds/s^2, s from d to inf <-> u from lam = 1/d to 0):
    # E_work(lam) = + integral_lam^0 M1(u) * M2(u) du = - integral_0^lam M1(u) * M2(u) du
    u_var = sp.symbols("u_var", positive=True)

    # C10: fixed M_i = m_i
    E_c10 = -m1 * m2 * lam

    # C11: quasistatic stress-work with STA-049 running M_i(s)
    M1_c8, M2_c8, _ = invert_two_body_relation(M1 / two_alpha1_lam, order=3)
    prod_c8 = sp.series(sp.expand(M1_c8 * M2_c8), lam, 0, 3).removeO()
    E_c11 = sp.expand(-sp.integrate(prod_c8.subs(lam, u_var), (u_var, 0, lam)))

    # C12: quasistatic stress-work with BL-parameter running M_i(s)
    prod_bl = sp.series(sp.expand(M1_bl * M2_bl), lam, 0, 3).removeO()
    E_c12 = sp.expand(-sp.integrate(prod_bl.subs(lam, u_var), (u_var, 0, lam)))

    for name, E_w in [
        ("C10_stress_work_fixed_M", E_c10),
        ("C11_stress_work_STA049_running", E_c11),
        ("C12_stress_work_BL_running", E_c12),
    ]:
        E_w = sp.collect(sp.expand(E_w), lam)
        c1 = sp.simplify(E_w.coeff(lam, 1))
        c2 = sp.factor(E_w.coeff(lam, 2))
        c3 = sp.factor(E_w.coeff(lam, 3))
        k1 = sp.simplify(c1 / (-m1 * m2))
        k2 = sp.simplify(c2 / (m1 * m2 * (m1 + m2)))
        cand_results[name] = {
            "E_int_O3": str(sp.factor_terms(E_w)),
            "O1_coeff_of_(-m1*m2/d)": str(k1),
            "O2_coeff_of_(m1*m2*(m1+m2)/d^2)": str(k2),
            "O3_term": str(c3),
            "diff_from_BL_O3": str(sp.factor_terms(sp.collect(sp.expand(E_w - E_BL_ser), lam))),
            "matches_BL_O1": sp.simplify(k1 - 1) == 0,
            "matches_BL_O2": sp.simplify(k1 - 1) == 0 and sp.simplify(k2 - sp.Rational(1, 2)) == 0,
        }

    out["candidates"] = cand_results

    with open("<local-path>", "w") as f:
        json.dump(out, f, indent=2)

    print("=== BRILL-LINDQUIST ===")
    for k, v in out["brill_lindquist"].items():
        print(f"  {k}: {v}")
    print("\n=== TOWER METRIC IDENTITIES ===")
    for k, v in out["tower_metric_identities"].items():
        print(f"  {k}: {v}")
    print("\n=== CANDIDATES ===")
    for name, info in cand_results.items():
        print(
            f"  {name}: O1={info['O1_coeff_of_(-m1*m2/d)']}, "
            f"O2={info['O2_coeff_of_(m1*m2*(m1+m2)/d^2)']}, "
            f"matchO1={info['matches_BL_O1']}, matchO2={info['matches_BL_O2']}\n"
            f"    E_int = {info['E_int_O3']}"
        )


if __name__ == "__main__":
    run()

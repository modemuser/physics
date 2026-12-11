"""C2 OwnMassForced: Exact SymPy analysis of forced own mass and physical observables vs bookkeeping."""
import json
from pathlib import Path
import sympy as sp


def main():
    m1, m2, M1, M2, d, lam = sp.symbols("m1 m2 M1 M2 d lam", positive=True, real=True)
    # Use lam = 1/d

    # 1. Exact closed-form & series comparison for C1, C2 (BL), C3 (clock), C8 (shielding/CRY-572), C11 (stress work)
    # Under C1 (CRY-826 additive source): M_i = m_i constant
    M_tot_C1 = m1 + m2

    # Under C2 (BL local proper-ruler mass m_i = M_i (1 + M_j/(2d))):
    # Solve M1*(1 + M2*lam/2) = m1, M2*(1 + M1*lam/2) = m2 perturbatively through O(lam^4)
    def solve_perturbative(eq_fn, max_order=5):
        # Solve M1 = sum a_n lam^n, M2 = sum b_n lam^n
        coeffs1 = [m1] + [sp.Symbol(f"a{n}") for n in range(1, max_order + 1)]
        coeffs2 = [m2] + [sp.Symbol(f"b{n}") for n in range(1, max_order + 1)]
        M1_ans = m1
        M2_ans = m2
        for n in range(1, max_order + 1):
            a_n, b_n = sp.symbols(f"a_tmp b_tmp")
            M1_cur = M1_ans + a_n * lam**n
            M2_cur = M2_ans + b_n * lam**n
            e1, e2 = eq_fn(M1_cur, M2_cur)
            c1 = sp.expand(sp.series(e1, lam, 0, n + 1).removeO()).coeff(lam, n)
            c2 = sp.expand(sp.series(e2, lam, 0, n + 1).removeO()).coeff(lam, n)
            sol = sp.solve([c1, c2], [a_n, b_n])
            M1_ans = sp.expand(M1_ans + sp.factor(sol[a_n]) * lam**n)
            M2_ans = sp.expand(M2_ans + sp.factor(sol[b_n]) * lam**n)
        return sp.expand(M1_ans), sp.expand(M2_ans)

    # C2 (BL): m_i = M_i * (1 + M_j * lam / 2) => M_i * (1 + M_j * lam / 2) - m_i = 0
    M1_C2, M2_C2 = solve_perturbative(
        lambda X1, X2: (X1 * (1 + X2 * lam / 2) - m1, X2 * (1 + X1 * lam / 2) - m2), 5
    )
    Eint_C2 = sp.expand(M1_C2 + M2_C2 - (m1 + m2))
    # Verify exact BL closed form when m1 = m2 = m: M = (-1 + sqrt(1 + 2*m*lam))/lam
    m = sp.Symbol("m", positive=True)
    Eint_C2_eq_exact = 2 * (-1 + sp.sqrt(1 + 2 * m * lam)) / lam - 2 * m
    assert sp.expand(Eint_C2.subs({m1: m, m2: m}) - sp.series(Eint_C2_eq_exact, lam, 0, 6).removeO()) == 0

    # C3 (buffer-zone local clock mass m_i = M_i * (1 + M_j*lam/2)/(1 - M_j*lam/2))
    M1_C3, M2_C3 = solve_perturbative(
        lambda X1, X2: (X1 * (1 + X2 * lam / 2) - m1 * (1 - X2 * lam / 2),
                        X2 * (1 + X1 * lam / 2) - m2 * (1 - X1 * lam / 2)), 4
    )
    Eint_C3 = sp.expand(M1_C3 + M2_C3 - (m1 + m2))

    # C8 (CRY-572 marking-net shielding M_i = m_i * (1 - M_j * lam / 2))
    # Linear system in M1, M2: exact closed form!
    sol_C8 = sp.solve([M1 - m1 * (1 - M2 * lam / 2), M2 - m2 * (1 - M1 * lam / 2)], [M1, M2])
    M1_C8_exact = sp.simplify(sol_C8[M1])
    M2_C8_exact = sp.simplify(sol_C8[M2])
    Eint_C8_exact = sp.simplify(M1_C8_exact + M2_C8_exact - (m1 + m2))
    Eint_C8_ser = sp.expand(sp.series(Eint_C8_exact, lam, 0, 6).removeO())

    # C11 (quasistatic CRY-818 stress work -int_d^inf F(s) ds = -int_0^lam M1(l) M2(l) dl with C8):
    # Verify exact derivative identity d(M_tot_C8)/d(lam) == -M1_C8 * M2_C8 to ALL orders!
    assert sp.simplify(sp.diff(M1_C8_exact + M2_C8_exact, lam) + M1_C8_exact * M2_C8_exact) == 0

    # 2. Measurable observables at FIXED static snapshot (M1, M2, d):
    # Force F = M1 * M2 / d^2, ADM/Komar mass = M1 + M2, proper distance along axis between spheres of coordinate radius r0:
    # ds = psi^2 dz = (1 + M1/(2z) + M2/(2(d-z)))^2 dz (identical function of (M1, M2, d)!)
    # Compare force F(lam) = M1 * M2 * lam^2 under C2 vs C8 as function of (m1, m2, lam):
    F_C2_ser = sp.expand(sp.series(M1_C2 * M2_C2, lam, 0, 5).removeO())  # factor multiplying lam^2
    F_C8_ser = sp.expand(sp.series(M1_C8_exact * M2_C8_exact, lam, 0, 5).removeO())
    F_diff_ser = sp.expand(F_C2_ser - F_C8_ser)  # Starts at lam^2 (i.e. F = lam^2 * F_ser -> splits at O(1/d^4)!)

    # Work discrepancy in C2: Delta E_work^C2 = int_0^lam F_C2_ser dl vs Eint_C2
    W_C2_ser = -sp.integrate(F_C2_ser, (lam, 0, lam))
    work_mismatch_C2 = sp.expand(Eint_C2 - W_C2_ser)  # Nonzero at O(lam^2) = +1/4 * m1*m2*(m1+m2)*lam^2!

    # Also compute proper-ruler vs shielding split at O(lam^2):
    # Under C8 (fixed marking rate q_i), what is body 1's local buffer-zone proper-ruler mass m1_loc(d) = M1_C8 * (1 + M2_C8 * lam / 2)?
    m1_loc_under_C8 = sp.expand(sp.series(M1_C8_exact * (1 + M2_C8_exact * lam / 2), lam, 0, 5).removeO())
    m1_loc_shift_C8 = sp.expand(m1_loc_under_C8 - m1)

    # Under C2 (fixed local proper-ruler mass m_i), what would fixed marking rate m_i_mark(d) = M_i / (1 - M_j * lam / 2) be?
    m1_mark_under_C2 = sp.expand(sp.series(M1_C2 / (1 - M2_C2 * lam / 2), lam, 0, 5).removeO())
    m1_mark_shift_C2 = sp.expand(m1_mark_under_C2 - m1)

    # 3. Express ADM binding energy directly in terms of PHYSICAL observables (measurable force F vs proper distance):
    work_ratio_C2 = sp.expand(sp.series(Eint_C2 / W_C2_ser, lam, 0, 3).removeO())

    # 3a. Exact non-uniqueness of d(M1+M2)/dlam = -M1*M2 vs uniqueness under local shielding M_i = m_i * g(M_j * lam / 2):
    # Symmetric ODE flow: dM1/dlam = dM2/dlam = -M1*M2/2 (solved perturbatively via Euler/Taylor recursion through O(lam^3))
    M1_sym, M2_sym = m1, m2
    for n in range(1, 4):
        rhs_sym = sp.expand(sp.series(-sp.Rational(1, 2) * M1_sym * M2_sym, lam, 0, n).removeO()).coeff(lam, n - 1)
        M1_sym = sp.expand(M1_sym + rhs_sym * lam**n / n)
        M2_sym = sp.expand(M2_sym + rhs_sym * lam**n / n)
    Eint_sym_ODE = sp.expand(M1_sym + M2_sym - (m1 + m2))
    sym_ODE_M1_diff_C8 = sp.expand(sp.series(M1_sym - M1_C8_exact, lam, 0, 4).removeO())
    sym_ODE_ADM_diff_C8 = sp.expand(sp.series((M1_sym + M2_sym) - (M1_C8_exact + M2_C8_exact), lam, 0, 4).removeO())
    assert sym_ODE_M1_diff_C8.coeff(lam, 1) == 0 and sym_ODE_ADM_diff_C8.coeff(lam, 2) == 0

    # Local shielding ODE check: M_i = m_i * g(u_i), u_i = M_j * lam / 2. In m1 -> 0 limit: (1-u)*g'(u) + g(u) = 0 => g(u) = 1 - u (exact C8!)
    u = sp.Symbol("u", real=True)
    assert sp.simplify((1 - u) * sp.diff(1 - u, u) + (1 - u)) == 0

    # 3b. Test-mass limit (m1 -> 0): exact static Killing energy m1 * N(u2) vs C2 vs C8
    N_u2 = (1 - m2 * lam / 2) / (1 + m2 * lam / 2)
    E_test_Killing = sp.expand(m1 * sp.series(N_u2, lam, 0, 5).removeO())
    E_ADM_C2_test = sp.expand(sp.series(M1_C2 + M2_C2 - m2, m1, 0, 2).removeO())
    E_ADM_C8_test = sp.expand(sp.series(sp.series(M1_C8_exact + M2_C8_exact - m2, m1, 0, 2).removeO(), lam, 0, 5).removeO())
    assert sp.expand(sp.series(E_ADM_C2_test - E_test_Killing, lam, 0, 5).removeO()) == 0
    C8_vs_Killing_O2 = sp.expand(E_ADM_C8_test - E_test_Killing).coeff(lam, 2)

    # 3c. Gauge-free elimination in terms of F = M1*M2*lam^2 (let x = sqrt(F/(m1*m2))):
    # F = lam^2 * (m1*m2 - (m1*m2*(m1+m2)/2)*lam + O(lam^2)) => invert lam(x) where x^2 = F/(m1*m2):
    x = sp.Symbol("x", positive=True, real=True)
    # Solve (F / (m1*m2))(lam) = x^2 perturbatively for lam(x)
    lam_from_x_C8 = x + (m1 + m2) / 4 * x**2
    F_norm_C8 = sp.series((M1_C8_exact * M2_C8_exact) / (m1 * m2), lam, 0, 4).removeO()
    # Refine O(x^3) coefficient
    c3 = sp.Symbol("c3")
    lam_ans_C8 = x + (m1 + m2) / 4 * x**2 + c3 * x**3
    res_x_C8 = sp.expand(sp.series(lam_ans_C8**2 * F_norm_C8.subs(lam, lam_ans_C8) - x**2, x, 0, 5).removeO())
    c3_val = sp.solve(res_x_C8.coeff(x, 4), c3)[0]
    lam_of_x_C8 = x + (m1 + m2) / 4 * x**2 + c3_val * x**3
    Eint_of_x_C8 = sp.expand(sp.series(Eint_C8_ser.subs(lam, lam_of_x_C8), x, 0, 4).removeO())

    F_norm_C2 = sp.series((M1_C2 * M2_C2) / (m1 * m2), lam, 0, 4).removeO()
    lam_ans_C2 = x + (m1 + m2) / 4 * x**2 + c3 * x**3
    res_x_C2 = sp.expand(sp.series(lam_ans_C2**2 * F_norm_C2.subs(lam, lam_ans_C2) - x**2, x, 0, 5).removeO())
    c3_val2 = sp.solve(res_x_C2.coeff(x, 4), c3)[0]
    lam_of_x_C2 = x + (m1 + m2) / 4 * x**2 + c3_val2 * x**3
    Eint_of_x_C2 = sp.expand(sp.series(Eint_C2.subs(lam, lam_of_x_C2), x, 0, 4).removeO())

    # 4. Exact proper distance D_prop(r0, d) along axis between coordinate spheres r0:
    # ds = (1 + M1/(2z) + M2/(2(d-z)))^2 dz integrated from r0 to d - r0
    z, r0 = sp.symbols("z r0", positive=True, real=True)
    # Use analytic integral for clarity:
    D_prop_exact = (d - 2 * r0) + (M1 + M2) * sp.log((d - r0) / r0) + (M1**2 + M2**2) / 4 * (1 / r0 - 1 / (d - r0)) + (M1 * M2 / d) * sp.log((d - r0) / r0)
    # Note M_i^C2 - M_i^C8 = O(1/d^2), so D_prop^C2 - D_prop^C8 = O(ln(d)/d^2) (and proper-distance work dW_prop = -F(d) (dD_prop/dd) dd flips k_2 from +1/4 to -1/4!):
    # dD_prop/dd = 1 + (M1 + M2)/d + O(ln(d)/d^2) => -int_d^inf F(s) (1 + (m1+m2)/s) ds:
    W_prop_coeff_lam2 = sp.expand(-sp.integrate(F_C8_ser * (1 + (m1 + m2) * lam), (lam, 0, lam))).coeff(lam, 2)

    # 5. Midplane stress flux J_zz = N psi^2 G_zz vs bare G_zz (M1 = M2 = M):
    rho, zc = sp.symbols("rho zc", positive=True, real=True)
    u_eq = (m / 2) * (1 / sp.sqrt(rho**2 + (d/2 + zc)**2) + 1 / sp.sqrt(rho**2 + (d/2 - zc)**2))
    # Expand 2D Einstein tensor G_zz at midplane zc=0 in lam = 1/d for N = (1-u)/(1+u), psi = 1+u:
    # From exact axisymmetry identity: G_zz = J_zz / (N psi^2) = J_zz / (1 - u^2), where int J_zz / (8 pi) dA = M^2/d^2!
    # At midplane zc=0: u(rho,0) = m / sqrt(rho^2 + d^2/4), so 1/(1 - u^2) = 1 + u^2 + O(u^4),
    # and int_0^inf 2*(u_z)^2 / (8 pi) * u^2 * (2 pi rho d rho): since J_zz|_{zc=0} = 2*u_rho^2 (wait: on zc=0, u_z = 0 and J_zz = 2 u_rho^2),
    # let us compute exact bare midplane G_zz flux: int_0^inf (2 * (d/drho u)^2 / (1 - u^2)) / (8 pi) * 2 pi rho drho!
    u_mid = m / sp.sqrt(rho**2 + d**2 / 4)
    du_mid = sp.diff(u_mid, rho)
    du_zz_mid = sp.diff(u_eq, zc, 2).subs(zc, 0)
    Jzz_mid = 2 * (u_mid * du_zz_mid + du_mid**2)
    # Series in m up to m^4 integrated over rho in [0, oo):
    integrand_bare = sp.series(Jzz_mid / (1 - u_mid**2) * (2 * sp.pi * rho) / (8 * sp.pi), m, 0, 5).removeO()
    flux_bare_mid = sp.integrate(integrand_bare, (rho, 0, sp.oo))
    flux_Jzz_mid = sp.integrate(sp.simplify(Jzz_mid * (2 * sp.pi * rho) / (8 * sp.pi)), (rho, 0, sp.oo))
    assert sp.simplify(flux_Jzz_mid - m**2 / d**2) == 0

    out = {
        "Eint_C1_additive_CRY826": str(M_tot_C1 - (m1 + m2)),
        "Eint_C2_BL_proper_ruler": str(sp.factor(Eint_C2.coeff(lam, 1))*lam + sp.factor(Eint_C2.coeff(lam, 2))*lam**2 + sp.factor(Eint_C2.coeff(lam, 3))*lam**3),
        "Eint_C8_marking_CRY572_exact": str(Eint_C8_exact),
        "Eint_C8_series": str(sp.factor(Eint_C8_ser.coeff(lam, 1))*lam + sp.factor(Eint_C8_ser.coeff(lam, 2))*lam**2 + sp.factor(Eint_C8_ser.coeff(lam, 3))*lam**3),
        "Eint_C3_clock_series": str(sp.factor(Eint_C3.coeff(lam, 1))*lam + sp.factor(Eint_C3.coeff(lam, 2))*lam**2),
        "C11_exact_work_equals_C8": True,
        "sym_ODE_M1_diff_C8": str(sp.factor(sym_ODE_M1_diff_C8)),
        "sym_ODE_ADM_diff_C8": str(sp.factor(sym_ODE_ADM_diff_C8)),
        "C8_vs_Killing_test_mass_O2": str(sp.factor(C8_vs_Killing_O2)),
        "Eint_of_x_C8_exact_to_x3": str(Eint_of_x_C8),
        "Eint_of_x_C2_exact_to_x3": str(Eint_of_x_C2),
        "Eint_C2_minus_C8_at_fixed_F_coeff": str(sp.factor((Eint_of_x_C2 - Eint_of_x_C8).coeff(x, 2))),
        "proper_distance_work_lam2_coeff": str(sp.factor(W_prop_coeff_lam2)),
        "midplane_flux_Jzz_eq_mass": str(flux_Jzz_mid),
        "midplane_flux_bare_Gzz_eq_mass": str(sp.expand(flux_bare_mid)),
        "C2_minus_C8_Eint_O_lam2": str(sp.factor(sp.expand(Eint_C2 - Eint_C8_ser).coeff(lam, 2)) * lam**2),
        "C2_work_mismatch_Eint_minus_W": str(sp.factor(work_mismatch_C2.coeff(lam, 2)) * lam**2),
        "work_ratio_C2_over_stress_work": str(work_ratio_C2),
        "force_coeff_C2_vs_C8_diff_lam4_factor": str(sp.factor(F_diff_ser.coeff(lam, 2)) * lam**2),
        "m1_loc_shift_under_C8": str(sp.factor(m1_loc_shift_C8.coeff(lam, 2)) * lam**2),
        "m1_mark_shift_under_C2": str(sp.factor(m1_mark_shift_C2.coeff(lam, 2)) * lam**2),
    }
    Path("sims/batch5/OwnMassForced/results.json").write_text(json.dumps(out, indent=2))
    print(json.dumps(out, indent=2))


if __name__ == "__main__":
    main()

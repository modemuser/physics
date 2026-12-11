"""A4 EvenBackground: divergence of uniform steady sources, clock/ruler curvature, and cosmological-constant conditions."""
import json
from pathlib import Path
import sympy as sp


def check_discrete_divergence():
    L_size = 2
    n_sites = L_size**3
    L_mat = sp.zeros(n_sites, n_sites)
    steps = [(1, 0, 0), (-1, 0, 0), (0, 1, 0), (0, -1, 0), (0, 0, 1), (0, 0, -1), (1, 1, 1), (-1, -1, -1)]
    def idx(x, y, z):
        return ((x % L_size) * L_size + (y % L_size)) * L_size + (z % L_size)
    for x in range(L_size):
        for y in range(L_size):
            for z in range(L_size):
                i = idx(x, y, z)
                L_mat[i, i] = 8
                for dx, dy, dz in steps:
                    j = idx(x + dx, y + dy, z + dz)
                    L_mat[i, j] -= 1
    ones = sp.ones(n_sites, 1)
    assert L_mat * ones == sp.zeros(n_sites, 1)
    assert ones.T * L_mat == sp.zeros(1, n_sites)
    assert sp.Matrix.hstack(L_mat, ones).rank() == L_mat.rank() + 1

    R, r, C = sp.symbols("R r C", positive=True)
    S_d3 = sp.integrate(4 * sp.pi * r**2 * (C / r), (r, 0, R))
    S_d7 = sp.integrate((2 * sp.pi**(sp.Rational(7, 2)) / sp.gamma(sp.Rational(7, 2))) * r**6 * (C / r**5), (r, 0, R))
    assert sp.simplify(S_d3 - 2 * sp.pi * C * R**2) == 0
    assert sp.simplify(S_d7 - sp.Rational(8, 15) * sp.pi**3 * C * R**2) == 0

    return {
        "finite_periodic_net_solvable": False,
        "rank_L": int(L_mat.rank()),
        "rank_augmented_with_ones": int(sp.Matrix.hstack(L_mat, ones).rank()),
        "ball_integral_d3": str(S_d3),
        "ball_integral_d7": str(S_d7),
    }


def einstein_tensor_metric(g_diag, coords):
    """Exact mixed Einstein tensor G^mu_nu for diagonal metric."""
    n = 4
    g = sp.diag(*g_diag)
    ginv = sp.diag(*[1 / entry for entry in g_diag])
    Gamma = [[[sp.Integer(0) for _ in range(n)] for _ in range(n)] for _ in range(n)]
    for lam in range(n):
        for mu in range(n):
            for nu in range(mu, n):
                val = sp.Integer(0)
                if ginv[lam, lam] != 0:
                    val = sp.Rational(1, 2) * ginv[lam, lam] * (
                        sp.diff(g[lam, mu], coords[nu])
                        + sp.diff(g[lam, nu], coords[mu])
                        - sp.diff(g[mu, nu], coords[lam])
                    )
                val = sp.cancel(val)
                Gamma[lam][mu][nu] = val
                Gamma[lam][nu][mu] = val

    Ric = sp.zeros(n, n)
    for mu in range(n):
        for nu in range(mu, n):
            val = sp.Integer(0)
            for lam in range(n):
                val += sp.diff(Gamma[lam][mu][nu], coords[lam]) - sp.diff(Gamma[lam][mu][lam], coords[nu])
                for sig in range(n):
                    val += Gamma[lam][lam][sig] * Gamma[sig][mu][nu] - Gamma[lam][nu][sig] * Gamma[sig][mu][lam]
            val = sp.cancel(val)
            Ric[mu, nu] = val
            Ric[nu, mu] = val

    R_scalar = sp.cancel(sum(ginv[mu, mu] * Ric[mu, mu] for mu in range(n)))
    G_dn = sp.Matrix(n, n, lambda mu, nu: sp.cancel(Ric[mu, nu] - sp.Rational(1, 2) * g[mu, nu] * R_scalar))
    G_mix = sp.Matrix(n, n, lambda mu, nu: sp.simplify(ginv[mu, mu] * G_dn[mu, nu]))
    return G_dn, G_mix, R_scalar


def analyze_metrics():
    t, r, th, ph = sp.symbols("t r theta phi", positive=True)
    sph_coords = (t, r, th, ph)
    x, y, z = sp.symbols("x y z", real=True)
    cart_coords = (t, x, y, z)

    def sph_g(N_expr, a_expr):
        return [-N_expr**2, a_expr**2, a_expr**2 * r**2, a_expr**2 * r**2 * sp.sin(th)**2]

    # 1. Constant even background u_bg
    u_bg = sp.Symbol("u_bg", real=True)
    _, Gmix_c, _ = einstein_tensor_metric(sph_g((1 - u_bg) / (1 + u_bg), (1 + u_bg)**2), sph_coords)
    assert Gmix_c == sp.zeros(4, 4)

    # 2. Constant u_bg + point mass M/(2r)
    M = sp.Symbol("M", positive=True)
    u_sh = u_bg + M / (2 * r)
    _, Gmix_sh, _ = einstein_tensor_metric(sph_g((1 - u_sh) / (1 + u_sh), (1 + u_sh)**2), sph_coords)
    Gmix_sh = sp.factor(Gmix_sh)
    assert Gmix_sh[0, 0] == 0
    assert Gmix_sh[1, 1].subs(u_bg, 0) == 0

    # 3. Static isotropic de Sitter vs tower quadratic u(r) = +- H^2 r^2 / 4
    H = sp.Symbol("H", positive=True)
    _, Gmix_dS, _ = einstein_tensor_metric(
        sph_g((1 - H**2 * r**2 / 4) / (1 + H**2 * r**2 / 4), 1 / (1 + H**2 * r**2 / 4)),
        sph_coords,
    )
    assert Gmix_dS == -3 * H**2 * sp.eye(4)

    u_q = H**2 * r**2 / 4
    _, Gmix_tw_q, _ = einstein_tensor_metric(sph_g((1 - u_q) / (1 + u_q), (1 + u_q)**2), sph_coords)
    rho_tw_q = sp.series(-Gmix_tw_q[0, 0] / (8 * sp.pi), H, 0, 5)
    pr_tw_q = sp.series(Gmix_tw_q[1, 1] / (8 * sp.pi), H, 0, 5)
    pt_tw_q = sp.series(Gmix_tw_q[2, 2] / (8 * sp.pi), H, 0, 5)

    u_qn = -H**2 * r**2 / 4
    _, Gmix_tw_qn, _ = einstein_tensor_metric(sph_g((1 - u_qn) / (1 + u_qn), (1 + u_qn)**2), sph_coords)
    rho_tw_qn = sp.series(-Gmix_tw_qn[0, 0] / (8 * sp.pi), H, 0, 5)
    pr_tw_qn = sp.series(Gmix_tw_qn[1, 1] / (8 * sp.pi), H, 0, 5)
    pt_tw_qn = sp.series(Gmix_tw_qn[2, 2] / (8 * sp.pi), H, 0, 5)

    # 4. Homogeneous time-dependent u(t) (FLRW)
    u_fn = sp.Function("u")(t)
    N_t = (1 - u_fn) / (1 + u_fn)
    a_t = (1 + u_fn)**2
    _, Gmix_t, _ = einstein_tensor_metric([-N_t**2, a_t**2, a_t**2, a_t**2], cart_coords)
    G00_t = sp.factor(Gmix_t[0, 0])
    G11_t = sp.factor(Gmix_t[1, 1])
    udot = sp.diff(u_fn, t)
    H_cos = 2 * udot / (1 - u_fn)
    assert sp.simplify(G00_t + 3 * H_cos**2) == 0
    w_t = sp.simplify(-G11_t / G00_t)
    cc_cond = sp.factor(sp.simplify(G11_t - G00_t))
    dH_dt = sp.factor(sp.diff(H_cos, t))

    u0, H0 = sp.symbols("u0 H0", real=True)
    u_cc_sol = 1 - (1 - u0) * sp.exp(-H0 * t / 2)
    assert sp.simplify((2 * sp.diff(u_cc_sol, t) / (1 - u_cc_sol)) - H0) == 0
    assert sp.simplify(Gmix_t.subs(u_fn, u_cc_sol).doit()) == -3 * H0**2 * sp.eye(4)

    gamma = sp.Symbol("gamma", positive=True)
    w_linear = sp.simplify(w_t.subs(u_fn, u0 + gamma * t).doit())

    return {
        "constant_u_bg_G": str(Gmix_c),
        "shifted_schwarzschild_G": [str(Gmix_sh[i, i]) for i in range(4)],
        "static_dS_verified": True,
        "tower_static_plus_quad": {
            "G00": str(sp.factor(Gmix_tw_q[0, 0])),
            "Grr": str(sp.factor(Gmix_tw_q[1, 1])),
            "Gtt": str(sp.factor(Gmix_tw_q[2, 2])),
            "small_H_rho": str(rho_tw_q),
            "small_H_pr": str(pr_tw_q),
            "small_H_pt": str(pt_tw_q),
        },
        "tower_static_minus_quad": {
            "small_H_rho": str(rho_tw_qn),
            "small_H_pr": str(pr_tw_qn),
            "small_H_pt": str(pt_tw_qn),
        },
        "flrw_u_of_t": {
            "G0_0": str(G00_t),
            "G1_1": str(G11_t),
            "H_cosmic": str(H_cos),
            "w_p_over_rho": str(w_t),
            "G11_minus_G00": str(cc_cond),
            "dH_dt": str(dH_dt),
            "cc_solution_u_of_t": str(u_cc_sol),
            "linear_u_w": str(w_linear),
        },
    }


def main():
    div_res = check_discrete_divergence()
    met_res = analyze_metrics()
    out = {"divergence_check": div_res, "metric_analysis": met_res}
    Path("sims/batch5/EvenBackground/results.json").write_text(json.dumps(out, indent=2))
    print(json.dumps(out, indent=2))


if __name__ == "__main__":
    main()

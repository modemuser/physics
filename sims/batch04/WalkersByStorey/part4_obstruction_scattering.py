"""Part 4: Obstruction for d in {2,4,5,6,8} and pure scattering walk W_d(p) for d = 1..8."""
import json
import numpy as np
import sympy as sp


def verify_obstruction():
    """Verify exact obstructions for d = 2, 4, 5, 6, 8."""
    # Even d (odd n = d+1): det(L^2) = det(-I_n) = (-1)^n = -1, while det(L)^2 >= 0 over R.
    # d = 5 (n = 6): if L_1..L_5 in M_6(R) satisfy L_a^2 = -I_6 and L_a L_b = -L_b L_a,
    # then P = L_1 L_2 L_3 L_4 L_5 satisfies:
    #   P^2 = (-1)^(5*4/2) * (-1)^5 * I_6 = (+1)*(-1)*I_6 = -I_6,
    #   P L_a = (-1)^4 L_a P = +L_a P for all a = 1..5.
    # Thus R^6 becomes C^3 with complex structure J = P, and L_1, L_2 are C-linear operators on C^3
    # satisfying L_1^2 = L_2^2 = -I_3 and L_1 L_2 = -L_2 L_1.
    # On C^3, L_1 has eigenvalues +-i; L_2 maps the +i eigenspace isomorphically onto the -i eigenspace,
    # forcing dim_C(E_+i) = dim_C(E_-i) = 3/2, impossible!
    # Also check Radon-Hurwitz number rho(n) - 1:
    def radon_hurwitz(n):
        # n = (odd) * 2^(4a + b) with 0 <= b <= 3 -> rho(n) = 8a + 2^b
        k = 0
        m = n
        while m % 2 == 0:
            m //= 2
            k += 1
        a, b = divmod(k, 4)
        return 8 * a + (2 ** b)

    obs = {}
    for d in range(1, 9):
        n = d + 1
        max_anticomm = radon_hurwitz(n) - 1
        obs[str(d)] = {
            "n_forward_links": n,
            "radon_hurwitz_max_anticommuting": max_anticomm,
            "possible_d_units_on_Rn": d <= max_anticomm,
            "obstruction": (
                "none (division algebra)" if d <= max_anticomm else (
                    "n = d+1 is odd: det(L^2) = -1 != det(L)^2 >= 0"
                    if n % 2 == 1 else
                    "n = 6: P = L_1..L_5 commutes with L_a and P^2 = -I_6, making L_1, L_2 anticommuting C-linear on C^3 (odd dim 3)"
                )
            ),
        }
    return obs


def rev_matrix(q: int) -> sp.Matrix:
    Z = sp.zeros(q, q)
    I = sp.eye(q)
    return sp.BlockMatrix([[Z, I], [I, Z]]).as_explicit()


def grover_coin(q: int) -> sp.Matrix:
    # S_{2q} = (2/(2q)) J - I = (1/q) J - I
    return sp.Rational(1, q) * sp.ones(2 * q, 2 * q) - sp.eye(2 * q)


def scattering_walk_exact(d: int):
    q = d + 1
    z = sp.symbols(f"z0:{q}")
    lam = sp.Symbol("lam")
    D = sp.diag(*([1 / zi for zi in z] + list(z)))
    S = grover_coin(q)
    Rev = rev_matrix(q)
    W = Rev * D * S

    # Compute exact characteristic polynomial via DomainMatrix over Laurent polynomial ring Z[z_i, z_i^-1]
    # Clear denominators by multiplying z_0..z_{q-1} into F = (1/q) * (1/2) sum (z_i + z_i^-1)
    # Wait: use sympy Matrix determinant via Berkowitz or DomainMatrix over polynomial ring in z_i, zi_inv!
    # Even simpler: replace 1/z_i by c_i - I*s_i? No, exact rational function in z_i:
    # W has entries in Q(z_0..z_{q-1}). DomainMatrix det is super fast over QQ[z0..zq, invz0..invzq]!
    # Actually, let ci = (zi + 1/zi)/2 -> (zi^2 + 1)/(2 zi). Let's substitute zi -> zi (no inv) by computing det(lam*I - W)
    # or check W_sub = D_inv_check? Even cleaner: write z_i = (1 + t_i)/(1 - t_i)? No, QQ.frac_field(z_0..z_{q-1})!
    ring = sp.QQ.old_frac_field(*z)
    # Convert lam * I - W into polynomial in lam over QQ(z_0..z_{q-1})
    # Better: evaluate charpoly in lam by DomainMatrix over QQ[lam, z0..z_{q-1}]?
    # Wait: W has 1/z_i, so multiply rows 0..q-1? No: row i of Rev*D*S has 1/z_i in bottom half (rows q..2q-1 have 1/z_i)!
    # Let's check: Rev swaps top (0..q-1) and bottom (q..2q-1), so top half of W has z_i and bottom half has 1/z_i!
    # Multiplying rows q..2q-1 of (lam*I - W) by z_0..z_{q-1} clears ALL denominators!
    M = sp.Matrix(lam * sp.eye(2 * q) - W)
    for i in range(q):
        for j in range(2 * q):
            M[q + i, j] = sp.expand(M[q + i, j] * z[i])
    dm = sp.polys.matrices.DomainMatrix.from_Matrix(M)
    det_num = dm.domain.to_sympy(dm.det())
    # Expected: (prod z_i) * (lam - 1)^d * (lam + 1)^d * (lam^2 - 2*F*lam + 1)
    F_expr = sp.Rational(1, 2 * q) * sum(zi + 1 / zi for zi in z)
    expected_expr = sp.prod(z) * (lam - 1) ** d * (lam + 1) ** d * (lam**2 - 2 * F_expr * lam + 1)
    diff = sp.expand(sp.sympify(det_num) - expected_expr)
    assert diff == 0, f"d={d} charpoly mismatch: {diff}"

    # Verify simplex speed numerically
    # Simplex vectors s_j in R^d: construct Gram (d+1)x(d+1) of space parts = I_{d+1} - J_{d+1}/(d+1)
    # Take orthonormal basis of w^perp via SVD / eigendecomposition of I - J/q
    P_space = np.eye(q) - np.ones((q, q)) / q
    evals, evecs = np.linalg.eigh(P_space)
    # evecs[:, 1:] has eigenvalues 1.0 (d of them), representing coordinates of s_j in R^d!
    S_coords = evecs[:, 1:]  # q x d matrix, row j is s_j in R^d
    assert np.allclose(S_coords @ S_coords.T, P_space, atol=1e-13)
    assert np.allclose(S_coords.T @ S_coords, np.eye(d), atol=1e-13)  # completeness sum s_j (x) s_j = I_d

    # Probe small k in 3 directions in R^d
    eps = 1e-4
    rng = np.random.default_rng(100 + d)
    test_dirs = [
        np.eye(d)[0],
        np.ones(d) / np.sqrt(d),
        rng.normal(size=d),
    ]
    test_dirs[2] /= np.linalg.norm(test_dirs[2])

    S_np = np.array(S.tolist(), dtype=float)
    Rev_np = np.array(Rev.tolist(), dtype=float)
    speeds = []
    for u in test_dirs:
        k_vec = eps * u
        p_vec = S_coords @ k_vec
        D_np = np.diag(np.concatenate([np.exp(-1j * p_vec), np.exp(1j * p_vec)]))
        W_np = Rev_np @ D_np @ S_np
        angs = np.sort(np.abs(np.angle(np.linalg.eigvals(W_np))))
        # d at 0, d at pi, 2 moving near eps / sqrt(q)
        moving = [float(a / eps) for a in angs if 1e-8 < a < np.pi - 1e-8]
        assert len(moving) == 2
        speeds.append(moving[0])

    expected_c = 1.0 / np.sqrt(q)
    max_speed_err = max(abs(sp_val - expected_c) for sp_val in speeds)
    assert max_speed_err < 1e-8

    return {
        "d": d,
        "q_forward_links": q,
        "total_links": 2 * q,
        "exact_charpoly": f"(lam - 1)^{d} * (lam + 1)^{d} * (lam^2 - 2*F_{d}(p)*lam + 1)",
        "F_expr": f"(1/{q}) * sum_{{j=0}}^{d} cos(p_j)",
        "flat_bands_0": d,
        "flat_bands_pi": d,
        "moving_scalar_bands": 2,
        "simplex_speed_exact": f"1/sqrt({q})",
        "simplex_speed_numeric": expected_c,
        "max_isotropy_speed_err_eps_1e4": float(max_speed_err),
    }


def main():
    obs = verify_obstruction()
    scattering = {}
    for d in range(1, 9):
        scattering[str(d)] = scattering_walk_exact(d)
        print(f"d={d} scattering walk charpoly & speed verified: c = {scattering[str(d)]['simplex_speed_exact']}")

    out = {"obstruction": obs, "scattering_walks": scattering}
    with open("sims/batch4/WalkersByStorey/scattering_results.json", "w") as f:
        json.dump(out, f, indent=2)
    print("Part 4 OK: scattering_results.json written.")


if __name__ == "__main__":
    main()

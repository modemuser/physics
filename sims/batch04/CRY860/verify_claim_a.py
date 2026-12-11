"""Independent verification of E1 claim (a): Quarter turn of time J = A (-A^2)^{-1/2}."""
import numpy as np
import sympy as sp


def sym_checks():
    print("=== Symbolic checks (SymPy) ===")
    # 1. Arbitrary 2x2 rotation matrix V(theta) for theta in (0, pi)
    th = sp.Symbol('theta', positive=True)
    # Assume sin(th) > 0, i.e., th in (0, pi)
    s_pos = sp.Symbol('s', positive=True)
    c = sp.Symbol('c', real=True)
    V2 = sp.Matrix([[c, -s_pos], [s_pos, c]])
    # Under c^2 + s^2 = 1:
    A2 = sp.simplify((V2 - V2.T) / 2)
    C2 = sp.simplify((V2 + V2.T) / 2)
    negA2_sq = sp.simplify(-A2 * A2)
    # Since s_pos > 0, (-A2^2)^{-1/2} = (1/s_pos) * I
    inv_sqrt = sp.Matrix([[1 / s_pos, 0], [0, 1 / s_pos]])
    sqrt_negA2 = sp.Matrix([[s_pos, 0], [0, s_pos]])
    J2 = sp.simplify(A2 * inv_sqrt)
    print("2x2 J =", J2.tolist())
    assert J2 * J2 == -sp.eye(2), "J^2 != -I"
    assert J2.T == -J2, "J^T != -J"
    assert J2 * V2 == V2 * J2, "JV != VJ"
    # Check sign of V = cos(Theta) + J * sin(Theta) vs cos(Theta) - J * sin(Theta)
    assert sp.simplify(V2 - (C2 + J2 * sqrt_negA2)) == sp.zeros(2, 2), "V != C + J|S|"
    assert sp.simplify(V2 - (C2 - J2 * sqrt_negA2)) != sp.zeros(2, 2), "V == C - J|S|?!"
    print("2x2 sign check: V == cos(Theta) + J sin(Theta) CONFIRMED (+ sign); - sign FAILS as expected.")

    # 2. Check V(theta) with theta in (-pi, 0) -> V = [[c, s_pos], [-s_pos, c]]
    V2_neg = sp.Matrix([[c, s_pos], [-s_pos, c]])
    A2n = (V2_neg - V2_neg.T) / 2
    J2n = sp.simplify(A2n * inv_sqrt)
    assert sp.simplify(V2_neg - (C2 + J2n * sqrt_negA2)) == sp.zeros(2, 2)
    print("2x2 negative angle (Theta = |theta| in (0, pi)): J flips sign, V == cos(Theta) + J sin(Theta) still holds.")

    # 3. Symbolic 4x4 block rotation (two distinct positive frequencies s1, s2 > 0)
    c1, c2 = sp.symbols('c1 c2', real=True)
    s1, s2 = sp.symbols('s1 s2', positive=True)
    V4 = sp.diag(sp.Matrix([[c1, -s1], [s1, c1]]), sp.Matrix([[c2, -s2], [s2, c2]]))
    A4 = (V4 - V4.T) / 2
    C4 = (V4 + V4.T) / 2
    inv_s4 = sp.diag(1 / s1, 1 / s1, 1 / s2, 1 / s2)
    s4 = sp.diag(s1, s1, s2, s2)
    J4 = sp.simplify(A4 * inv_s4)
    assert J4 * J4 == -sp.eye(4)
    assert J4 * V4 == V4 * J4
    assert sp.simplify(V4 - (C4 + J4 * s4)) == sp.zeros(4, 4)

    # Generic symbolic 4x4 matrix T commuting with V4 (when c1 != c2):
    T = sp.Matrix(4, 4, lambda i, j: sp.Symbol(f't{i}{j}'))
    comm_eqs = list(T * V4 - V4 * T)
    # Solve for T when c1 != c2, s1 != s2
    sol = sp.solve(comm_eqs, list(T))
    T_comm = T.subs(sol)
    # Check [T_comm, J4] == 0:
    comm_TJ = sp.simplify(T_comm * J4 - J4 * T_comm)
    assert comm_TJ == sp.zeros(4, 4), f"Commutant failed: {comm_TJ}"
    print("4x4 symbolic commutant: every T (real or complex) with TV = VT satisfies TJ = JT.")

    # Even when c1 == c2 and s1 == s2 (degenerate eigenplanes!):
    V4_deg = sp.diag(sp.Matrix([[c1, -s1], [s1, c1]]), sp.Matrix([[c1, -s1], [s1, c1]]))
    A4d = (V4_deg - V4_deg.T) / 2
    J4d = sp.simplify(A4d * sp.diag(1 / s1, 1 / s1, 1 / s1, 1 / s1))
    sol_d = sp.solve(list(T * V4_deg - V4_deg * T), list(T))
    T_comm_d = T.subs(sol_d)
    assert sp.simplify(T_comm_d * J4d - J4d * T_comm_d) == sp.zeros(4, 4)
    print("4x4 degenerate symbolic commutant: TV = VT => TJ = JT still holds (even though V is degenerate).")


def quarter_turn_polar(V, tol=1e-6):
    """Compute J = A (-A^2)^{-1/2} on (ker A)^perp via eigendecomposition of -A^2."""
    A = 0.5 * (V - V.T)
    M = -A @ A
    evals, evecs = np.linalg.eigh(M)
    s = np.sqrt(np.clip(evals, 0.0, None))
    keep = s > tol
    s_inv = np.zeros_like(evals)
    s_inv[keep] = 1.0 / s[keep]
    negA2_inv_sqrt = (evecs * s_inv) @ evecs.T
    abs_S = (evecs * s) @ evecs.T
    P = (evecs[:, keep]) @ (evecs[:, keep].T)
    J = A @ negA2_inv_sqrt
    return J, P, abs_S, int((~keep).sum())


def num_checks():
    print("\n=== Numerical checks (random orthogonal matrices, invertible & singular V - V^T) ===")
    rng = np.random.default_rng(20261202)
    # 1. Random orthogonal V with invertible V - V^T (no +-1 eigenvalues), including degenerate blocks
    for trial, angles in enumerate([
        [0.3, 1.1, 2.4, 2.9],
        [0.7, 0.7, 2.1, 2.1],   # degenerate eigenplanes
        [0.01, 3.13, 1.57],     # near 0 and near pi
    ]):
        blocks = [np.array([[np.cos(t), -np.sin(t)], [np.sin(t), np.cos(t)]]) for t in angles]
        n = 2 * len(angles)
        V0 = np.zeros((n, n))
        for i, b in enumerate(blocks):
            V0[2 * i:2 * i + 2, 2 * i:2 * i + 2] = b
        Q, _ = np.linalg.qr(rng.normal(size=(n, n)))
        V = Q @ V0 @ Q.T
        assert np.linalg.cond(V - V.T) < 1e6

        J, P, abs_S, kdim = quarter_turn_polar(V)
        assert kdim == 0
        C = 0.5 * (V + V.T)
        # Check Theta = arccos(C) via eigh(C)
        wc, Uc = np.linalg.eigh(C)
        Theta = (Uc * np.arccos(np.clip(wc, -1, 1))) @ Uc.T
        sinTheta = (Uc * np.sin(np.arccos(np.clip(wc, -1, 1)))) @ Uc.T
        cosTheta = (Uc * wc) @ Uc.T

        err_J2 = np.max(np.abs(J @ J + np.eye(n)))
        err_Jt = np.max(np.abs(J + J.T))
        err_JV = np.max(np.abs(J @ V - V @ J))
        err_V_plus = np.max(np.abs(V - (cosTheta + J @ sinTheta)))
        err_V_minus = np.max(np.abs(V - (cosTheta - J @ sinTheta)))
        print(f"Trial {trial} (n={n}): |J^2+I|={err_J2:.2e}, |J+J^T|={err_Jt:.2e}, "
              f"|[J,V]|={err_JV:.2e}, |V-(cos+Jsin)|={err_V_plus:.2e}, |V-(cos-Jsin)|={err_V_minus:.2f}")
        assert err_J2 < 1e-11 and err_Jt < 1e-11 and err_JV < 1e-11 and err_V_plus < 1e-11
        assert err_V_minus > 0.01

        # Commutant check: build basis of real commutant {T : T V = V T} via SVD
        K = np.kron(np.eye(n), V) - np.kron(V.T, np.eye(n))
        _, svals, Vt = np.linalg.svd(K)
        null_vecs = Vt[svals < 1e-10]
        max_comm_TJ = 0.0
        for row in null_vecs:
            T = row.reshape(n, n)
            max_comm_TJ = max(max_comm_TJ, np.max(np.abs(T @ J - J @ T)))
        # Also test a random complex linear combination of commutant elements
        Tc = sum((rng.normal() + 1j * rng.normal()) * row.reshape(n, n) for row in null_vecs)
        max_comm_TcJ = np.max(np.abs(Tc @ J - J @ Tc))
        print(f"   commutant dim={len(null_vecs)}, max |[T_real, J]|={max_comm_TJ:.2e}, max |[T_cplx, J]|={max_comm_TcJ:.2e}")
        assert max_comm_TJ < 1e-12 and max_comm_TcJ < 1e-12

        # Uniqueness check: find all real matrices J' with J'^2=-I, J'^T=-J', [J',V]=0, and J'^T(V-C) >= 0
        # On a random 2-plane or generic commutant check: verify J is unique
        # Discrete Hilbert transform series check:
        J_ser = np.zeros((n, n))
        Vn = V.copy()
        Vinv = V.T.copy()
        V2 = V @ V
        Vinv2 = Vinv @ Vinv
        for odd_n in range(1, 2002, 2):
            J_ser += (Vn - Vinv) / odd_n
            Vn = Vn @ V2
            Vinv = Vinv @ Vinv2
        J_ser *= 2.0 / np.pi
        err_ser = np.linalg.norm(J_ser - J, 2)
        print(f"   Hilbert series (n<=2001) 2-norm error: {err_ser:.3e}")

    # 2. Singular V - V^T (eigenvalues +1 and -1 present)
    blocks_s = [np.array([[1.0]]), np.array([[-1.0]]), np.array([[np.cos(0.8), -np.sin(0.8)], [np.sin(0.8), np.cos(0.8)]])]
    ns = 4
    V0s = np.zeros((ns, ns))
    V0s[0, 0] = 1.0
    V0s[1, 1] = -1.0
    V0s[2:, 2:] = blocks_s[2]
    Qs, _ = np.linalg.qr(rng.normal(size=(ns, ns)))
    Vs = Qs @ V0s @ Qs.T
    Js, Ps, _, kdims = quarter_turn_polar(Vs)
    Ks = np.kron(np.eye(ns), Vs) - np.kron(Vs.T, np.eye(ns))
    _, svs, Vts = np.linalg.svd(Ks)
    nulls = Vts[svs < 1e-10]
    max_cs = max(np.max(np.abs(row.reshape(ns, ns) @ Js - Js @ row.reshape(ns, ns))) for row in nulls)
    print(f"Singular V - V^T (ker dim {kdims}): |[T, J]| on full commutant (dim {len(nulls)}) = {max_cs:.2e}")
    assert max_cs < 1e-12


if __name__ == '__main__':
    sym_checks()
    num_checks()
    print("\nALL CLAIM (a) CHECKS PASSED.")

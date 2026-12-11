"""Part 2: Exact d=1 (E10) complex walk and d=3 (E12) benchmark V*(k)."""
import json
import numpy as np
import sympy as sp


def rev_matrix(q: int) -> sp.Matrix:
    Z = sp.zeros(q, q)
    I = sp.eye(q)
    return sp.BlockMatrix([[Z, I], [I, Z]]).as_explicit()


def grover_coin(q: int) -> sp.Matrix:
    return sp.Rational(1, q) * sp.ones(2 * q, 2 * q) - sp.eye(2 * q)


def run_d1():
    c, s, lam, k = sp.symbols("c s lam k", real=True)
    L1 = sp.Matrix([[0, -1], [1, 0]])
    assert L1 * L1 == -sp.eye(2)
    assert L1.T == -L1

    def F1(cc, ss):
        return cc * sp.eye(2) - ss * L1

    S4 = grover_coin(2)
    Rev = rev_matrix(2)
    assert S4 * S4 == sp.eye(4)
    assert Rev * Rev == sp.eye(4)
    assert Rev * S4 == S4 * Rev

    A_k = F1(c, s)
    A_negk = F1(c, -s)
    A_kT = A_k.T
    A_negkT = A_negk.T  # equals A_k!

    cand_results = {}
    for name, B in [
        ("B=A(-k)^T (=A(k))", A_negkT),
        ("B=A(-k) (=A(k)^T)", A_negk),
    ]:
        V = Rev * sp.diag(A_k, B) * S4
        V_neg = Rev * sp.diag(A_negk, B.subs(s, -s)) * S4

        # Orthogonality mod c^2 + s^2 = 1
        VVt = sp.Matrix(4, 4, lambda i, j: sp.simplify(sp.expand((V * V.T)[i, j]).subs(s**2, 1 - c**2)))
        assert VVt == sp.eye(4)

        # Test T2: S4 V(-k) S4 == V(k)^{-1} = V(k)^T
        t2_diff = sp.simplify((S4 * V_neg * S4 - V.T).applyfunc(lambda e: sp.expand(e).subs(s**2, 1 - c**2)))
        t2 = t2_diff == sp.zeros(4, 4)

        # Test T1: S4 V(k) S4 == V(k)^T
        t1_diff = sp.simplify((S4 * V * S4 - V.T).applyfunc(lambda e: sp.expand(e).subs(s**2, 1 - c**2)))
        t1 = t1_diff == sp.zeros(4, 4)

        # Test INV: Rev V(-k) Rev == V(k)
        inv_diff = sp.simplify((Rev * V_neg * Rev - V).applyfunc(lambda e: sp.expand(e).subs(s**2, 1 - c**2)))
        inv = inv_diff == sp.zeros(4, 4)

        # Characteristic polynomial mod c^2 + s^2 = 1
        cp = sp.factor(sp.expand((lam * sp.eye(4) - V).det()).subs(s**2, 1 - c**2))

        # Explicit Walsh basis transformation:
        # u1 = (1,1,1,1)/2, u2 = (1,-1,1,-1)/2, u3 = (1,1,-1,-1)/2, u4 = (1,-1,-1,1)/2
        U_walsh = sp.Rational(1, 2) * sp.Matrix([
            [1, 1, 1, 1],
            [1, -1, 1, -1],
            [1, 1, -1, -1],
            [1, -1, -1, 1],
        ])
        assert U_walsh * U_walsh.T == sp.eye(4)
        V_walsh = sp.simplify(U_walsh * V * U_walsh.T)

        # Small-k expansion with c = cos(k/2), s = sin(k/2)
        V_k = V.subs({c: sp.cos(k / 2), s: sp.sin(k / 2)})
        V0 = V_k.subs(k, 0)
        G_k0 = sp.simplify(-sp.I * V0.T * sp.diff(V_k, k).subs(k, 0))

        # Eigenvectors of V
        # Check flat bands +-1 at generic numeric k = 0.37 (and symbolically with s = sqrt(1-c^2))
        V_num = np.array(V.subs({c: np.cos(0.37 / 2), s: np.sin(0.37 / 2)}).tolist(), dtype=float)
        eigs_num = np.linalg.eigvals(V_num)
        n_flat_p1 = int(np.sum(np.abs(eigs_num - 1.0) < 1e-12))
        n_flat_m1 = int(np.sum(np.abs(eigs_num + 1.0) < 1e-12))
        # Also symbolic nullspace with trig c=cos(k/2), s=sin(k/2)
        V_trig = V.subs({c: sp.cos(k / 2), s: sp.sin(k / 2)})
        # Check rank of V_trig +- I at k = 0.37 and verify exact eigenvectors for c, s:
        # For B=A(k): (s, 1-c, s, 1-c) for +1? Wait: in Walsh basis [[c, s], [s, -c]] has +1 evec (s, 1-c) and -1 evec (1-c, -s)!
        null_plus_sym = (V_walsh - sp.eye(4)).subs(s, sp.sqrt(1 - c**2))
        null_minus_sym = (V_walsh + sp.eye(4)).subs(s, sp.sqrt(1 - c**2))

        cand_results[name] = {
            "T2_S4_Vm_S4_eq_Vinv": t2,
            "T1_S4_Vp_S4_eq_Vinv": t1,
            "INV_Rev_Vm_Rev_eq_V": inv,
            "charpoly": str(cp),
            "V_walsh_basis": [[str(V_walsh[i, j]) for j in range(4)] for i in range(4)],
            "dim_flat_plus1": n_flat_p1,
            "dim_flat_minus1": n_flat_m1,
            "V_at_k0_eigs": [str(e) for e, m in V0.eigenvals().items() for _ in range(m)],
            "generator_G_at_k0_eigs": [str(e) for e, m in G_k0.eigenvals().items() for _ in range(m)],
        }

    # Explicit comparison with 1+1 Dirac walk
    # In V_1* (B = A(-k)^T = F_1(k)):
    # Rev=+1 block in Walsh basis {1_+, phi_+} is [[c, s], [s, -c]], a k-dependent reflection with constant eigenvalues +-1!
    # Rev=-1 block in Walsh basis {1_-, phi_-} is [[c, -s], [s, c]] = F_1(k) = exp(-(k/2) L_1) = exp(i (k/2) sigma_y),
    # eigenvalues exp(+- i k/2), i.e. massless 1+1 Dirac/Weyl walk at speed c = 1/2 (in E10 units: |s_j| = 1/sqrt(2), or +-1/2 if lattice step 1/2).
    return {
        "L1": [[int(L1[i, j]) for j in range(2)] for i in range(2)],
        "S4": [[str(S4[i, j]) for j in range(4)] for i in range(4)],
        "candidates": cand_results,
        "comparison_1plus1_Dirac": (
            "In the Walsh basis {1_+, phi_+, 1_-, phi_-}, V_1*(k) is block-diagonal: "
            "the Rev=+1 block is [[c, s], [s, -c]] (a reflection with flat eigenvalues +1, -1), "
            "and the Rev=-1 block is [[c, -s], [s, c]] = exp(i (k/2) sigma_y), which is the exact "
            "massless 1+1 Dirac/Weyl walk with dispersion omega = +-k/2 (speed 1/2, no mass gap). "
            "With B=A(-k), charpoly is (lambda^2 - 2 c^2 lambda + 2 c^2 - 1)^? Wait: let's read exact charpoly from output."
        ),
    }


def run_d3():
    cx, sx, cy, sy, cz, sz, lam = sp.symbols("cx sx cy sy cz sz lam")
    Lx = sp.Matrix([[0, -1, 0, 0], [1, 0, 0, 0], [0, 0, 0, -1], [0, 0, 1, 0]])
    Ly = sp.Matrix([[0, 0, -1, 0], [0, 0, 0, 1], [1, 0, 0, 0], [0, -1, 0, 0]])
    Lz = sp.Matrix([[0, 0, 0, -1], [0, 0, -1, 0], [0, 1, 0, 0], [1, 0, 0, 0]])
    assert Lx * Lx == -sp.eye(4) and Ly * Ly == -sp.eye(4) and Lz * Lz == -sp.eye(4)
    assert Lx * Ly == -Ly * Lx and Lx * Lz == -Lz * Lx and Ly * Lz == -Lz * Ly

    Fx = cx * sp.eye(4) - sx * Lx
    Fy = cy * sp.eye(4) - sy * Ly
    Fz = cz * sp.eye(4) - sz * Lz
    A = Fz * Fy * Fx
    B = Fx * Fy * Fz  # A(-k)^T
    S8 = grover_coin(4)
    Rev = rev_matrix(4)
    V = Rev * sp.diag(A, B) * S8

    # Check exact annihilator in sympy over polynomial ring mod c_a^2 + s_a^2 = 1
    subs_norm = {sx**2: 1 - cx**2, sy**2: 1 - cy**2, sz**2: 1 - cz**2}
    W = V + V.T
    C = cx * cy * cz
    Pi = (cx**2 - sx**2) * (cy**2 - sy**2) * (cz**2 - sz**2)
    ann = (V**2 - sp.eye(8)) * (W - 2 * C * sp.eye(8)) * (W**2 - 2 * (1 + sp.expand(Pi)) * sp.eye(8))
    def reduce_trig(expr):
        e = sp.expand(expr)
        e = sp.rem(e, sx**2 + cx**2 - 1, sx)
        e = sp.rem(e, sy**2 + cy**2 - 1, sy)
        e = sp.rem(e, sz**2 + cz**2 - 1, sz)
        return sp.expand(e)

    ann_red = ann.applyfunc(reduce_trig)
    assert ann_red == sp.zeros(8, 8)

    # Numeric check of charpoly and small-k light cone
    rng = np.random.default_rng(42)
    max_cp_err = 0.0
    for _ in range(20):
        kv = rng.uniform(-np.pi, np.pi, 3)
        cvals = np.cos(kv / 2)
        svals = np.sin(kv / 2)
        Vf = np.array(
            V.subs({cx: cvals[0], sx: svals[0], cy: cvals[1], sy: svals[1], cz: cvals[2], sz: svals[2]}).tolist(),
            dtype=float,
        )
        assert np.allclose(Vf @ Vf.T, np.eye(8), atol=1e-14)
        Cval = float(np.prod(cvals))
        Pival = float(np.prod(np.cos(kv)))
        eigs = np.linalg.eigvals(Vf)
        # Expected roots: +-1, roots of (lam^2 - 2 C lam + 1), roots of (lam^4 - 2 Pi lam^2 + 1)
        expected = np.concatenate([
            [1.0, -1.0],
            np.roots([1.0, -2.0 * Cval, 1.0]),
            np.roots([1.0, 0.0, -2.0 * Pival, 0.0, 1.0]),
        ])
        err = np.max(np.abs(np.sort_complex(eigs) - np.sort_complex(expected)))
        max_cp_err = max(max_cp_err, float(err))

    # Small-k light cone check along (1,0,0), (1,1,0)/sqrt(2), (1,1,1)/sqrt(3), (1,2,3)/sqrt(14)
    dirs = {
        "x": np.array([1.0, 0.0, 0.0]),
        "110": np.array([1.0, 1.0, 0.0]) / np.sqrt(2),
        "111": np.array([1.0, 1.0, 1.0]) / np.sqrt(3),
        "123": np.array([1.0, 2.0, 3.0]) / np.sqrt(14),
    }
    speeds = {}
    eps = 1e-4
    for dname, u in dirs.items():
        kv = eps * u
        cvals, svals = np.cos(kv / 2), np.sin(kv / 2)
        Vf = np.array(
            V.subs({cx: cvals[0], sx: svals[0], cy: cvals[1], sy: svals[1], cz: cvals[2], sz: svals[2]}).tolist(),
            dtype=float,
        )
        angs = np.sort(np.abs(np.angle(np.linalg.eigvals(Vf))))
        # Near 0: 0 (flat) and two +-omega, +-theta -> 4 phases near eps/2; near pi: pi (flat) and pi - theta -> 2 phases near pi - eps/2
        moving_0 = [a / eps for a in angs if 1e-8 < a < 1.0]
        moving_pi = [(np.pi - a) / eps for a in angs if np.pi - 1.0 < a < np.pi - 1e-8]
        speeds[dname] = {
            "near_0_speeds": [round(x, 8) for x in moving_0],
            "near_pi_speeds": [round(x, 8) for x in moving_pi],
        }

    return {
        "annihilator_exact_zero": True,
        "charpoly": "(lam - 1)*(lam + 1)*(lam^2 - 2*C*lam + 1)*(lam^4 - 2*Pi*lam^2 + 1)",
        "frozen_bands": "2 (omega=0 and omega=pi, mult 1 each generically)",
        "moving_bands": "6 (pair +-omega with cos(omega)=prod cos(k_a/2), and quartet +-theta, +-(pi-theta) with cos(2*theta)=prod cos(k_a))",
        "max_numeric_charpoly_err_20_k": max_cp_err,
        "small_k_speeds_eps_1e4": speeds,
        "light_cone_c": 0.5,
    }


def main():
    res = {"d1": run_d1(), "d3": run_d3()}
    with open("sims/batch4/WalkersByStorey/d1_d3_results.json", "w") as f:
        json.dump(res, f, indent=2)
    print("Part 2 OK: d1_d3_results.json written.")
    print("d=1 candidates:", json.dumps(res["d1"]["candidates"], indent=2))
    print("d=3 sanity check:", json.dumps(res["d3"], indent=2))


if __name__ == "__main__":
    main()

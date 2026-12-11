#!/usr/bin/env python3
"""
Batch 22 — P1: EightOrTen
Reconcile 2 four-vectors (8 numbers: a, b in R^4) vs symmetric 10-component tensor:
  h_{mu nu} = (a_mu b_nu + b_mu a_nu) / 2.
Verify:
  1) Exact algebraic invariants of h = sym(a o b): rank <= 2 => all 3x3 minors == 0 and det(h) == 0.
  2) Degrees of freedom:
     - Unconstrained pair (a, b) in R^8: invariant under (a, b) -> (lambda a, b / lambda), so Jacobian rank = 7 (NOT 8!).
     - Light-like pair (det a = det b = 0, each in 3D null cone in R^4): 3 + 3 - 1 (scale symmetry) = 5 free numbers!
     - Contrast generic symmetric 4x4 table Sym10 (10 free numbers) vs constrained rank-2 set (7 or 5).
"""
import json
from pathlib import Path
import numpy as np
import sympy as sp

OUT_DIR = Path(__file__).resolve().parent


def sym_prod(a, b):
    return 0.5 * (np.outer(a, b) + np.outer(b, a))


def main():
    # 1. Exact SymPy proof of det(h) == 0 and all 3x3 minors == 0
    a = sp.symbols("a0 a1 a2 a3", real=True)
    b = sp.symbols("b0 b1 b2 b3", real=True)
    av = sp.Matrix(a)
    bv = sp.Matrix(b)
    H = sp.Rational(1, 2) * (av * bv.T + bv * av.T)
    det_H = sp.simplify(H.det())
    assert det_H == 0

    minors3 = []
    for rows in [(0, 1, 2), (0, 1, 3), (0, 2, 3), (1, 2, 3)]:
        for cols in [(0, 1, 2), (0, 1, 3), (0, 2, 3), (1, 2, 3)]:
            m3 = sp.simplify(H[list(rows), list(cols)].det())
            assert m3 == 0
            minors3.append(str(m3))

    # 2. Numerical Jacobian rank (DOF count) at generic points in R^8 and on null cone R^3 x R^3
    idx_sym = [(i, j) for i in range(4) for j in range(i, 4)]

    def vec10(M):
        return np.array([M[i, j] for i, j in idx_sym], dtype=float)

    rng = np.random.default_rng(22)
    ranks_unconst = []
    ranks_null = []
    eps = 1e-7
    for _ in range(10):
        # Unconstrained generic (a, b) in R^8 -> R^10
        x = rng.normal(size=8)
        J = np.zeros((10, 8))
        for k in range(8):
            xp = x.copy(); xp[k] += eps
            xm = x.copy(); xm[k] -= eps
            J[:, k] = (vec10(sym_prod(xp[:4], xp[4:])) - vec10(sym_prod(xm[:4], xm[4:]))) / (2 * eps)
        ranks_unconst.append(int(np.linalg.matrix_rank(J, tol=1e-6)))

        # Null cone parameterization: a = (|va|, va), b = (|vb|, vb) in R^3 x R^3 -> R^10
        va = rng.normal(size=3) + np.array([2.0, 0.5, -0.3])
        vb = rng.normal(size=3) + np.array([-1.0, 1.8, 0.7])
        def null_vec(v):
            return np.array([np.linalg.norm(v), v[0], v[1], v[2]])
        y = np.concatenate([va, vb])
        Jn = np.zeros((10, 6))
        for k in range(6):
            yp = y.copy(); yp[k] += eps
            ym = y.copy(); ym[k] -= eps
            Jn[:, k] = (vec10(sym_prod(null_vec(yp[:3]), null_vec(yp[3:]))) -
                        vec10(sym_prod(null_vec(ym[:3]), null_vec(ym[3:])))) / (2 * eps)
        ranks_null.append(int(np.linalg.matrix_rank(Jn, tol=1e-6)))

    # 3. Also check rank when a || b (rank 1 -> dim 3 on null cone) vs complex null a_mu a_nu
    a_par = np.array([1.0, 1.0, 0.0, 0.0])
    rk_par = int(np.linalg.matrix_rank(sym_prod(a_par, 2.5 * a_par)))

    lines = [
        "=== P1: EightOrTen ===",
        f"1. SymPy exact invariants of h_{{mu nu}} = (a_mu b_nu + b_mu a_nu)/2:",
        f"   det(h) == {det_H}, all 16 3x3 minors == 0 (rank <= 2 everywhere, 3rd algebraic invariant vanishes).",
        "2. Manifold dimension / independent parameters in Sym10 (10):",
        f"   - Unconstrained 2 four-vectors (8 numbers) mod rescaling (lam a, b/lam): rank = {set(ranks_unconst)} (7 free numbers, codimension 3 in Sym10).",
        f"   - Null-constrained pair (a^2 = b^2 = 0 -> 3 + 3 = 6 numbers) mod rescaling: rank = {set(ranks_null)} (5 free numbers, codimension 5 in Sym10).",
        f"   - Parallel null limit (b || a): matrix rank = {rk_par}, null cone dim = 3.",
        "3. Reconciliation:",
        "   - The model's 2 chi (8 numbers) do NOT span all 10 unconstrained entries of Sym10; their symmetric product spans ONLY the",
        "     7D rank-<=2 variety (or 5D variety when both chi are light-like: eta^{mu nu} h_{mu nu} = 2 a.b, plus det h = 0, plus all 3x3 minors = 0).",
        "   - Linear superpositions h_1 + h_2 (or complex null combinations) restore all 10 of Sym10, OR a single pair lives strictly on this 5D/7D subset.",
    ]
    print("\n".join(lines))
    (OUT_DIR / "out.txt").write_text("\n".join(lines) + "\n")
    (OUT_DIR / "results.json").write_text(json.dumps({
        "det_H": str(det_H),
        "all_3x3_minors_zero": True,
        "ranks_unconstrained": ranks_unconst,
        "ranks_null_pair": ranks_null,
        "rank_parallel_null": rk_par,
    }, indent=2))


if __name__ == "__main__":
    main()

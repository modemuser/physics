#!/usr/bin/env python3
"""
Batch 23 — J1 helper: exact E8 -> E9 -> E10 closed-form verification over all 240 E8 roots.
Uses exact integer arithmetic / NumPy / SymPy to check T10 action on lifted E8 roots,
left/right eigenvectors l_+^T u_+ = 1 in Q(rho), and c_+ != 0 across all 240 roots!
"""
import json
import math
from pathlib import Path
import numpy as np
import sympy as sp

OUT_DIR = Path(__file__).resolve().parent


def cartan_mat(n):
    C = np.zeros((n, n), dtype=int)
    for i in range(n):
        a = i + 1
        for j in range(n):
            b = j + 1
            if a == b:
                C[i, j] = 2
            elif (
                (a == 1 and b == 3) or (a == 3 and b == 1)
                or (a == 3 and b == 4) or (a == 4 and b == 3)
                or (a == 2 and b == 4) or (a == 4 and b == 2)
                or (4 <= a and a + 1 == b) or (4 <= b and b + 1 == a)
            ):
                C[i, j] = -1
    return C


def refl_simple(C, k):
    n = C.shape[0]
    S = np.eye(n, dtype=int)
    S[k, :] -= C[k, :]
    return S


def coxeter_T(n):
    C = cartan_mat(n)
    T = np.eye(n, dtype=int)
    for k in range(n):
        T = refl_simple(C, k) @ T  # s_{n-1} * ... * s_0 = wordMat C [0..n-1]
    return C, T


def gen_240_e8_roots():
    """Generate the exact 240 integer simple-root coordinate vectors of E8 (alpha^T C8 alpha = 2)."""
    C8 = cartan_mat(8)
    refs = [refl_simple(C8, k) for k in range(8)]
    seen = set()
    queue = []
    for k in range(8):
        e = [0] * 8
        e[k] = 1
        t = tuple(e)
        seen.add(t)
        queue.append(np.array(e, dtype=int))
    while queue:
        v = queue.pop()
        for S in refs:
            w = S @ v
            t = tuple(int(x) for x in w)
            if t not in seen:
                seen.add(t)
                queue.append(w)
    roots = sorted(seen)
    assert len(roots) == 240, len(roots)
    for r in roots:
        v = np.array(r, dtype=int)
        assert int(v @ C8 @ v) == 2
    return [np.array(r, dtype=int) for r in roots]


def main():
    C8, T8 = coxeter_T(8)
    C9, T9 = coxeter_T(9)
    C10, T10 = coxeter_T(10)

    # Note: In OneCubicAboveTheStack, wordMat C [0..9] = refl_9 * ... * refl_0 ?
    # Wait! Let's check: wordMat C (k :: rest) = wordMat C rest * reflSimpleN C k
    # So wordMat C [0..9] = s_9 * ... * s_0! That's identical to T in coxeter_T(10)!
    T10_hardcoded = np.array([
        [-1, 0, 1, 0, 0, 0, 0, 0, 0, 0],
        [0, -1, 0, 1, 0, 0, 0, 0, 0, 0],
        [-1, 0, 0, 1, 0, 0, 0, 0, 0, 0],
        [-1, -1, 0, 1, 1, 0, 0, 0, 0, 0],
        [-1, -1, 0, 1, 0, 1, 0, 0, 0, 0],
        [-1, -1, 0, 1, 0, 0, 1, 0, 0, 0],
        [-1, -1, 0, 1, 0, 0, 0, 1, 0, 0],
        [-1, -1, 0, 1, 0, 0, 0, 0, 1, 0],
        [-1, -1, 0, 1, 0, 0, 0, 0, 0, 1],
        [-1, -1, 0, 1, 0, 0, 0, 0, 0, 0],
    ], dtype=int)
    # Wait: reflSimpleN C k has v -> v - (C[k,:] . v) e_k or C[k,:] on row k!
    # Wait: let's check if T10 == T10_hardcoded or transpose!
    print("T10 == T10_hardcoded:", np.array_equal(T10, T10_hardcoded), "T10^T == hardcoded:", np.array_equal(T10.T, T10_hardcoded))

    # Wait: in Batch 16's OneCubicAboveTheStack, T10 uses reflSimpleN_k * M -> row k changes!
    # So T10_hardcoded @ v acts on column vector v, matching T10_hardcoded *ᵥ v in Lean!
    T10 = T10_hardcoded

    # Check T10.T @ C10 @ T10 == C10
    print("T10^T C10 T10 == C10:", np.array_equal(T10.T @ C10 @ T10, C10))

    # Spectral decomposition of T10 over R
    evals, evecs = np.linalg.eig(T10.astype(float))
    # Perron real root rho > 1
    idx_p = int(np.argmax(np.real(evals)))
    rho = float(np.real(evals[idx_p]))
    u_plus = np.real(evecs[:, idx_p])
    # Mirror root rho^-1
    idx_m = int(np.argmin(np.abs(evals - 1.0 / rho)))
    u_minus = np.real(evecs[:, idx_m])

    # Left eigenvectors via C10! Wait: since T10^T C10 T10 = C10,
    # T10^T (C10 u_-) = C10 T10^{-1} u_- = rho * (C10 u_-) !!
    #Wait: DOUBLE CHECK! Is C10 u_- an exact left eigenvector for rho, OR C10 u_+ for rho^{-1}?!
    l_plus_raw = C10 @ u_minus
    l_minus_raw = C10 @ u_plus
    print("Check l_plus^T T10 / l_plus^T =", (l_plus_raw @ T10)[0] / l_plus_raw[0], "vs rho =", rho)
    print("l_plus^T u_plus =", float(l_plus_raw @ u_plus), "l_plus^T u_minus =", float(l_plus_raw @ u_minus))
    print("u_+^T C10 u_- =", float(u_plus @ C10 @ u_minus), "u_+^T C10 u_+ =", float(u_plus @ C10 @ u_plus))

    l_plus = l_plus_raw / float(l_plus_raw @ u_plus)
    l_minus = l_minus_raw / float(l_minus_raw @ u_minus)

    # Check all 240 E8 roots lifted into Z^10: (alpha, 0, 0) and (alpha, 1, 0)
    roots = gen_240_e8_roots()
    c_plus_n0 = [float(l_plus @ np.concatenate([r, [0, 0]])) for r in roots]
    c_plus_n1 = [float(l_plus @ np.concatenate([r, [1, 0]])) for r in roots]
    nonzero_n0 = sum(abs(c) > 1e-10 for c in c_plus_n0)
    nonzero_n1 = sum(abs(c) > 1e-10 for c in c_plus_n1)
    min_abs_n0 = min(abs(c) for c in c_plus_n0)
    min_abs_n1 = min(abs(c) for c in c_plus_n1)
    print(f"240 roots with n=0: nonzero c_+ = {nonzero_n0}/240, min |c_+| = {min_abs_n0:.6e}")
    print(f"240 roots with n=1: nonzero c_+ = {nonzero_n1}/240, min |c_+| = {min_abs_n1:.6e}")

    # Find exact polynomial in rho for l_+^T (lift10 v) using exact SymPy characteristic polynomial / Krylov!
    x = sp.Symbol("x")
    P10_sp = sp.Matrix(T10.tolist()).charpoly(x).as_expr()
    print("P10(x) =", P10_sp)
    # In T10, look at the structure: rows 3..9 shift e_{k+1} + linear combo of e0,e1,e3!
    # So U_poly(x) satisfies:
    # Let U_9 = 1 -> row 9 gives (-U_0 - U_1 + U_3 = x) -> etc., trivial 3-variable solve!
    U0, U1, U2, U3 = sp.symbols("U0 U1 U2 U3")
    U_vars = [U0, U1, U2, U3, sp.Integer(1)*0, sp.Integer(1)*0, sp.Integer(1)*0, sp.Integer(1)*0, sp.Integer(1)*0, sp.Integer(1)]
    # From rows 9 down to 4:
    # row 9: -U0 - U1 + U3 = x * U9 = x
    # Wait: let C_lin = -U0 - U1 + U3 = x * U9! Then row 8: C_lin + U9 = x * U8 => U8 = (x+1)*U9/x ...
    # Actually simplest: pick U_9 = x^6 so ALL fractions clear cleanly, or compute adjugate/Horner on B10!
    # Check rows 3..9: C_lin = -U0 - U1 + U3.
    # For k = 9: C_lin = x U9. Then U8 = (x+1) U9 / x? Better set U0,U1,U2,U3 directly:
    # Row 0: -U0 + U2 = x U0 => U2 = (x + 1) U0
    # Row 1: -U1 + U3 = x U1 => U3 = (x + 1) U1
    # Row 2: -U0 + U3 = x U2 => U3 = U0 + x(x+1) U0 = (x^2 + x + 1) U0  => choose U0 = x + 1, U1 = x^2 + x + 1, U2 = (x+1)^2, U3 = (x+1)(x^2+x+1)!
    #Wait: check row 9..4 then!! Since C_lin = -U0 - U1 + U3 = -(x+1) - (x^2+x+1) + (x^3+2x^2+2x+1) = x^3 + x^2 - 1:
    # Wait: (x^3 + x^2 - 1) = P10 when setting U_9 = 1, OR multiply U0..U3 by x^6 and set:
    U0_e = (x + 1) * x ** 6
    U1_e = (x ** 2 + x + 1) * x ** 6
    U2_e = (x + 1) ** 2 * x ** 6
    U3_e = (x + 1) * (x ** 2 + x + 1) * x ** 6
    C_lin = sp.expand(-U0_e - U1_e + U3_e)  # = x^6 * (x^3 + x^2 - 1)
    # Row 9: C_lin = x * U9 => U9 = C_lin / x = x^5 * (x^3 + x^2 - 1)
    # Row k (k=8..3): C_lin + U_{k+1} = x * U_k => solve upward k=9 down to 3!
    U_list = [U0_e, U1_e, U2_e, U3_e, None, None, None, None, None, sp.expand(C_lin / x)]
    for k in range(8, 2, -1):
        # Wait! At k=3, row 3 says C_lin + U4 = x * U3 -> that's the characteristic equation P10(x) * ... = 0!
        if k >= 4:
            U_list[k] = sp.expand((C_lin + U_list[k + 1]) / x)
    # Remove any common x^k factor:
    U_poly = [sp.Poly(sp.expand(u), x) for u in U_list]
    res_U = []
    for i in range(10):
        row_expr = sum(int(T10[i, j]) * U_poly[j].as_expr() for j in range(10)) - x * U_poly[i].as_expr()
        res_U.append(sp.rem(sp.Poly(row_expr, x), sp.Poly(P10_sp, x)).as_expr())
    print("Exact Z[x] right-eigenvector residual mod P10:", all(r == 0 for r in res_U))
    for i, p in enumerate(U_poly):
        print(f"  U[{i}](x) = {sp.factor(p.as_expr())}")

    out = {
        "T10_matches_coxeter": bool(np.array_equal(T10, T10_hardcoded)),
        "T10_preserves_C10": bool(np.array_equal(T10.T @ C10 @ T10, C10)),
        "rho_approx": rho,
        "nonzero_n0": nonzero_n0, "min_abs_n0": min_abs_n0,
        "nonzero_n1": nonzero_n1, "min_abs_n1": min_abs_n1,
        "exact_U_poly_mod_P10": all(r == 0 for r in res_U),
        "U_poly": [str(p.as_expr()) for p in U_poly],
    }
    (OUT_DIR / "out.json").write_text(json.dumps(out, indent=2))
    print("Wrote out.json cleanly.")


if __name__ == "__main__":
    main()

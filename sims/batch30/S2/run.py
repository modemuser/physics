import sys
sys.dont_write_bytecode = True

import os
sys.path.insert(0, os.path.abspath(os.path.join(os.path.dirname(__file__), "../../..")))

import numpy as np
import sympy as sp

from physics.e8 import (
    CARTAN, I8, ROOTS, S, THETA, act, inner, matrix_order, orbits, word
)
from physics.tick import (
    STANDARD_ORDER, LITERAL_ORDER, tick_matrix, day_vector, bits, counts, rings
)


def charpoly_coeffs(M: np.ndarray) -> sp.Poly:
    x = sp.Symbol("x")
    Ms = sp.Matrix([[int(v) for v in row] for row in M])
    return sp.Poly(Ms.charpoly(x).as_expr(), x)


def minimal_poly(M: np.ndarray) -> sp.Poly:
    x = sp.Symbol("x")
    Ms = sp.Matrix([[int(v) for v in row] for row in M])
    # Compute minimal polynomial from rational canonical / factor check
    cp = sp.factor_list(charpoly_coeffs(M).as_expr(), x)
    # Build product of minimal exponents dividing zero on M
    def eval_poly(poly_expr):
        coeffs = sp.Poly(poly_expr, x).all_coeffs()
        res = sp.zeros(8, 8)
        for c in coeffs:
            res = res * Ms + int(c) * sp.eye(8)
        return res
    min_expr = sp.Integer(1)
    for fac, mult in cp[1]:
        p = fac
        while eval_poly(min_expr * p) != sp.zeros(8, 8):
            min_expr *= fac
            break
    # Better: just try powers 1..mult for each irreducible factor
    # Wait: if irreducible factors are distinct (squarefree), minpoly == charpoly!
    return cp


def main():
    x = sp.Symbol("x")
    W_std = tick_matrix(STANDARD_ORDER)
    W_lit = tick_matrix(LITERAL_ORDER)
    c_std = word((1, 2, 3, 4, 5, 6, 7, 8))
    c_rev = word((8, 7, 6, 5, 4, 3, 2, 1))

    # Phi_30(x)
    phi30 = sp.cyclotomic_poly(30, x)

    print("=== S2: Tick W vs E8 Coxeter element c ===")
    print("Preserves CARTAN (M^T C M == C):")
    for name, M in [("W_std", W_std), ("W_lit", W_lit), ("c_std", c_std), ("c_rev", c_rev)]:
        ok = bool((M.T @ CARTAN @ M == CARTAN).all())
        det = int(round(np.linalg.det(M)))
        # exact integer det via sympy
        Ms = sp.Matrix([[int(v) for v in row] for row in M])
        det_exact = int(Ms.det())
        ord_M = matrix_order(M)
        m15_eq_negI = bool((np.linalg.matrix_power(M, 15) == -I8).all())
        cp = sp.Poly(Ms.charpoly(x).as_expr(), x)
        fac = sp.factor(cp.as_expr())
        ker_dim = len((Ms - sp.eye(8)).nullspace())
        print(f"  {name}: preserves_C={ok}, det={det_exact}, order={ord_M}, M^15==-I: {m15_eq_negI}, ker(M-I)={ker_dim}")
        print(f"    charpoly = {cp.as_expr()}")
        print(f"    factored = {fac}")

    print(f"\nPhi_30(x) = {phi30}")

    # Check conjugacy between W_std, W_lit and c_std, c_rev in W(E8)
    print("\nConjugacy checks:")
    print(f"  det(W_std) = {int(sp.Matrix([[int(v) for v in row] for row in W_std]).det())}, "
          f"det(c_std) = {int(sp.Matrix([[int(v) for v in row] for row in c_std]).det())}")
    print("  Since det(W) = -1 != +1 = det(c) (and W has eigenvalue +1 while c does not),")
    print("  W is NOT in SO(CARTAN) and CANNOT be conjugate to c in O(CARTAN) or W(E8),")
    print("  nor in GL_8(R)!")

    # Verify E9 affine lift W_aff vs c_aff on (alpha, n)
    b = day_vector(STANDARD_ORDER)
    print(f"\nDay vector b = {b}, <b, b> = {inner(b, b)}")
    print(f"W_std @ b == b: {bool((W_std @ np.array(b, dtype=np.int64) == np.array(b, dtype=np.int64)).all())}")
    b_Ms = sp.Matrix(list(b))
    c_ker = (sp.Matrix([[int(v) for v in row] for row in c_std]) - sp.eye(8)).nullspace()
    print(f"ker(W_std - I) basis = {(sp.Matrix([[int(v) for v in row] for row in W_std]) - sp.eye(8)).nullspace()}")
    print(f"ker(c_std - I) = {c_ker}")
    # Check W_std vs affine lift on simple roots: W^30 (alpha, 0) = (alpha, -<alpha, b>)
    print("Affine stack shifts W_std^30(a_i, 0) level = -<a_i, b>:",
          [-inner(tuple(int(z) for z in I8[k]), b) for k in range(8)])

    # Eigenvalues on b^perp of W_std
    # Compute characteristic polynomial of W_std divided by (x - 1)
    W_cp = charpoly_coeffs(W_std).as_expr()
    W_perp = sp.simplify(W_cp / (x - 1))
    print(f"charpoly(W_std) / (x - 1) factored = {sp.factor(W_perp)}")

    # Orbit structure on the 240 roots
    print("\nRoot orbits on the 240 E8 roots:")
    orbs_W = orbits(W_std)
    orbs_c = orbits(c_std)
    len_W = {}
    for o in orbs_W:
        len_W[len(o)] = len_W.get(len(o), 0) + 1
    len_c = {}
    for o in orbs_c:
        len_c[len(o)] = len_c.get(len(o), 0) + 1
    print(f"  W_std: {len(orbs_W)} orbits, length histogram = {sorted(len_W.items())}")
    print(f"  c_std: {len(orbs_c)} orbits, length histogram = {sorted(len_c.items())}")

    # 7 (E, Q) count classes under W_std and c_std
    root_eq = {r: counts(r, STANDARD_ORDER) for r in ROOTS}
    eq_hist = {}
    for r, eq in root_eq.items():
        eq_hist[eq] = eq_hist.get(eq, 0) + 1
    print(f"\n7 (E, Q) count classes ({len(eq_hist)} distinct pairs):")
    for eq, cnt in sorted(eq_hist.items()):
        print(f"  {eq}: {cnt} roots")

    # Check invariance of (E, Q) under W_std and c_std
    W_preserves_eq = all(root_eq[act(W_std, r)] == root_eq[r] for r in ROOTS)
    c_preserves_eq = all(root_eq[act(c_std, r)] == root_eq[r] for r in ROOTS)
    print(f"\nDoes W_std preserve (E, Q) on all 240 roots? {W_preserves_eq}")
    print(f"Does c_std preserve (E, Q) on all 240 roots? {c_preserves_eq}")

    # Distribution of W_std orbits inside (E, Q) classes and c_std orbits across (E, Q) classes
    print("\nW_std orbits grouped by (E, Q) and orbit length:")
    eq_to_orbs = {}
    for o in orbs_W:
        eq = root_eq[o[0]]
        assert all(root_eq[r] == eq for r in o)
        eq_to_orbs.setdefault(eq, []).append(len(o))
    for eq in sorted(eq_to_orbs):
        print(f"  (E, Q) = {eq}: orbit lengths = {sorted(eq_to_orbs[eq])}")

    print("\nc_std orbits grouped by how many (E, Q) classes each orbit hits:")
    for idx, o in enumerate(orbs_c):
        eqs = {}
        for r in o:
            eq = root_eq[r]
            eqs[eq] = eqs.get(eq, 0) + 1
        print(f"  c-orbit {idx} (len {len(o)}): {len(eqs)} distinct (E,Q) classes -> {sorted(eqs.items())}")

    # Also test c_std's own affine-less analog of (E, Q): number of zeros of <c^t r, theta>
    THETA_ROW = np.array(THETA, dtype=np.int64) @ CARTAN
    P_c = [I8]
    for _ in range(30):
        P_c.append(c_std @ P_c[-1])
    c_eq = {}
    for r in ROOTS:
        rv = np.array(r, dtype=np.int64)
        g = [int(THETA_ROW @ (P_c[t] @ rv)) for t in range(30)]
        E_c = sum(1 for v in g if v == 0)
        key = (E_c, 30 - E_c)
        c_eq[key] = c_eq.get(key, 0) + 1
    print(f"\nIf replacing W by c_std in bit definition g_t = <c^t r, theta>: {len(c_eq)} classes:")
    for eq, cnt in sorted(c_eq.items()):
        print(f"  {eq}: {cnt} roots")


if __name__ == "__main__":
    main()

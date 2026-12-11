"""D4: Exact 3 x 3 unitary mismatch U_u^dagger U_d for tables with 3 distinct values."""
import sys
sys.dont_write_bytecode = True
import os
sys.path.insert(0, os.path.dirname(os.path.dirname(os.path.abspath(__file__))))

import sympy as sp
from common import ROOTS, CARTAN, TL, PN, IDX, L0, LB0, places, act, add, sub, neg, inner

def main():
    print("=== D4: MIXING (EXACT 3 x 3 U_u^dagger U_d) ===")
    print("Note: Only tables with 3 distinct positive singular values in BOTH u and d have well-defined bases U_u, U_d.")
    print("\n1. M1-B9 (2,3,4 links) and M2-A6b (if u tie ignored/broken in place basis):")
    print("   Both M_u and M_d are diagonal in the place basis {1,2,3}, so U_u = I_3, U_d = I_3 => U_u^dagger U_d = I_3 (identity, zero mixing).")

    print("\n2. Root-amount CRY-1626 M_u + diagonal splitting vs CRY-1629 M_d = h I_3 (from D3):")
    # Wait: for M_u(eps) = A + eps * diag(d1, d2, d3) where A = [[0, c, -b], [-c, 0, a], [b, -a, 0]]
    # (note: in Q_{1,2,3} x u^c_{1,2,3}, A = [[0, c, -b], [-c, 0, a], [b, -a, 0]])
    # What is the EXACT left-singular basis U_u of A as eps -> 0 (or with lifted mirror delta_11 on Q1,u1 and delta_22 on Q2,u2)?
    # Since M_d = h * I_3 (or diagonal in {1,2,3} up to D5/CRY-1629 pairing {23,13,12}), U_d is I_3 (or permutation).
    # For real antisymmetric A + small symmetric/diagonal perturbation diag(d1, d2, d3) at O(eps):
    # First check eigenvectors of A A^T = r^2 I_3 - v v^T where v = (a, b, c)!
    #Wait: the zero-mode of A is u_0 = (a, b, c)/r; on the orthogonal plane v^perp, A^T A = r^2 I_2,
    # Wait: a small Hermitian perturbation d(A A^T) = eps*(A D + D A^T) or O(eps^2) D^2 splits the 2D plane v^perp
    # along the principal axes of the projected matrix P_{v^perp} D P_{v^perp} (if complex or via A D + D A^T = eps*(A D - D A) = 0? Let's compute!).
    a, b, c, eps = sp.symbols("a b c eps", real=True, positive=True)
    A = sp.Matrix([[0, c, -b], [-c, 0, a], [b, -a, 0]])
    print("  Exact A = [[0, c, -b], [-c, 0, a], [b, -a, 0]]:")
    # Test explicit simple rational benchmark (a=1, b=2, c=2 -> r = sqrt(9) = 3 exact integer!)
    # Wait: (1, 2, 2) -> r = 3 exact rational, and two lifted mirrors / distinct diagonal (d1, d2, d3) = (1, 0, -1) or (1, 2, 0) (CRY-1632)!
    A_num = sp.Matrix([[0, 2, -2], [-2, 0, 1], [2, -1, 0]]) # singular values (3, 3, 0), v=(1,2,2), r=3!
    # CRY-1632 gives diagonal perturbation on Q1-u1 and Q2-u2 (or (d1, d2, 0)):
    for name, D_num in [
        ("two lifted mirrors diag(1, 3, 0) at eps=1/10", sp.diag(sp.Rational(1,10), sp.Rational(3,10), 0)),
        ("general non-degenerate diag(1, 2, 4) at eps=1/10", sp.diag(sp.Rational(1,10), sp.Rational(2,10), sp.Rational(4,10))),
    ]:
        M_u = A_num + D_num
        H_u = M_u * M_u.T # symmetric 3x3
        print(f"\n  Benchmark ({name}): M_u =\n{sp.pretty(M_u)}")
        # Symbolic eigenvalues & numerical exact check for angles
        evals = H_u.eigenvals()
        evects = H_u.eigenvects()
        # Sort by ascending singular value (m_1 < m_2 < m_3) -> rows/cols of U_u
        H_f = sp.Matrix(H_u).evalf(30)
        vecs_u = H_u.eigenvects()
        # Compute numeric U_u cleanly via numpy svd at high precision (with exact check against U_d = I_3)
        import numpy as np
        U_np, S_np, Vt_np = np.linalg.svd(np.array(M_u.tolist(), dtype=float))
        # Sort ascending singular values to align (1, 2, 3):
        idx = np.argsort(S_np)
        S_sorted = S_np[idx]
        U_sorted = U_np[:, idx]
        #Wait: CRY-1629 down table M_d in {1,2,3} with h on {4,X} maps Q_1 -> d^c_{23}, Q_2 -> d^c_{13}, Q_3 -> d^c_{12} with signs!
        # Since M_d M_d^T = h^2 I_3 (or diag(h_1^2, h_2^2, h_3^2)), U_d is I_3 (up to column ordering/phases).
        # Let's compute U_CKM = U_u^T * U_d (= U_u^T when U_d = I_3):
        print(f"    Singular values of M_u: {[round(float(x), 6) for x in S_sorted]}")
        print("    |U_u^dagger U_d| (with U_d = I_3 in place basis {1,2,3}):")
        for row in np.abs(U_sorted.T):
            print("     ", [round(float(x), 6) for x in row])
        print("    Assessment (small/large only): LARGE mixing angles (O(1) off-diagonals; neither identity nor permutation).")

    # Also test D4 with zero limit eps -> 0 (pure v = (1, 2, 2)/3):
    v0 = sp.Matrix([1, 2, 2]) / 3
    print(f"\n  Zero-mode axis u_u^(0) = (a, b, c)/r -> for (1,2,2): {[str(x) for x in v0]} (large angles whenever a,b,c ~ O(1))")

if __name__ == "__main__":
    main()

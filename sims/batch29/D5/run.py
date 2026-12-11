"""D5: The neutrinos' place (40 x 40 neutral table & atlas candidates)."""
import sys
sys.dont_write_bytecode = True
import os
sys.path.insert(0, os.path.dirname(os.path.dirname(os.path.abspath(__file__))))

import sympy as sp
from collections import Counter
from common import ROOTS, CARTAN, TL, OLD, PN, IDX, PAIRS, L0, LB0, MOV, EPS0, BVEC, places, cls, ckey, add, sub, neg, inner

def sgm(eps, r):
    return eps(r, neg(r))

def form(rows, cols, phi, eps):
    F = sp.zeros(len(rows), len(cols))
    for i, a in enumerate(rows):
        for j, b in enumerate(cols):
            if inner(a, b) == -1:
                r = neg(add(a, b))
                if r in phi:
                    F[i, j] = eps(a, b) * sgm(eps, r) * phi[r]
    return F

def main():
    print("=== D5: THE NEUTRINOS' PLACE ===")
    C0 = (0, 0, 0)
    NEU = sorted([r for r in ROOTS if TL[r].charge == 0 and ckey(r) == C0 and cls(r) != "gauge"],
                 key=lambda r: (TL[r].kind, len(places(r)), [IDX[p] for p in places(r)]))
    NEUC = [neg(r) for r in NEU]
    print(f"Neutral colourless matter states: {len(NEU)} ({Counter(TL[r].kind for r in NEU)})")

    L_indices = [i for i, r in enumerate(NEU) if TL[r].kind == "L"]
    M_indices = [i for i, r in enumerate(NEU) if TL[r].kind == "nu^c/singlet"]
    print(f"Indices in NEU: L0 = {len(L_indices)}, movers = {len(M_indices)}, Lbar0 = {40 - len(L_indices) - len(M_indices)}")

    def inspect_phi(title, phi_dict):
        F = form(NEU, NEUC, phi_dict, EPS0)
        # Note: F is 40x40; check rank and nullspace projection onto L0 columns vs all!
        rk = F.rank()
        ker = F.nullspace()
        # Rank of kernel restricted to L0 entries (neutral doublets without mass):
        if ker:
            L_proj = sp.Matrix([[v[j] for v in ker] for j in L_indices])
            zero_L = L_proj.rank()
        else:
            zero_L = 0
        # Also compute non-zero eigenvalues of F * F^T (numeric check via rational/int matrix or exact charpoly? Wait: F entries are integers!)
        # If symbolic, substitute prime numbers to get exact generic rank & eigenvalue multiplicities:
        print(f"\n  Case: {title}")
        print(f"    40x40 rank = {rk}, nullspace = {len(ker)}, neutral doublets L0 without mass = {zero_L}/10")
        if all(sp.sympify(v).is_number for v in phi_dict.values()):
            H = F * F.T
            cp = sp.factor(H.charpoly().as_expr())
            print(f"    charpoly(F F^T) = {cp}")

    # 1. CRY-1627 / CRY-1629: one amount on {4, X} (h = 1) both chiral-only and conjugate-symmetric:
    inspect_phi("One root on {4, X} (LB0 only, h=1)", {LB0[("4", "X")]: 1})
    inspect_phi("One root on {4, X} (h + conj, h=1, CRY-1627/1629)", {LB0[("4", "X")]: 1, L0[("4", "X")]: -sgm(EPS0, LB0[("4", "X")])})

    # 2. C1 three: 3 amounts on {12, 13, 23} ONLY (1, 2, 3)
    inspect_phi("Three inside {1,2,3} only (1, 2, 3)", {
        LB0[("1", "2")]: 1, L0[("1", "2")]: -sgm(EPS0, LB0[("1", "2")]),
        LB0[("1", "3")]: 2, L0[("1", "3")]: -sgm(EPS0, LB0[("1", "3")]),
        LB0[("2", "3")]: 3, L0[("2", "3")]: -sgm(EPS0, LB0[("2", "3")]),
    })

    # 3. C1 four amounts: {12, 13, 23} AND {4, X} (1, 2, 3, 5)
    inspect_phi("Four amounts {12,13,23,4X} (1, 2, 3, 5)", {
        LB0[("1", "2")]: 1, L0[("1", "2")]: -sgm(EPS0, LB0[("1", "2")]),
        LB0[("1", "3")]: 2, L0[("1", "3")]: -sgm(EPS0, LB0[("1", "3")]),
        LB0[("2", "3")]: 3, L0[("2", "3")]: -sgm(EPS0, LB0[("2", "3")]),
        LB0[("4", "X")]: 5, L0[("4", "X")]: -sgm(EPS0, LB0[("4", "X")]),
    })

    # 4. Two amounts on {1,2} and {3,4} (CRY-1632 mirror pairs, 2 & 5)
    inspect_phi("Two pairs {1,2}, {3,4} (2, 5, CRY-1632)", {
        LB0[("1", "2")]: 2, L0[("1", "2")]: -sgm(EPS0, LB0[("1", "2")]),
        LB0[("3", "4")]: 5, L0[("3", "4")]: -sgm(EPS0, LB0[("3", "4")]),
    })

    # 5. Generic all 10 pairs non-zero (distinct primes)
    primes10 = [2, 3, 5, 7, 11, 13, 17, 19, 23, 29]
    phi10 = {}
    for p, val in zip(PAIRS, primes10):
        phi10[LB0[p]] = val
        phi10[L0[p]] = -sgm(EPS0, LB0[p]) * val
    inspect_phi("All 10 pairs nonzero (primes)", phi10)

    print("\n  Atlas M1/M2 neutrino masses (L0 neutral doublets vs charged counterparts):")
    print("    M1-B1b (4 links): every L0 root has |f|=3 -> m^2 = 12 * 3^2 = 108 (identical to charged L-, NOT zero; < d^c(48)? Wait: L0=108 > d^c=48!)")
    print("    M1-B9 (2,3,4 links on L): m^2 = (18, 54, 108) -> massive at L scale, NOT suppressed.")
    print("    M2-A6b: no triple Q+L0+L0 or e^c+L0+... in (Q,u^c,d^c,e^c); L0 joins only L0-Lbar0-movers at f_L = +3, f_R = 0 -> |df|=3.")

if __name__ == "__main__":
    main()

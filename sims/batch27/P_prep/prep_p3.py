"""Generate similarity matrix P for P3 (W12 ~ blockDiag(C2, C10)) over Q."""
import sys
from fractions import Fraction
import numpy as np
sys.path.insert(0, ".")
from physics import e8

C8 = np.array(e8.CARTAN, dtype=int)
C12 = np.zeros((12, 12), dtype=int)
C12[:8, :8] = C8
for i in range(8, 12):
    C12[i, i] = 2
    prev = 7 if i == 8 else i - 1
    C12[i, prev] = -1
    C12[prev, i] = -1

def refl12(k):
    M = np.eye(12, dtype=int)
    M[k, :] -= C12[k, :]
    return M

S = [refl12(k) for k in range(12)]
c8 = np.eye(12, dtype=int)
for k in [3, 1, 2, 4, 0, 5, 6, 7]:
    c8 = S[k] @ c8
W12 = (S[9] @ S[10] @ S[11]) @ S[8] @ c8  # (s10 s11 s12) s9 c8

# Notice W12^2 + W12 + I = K_10 or K_2: let us build cyclic bases!
# First find a vector v2 in ker(W12^2 + W12 + I) and a vector v10 orthogonal/cyclic for the 10-dim factor!
import sympy as sp
Wsp = sp.Matrix(W12.tolist())
p2_M = Wsp**2 + Wsp + sp.eye(12)
ns2 = p2_M.nullspace()
print("dim ker(W^2+W+I):", len(ns2))
p10_M = Wsp**10 - Wsp**8 - Wsp**5 - Wsp**2 + sp.eye(12)
ns10 = p10_M.nullspace()
print("dim ker(p10(W)):", len(ns10))

# Build cyclic basis [v2, W*v2, v10, W*v10, ..., W^9*v10] from e.g. e_0 + ...
v2 = ns2[0]
# clear denominators so integer!
v2 = sp.Matrix([sp.Integer(x) for x in v2 * sp.ilcm(*[x.q for x in v2])])
B2 = [v2, Wsp * v2]
# For v10, pick e_0 projected onto ker(p10) or just compute exact Krylov of ns10[0] or W^2+W+I image of e_k:
# Remember (W^2 + W + I)(e_k) kills the 2-dim eigenspace (wait: actually evaluate P(W) on e_0)!
# Wait: does W^2 + W + I kill EVERYTHING in ker(W^2 + W + I) and stay inside im(W^2 + W + I) = ker(p10)?!
# Wait: only if gcd(p2, p10) == 1! Check: (x^2+x+1) divides p10(x)? Test p10(w) where w^2+w+1=0:
# w^10 - w^8 - w^5 - w^2 + 1 = w - w^2 - w^2 - w^2 + 1 = w - 3 w^2 + 1 != 0! Coprime!
for k in range(12):
    cand = (Wsp**2 + Wsp + sp.eye(12)) * sp.eye(12)[:, k]
    cols = B2 + [ (Wsp**j) * cand for j in range(10) ]
    P = sp.Matrix.hstack(*cols)
    if P.det() != 0:
        print(f"Found full cyclic basis from e_{k}! det = {P.det()}")
        Pinv = P.inv()
        Bdiag = Pinv * Wsp * P
        print("Bdiag top-left 2x2:\n", Bdiag[:2, :2])
        print("Bdiag off-diag max:", max(abs(Bdiag[r, c]) for r in range(2) for c in range(2, 12)),
              max(abs(Bdiag[r, c]) for r in range(2, 12) for c in range(2)))
        print("Bdiag bot-right 10x10:\n", Bdiag[2:, 2:])
        break

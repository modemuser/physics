"""Run 1614: the E13 Phi_8 pocket vs E8-perp, null links, Lorentz structure. Exact sympy."""
import sympy as sp, json, itertools
from sympy import Matrix, Rational, symbols, factor, cyclotomic_poly, eye, zeros
OUT = {}

def cartan(N):
    C = zeros(N, N)
    for i in range(N): C[i, i] = 2
    ed = [(1,3),(3,4),(4,2),(4,5)] + [(k,k+1) for k in range(5,N)]
    ed = [e for e in ed if e[1] <= N and e[0] <= N]
    for a,b in ed: C[a-1,b-1] = C[b-1,a-1] = -1
    return C

def refl(C, k):
    n = C.shape[0]; M = eye(n)
    for j in range(n): M[k-1, j] -= C[k-1, j]
    return M

def turn(N):
    C = cartan(N)
    Fn = [i for i in range(1, N+1) if i in (2,3) or (i >= 5 and i % 2 == 1)]
    Gn = [i for i in range(1, N+1) if i not in Fn]
    Fm = eye(N)
    for k in Fn: Fm = refl(C, k) * Fm
    Gm = eye(N)
    for k in Gn: Gm = refl(C, k) * Gm
    return C, Gm * Fm

x = symbols('x')
def sig(G):
    ev = G.eigenvals()
    p = sum(1 for e in ev.keys() for _ in range(ev[e]) if sp.N(e) > 1e-12)
    m = sum(1 for e in ev.keys() for _ in range(ev[e]) if sp.N(e) < -1e-12)
    return (p, m, G.shape[0]-p-m)

def sig_num(G):
    import numpy as np
    w = np.linalg.eigvalsh(np.array(G.tolist(), dtype=float))
    return (int((w>1e-9).sum()), int((w<-1e-9).sum()), int((abs(w)<=1e-9).sum()))

def pocket(N, m):
    C, T = turn(N)
    cp = factor(T.charpoly(x).as_expr())
    Phi = cyclotomic_poly(m, x)
    P = Poly = sp.Poly(Phi, x)
    A = zeros(N, N)
    for c, k in zip(P.all_coeffs()[::-1], range(P.degree()+1)): A += c * T**k
    ns = A.nullspace()
    # integer saturation not attempted here; clear denominators
    B = [ (v * sp.ilcm(*[sp.fraction(e)[1] for e in v])) for v in ns ]
    return C, T, cp, B

if __name__ == "__main__":
    C, T, cp, B = pocket(13, 8)
    print("charpoly T13 =", cp)
    OUT['charpoly_T13'] = str(cp)
    Bm = Matrix.hstack(*B)
    print("V basis (columns):"); sp.pprint(Bm)
    GV = Bm.T * C * Bm
    print("Gram V", GV.tolist(), "det", GV.det(), "sig", sig_num(GV))

def nullints(A):
    ns = A.nullspace()
    return [v * sp.ilcm(*[sp.fraction(e)[1] for e in v]) for v in ns]

def part2(N=13):
    C, T, cp, B = pocket(N, 8)
    Bm = Matrix.hstack(*B)
    E8 = Matrix.eye(N)[:, :8]
    P = C[:8, :] * Bm           # pairings of V basis with E8 simple roots
    print("rank of E8-pairings on V:", P.rank())
    # V ∩ M4: coefficients c with P c = 0
    c = P.nullspace()
    print("dim V∩E8perp =", len(c))
    print("dim V∩E8⊗Q =", len((Bm[8:, :]).nullspace()))
    # M_4
    M4 = nullints(C[:8, :])
    M4m = Matrix.hstack(*M4)
    print("M4 basis rank", M4m.shape, "Gram det", (M4m.T*C*M4m).det())
    return C, T, Bm, M4m

if __name__ == "__main__":
    C, T, Bm, M4m = part2(13)
    # rational orth decomposition: E8 ⊗Q and its perp M4 are complementary? (E8 unimodular) yes.
    E8b = Matrix.eye(13)[:, :8]
    # projection of V onto E8⊗Q: p = E8b * (C88)^{-1} * (E8b^T C v)
    C88 = C[:8, :8]
    projE = E8b * C88.inv() * (E8b.T * C * Bm)
    projM = Bm - projE
    G_E = projE.T*C*projE; G_M = projM.T*C*projM
    print("Gram of proj onto E8:", G_E.tolist(), "rank", G_E.rank())
    print("Gram of proj onto M4:", G_M.tolist(), "rank", G_M.rank())
    print("projE integral?", all(e.q==1 for e in projE))
    print("projM columns:"); sp.pprint(projM)
    # E8 projection of V is rank?
    print("rank projE", projE.rank(), "rank projM", projM.rank())

"""run 1710 lib: S_N forms (from run 1705), stabiliser search in W(E8)."""
import sys, json, math
from fractions import Fraction as Fr
sys.path.insert(0, "<local-path>")
import numpy as np
from tower import e8, standard_model as sm
SMB = sm.build(); COPY = SMB["COPY"]; LAB = sm.LAB; MEMBER = SMB["member"]
RO = [tuple(r) for r in e8.ROOTS]
C8 = np.array(e8.CARTAN, dtype=np.int64)
THETA = np.array(e8.THETA, dtype=np.int64)
RUNGS = [9, 13, 18, 25, 38]
def frac(s): return Fr(s)
_S = json.load(open("<local-path>"))
def Sfr(N): return [[frac(x) for x in row] for row in _S[str(N)]]
def Sint(N):
    S = Sfr(N); D = 1
    for row in S:
        for x in row: D = D*x.denominator//math.gcd(D, x.denominator)
    return np.array([[int(x*D) for x in row] for row in S], dtype=object), D
ROOTS = np.array(RO, dtype=np.int64)          # 240 x 8, simple-root coordinates
MATTER = [r for r in RO if COPY.get(r) in LAB]
def copy_of(r): return LAB.index(COPY[r])
E = np.eye(8, dtype=np.int64)
BASE = [E[6], E[7], THETA, E[0], E[1], E[2], E[3], E[4], E[5]]   # e7, e8, theta, e1..e6 (spans Q^8)

class Stab:
    """isometries w of the E8 lattice (root coords) with w^T S w = S, found by images of BASE vectors."""
    def __init__(self, N, base=BASE, Sover=None):
        self.N = N
        if Sover is None: self.Si, self.D = Sint(N)
        else:
            D = 1
            for row in Sover:
                for x in row: D = D*x.denominator//math.gcd(D, x.denominator)
            self.Si, self.D = np.array([[int(x*D) for x in row] for row in Sover], dtype=object), D
        self.Si = np.array(self.Si, dtype=np.int64)
        self.base = [np.array(b, dtype=np.int64) for b in base]
        self.C = C8
        self.RC = ROOTS @ C8                    # 240x8
        self.RS = ROOTS @ self.Si
        self.bc = [b @ C8 for b in self.base]; self.bs = [b @ self.Si for b in self.base]
        self.rr_s = np.einsum('ij,ij->i', self.RS, ROOTS)
        self.bb_s = [int(b @ self.Si @ b) for b in self.base]
        self.bb_c = [int(b @ C8 @ b) for b in self.base]
        # pair tables among base
        n = len(self.base)
        self.Pc = [[int(self.base[i] @ C8 @ self.base[j]) for j in range(n)] for i in range(n)]
        self.Ps = [[int(self.base[i] @ self.Si @ self.base[j]) for j in range(n)] for i in range(n)]
    def cands(self, i, imgs):
        m = (self.rr_s == self.bb_s[i])
        for j, a in enumerate(imgs):
            m &= (self.RC[:, :] @ a == 0) if False else True
            m &= ((ROOTS @ C8 @ a) == self.Pc[i][j]) & ((ROOTS @ self.Si @ a) == self.Ps[i][j])
        return np.nonzero(m)[0]
    def extend(self, imgs, i=None, check=None, first=True):
        """DFS: yield complete image lists extending imgs (first only if first)."""
        i = len(imgs) if i is None else i
        if i == len(self.base):
            if check is None or check(imgs): yield list(imgs)
            return
        for ci in self.cands(i, imgs):
            imgs.append(ROOTS[ci])
            if check is not None and not check(imgs, partial=True):
                imgs.pop(); continue
            got = False
            for sol in self.extend(imgs, i+1, check, first):
                yield sol; got = True
                if first: break
            imgs.pop()
            if got and first and False: pass
    def exists(self, imgs):
        for _ in self.extend(list(imgs)): return True
        return False
    def matrix(self, imgs):
        """w as 8x8 integer matrix (columns = images of simple roots) from images of BASE."""
        B = np.array(self.base, dtype=object).T          # 8x9
        A = np.array(imgs, dtype=object).T
        import sympy as sp
        Bm = sp.Matrix(B.tolist()); Am = sp.Matrix(A.tolist())
        # solve W Bm = Am (least squares exact): use first 8 independent columns
        piv = Bm.T.rref()[1]
        Bp = Bm[:, list(piv)]; Ap = Am[:, list(piv)]
        W = Ap * Bp.inv()
        assert W * Bm == Am
        return W

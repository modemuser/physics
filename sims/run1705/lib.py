"""run 1705 lib: pockets of the five islands (conventions of runs 1511/1517/1701/1703), projection forms, labels."""
import sys, math, itertools
from fractions import Fraction as Fr
sys.path.insert(0, "<local-path>")
import numpy as np
import sympy as sp
from sympy.polys.matrices import DomainMatrix
from sympy import ZZ, QQ
from tower import e8, standard_model as sm

SMB = sm.build()
COPY = SMB["COPY"]; LAB = sm.LAB; MEMBER = SMB["member"]
RO = list(e8.ROOTS)
C8 = [list(r) for r in e8.CARTAN]
RUNGS = [(9, 5), (13, 8), (18, 12), (25, 18), (38, 30)]   # (N, h); zero node = N-h+... see ZERO

def cartan_N(n):
    C = [[0]*n for _ in range(n)]
    for i in range(8):
        for j in range(8):
            C[i][j] = C8[i][j]
    for i in range(n):
        C[i][i] = 2
    for i in range(7, n-1):
        C[i][i+1] = C[i+1][i] = -1
    return C

def eye(n): return [[int(i == j) for j in range(n)] for i in range(n)]
def mm(A, B): return (np.array(A, dtype=object) @ np.array(B, dtype=object)).tolist()

def bip(C):
    n = len(C)
    def mir(idx):
        M = eye(n)
        for j in range(n): M[idx][j] -= C[idx][j]
        return M
    f = [i for i in range(1, n+1) if i in (2, 3) or (i >= 5 and i % 2 == 1)]
    g = [i for i in range(1, n+1) if i not in f]
    Fm = eye(n)
    for k in f: Fm = mm(mir(k-1), Fm)
    Gm = eye(n)
    for k in g: Gm = mm(mir(k-1), Gm)
    return Fm, Gm, mm(Gm, Fm)

def cyc(d):
    x = sp.symbols("x")
    return [int(c) for c in sp.Poly(sp.cyclotomic_poly(d, x), x).all_coeffs()]

def polyM(coeffs, A):
    n = len(A); res = [[0]*n for _ in range(n)]
    for c in coeffs:
        res = mm(res, A)
        for i in range(n): res[i][i] += c
    return res

def pocket(N, h):
    """returns dict: C (NxN), T (NxN), B (list of d basis vectors in Z^N or Q^N, rational basis of ker Phi_h(T)),
    Gram (sympy QQ matrix), Ginv."""
    C = cartan_N(N); Fm, Gm, T = bip(C)
    K = polyM(cyc(h), T)
    dm = DomainMatrix([[QQ(int(v)) for v in row] for row in K], (N, N), QQ)
    ns = dm.nullspace().rref()[0].to_Matrix()   # rows
    B = sp.Matrix(ns)   # d x N rational
    Cm = sp.Matrix(C)
    Gram = B * Cm * B.T
    return dict(N=N, h=h, C=Cm, T=T, B=B, Gram=Gram, Ginv=Gram.inv(), F=Fm, G=Gm)

def Smatrix(P):
    """S (8x8, rational): ||P_V (r,0..)||^2 = r^T S r for r in simple-root coordinates on nodes 1..8."""
    N = P["N"]
    E = sp.zeros(N, 8)
    for i in range(8): E[i, i] = 1
    W = P["B"] * P["C"] * E      # d x 8
    return W.T * P["Ginv"] * W

def qform(S, r):
    v = sp.Matrix(r)
    return (v.T * S * v)[0, 0]

def frac(x):
    x = sp.Rational(x); return Fr(int(x.p), int(x.q))

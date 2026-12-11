import sys; sys.dont_write_bytecode = True
"""Run 1887, part 1: the walk's operators (copied from sims/run1660/lib1659.py and sims/run1859/run.py, T1 and Pi rebuilt here
by nullspace so that nothing is read from another run's files). Hands are real 8x8 matrices; k is the hop argument (angles k/2)."""
import numpy as np, itertools

def qmul(p, q):
    a0, a1, a2, a3 = p; b0, b1, b2, b3 = q
    return np.array([a0*b0-a1*b1-a2*b2-a3*b3, a0*b1+a1*b0+a2*b3-a3*b2, a0*b2-a1*b3+a2*b0+a3*b1, a0*b3+a1*b2-a2*b1+a3*b0])
E4 = np.eye(4)
def Lm(q): return np.array([qmul(q, E4[:, j]) for j in range(4)]).T
def Rm(q): return np.array([qmul(E4[:, j], q) for j in range(4)]).T
LQ = [Lm(E4[:, a+1]) for a in range(3)]; RQ = [Rm(E4[:, a+1]) for a in range(3)]
S8 = np.ones((8, 8))/4 - np.eye(8)
Rev = np.kron(np.array([[0, 1], [1, 0]]), np.eye(4)); Z4 = np.zeros((4, 4))
def blk(A, B): return np.block([[A, Z4], [Z4, B]])
def F(a, k, G): return np.cos(k/2)*np.eye(4) - np.sin(k/2)*G[a]
def A_(k, G): return F(2, k[2], G) @ F(1, k[1], G) @ F(0, k[0], G)
def B_(k, G): return F(0, k[0], G) @ F(1, k[1], G) @ F(2, k[2], G)
def Uh(k, G):
    k = np.asarray(k, float); return Rev @ blk(A_(k, G), B_(k, G)) @ S8
def UL(k): return Uh(k, LQ)
def UR(k): return Uh(k, RQ)
def URlag(k): return S8 @ UR(k) @ S8            # the lagged right hand (CRY-1104)

def nullsp(pairs, tol=1e-8):
    """all P with P X = Y P for all pairs (X, Y)"""
    n = pairs[0][0].shape[0]; I = np.eye(n)
    Mx = np.vstack([np.kron(X.T, I) - np.kron(I, Y) for X, Y in pairs])
    if Mx.shape[0] > 4*Mx.shape[1]: Mx = np.linalg.qr(Mx, mode='r')
    u, sv, vh = np.linalg.svd(Mx, full_matrices=False)
    r = int(np.sum(sv > tol)); return vh[r:].conj().T

def unitary_part(ns, n):
    """a unitary element of the intertwiner space (polar part of a random element), or None"""
    if ns.shape[1] == 0: return None
    rng = np.random.default_rng(1); c = rng.normal(size=ns.shape[1]) + 1j*rng.normal(size=ns.shape[1])
    P = (ns @ c).reshape(n, n, order='F'); u, s, vh = np.linalg.svd(P)
    return (u @ vh) if s.min() > 1e-6*s.max() else None

def rebuild_Pi_T1(rng):
    ks = [rng.normal(size=3)*0.7 for _ in range(12)]
    ns = nullsp([(UL(k), UR(-k)) for k in ks])                    # Pi UL(k) = UR(-k) Pi
    assert ns.shape[1] == 1, ns.shape
    P = ns[:, 0].reshape(8, 8, order='F'); P = P/np.linalg.norm(P)*np.sqrt(8)
    i = np.argmax(np.abs(P)); P = (P*np.exp(-1j*np.angle(P.flat[i]))).real
    if P[0, 0] < 0: P = -P
    return P, -S8 @ P                                              # Pi, T1 = -S8 Pi (CRY-1122)

def swapW(W): return np.block([[np.zeros((8, 8)), W.T], [W, np.zeros((8, 8))]]).astype(complex)
def Mm(X, m): return np.cos(m)*np.eye(16) - 1j*np.sin(m)*X

"""The map's body walk (DiracWalk.latticeStep) on a torus, amounts chi = a + j b (complex structure: right i)."""
import numpy as np
def qm(p, q):
    a0, a1, a2, a3 = p; b0, b1, b2, b3 = q
    return np.array([a0*b0 - a1*b1 - a2*b2 - a3*b3, a0*b1 + a1*b0 + a2*b3 - a3*b2,
                     a0*b2 - a1*b3 + a2*b0 + a3*b1, a0*b3 + a1*b2 - a2*b1 + a3*b0])
E1 = np.array([1., 0, 0, 0]); EJ = np.array([0., 0, 1, 0])
def coords(x): return np.array([x[0] + 1j*x[1], x[2] - 1j*x[3]])
def Lmat(q): return np.stack([coords(qm(q, E1)), coords(qm(q, EJ))], axis=1)
LQ = [Lmat(np.array(v, float)) for v in ([0, 1, 0, 0], [0, 0, 1, 0], [0, 0, 0, 1])]   # left i, j, k
UP = [(np.eye(2) - 1j*L)/2 for L in LQ]; DN = [(np.eye(2) + 1j*L)/2 for L in LQ]
def ap(M, psi): return psi @ M.T
def move(ax, psi, th=None):      # up part comes from n - e, down part from n + e
    if th is None: return ap(UP[ax], np.roll(psi, 1, ax)) + ap(DN[ax], np.roll(psi, -1, ax))
    f = np.exp(1j*th[ax])[..., None]
    return ap(UP[ax], np.roll(f*psi, 1, ax)) + ap(DN[ax], np.conj(f)*np.roll(psi, -1, ax))
def moveinv(ax, psi, th=None):
    if th is None: return ap(UP[ax], np.roll(psi, -1, ax)) + ap(DN[ax], np.roll(psi, 1, ax))
    f = np.exp(1j*th[ax])[..., None]
    return ap(UP[ax], np.conj(f)*np.roll(psi, -1, ax)) + ap(DN[ax], np.roll(f*psi, 1, ax))
def W(s, psi, th=None):          # s=+1: weylMove (z, then y, then x); s=-1: reversed order
    for ax in ((2, 1, 0) if s > 0 else (0, 1, 2)): psi = move(ax, psi, th)
    return psi
def Winv(s, psi, th=None):
    for ax in ((0, 1, 2) if s > 0 else (2, 1, 0)): psi = moveinv(ax, psi, th)
    return psi
def flip(a, P):
    c = np.cos(a)[..., None]; sn = np.sin(a)[..., None]
    return (c*P[0] - sn*P[1], sn*P[0] + c*P[1])
def step(s, a, P, th=None, V=None):
    Q = flip(a, (W(s, P[0], th), Winv(s, P[1], th)))
    if V is not None: f = np.exp(-1j*V)[..., None]; Q = (f*Q[0], f*Q[1])
    return Q
def stepinv(s, a, P, th=None, V=None):
    if V is not None: f = np.exp(1j*V)[..., None]; P = (f*P[0], f*P[1])
    Q = flip(-a, P)
    return (Winv(s, Q[0], th), W(s, Q[1], th))
def inv_place(x): return np.roll(x[::-1, ::-1, ::-1], 1, (0, 1, 2))          # n -> -n
def Pi(P): return (inv_place(P[0]), inv_place(P[1]))
def Gam(a, P): return flip(a, (P[1], P[0]))
def kj(x): return np.stack([-np.conj(x[..., 1]), np.conj(x[..., 0])], -1)    # chi -> chi j
def Kj(P): return (kj(P[0]), kj(P[1]))
def Kjinv(P): return (-kj(P[0]), -kj(P[1]))
def Jt(P): return (-P[1], P[0])                                              # the pair turned a quarter turn
def Jtinv(P): return (P[1], -P[0])
def Xs(P): return (P[1], P[0])
def dist(P, Q): return float(max(np.abs(P[0] - Q[0]).max(), np.abs(P[1] - Q[1]).max()))
def rnd(rng, L): return tuple(rng.normal(size=L + (2,)) + 1j*rng.normal(size=L + (2,)) for _ in range(2))

"""run1638 lib: walk with marking at rate gamma on BCC net, momentum-resolved density matrix. Cube side 1.
a1=(1,1,-1)/2, a2=(1,-1,1)/2, a3=(-1,1,1)/2 ; links in lattice coords."""
import numpy as np, itertools
S_STEPS = np.array([(1,0,0),(-1,0,0),(0,1,0),(0,-1,0),(0,0,1),(0,0,-1),(1,1,1),(-1,-1,-1)], float)
REV = np.arange(8) ^ 1
S8 = np.ones((8, 8)) / 4 - np.eye(8)
PERM = np.zeros((8, 8)); PERM[REV, np.arange(8)] = 1
A_VEC = np.array([(1,1,-1),(1,-1,1),(-1,1,1)], float) / 2

def theta_of_k(k):
    """lattice phases theta_i = k . a_i for physical k (may be complex)"""
    return A_VEC @ np.asarray(k)

def Umat(theta):
    """U(theta) batch: theta shape (...,3) -> (...,8,8):  P diag(e^{i theta.s}) S8"""
    ph = np.exp(1j * (theta @ S_STEPS.T))                  # (...,8)
    return PERM @ (ph[..., :, None] * S8)

def Ustar(theta):
    """complex conjugate of U(theta) for real theta, as analytic function of theta: P diag(e^{-i theta.s}) S8"""
    ph = np.exp(-1j * (theta @ S_STEPS.T))
    return PERM @ (ph[..., :, None] * S8)

def qgrid(Lq):
    m = 2 * np.pi * np.arange(Lq) / Lq
    g = np.stack(np.meshgrid(m, m, m, indexing='ij'), -1).reshape(-1, 3)
    return g

def masks(gamma):
    a = (1 - gamma) ** 2
    g = np.full((8, 8), 1 - gamma); np.fill_diagonal(g, 1.0)
    return a, g - a

class Op:
    """one tick on R(q) (Nq,8,8) at density wavevector k (3-vector, complex allowed)."""
    def __init__(self, k, gamma, Lq, qg=None):
        self.qg = qgrid(Lq) if qg is None else qg
        tau = theta_of_k(k)
        self.A = Umat(self.qg + tau / 2)               # ket
        self.Bt = np.swapaxes(Ustar(self.qg - tau / 2), -1, -2)   # (U*)^T = U^dagger for real
        self.a, self.Delta = masks(gamma)
        self.Nq = len(self.qg)
    def Y(self, R):
        return self.A @ R @ self.Bt
    def step(self, R):
        Y = self.Y(R); Z = Y.mean(0)
        return self.a * Y + self.Delta * Z, Z
    def matvec(self, v):
        R = v.reshape(self.Nq, 8, 8)
        return self.step(R)[0].reshape(-1)

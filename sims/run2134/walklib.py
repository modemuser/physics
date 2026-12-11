"""run2134 library: the light machine we have (the scattering walk on the eight links, CRY-575, CRY-1050),
with the phase on what bounces (BOD-015) as the only extra part. Writes nothing.

Conventions (as sims/run1852/run.py and sims/run1660/lib1659.py: Rev = kron(X, I4), S8 = J/4 - 1,
coin -C_chi = S8 exp(-2 i m P_N), chi = pi - 2m; chi = pi is the Grover coin, the light machine; chi = 0 is -1,
'everything bounces and nothing moves' (BOD-015 at D = pi)).
Momentum space: a hop along s multiplies by exp(-i q.s), eigenvalue lambda = exp(-i omega), so that the
Hellmann-Feynman current sum_j t_j s_j equals d omega/dq.
Units: cube sides for q and positions; one tick per step. E12 units: links null, a link one unit long a tick
(|s| = sqrt3/2 cube sides = 1 link). The walk's own long-wave cone is 1/2 cube side a tick = 1/sqrt3 link a tick.
"""
import numpy as np

SV = np.array([[1, 1, 1], [1, -1, -1], [-1, 1, -1], [-1, -1, 1]]) / 2.0   # four forward links (tetrahedron), cube sides
S8V = np.vstack([SV, -SV])                                                 # eight links, both ways
SHAT8 = S8V / np.linalg.norm(S8V, axis=1)[:, None]
SHAT4 = SV / np.linalg.norm(SV, axis=1)[:, None]
REV8 = np.kron(np.array([[0, 1], [1, 0]]), np.eye(4))
REV2 = np.array([[0, 1], [1, 0]])


def coin(n, m):
    """-C_chi on n links, chi = pi - 2m: S_n exp(-2 i m P_N), S_n = (2/n)J - 1 (Grover). m = 0: light; m = pi/2: -1."""
    P = np.ones((n, n)) / n
    S = 2 * P - np.eye(n)
    return S @ (np.eye(n) + (np.exp(-2j * m) - 1) * P)


def U8(q, m):
    """eight links both ways: hop then reversal, coin first (CRY-1050's Rev D C)."""
    th = S8V @ np.asarray(q, float)
    return REV8 @ np.diag(np.exp(-1j * th)) @ coin(8, m)


def U4(q, m):
    """four links one way (tetrahedron), no reversal (run 1852's E1)."""
    th = SV @ np.asarray(q, float)
    return np.diag(np.exp(-1j * th)) @ coin(4, m)


def U2(q, m):
    """two links on one line, both ways (the 1D walk); links of unit length."""
    th = np.array([1.0, -1.0]) * q
    return REV2 @ np.diag(np.exp(-1j * th)) @ coin(2, m)


def bands(U):
    w, v = np.linalg.eig(U)
    return -np.angle(w), v   # omega, eigenvectors

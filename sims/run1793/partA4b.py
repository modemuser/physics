"""Run 1793 A4b: on the identified sector, J_pair = J1 x 1 where Theta1 + Theta2 < pi and = -J1 x 1 where > pi (aliasing of whole ticks)."""
import numpy as np, sys
sys.path.insert(0,'<local-path>')
rng = np.random.default_rng(5)
def qt(V, tol=1e-6):
    A = (V - V.T)/2; w, U = np.linalg.eigh(-A@A); s = np.sqrt(np.clip(w, 0, None)); keep = s > tol
    return A@((U[:, keep]*(1/s[keep]))@U[:, keep].T), U[:, keep]@U[:, keep].T
def rot(th): return np.array([[np.cos(th), -np.sin(th)], [np.sin(th), np.cos(th)]])
# two walkers as sums of planes with known frequencies (any real orthogonal step is this up to an orthogonal change of basis)
th1 = rng.uniform(0.05, 3.1, 6); th2 = rng.uniform(0.05, 3.1, 6)
from scipy.linalg import block_diag
V1 = block_diag(*[rot(t) for t in th1]); V2 = block_diag(*[rot(t) for t in th2])
O1 = np.linalg.qr(rng.normal(size=(12,12)))[0]; O2 = np.linalg.qr(rng.normal(size=(12,12)))[0]
V1 = O1@V1@O1.T; V2 = O2@V2@O2.T
J1,_ = qt(V1); J2,_ = qt(V2); Jp, Pp = qt(np.kron(V1, V2))
J1x = np.kron(J1, np.eye(12)); xJ2 = np.kron(np.eye(12), J2)
Pid = (np.eye(144) - J1x@xJ2)/2
M = Pid@(Jp@J1x)@Pid; w = np.linalg.eigvalsh((M+M.T)/2)
pred_alias = 2*int(np.sum((th1[:,None]+th2[None,:]) > np.pi))   # each pair of planes gives 2 real dims in the identified sector
print("identified sector, 144/2 = 72 dims: J_pair = +J1 on", int(np.sum(w < -0.5)), "dims, = -J1 on", int(np.sum(w > 0.5)),
      "dims; predicted -J1 (Theta1+Theta2 > pi):", pred_alias)

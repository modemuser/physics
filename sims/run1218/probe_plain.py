"""Run 1218, probe. Same as run.py 'delay', but the pair's part is a plain turn where the body is:
coin angle m (unchanged), plain turn exp(+i * m*k*r/2) for each body (half of its reading, as arrived).
Then what a body reads (through its place) is what it writes (by its place)."""
import numpy as np, sys
sys.path.insert(0, 'sims/run1218')
import importlib.util
spec = importlib.util.spec_from_file_location('r', 'sims/run1218/run.py')
src = open('sims/run1218/run.py').read().split("\nn = 9\n")[0]
exec(src)
def joint_plain(n, D, k):
    off = n + 2; L = D + 2 * n + 5
    cA, xA = paths(n, 0); cB, xB = paths(n, D)
    UA = fields(xA, n, L, off); UB = fields(xB, n, L, off)
    W = np.full((len(cA), len(cB)), 0.5 + 0j)
    for t in range(n):
        rA = UB[:, t, :][:, xA[:, t] + off].T; rB = UA[:, t, :][:, xB[:, t] + off]
        W = W * entry(cA[:, t][:, None], cA[:, t + 1][:, None], m) * entry(cB[:, t][None, :], cB[:, t + 1][None, :], m)
        W = W * np.exp(0.5j * m * k * (rA + rB))
    Psi = np.zeros((L, 2, L, 2), complex)
    ia = np.broadcast_to((xA[:, n] + off)[:, None], W.shape); ca = np.broadcast_to(cA[:, n][:, None], W.shape)
    ib = np.broadcast_to((xB[:, n] + off)[None, :], W.shape); cb = np.broadcast_to(cB[:, n][None, :], W.shape)
    np.add.at(Psi, (ia, ca, ib, cb), W)
    M = Psi.reshape(2 * L, 2 * L); nm = np.real(np.vdot(M, M)); rho = M @ M.conj().T
    return nm, np.real(np.trace(rho @ rho)) / nm ** 2
for k in (0.0125, 0.025, 0.05, 0.1, 0.2):
    nm, pu = joint_plain(9, 3, k)
    print(f"k={k:6.4f}  budget-1 {nm - 1:+.3e}   (budget-1)/k^2 {(nm - 1) / k**2:+.4e}   purity {pu:.6f}")
for nn in (3, 5, 7, 9):
    nm, pu = joint_plain(nn, 3, 0.05); print(f"n={nn}  budget-1 {nm - 1:+.3e}")

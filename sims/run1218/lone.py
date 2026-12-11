"""Run 1218, a lone walker and its own waves. n ticks, all pairs of its paths that end alike.
It never reads its own field on a line (it always stands on the other colour), so the turn is nothing;
what is left is the loss from its own waves: (c/4)(J-J') C (J-J')."""
import numpy as np
m, g = 0.6, 0.5
src = open('sims/run1218/run.py').read().split("\nn = 9\n")[0]; exec(src)
n = 9; off = n + 2
c_, x = paths(n, 0)
w = np.full(len(c_), 1 / np.sqrt(2) + 0j)
for t in range(n): w = w * entry(c_[:, t], c_[:, t + 1], m)
end = (x[:, n] + off) * 2 + c_[:, n]; same = end[:, None] == end[None, :]
Lr = 61; q = 2 * np.pi * np.arange(1, Lr) / Lr; om = np.minimum(q, 2 * np.pi - q); t = np.arange(n)
amp = lambda s: np.exp(-1j * x[:, :n, None] * q + s * 1j * om * t[None, :, None]).sum(1)
al, be = amp(+1), amp(-1); wt = (2 * g / Lr) / (2 * np.sin(om))
B = np.real((al.conj() * wt) @ al.T + (be.conj() * wt) @ be.T); dB = np.diag(B)
ends = np.unique(end)
for k in (0.0, 0.05, 0.1, 0.2, 0.4):
    F = np.exp(-0.25 * m * k * (dB[:, None] + dB[None, :] - 2 * B))
    rho_paths = (w[:, None] * w.conj()[None, :]) * F
    # table over ends: rho[e, e'] = sum over paths to e and to e'
    S = (end[:, None] == ends[None, :]).astype(float)
    rho = S.T @ rho_paths @ S
    print(f"k={k:4.2f}  budget {np.real(np.trace(rho)):.12f}   purity of the lone walker {np.real(np.trace(rho @ rho)):.6f}   smallest overlap of two of its paths {F.min():.4f}")

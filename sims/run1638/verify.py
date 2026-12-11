"""run1638 check of the mask algebra: explicit real-space density matrix on a 3x3x3 torus of lattice cells (27 places, 8 links) with the product of per-place channels
(1-g) id + g D_y, against the Fourier code (lib.Op) on the matching q-grid. Compare the density Fourier mode n_k(t) for t = 1..8, gamma in {1, 0.5, 0.2}."""
import sys; sys.path.insert(0, '<local-path>')
import numpy as np, itertools
from lib import *
L = 3
sites = list(itertools.product(range(L), repeat=3)); idx = {s: i for i, s in enumerate(sites)}; Ns = len(sites)
def ix(i, l): return 8 * i + l
Ux = np.zeros((8 * Ns, 8 * Ns))
for s in sites:
    for l in range(8):
        st = S_STEPS[l].astype(int)
        t = tuple((s[j] + st[j]) % L for j in range(3))
        # leave along l from s, arrive at t on REV[l]; scattering first: (S psi)(s, l) = sum_m S8[l,m] psi(s,m)
        for m in range(8):
            Ux[ix(idx[t], REV[l]), ix(idx[s], m)] += S8[l, m]
assert np.allclose(Ux @ Ux.T, np.eye(8 * Ns))
def Dy(rho, y):
    out = np.zeros_like(rho); blk = [ix(y, l) for l in range(8)]
    mask = np.zeros(8 * Ns, bool); mask[blk] = True
    for b in blk:
        out[b, b] = rho[b, b]
    rest = ~mask
    out[np.ix_(rest, rest)] = rho[np.ix_(rest, rest)]
    return out
def tick(rho, g):
    rho = Ux @ rho @ Ux.T
    for y in range(Ns):
        rho = (1 - g) * rho + g * Dy(rho, y)
    return rho
res = {}
for g in (1.0, 0.5, 0.2):
    rho = np.zeros((8 * Ns, 8 * Ns))
    o = idx[(0, 0, 0)]
    for l in range(8): rho[ix(o, l), ix(o, l)] = 1 / 8
    # density mode with lattice phase tau = (2 pi/3, 0, 0): n_k = sum_x n(x) exp(i tau.n)
    tau = np.array([2 * np.pi / L, 0, 0])
    ph = np.array([np.exp(1j * tau @ np.array(s)) for s in sites])
    nreal = []
    for t in range(1, 9):
        rho = tick(rho, g)
        d = np.real(np.diag(rho)).reshape(Ns, 8).sum(1)
        nreal.append((d * ph).sum())
    # Fourier code: q grid (L^3) with ket momentum q+tau/2 on grid -> choose qg = grid - tau/2 (lattice phases)
    grid = qgrid(L)
    # Op uses theta_of_k(k); to impose tau directly build with k such that theta_of_k(k) = tau (solve A_VEC k = tau)
    k = np.linalg.solve(A_VEC, tau)
    op = Op(k.astype(complex), g, L, qg=grid + tau / 2)   # ket q+tau/2 -> grid+tau (on grid); bra q-tau/2 -> grid
    R = np.broadcast_to(np.eye(8) / 8, (op.Nq, 8, 8)).astype(complex).copy()
    nf = []
    for t in range(8):
        R, Z = op.step(R); nf.append(np.trace(Z))
    nf = np.array(nf)
    # sign convention: Fourier code uses e^{+i theta.s} for leaving along s (plane wave e^{-i theta.n}): compare with conj
    err = min(np.abs(nf - np.array(nreal)).max(), np.abs(nf - np.conj(nreal)).max())
    print('gamma', g, 'max |n_k(t) torus - Fourier| over t=1..8:', err, ' n(1..3):', np.round(nf[:3], 6), np.round(nreal[:3], 6))
    res[g] = float(err)
import json; json.dump(res, open('<local-path>', 'w'))

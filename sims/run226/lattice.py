"""Run 226a: geometry and exact mean steady state for a rotating source.

Model = run 205 / Stage 6 of physics, on a ball-shaped box:
- cells with |x| <= R are the world; every cell outside is reservoir (lam ticks, lam heat per cell);
- matter = cells with |x| <= a; a tick arriving in a matter cell turns into heat with probability k;
- ticks and heat hop with identical rules (type-blind motion).

Rotation, three ways (each switchable):
- DRIFT ('walkers with a net circulation inside the matter'): inside matter the hop probabilities get an
  antisymmetric, divergence-free bias delta on bonds, built from a stream function psi on plaquettes of
  each xy-layer. Outflow and inflow of every cell stay exactly 1 (doubly stochastic), so total density
  stays uniform.
- SINK ('a rotating sink'): conversion probability depends on the hop direction e that brought the tick in,
  k_e = k (1 - s e.v/|v|max) (a moving absorber eats head-on ticks more), v = Omega z x x.
- LABELS (the extension): a conversion event in matter at y stamps the new heat walker with a vector
  label of mean v(y) (discrete: +-x or +-y with probabilities |v_x|, |v_y|). Labels ride along unchanged
  (motion ignores them), are never created elsewhere, and leave with the walker into the reservoir.
  Control: labels decay with probability gamma per step.

Mean equations (exact for independent walkers, by linearity of expectation, as in Stage 6):
  arrivals A(x) = sum_y P[x,y] f(y) + b(x) lam
  ticks  tau = (1 - k) A_tau        (or direction-resolved for SINK)
  heat   eta = A_eta + k A_tau
  labels W_i = (1-gamma) sum_y P[x,y] W_i(y) + v_i k A_tau   (label-carrying heat, summed label)
"""
from __future__ import annotations

import time

import numpy as np
import scipy.sparse as sps
import scipy.sparse.linalg as spla

DIRS = np.array([[1, 0, 0], [-1, 0, 0], [0, 1, 0], [0, -1, 0], [0, 0, 1], [0, 0, -1]])


class Geometry:
    def __init__(self, R: int, a: float, Omega: float = 0.0, drift: float = 0.0):
        self.R, self.a, self.Omega, self.drift = R, a, Omega, drift
        n = 2 * R + 3  # padded cube, so every world cell has all 6 neighbours in the array
        self.n = n
        self.c = c = R + 1
        ax = np.arange(n) - c
        X, Y, Z = np.meshgrid(ax, ax, ax, indexing='ij')
        self.X, self.Y, self.Z = X.ravel(), Y.ravel(), Z.ravel()
        self.r = np.sqrt(self.X ** 2 + self.Y ** 2 + self.Z ** 2)
        self.inside = self.r <= R
        self.matter = self.r <= a
        self.stride = np.array([n * n, n, 1])
        self.off = DIRS @ self.stride  # flat offsets of the 6 hops
        self.idx = np.flatnonzero(self.inside)  # world cells, in flat order
        self.N = self.idx.size
        self.pos_of = -np.ones(n ** 3, np.int64)
        self.pos_of[self.idx] = np.arange(self.N)
        # hop probability from cell (flat) in direction d: p[flat, d]
        self.p = np.full((n ** 3, 6), 1 / 6)
        if drift:
            self._build_drift()
        # velocity of the rotating matter, v = Omega z x x (only used in matter)
        self.vx = -Omega * self.Y * self.matter
        self.vy = Omega * self.X * self.matter

    def _build_drift(self):
        """Stream function psi on plaquette centres (i+1/2, j+1/2) of each xy layer; support |p| <= a-1.
        Bond x->x+1 at (i+1/2, j): delta = psi(i+1/2, j+1/2) - psi(i+1/2, j-1/2);
        bond y->y+1 at (i, j+1/2): delta = -(psi(i+1/2, j+1/2) - psi(i-1/2, j+1/2)).
        psi = +drift * (1 - |p|^2/(a-1)^2)_+ * (a-1)^2 / 2  -> rigid rotation (counter-clockwise, v = (-y, x) drift) at small |p|."""
        a1 = self.a - 1.0
        X, Y, Z = self.X, self.Y, self.Z

        def psi(px, py, pz):
            s = 1 - (px ** 2 + py ** 2 + pz ** 2) / a1 ** 2
            return self.drift * np.clip(s, 0, None) * a1 ** 2 / 2

        dx = psi(X + .5, Y + .5, Z) - psi(X + .5, Y - .5, Z)   # bond (x,y,z)->(x+1,y,z)
        dy = -(psi(X + .5, Y + .5, Z) - psi(X - .5, Y + .5, Z))  # bond (x,y,z)->(x,y+1,z)
        if np.abs(dx).max() > 1 / 6 or np.abs(dy).max() > 1 / 6:
            raise ValueError('drift too strong: |delta| > 1/6')
        st = self.stride
        flat = np.arange(self.n ** 3)
        self.p[:, 0] += dx
        self.p[:, 2] += dy
        # the reverse hop on the same bond: from x+1 going -x has -delta
        m = flat[(flat + st[0]) < self.n ** 3]
        self.p[m + st[0], 1] -= dx[m]
        m = flat[(flat + st[1]) < self.n ** 3]
        self.p[m + st[1], 3] -= dy[m]
        bad = (~self.matter) & (np.abs(self.p - 1 / 6).max(axis=1) > 1e-15)
        assert not bad.any(), 'drift leaked out of the matter'
        assert np.allclose(self.p.sum(axis=1), 1)
        # divergence-free: inflow into every cell = 1
        inflow = np.zeros(self.n ** 3)
        for d in range(6):
            src = flat - self.off[d]
            ok = (src >= 0) & (src < self.n ** 3)
            inflow[flat[ok]] += self.p[src[ok], d]
        assert np.allclose(inflow[self.inside], 1), 'drift is not divergence-free'

    def hop_matrices(self):
        """Per direction d: Pd[x, y] = prob of hop y -> x along d, for world cells x, y; plus bd[x] = inflow
        weight from reservoir cells along d (reservoir hops are unbiased)."""
        Ps, bs = [], []
        for d in range(6):
            src = self.idx - self.off[d]  # x - e_d: the cell that hops into x along d
            ins = self.inside[src]
            rows = np.flatnonzero(ins)
            cols = self.pos_of[src[ins]]
            vals = self.p[src[ins], d]
            Ps.append(sps.csr_matrix((vals, (rows, cols)), shape=(self.N, self.N)))
            bs.append(np.where(ins, 0.0, 1 / 6))
        return Ps, bs


def solve(A, rhs, tol=1e-12):
    """Sparse solve; direct for small, gmres+ILU for big."""
    if A.shape[0] <= 8000:
        return spla.spsolve(A.tocsc(), rhs)
    ilu = spla.spilu(A.tocsc(), drop_tol=1e-5, fill_factor=10)
    Mop = spla.LinearOperator(A.shape, ilu.solve)
    out = []
    for col in (rhs.T if rhs.ndim == 2 else [rhs]):
        x, info = spla.gmres(A, col, M=Mop, rtol=tol, atol=0, restart=60, maxiter=200)
        assert info == 0, f'gmres info {info}'
        out.append(x)
    return np.array(out).T if rhs.ndim == 2 else out[0]


def mean_steady(geo: Geometry, lam=2.0, k=0.3, sink_s=0.0, gamma=0.0, labels=True):
    """Exact mean fields per world cell. Returns dict of arrays (length N, world order)."""
    t0 = time.perf_counter()
    Ps, bs = geo.hop_matrices()
    P = sum(Ps)
    b = sum(bs)
    I = sps.identity(geo.N, format='csr')
    m = geo.matter[geo.idx].astype(float)
    if sink_s:
        vmax = max(np.abs(geo.vx).max(), np.abs(geo.vy).max(), 1e-300)
        # k_e = k (1 - s e.v / vmax) per arrival direction d (e = DIRS[d], the hop direction)
        kd = [k * m * (1 - sink_s * (DIRS[d, 0] * geo.vx[geo.idx] + DIRS[d, 1] * geo.vy[geo.idx]) / vmax)
              for d in range(6)]
        for kk in kd:
            assert kk.min() >= 0 and kk.max() <= 1
        Atau = I - sum(sps.diags(1 - kd[d]) @ Ps[d] for d in range(6))
        rtau = sum((1 - kd[d]) * bs[d] for d in range(6)) * lam
        tau = solve(Atau, rtau)
        conv = sum(kd[d] * (Ps[d] @ tau + bs[d] * lam) for d in range(6))  # conversions per step per cell
    else:
        kk = k * m
        Atau = I - sps.diags(1 - kk) @ P
        tau = solve(Atau, (1 - kk) * b * lam)
        conv = kk * (P @ tau + b * lam)
    eta = solve((I - P).tocsr(), b * lam + conv)
    out = dict(tau=tau, eta=eta, conv=conv)
    if labels:
        vx, vy = geo.vx[geo.idx], geo.vy[geo.idx]
        AW = (I - (1 - gamma) * P).tocsr()
        W = solve(AW, np.stack([vx * conv, vy * conv], axis=1))
        out['Wx'], out['Wy'] = W[:, 0], W[:, 1]
    # mean bond currents for the total and the ticks along +x and +y from every cell
    for name, f in (('tot', tau + eta), ('tick', tau)):
        full = np.zeros(geo.n ** 3)
        full[geo.idx] = f
        full[~geo.inside] = lam if name == 'tick' else 2 * lam  # reservoir
        # a reservoir tick hopping in is a tick; fine for currents between world cells
        for ax, (dp, dm) in enumerate(((0, 1), (2, 3))):
            st = geo.stride[ax]
            j = full[geo.idx] * geo.p[geo.idx, dp] - full[geo.idx + st] * geo.p[geo.idx + st, dm]
            out[f'j{name}_{"xy"[ax]}'] = j
    out['seconds'] = time.perf_counter() - t0
    return out

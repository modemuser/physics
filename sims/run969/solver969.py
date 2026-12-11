"""Run 969 solver: source system on a matter set S (lazy walk, runs 934/948):
    Q_s (1 - k) + k sum_t Q_t Gz(s - t) = 2k   <=>   (eps I + G_SS) Q = 2,  eps = (1-k)/k.
U = Gz * Q, M = sum Q / pi.  On matter: U = 2 - eps Q  (w = 2 - U = eps Q).
FFT convolution on a zero-padded grid; preconditioned CG (SPD).
Preconditioner: B = (I - P)_SS (Dirichlet lazy Laplacian on S) ~ G_SS^{-1};  M^-1 = B (I + eps B)^-1
(fixed Chebyshev polynomial in B => SPD).
Core refinement: inside matter avg w = (1 + c) w, c = 1/eps; Jacobi from the boundary layer with all terms
positive keeps componentwise relative accuracy where CG's absolute accuracy cannot resolve w.
"""
import time
import numpy as np
import scipy.fft as sfft
from green969 import load, kernel_value

WORKERS = 8


def _sl(ax, s):
    t = [slice(None)] * 3
    t[ax] = s
    return tuple(t)


def lazy_avg(f):
    """Lazy 3D step average (27-point product stencil, self weight 1/8) on a grid, zero outside."""
    g = f
    for ax in range(3):
        h = 0.5 * g
        h[_sl(ax, slice(1, None))] += 0.25 * g[_sl(ax, slice(None, -1))]
        h[_sl(ax, slice(None, -1))] += 0.25 * g[_sl(ax, slice(1, None))]
        g = h
    return g


class Body:
    def __init__(self, mask, k, T0=128, log=print):
        """mask: boolean 3D array of matter cells, padded with >= 2 empty cells on each side."""
        self.mask = mask
        self.k = k
        self.eps = (1 - k) / k
        self.log = log
        self.shape = mask.shape
        self.idx = np.nonzero(mask)
        self.n = len(self.idx[0])
        G, c5 = load(T0)
        t0 = time.time()
        N = self.shape
        self.P = tuple(sfft.next_fast_len(2 * Ni - 1, real=True) for Ni in N)
        K = np.zeros(self.P)
        dy, dz = np.meshgrid(np.arange(N[1]), np.arange(N[2]), indexing="ij")
        Koct = np.empty(N)
        for i in range(N[0]):
            Koct[i] = kernel_value(np.full_like(dy, i), dy, dz, G, c5)
        for sx in (1, -1):
            for sy in (1, -1):
                for sz in (1, -1):
                    ix = (sx * np.arange(N[0])) % self.P[0]
                    iy = (sy * np.arange(N[1])) % self.P[1]
                    iz = (sz * np.arange(N[2])) % self.P[2]
                    K[np.ix_(ix, iy, iz)] = Koct
        del Koct
        self.Kf = sfft.rfftn(K, workers=WORKERS)
        del K
        self.t_kernel = time.time() - t0
        log(f"  kernel P={self.P} built in {self.t_kernel:.1f}s, {self.n} matter cells")

    def conv_grid(self, grid):
        f = sfft.rfftn(grid, s=self.P, workers=WORKERS)
        f *= self.Kf
        out = sfft.irfftn(f, s=self.P, workers=WORKERS)
        return out[: self.shape[0], : self.shape[1], : self.shape[2]]

    def U_grid(self, Q=None):
        g = np.zeros(self.shape)
        g[self.idx] = self.Q if Q is None else Q
        return self.conv_grid(g)

    def A(self, x):
        g = np.zeros(self.shape)
        g[self.idx] = x
        return self.eps * x + self.conv_grid(g)[self.idx]

    def B(self, x):
        g = np.zeros(self.shape)
        g[self.idx] = x
        return x - lazy_avg(g)[self.idx]

    def precond(self, r, deg=4):
        y = self.B(r)
        if self.eps < 0.05:
            return y
        # Chebyshev iteration (fixed degree, zero start => linear SPD map) for (I + eps B) z = y,
        # spectrum in [1, 1 + eps]
        a, b = 1.0, 1.0 + self.eps
        theta, delta = (a + b) / 2, (b - a) / 2
        sigma = theta / delta
        rho = 1 / sigma
        z = y / theta
        res = y - (z + self.eps * self.B(z))
        d = res / theta
        for _ in range(deg):
            rho_new = 1 / (2 * sigma - rho)
            d = rho_new * rho * d + 2 * rho_new / delta * res
            z = z + d
            res = y - (z + self.eps * self.B(z))
            rho = rho_new
        return z

    def solve(self, tol=1e-13, maxit=3000, use_pc=True):
        b = np.full(self.n, 2.0)
        x = np.zeros(self.n)
        r = b.copy()
        z = self.precond(r) if use_pc else r.copy()
        p = z.copy()
        rz = r @ z
        bn = np.linalg.norm(b)
        t0 = time.time()
        hist = []
        for it in range(1, maxit + 1):
            Ap = self.A(p)
            alpha = rz / (p @ Ap)
            x += alpha * p
            r -= alpha * Ap
            rn = np.linalg.norm(r) / bn
            hist.append(rn)
            if it == 3:
                self.log(f"  CG: 3 its in {time.time() - t0:.2f}s, res {rn:.1e}")
            if rn < tol:
                break
            z = self.precond(r) if use_pc else r
            rz_new = r @ z
            p = z + (rz_new / rz) * p
            rz = rz_new
        self.t_cg = time.time() - t0
        self.iters = it
        self.Q = x
        self.cg_hist = hist
        Ug = self.U_grid()
        self.Ugrid = Ug
        Um = Ug[self.idx]
        self.true_res = np.linalg.norm(b - (self.eps * x + Um)) / bn
        self.ident_err = np.abs(Um - (2 - self.eps * x)).max()
        self.log(f"  CG: {it} its, {self.t_cg:.1f}s, res {hist[-1]:.1e}, true res {self.true_res:.1e}, "
                 f"max|U - (2 - eps Q)| = {self.ident_err:.1e}")
        return x

    def refine_core(self, rtol=1e-13, maxit=20000):
        """w = 2 - U on matter with componentwise relative accuracy. Boundary layer (cells with a lazy
        neighbour outside S) from CG; interior by Jacobi from w = 0 (monotone from below)."""
        mask = self.mask
        g = mask.astype(np.float64)
        inter = (lazy_avg(g) > 1 - 1e-12) & mask
        bnd = mask & ~inter
        c = 1 / self.eps
        denom = 1 + c - 0.125
        w = np.zeros(self.shape)
        wfull = np.zeros(self.shape)
        wfull[self.idx] = self.eps * self.Q
        w[bnd] = wfull[bnd]
        t0 = time.time()
        it = 0
        while it < maxit:
            it += 1
            new = (lazy_avg(w) - 0.125 * w) / denom
            new = np.where(inter, new, w)
            with np.errstate(invalid="ignore", divide="ignore"):
                ch = np.where(inter & (new > 1e-290), (new - w) / new, 0.0)
            w = new
            mx = np.abs(ch).max()
            if it > 5 and mx < rtol:
                break
        self.t_core = time.time() - t0
        self.core_iters = it
        self.w = w
        self.wbnd_min = w[bnd].min()
        # agreement with CG where CG resolves w
        ok = inter & (wfull > 1e-6)
        self.core_vs_cg = float(np.abs(w[ok] / wfull[ok] - 1).max()) if ok.any() else float("nan")
        self.log(f"  core: {it} Jacobi its, {self.t_core:.1f}s, rel change {mx:.1e}, "
                 f"vs CG where w>1e-6: {self.core_vs_cg:.1e}")
        return w


def ball_mask(R, margin=2):
    H = R + margin
    a = np.arange(-H, H + 1)
    x, y, z = np.meshgrid(a, a, a, indexing="ij")
    return (x * x + y * y + z * z) <= R * R, H


def box_mask(a, b, c, margin=2):
    """Box with side lengths a, b, c cells (centred)."""
    dims = (a, b, c)
    m = np.zeros(tuple(d + 2 * margin for d in dims), bool)
    m[margin:margin + a, margin:margin + b, margin:margin + c] = True
    return m

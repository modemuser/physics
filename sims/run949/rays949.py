"""Run 949: ray-ensemble prediction (classical limit of the walk), addendum 3.

Rays of the walk's own classical Hamiltonian  H(x,k) = sqrt(F(x)^2 * sum_i sin^2 k_i + m^2 N(x)^2)
(F = N/L 'full', N 'clock', 1 'free'; N -> 1 for 'free'), with initial (x, k) drawn from the prepared packet's
Wigner function: x ~ N(c, w^2), k ~ N(k0, 1/(4 w^2)) per axis.  Field run minus control gives D_ray(t).
'gr' dispersion: sin k -> k (continuum), i.e. GR geodesics H = N sqrt(m^2 + p^2/L^2) for the same ensemble.
Fields: lattice arrays on the box, bilinear interpolation (map_coordinates order 1)."""
import numpy as np
from scipy.ndimage import map_coordinates
from green949 import U_grid, Nclock, Lruler


class RayField:
    def __init__(self, Q, lo, shape, table, mode, Ufield=None):
        coords = [np.arange(lo[i], lo[i] + shape[i]) for i in range(len(shape))]
        self.lo = np.array(lo, float)
        if mode == "free":
            U = np.zeros(shape)
        elif Ufield is not None:
            U = np.asarray(Ufield, float)
        else:
            U = U_grid(Q, coords, table)
        N = Nclock(U)
        F = N / Lruler(U) if mode == "full" else (N if mode == "clock" else np.ones(shape))
        if mode == "free":
            N = np.ones(shape)
        self.arr = [F, N] + list(np.gradient(F)) + list(np.gradient(N))
        self.dim = len(shape)

    def at(self, x):
        pc = (x - self.lo).T
        return [map_coordinates(a, pc, order=1, mode="nearest") for a in self.arr]


def rhs(fld, x, k, m, disp):
    d = fld.dim
    vals = fld.at(x)
    F, N = vals[0], vals[1]
    dF = np.stack(vals[2:2 + d], 1); dN = np.stack(vals[2 + d:2 + 2 * d], 1)
    if disp == "lat":
        s, sc = np.sin(k), np.sin(k) * np.cos(k)
    else:
        s, sc = k, k
    S = (s * s).sum(1)
    H = np.sqrt(F * F * S + m * m * N * N)
    xd = (F * F / H)[:, None] * sc
    kd = -((F * S / H)[:, None] * dF + (m * m * N / H)[:, None] * dN)
    return xd, kd


def ensemble(Q, lo, shape, table, mode, m, c, w, k0, tgrid, n, disp="lat", nray=4000, seed=7, dt=0.5, Ufield=None,
             full_xy=False):
    """Mean of x.n at the times tgrid for nray rays."""
    rng = np.random.default_rng(seed)
    d = len(shape)
    x = np.asarray(c, float)[None, :] + w * rng.standard_normal((nray, d))
    k = np.asarray(k0, float)[None, :] + rng.standard_normal((nray, d)) / (2 * w)
    fld = RayField(Q, lo, shape, table, mode, Ufield)
    out = []
    t = 0.0
    for tg in tgrid:
        while t < tg - 1e-9:
            h = min(dt, tg - t)
            a1, b1 = rhs(fld, x, k, m, disp)
            a2, b2 = rhs(fld, x + 0.5 * h * a1, k + 0.5 * h * b1, m, disp)
            a3, b3 = rhs(fld, x + 0.5 * h * a2, k + 0.5 * h * b2, m, disp)
            a4, b4 = rhs(fld, x + h * a3, k + h * b3, m, disp)
            x = x + h / 6 * (a1 + 2 * a2 + 2 * a3 + a4)
            k = k + h / 6 * (b1 + 2 * b2 + 2 * b3 + b4)
            t += h
        out.append(x.mean(0).copy() if full_xy else float((x @ n).mean()))
    return np.array(out)


def D_ray(Q, lo, shape, table, mode, m, c, w, k0, tgrid, n, disp="lat", nray=4000, seed=7):
    """Field minus control with the same rays (common initial draws)."""
    a = ensemble(Q, lo, shape, table, mode, m, c, w, k0, tgrid, n, disp, nray, seed)
    b = ensemble(Q, lo, shape, table, "free", m, c, w, k0, tgrid, n, disp, nray, seed)
    return a - b

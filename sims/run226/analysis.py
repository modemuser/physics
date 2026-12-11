"""Run 226a read-outs shared by the mean solver and the walker MC (Monte Carlo)."""
from __future__ import annotations

import numpy as np


def to_full(geo, f, fill=0.0):
    full = np.full(geo.n ** 3, fill, float)
    full[geo.idx] = f
    return full


def loop_circulation(geo, jx, jy, s, z=0):
    """Counter-clockwise circulation of a bond current around the square |x|,|y| = s in layer z.
    jx, jy: world-ordered currents on bonds (x -> x+1), (y -> y+1)."""
    c, n = geo.c, geo.n
    JX = to_full(geo, jx).reshape(n, n, n)
    JY = to_full(geo, jy).reshape(n, n, n)
    zz = c + z
    tot = 0.0
    for x in range(-s, s):
        tot += JX[c + x, c - s, zz]      # bottom, +x
        tot -= JX[c + x, c + s, zz]      # top, -x
    for y in range(-s, s):
        tot += JY[c + s, c + y, zz]      # right, +y
        tot -= JY[c - s, c + y, zz]      # left, -y
    return tot


def max_plaquette_curl(geo, jx, jy, rmin):
    """Largest |circulation| of the current around single xy plaquettes whose 4 cells all lie outside r >= rmin."""
    n = geo.n
    JX = to_full(geo, jx).reshape(n, n, n)
    JY = to_full(geo, jy).reshape(n, n, n)
    curl = JX[:-1, :-1, :] + JY[1:, :-1, :] - JX[:-1, 1:, :] - JY[:-1, :-1, :]
    r = geo.r.reshape(n, n, n)
    rr = np.minimum.reduce([r[:-1, :-1], r[1:, :-1], r[:-1, 1:], r[1:, 1:]])
    ins = geo.inside.reshape(n, n, n)
    ok = (rr >= rmin) & ins[:-1, :-1] & ins[1:, 1:] & ins[1:, :-1] & ins[:-1, 1:]
    return float(np.abs(curl[ok]).max()) if ok.any() else 0.0


def shells(geo, f, mask=None, rmax=None):
    """Mean of f over integer-radius shells (round(r)) of world cells outside matter."""
    r = geo.r[geo.idx]
    ok = ~geo.matter[geo.idx]
    if mask is not None:
        ok &= mask
    R = np.rint(r).astype(int)
    m = R.max() + 1
    cnt = np.bincount(R[ok], minlength=m)
    s = np.bincount(R[ok], weights=f[ok], minlength=m)
    rs = np.bincount(R[ok], weights=r[ok], minlength=m)
    good = cnt > 0
    return rs[good] / cnt[good], s[good] / cnt[good], cnt[good]


def fit_mass(geo, U, rlo, rhi):
    """Fit U = M (1/r - 1/Rb) on cells with rlo <= r <= rhi (least squares in M, M/Rb)."""
    r = geo.r[geo.idx]
    ok = (~geo.matter[geo.idx]) & (r >= rlo) & (r <= rhi)
    A = np.stack([1 / r[ok], -np.ones(ok.sum())], axis=1)
    (M, MRb), *_ = np.linalg.lstsq(A, U[ok], rcond=None)
    resid = U[ok] - A @ np.array([M, MRb])
    return dict(M=float(M), Rb=float(M / MRb), rms=float(np.sqrt(np.mean(resid ** 2))))


def fit_spin(geo, Wtx, Wty, rlo, rhi):
    """W_phi(x) = W . phi_hat. Dipole in a Dirichlet ball: W_phi = (J/2) sin(theta) (1/r^2 - r/Rb^3).
    Fit J and J/Rb^3 linearly on cells off the axis."""
    X, Y = geo.X[geo.idx], geo.Y[geo.idx]
    r = geo.r[geo.idx]
    rc = np.hypot(X, Y)
    ok = (~geo.matter[geo.idx]) & (r >= rlo) & (r <= rhi) & (rc > 0.5)
    Wphi = (-Y * Wtx + X * Wty) / np.where(rc > 0, rc, 1)
    sin = rc / r
    A = np.stack([sin * 0.5 / r ** 2, -sin * 0.5 * r], axis=1)[ok]
    (J, JR3), *_ = np.linalg.lstsq(A, Wphi[ok], rcond=None)
    resid = Wphi[ok] - A @ np.array([J, JR3])
    Rb = (J / JR3) ** (1 / 3) if JR3 > 0 else float('nan')
    return dict(J=float(J), Rb=float(Rb), rms=float(np.sqrt(np.mean(resid ** 2))))


def equatorial_drag(geo, Wtx, Wty, Rb_fit=None):
    """Equatorial (z=0) dragging rate from the linear read-out g_0i = -4 W_i:
    omega = -g_tphi / g_phiphi = 4 W.(z x x) / rho^2, averaged over rings of integer radius."""
    X, Y, Z = geo.X[geo.idx], geo.Y[geo.idx], geo.Z[geo.idx]
    rc = np.hypot(X, Y)
    ok = (Z == 0) & (rc > 0) & (~geo.matter[geo.idx])
    om = 4 * (-Y * Wtx + X * Wty) / np.where(rc > 0, rc ** 2, 1)
    Rr = np.rint(rc).astype(int)
    m = Rr.max() + 1
    cnt = np.bincount(Rr[ok], minlength=m)
    s = np.bincount(Rr[ok], weights=om[ok], minlength=m)
    s2 = np.bincount(Rr[ok], weights=om[ok] ** 2, minlength=m)
    rr = np.bincount(Rr[ok], weights=rc[ok], minlength=m)
    g = cnt > 0
    return rr[g] / cnt[g], s[g] / cnt[g], cnt[g]


def source_moments(geo, conv, Omega):
    """M_s = sum conv (the U source), J_s = Omega sum conv * rho_cyl^2 (rigid rotation): J/M = Omega <rho^2>_s."""
    X, Y = geo.X[geo.idx], geo.Y[geo.idx]
    w = conv * geo.matter[geo.idx]
    return dict(sum=float(w.sum()), rho2=float((w * (X ** 2 + Y ** 2)).sum() / w.sum()),
                J_over_M=float(Omega * (w * (X ** 2 + Y ** 2)).sum() / w.sum()))

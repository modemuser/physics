"""Run 981 engine: the lazy-kernel wave with real matter cells.

Ticks tau on a periodic N^3 box of the lazy lattice, far-field value lambda = 1. Matter: conversion chance k(x, t).
    tau(t+1) = 2 tau(t) - tau(t-1) + 4 [ (1 - k) avgL tau(t) - tau(t) ]
Its fixed points are exactly the paper's steady states  tau = (1 - k) avgL tau  (Lean: LazySteady.ticks).
Heat follows from tau + eta = 2 (the total obeys the source-free wave and starts uniform), so U = 2 - 2 tau.
Source strength of a cell (the paper's Q_s): Q_s = 2 k_s avgL tau(s).  Start: tau = 1 everywhere, no matter;
k is switched on with a sin^2 ramp.  Stop before any front wraps.
"""
import time, os
import numpy as np
from scipy.ndimage import convolve1d

W3 = np.array([0.25, 0.5, 0.25])

def avgL(a):
    for ax in range(3):
        a = convolve1d(a, W3, axis=ax, mode="wrap")
    return a

def ramp(t, t_ramp):
    return 1.0 if t >= t_ramp else float(np.sin(0.5 * np.pi * t / t_ramp) ** 2)

def blob(center, sigma, K, N, cut=4.0):
    """Gaussian matter of total conversion K around a (possibly non-integer) centre: (index arrays, k values)."""
    if sigma <= 0:
        c = tuple(int(round(x)) % N for x in center)
        return (np.array([c[0]]), np.array([c[1]]), np.array([c[2]])), np.array([K])
    h = int(np.ceil(cut * sigma))
    base = [int(np.floor(x)) for x in center]
    ax = [np.arange(b - h, b + h + 2) for b in base]
    g = [np.exp(-0.5 * ((a - x) / sigma) ** 2) for a, x in zip(ax, center)]
    w = g[0][:, None, None] * g[1][None, :, None] * g[2][None, None, :]
    w *= K / w.sum()
    I, J, L = np.meshgrid(ax[0] % N, ax[1] % N, ax[2] % N, indexing="ij")
    return (I.ravel(), J.ravel(), L.ravel()), w.ravel()

def run(N, T, t_ramp, matter, tag, here, every=None, on_read=None):
    """matter(t) -> list of (idx, kvals). Returns (tau, last_Q list, seconds, per-step)."""
    tau = np.ones((N, N, N)); old = tau.copy()
    t0 = time.time(); Q = []
    every = every or max(1, T // 8)
    for n in range(T):
        A = avgL(tau)
        new = 2 * tau - old + 4 * (A - tau)
        a = ramp(n, t_ramp); Q = []
        for idx, kv in matter(n):
            new[idx] -= 4 * a * kv * A[idx]
            Q.append(float((2 * a * kv * A[idx]).sum()))
        old, tau = tau, new
        if n == 4:
            print(f"[{tag}] {(time.time() - t0) / 5:.3f} s per tick over the first 5; {T} ticks", flush=True)
        if (n + 1) % every == 0 or n + 1 == T:
            sps = (time.time() - t0) / (n + 1)
            extra = on_read(tau, Q, n + 1) if on_read else ""
            with open(os.path.join(here, f"dashboard_{tag}.html"), "w") as fh:
                fh.write(f"<meta http-equiv='refresh' content='5'><body style='font-family:sans-serif;max-width:700px;margin:2em auto'>"
                         f"<h3>Run 981/982 &middot; {tag}</h3><p>tick {n + 1} / {T} &middot; {sps:.3f} s per tick &middot; about {sps * (T - n - 1):.0f} s left</p>"
                         f"<p>source strengths Q: {', '.join(f'{q:.5f}' for q in Q)}</p><pre>{extra}</pre></body>")
    return tau, Q, time.time() - t0

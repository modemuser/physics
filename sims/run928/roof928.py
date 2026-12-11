"""Run 928 roof: batched generalised Euler tops on so(n) and compact E8, read through NAND walls.

World (same as run 905): dM/dt = [M, I^-1 M], I diagonal in an orthonormal basis, I_a ~ U[1, 2].
Start: M uniform on the unit sphere |M| = 1. This law is invariant under the flow (textbook: the
Lie-Poisson field is divergence-free and |M| is conserved), so burn-in changes nothing; we burn in anyway.

Readouts (one bit per wall per snapshot, heat = 1):
  sign_*  : NAND(M_a > 0, M_b > 0) for a fixed set of disjoint component pairs (a, b).
            'generic'  = a random perfect matching of the components (seeded).
            'sameroot' = E8 only: X_alpha with Y_alpha (120 walls) + Cartan Z pairs (4 walls).
  share   : run 905's coin, heat_a = 1 when s_a = M_a^2/|M|^2 is in the top theta = 3/4 of its law.
            On the sphere s_a ~ Beta(1/2, (D-1)/2) exactly, so the threshold is the exact 1/4 quantile.

Per job (algebra, inertia seed, R replicas) the worker integrates all R replicas at once and saves
per replica and wall: lag sums of (h_t - 3/4)(h_{t+k} - 3/4) over time origins, the same on a
replica-shuffled partner (r -> r+1 mod R), the time average of h, the equal-time cross-wall sum, and the
conserved values. Snapshot bits are also saved (packed) for post-hoc work.
"""
import json
import os
import time

import numpy as np
from scipy.stats import beta as beta_dist

import ctypes

import lie905
import world905

_LIB = ctypes.CDLL(os.path.join(os.path.dirname(os.path.abspath(__file__)), "libtop928.so"))
_P = ctypes.POINTER
_LIB.rk4_run.argtypes = [ctypes.c_int, ctypes.c_int, _P(ctypes.c_int), _P(ctypes.c_int), _P(ctypes.c_int),
                         _P(ctypes.c_double), _P(ctypes.c_double), ctypes.c_int, ctypes.c_double, ctypes.c_int]


class CTop:
    """Same equations as world905.Top (halved form), advanced in C."""

    def __init__(self, top):
        self.top = top
        self.D = top.n
        self.a = np.ascontiguousarray(top.a, dtype=np.int32)
        self.b = np.ascontiguousarray(top.b, dtype=np.int32)
        self.c = np.ascontiguousarray(top.c, dtype=np.int32)
        self.g = np.ascontiguousarray(top.g, dtype=np.float64)

    def advance(self, M, dt, nsteps):
        """In place on a C-contiguous float64 (R, D) array."""
        assert M.flags["C_CONTIGUOUS"] and M.dtype == np.float64
        ip = lambda x: x.ctypes.data_as(_P(ctypes.c_int))
        _LIB.rk4_run(self.D, len(self.g), ip(self.a), ip(self.b), ip(self.c),
                     self.g.ctypes.data_as(_P(ctypes.c_double)), M.ctypes.data_as(_P(ctypes.c_double)),
                     M.shape[0], dt, nsteps)
        return M

HERE = os.path.dirname(os.path.abspath(__file__))
THETA = 0.75
LAGS_SNAP = [1, 2, 3, 4, 6, 8, 11, 16, 23, 32, 45, 64, 91, 128, 181, 256, 362, 512, 724, 1024, 1448, 2048,
             2896, 4096]


# ----------------------------------------------------------------------------- algebras
_ALG = {}


def algebra(name):
    if name in _ALG:
        return _ALG[name]
    if name == "e8":
        z = np.load(os.path.join(HERE, "results", "e8_compact.npz"))
        alg = dict(a=z["a"], b=z["b"], c=z["c"], f=z["f"], n=248, labels=[str(s) for s in z["labels"]],
                   roots=z["roots"])
    elif name.startswith("so"):
        m = int(name[2:])
        alg = lie905.build_so(m, checks=False)
        alg["labels"] = [f"L{i}{j}" for i in range(m) for j in range(i + 1, m)]
    else:
        raise ValueError(name)
    _ALG[name] = alg
    return alg


def pairings(name, D):
    """Disjoint component pairs for the sign readouts. Returns dict name -> (W, 2) int array."""
    rng = np.random.default_rng(928)
    perm = rng.permutation(D)
    out = {"generic": perm.reshape(-1, 2)}
    if name == "e8":
        # labels: X0..X119, Y0..Y119, Z0..Z7 in that order (run 905 compact basis)
        xy = np.array([[i, 120 + i] for i in range(120)])
        zz = np.array([[240 + 2 * k, 241 + 2 * k] for k in range(4)])
        out["sameroot"] = np.vstack([xy, zz])
    return out


def share_threshold(D, theta=THETA):
    """heat when s > q with P(s > q) = theta, s ~ Beta(1/2, (D-1)/2)."""
    return float(beta_dist.ppf(1 - theta, 0.5, (D - 1) / 2))


def readouts(M, pairs, q):
    """M: (R, D) -> dict of uint8 (R, W)."""
    pos = M > 0
    out = {}
    for k, p in pairs.items():
        out["sign_" + k] = (~(pos[:, p[:, 0]] & pos[:, p[:, 1]])).astype(np.uint8)
    s = M * M / np.sum(M * M, axis=1, keepdims=True)
    out["share"] = (s > q).astype(np.uint8)
    return out


def inertia(D, seed):
    return np.random.default_rng(10_000 + seed).uniform(1.0, 2.0, D)


def start(R, D, seed):
    M = np.random.default_rng(20_000 + seed).standard_normal((R, D))
    return M / np.linalg.norm(M, axis=1, keepdims=True)


# ----------------------------------------------------------------------------- statistics
def lag_sums(H, lags):
    """H: (T, R, W) uint8. Returns csum (R, nk, W), null (R, nk, W), nori (nk,).
    csum = sum_t x_t x_{t+d} per replica and wall, x = h - 3/4; null pairs replica r with r+1."""
    T, R, W = H.shape
    X = H.astype(np.float32) - np.float32(THETA)
    Xn = np.roll(X, -1, axis=1)
    nk = len(lags)
    cs = np.zeros((R, nk, W)); nu = np.zeros((R, nk, W)); no = np.zeros(nk, dtype=np.int64)
    for i, d in enumerate(lags):
        if d >= T:
            continue
        cs[:, i] = np.einsum("trw,trw->rw", X[:-d], X[d:], dtype=np.float64)
        nu[:, i] = np.einsum("trw,trw->rw", X[:-d], Xn[d:], dtype=np.float64)
        no[i] = T - d
    return cs, nu, no


def equal_time(H):
    """Per replica: sum_t sum_{a != b} x_a x_b, sum_t sum_a x_a^2, sum_t sum_a h_a."""
    X = H.astype(np.float64) - THETA
    K = X.sum(axis=2)                       # (T, R)
    sq = (X * X).sum(axis=2)
    return (K * K - sq).sum(axis=0), sq.sum(axis=0), H.sum(axis=(0, 2), dtype=np.int64)


# ----------------------------------------------------------------------------- job
def run_job(spec, outdir, progress_path=None):
    """spec: id, alg, seed (inertia), rep_seed, R, dt, ds, T, burn, lags (in snapshots)."""
    alg = algebra(spec["alg"])
    D = alg["n"]
    I = inertia(D, spec["seed"])
    top = world905.Top(alg["a"], alg["b"], alg["c"], alg["f"], D, I)
    M = start(spec["R"], D, spec["rep_seed"])
    pairs = pairings(spec["alg"], D)
    q = share_threshold(D)
    dt, ds = spec["dt"], spec["ds"]
    k = int(round(ds / dt)); assert abs(k * dt - ds) < 1e-9
    nburn = int(round(spec["burn"] / dt))
    nsnap = int(round(spec["T"] / ds))
    E0, N0 = top.energy(M), np.sum(M * M, axis=1)
    t0 = time.time()

    def prog(done, total, phase):
        if progress_path:
            el = time.time() - t0
            json.dump({"id": spec["id"], "done": done, "total": total, "elapsed": el, "phase": phase,
                       "eta": el / max(done, 1) * (total - done), "status": "running"},
                      open(progress_path, "w"))

    total = nburn + nsnap * k
    ct = CTop(top)
    M = np.ascontiguousarray(M)
    for i in range(0, nburn, 500):
        ct.advance(M, dt, min(500, nburn - i))
        prog(i, total, "burn")
    # equal-time statistics at the end of burn-in also double as a stationarity check (t = burn)
    names = list(readouts(M, pairs, q).keys())
    Hs = {n: np.empty((nsnap, spec["R"], readouts(M[:1], pairs, q)[n].shape[1]), np.uint8) for n in names}
    for s in range(nsnap):
        ro = readouts(M, pairs, q)
        for n in names:
            Hs[n][s] = ro[n]
        ct.advance(M, dt, k)
        if s % 200 == 0:
            prog(nburn + s * k, total, "run")
    integ = time.time() - t0
    E1, N1 = top.energy(M), np.sum(M * M, axis=1)
    lags = [d for d in spec["lags"] if d < nsnap]
    out = dict(spec=json.dumps(spec), D=D, inertia=I, E0=E0, N0=N0, E1=E1, N1=N1, q=q,
               lags=np.array(lags), ds=ds, integ_seconds=integ, M_end=M)
    for n in names:
        cs, nu, no = lag_sums(Hs[n], lags)
        et, sq, hsum = equal_time(Hs[n])
        out[n + "_cs"], out[n + "_null"], out[n + "_nori"] = cs, nu, no
        out[n + "_et"], out[n + "_sq"], out[n + "_hsum"] = et, sq, hsum
        out[n + "_gbar"] = Hs[n].mean(axis=0)                     # (R, W) time averages
        out[n + "_bits"] = np.packbits(Hs[n], axis=0)             # (ceil(T/8), R, W)
    for n, p in pairs.items():
        out["pairs_" + n] = p
    path = os.path.join(outdir, spec["id"] + ".npz")
    np.savez_compressed(path, **out)
    secs = time.time() - t0
    if progress_path:
        json.dump({"id": spec["id"], "done": total, "total": total, "elapsed": secs, "eta": 0,
                   "phase": "done", "status": "done"}, open(progress_path, "w"))
    return path, secs


def time_steps(name, R, dt=0.1, nsteps=200):
    alg = algebra(name)
    D = alg["n"]
    top = world905.Top(alg["a"], alg["b"], alg["c"], alg["f"], D, inertia(D, 1))
    M = start(R, D, 1)
    ct = CTop(top)
    ct.advance(M, dt, 20)
    t = time.time()
    ct.advance(M, dt, nsteps)
    return (time.time() - t) / nsteps


def check_c_kernel(name, R=3, nsteps=50, dt=0.1):
    """Max abs difference between the C kernel and world905.Top.step after nsteps."""
    alg = algebra(name)
    D = alg["n"]
    top = world905.Top(alg["a"], alg["b"], alg["c"], alg["f"], D, inertia(D, 1))
    M = start(R, D, 1)
    Mp = M.copy()
    for _ in range(nsteps):
        Mp = top.step(Mp, dt)
    CTop(top).advance(M, dt, nsteps)
    return float(np.abs(M - Mp).max())

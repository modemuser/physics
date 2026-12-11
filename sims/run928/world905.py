"""Run 905 world: generalised Euler top dM/dt = [M, Omega], Omega = I^-1 M, on a compact Lie algebra.

With [X_a, X_b] = f_abc X_c and f totally antisymmetric in an orthonormal basis:
  dM_c/dt = sum_ab f_abc M_a Omega_b = sum_{a<b} f_abc M_a M_b (1/I_b - 1/I_a).
Conserved: |M|^2 (antisymmetry in a,c), energy E = 1/2 sum M_a^2 / I_a (antisymmetry in b,c), Casimirs.
Integrator: classical RK4, fixed dt (checked against dt/2 and by the drift of |M|^2 and E).
"""
import time

import numpy as np
import scipy.sparse as sp


class Top:
    def __init__(self, a, b, c, f, n, inertia):
        self.n = n
        self.I = np.asarray(inertia, float)
        w = 1.0 / self.I
        keep = a < b
        self.a, self.b, self.c = a[keep], b[keep], c[keep]
        self.g = f[keep] * (w[self.b] - w[self.a])
        # S maps entry -> output component c
        self.S = sp.csr_matrix((np.ones(len(self.c)), (self.c, np.arange(len(self.c)))),
                               shape=(n, len(self.c)))

    def rhs(self, M):
        """M shape (n,) or (B, n)."""
        if M.ndim == 1:
            return np.bincount(self.c, self.g * M[self.a] * M[self.b], minlength=self.n)
        v = self.g * M[:, self.a] * M[:, self.b]
        return np.asarray((self.S @ v.T).T)

    def step(self, M, dt):
        k1 = self.rhs(M)
        k2 = self.rhs(M + 0.5 * dt * k1)
        k3 = self.rhs(M + 0.5 * dt * k2)
        k4 = self.rhs(M + dt * k3)
        return M + dt / 6.0 * (k1 + 2 * k2 + 2 * k3 + k4)

    def energy(self, M):
        return 0.5 * np.sum(M * M / self.I, axis=-1)


def make_world(alg, seed, inertia_law="uniform12"):
    rng = np.random.default_rng(seed)
    n = alg["n"]
    if inertia_law == "uniform12":
        I = rng.uniform(1.0, 2.0, n)
    elif inertia_law == "loguniform10":
        I = np.exp(rng.uniform(np.log(0.1), np.log(10.0), n))
    else:
        raise ValueError(inertia_law)
    M0 = rng.standard_normal(n)
    M0 /= np.linalg.norm(M0)
    return Top(alg["a"], alg["b"], alg["c"], alg["f"], n, I), M0


def integrate(top, M0, dt, ds, T, burn=0.0, progress=None):
    """Snapshots every ds (multiple of dt) for t in [burn, burn+T). Returns (snaps float32, info)."""
    k = int(round(ds / dt))
    assert abs(k * dt - ds) < 1e-9 * ds, (ds, dt)
    nb = int(round(burn / dt))
    nsnap = int(round(T / ds))
    M = M0.copy()
    E0, N0 = top.energy(M), M @ M
    t0 = time.time()
    for _ in range(nb):
        M = top.step(M, dt)
    out = np.empty((nsnap, top.n), np.float32)
    drift = []
    for i in range(nsnap):
        out[i] = M
        for _ in range(k):
            M = top.step(M, dt)
        if progress and (i + 1) % max(1, nsnap // 20) == 0:
            drift.append((i + 1, float(M @ M / N0 - 1), float(top.energy(M) / E0 - 1)))
            progress(i + 1, nsnap, time.time() - t0, drift[-1])
    info = dict(norm_drift=float(M @ M / N0 - 1), energy_drift=float(top.energy(M) / E0 - 1),
                seconds=time.time() - t0, steps=nb + nsnap * k, drift_log=drift, M_end=M)
    return out, info


def lyapunov(top, M0, dt, T, renorm, d0=1e-8, seed=0):
    """Benettin twin-trajectory estimate of the largest Lyapunov exponent."""
    rng = np.random.default_rng(seed)
    u = rng.standard_normal(top.n); u /= np.linalg.norm(u)
    X = np.stack([M0, M0 + d0 * u])
    k = int(round(renorm / dt))
    nren = int(round(T / renorm))
    logs = []
    for _ in range(nren):
        for _ in range(k):
            X = top.step(X, dt)
        dvec = X[1] - X[0]
        dn = np.linalg.norm(dvec)
        logs.append(np.log(dn / d0))
        X[1] = X[0] + d0 * dvec / dn
    logs = np.array(logs)
    lam = logs.sum() / (nren * k * dt)
    # running estimate in halves for a crude convergence check
    h = nren // 2
    return dict(lam=float(lam), lam_first_half=float(logs[:h].sum() / (h * k * dt)),
                lam_second_half=float(logs[h:].sum() / ((nren - h) * k * dt)), T=T)

"""Run 975: spectrum of run 949's actual walker step (free, massless, 3D), made periodic.

Uses walk949.Walk unchanged for the gates; only adds the wrap-around links (n-1, 0) so that the box is periodic.
Questions: (1) is W + W^dagger a scalar function of k (so that a scalar field can ride on it)?
(2) where does 2 - (W + W^dagger) vanish? (3) what is the long-wavelength speed?
"""
import sys, time, json
import numpy as np
sys.path.insert(0, "<local-path>")
from walk949 import Walk


class PeriodicWalk(Walk):
    def __init__(self, shape, eps):
        super().__init__(lo=[0] * len(shape), shape=shape, Q=0.0, mode="free", m=0.0, eps=eps)
        layers = []
        for (ax, sa, sb, rate) in self.layers:
            layers.append((ax, sa, sb, rate))
            if sa[ax].start == 1:                       # odd layer: add the wrap link (n-1, 0)
                n = self.shape[ax]
                wa = list(sa); wb = list(sb)
                wa[ax] = slice(n - 1, n); wb[ax] = slice(0, 1)
                shp = list(self.shape); shp[ax] = 1
                layers.append((ax, tuple(wa), tuple(wb), np.ones(shp)))
        self.layers = layers
        h = 0.5 * eps
        self.cs = [(np.cos(0.5 * h * l[3]), np.sin(0.5 * h * l[3])) for l in self.layers]


def step_matrix(shape, eps):
    w = PeriodicWalk(shape, eps)
    n = 4 * int(np.prod(shape))
    W = np.zeros((n, n), complex)
    for j in range(n):
        psi = np.zeros(n, complex); psi[j] = 1
        w.psi = psi.reshape((4,) + tuple(shape))
        w.step(1)
        W[:, j] = w.psi.ravel()
    return W


out = {}
for eps in (0.25, 0.05):
    t0 = time.time()
    L = 6
    W = step_matrix((L, L, L), eps)
    unit = np.abs(W.conj().T @ W - np.eye(len(W))).max()
    th = np.sort(np.abs(np.angle(np.linalg.eigvals(W))))
    ks = 2 * np.pi * np.arange(L) / L
    E = np.sqrt(sum(np.sin(k) ** 2 for k in np.meshgrid(ks, ks, ks, indexing="ij"))).ravel()
    pred = np.sort(np.repeat(E, 4)) * eps               # +-E, each twice
    nzero = int((th < 1e-9).sum())
    out[f"eps{eps}"] = dict(unitarity=float(unit), max_dev_theta=float(np.abs(th - pred).max()),
                            rel_dev=float(np.abs(th - pred).max() / pred.max()), zero_modes=nzero,
                            seconds=time.time() - t0)
    # scalar test: is W + W^dagger = 2 cos(eps E) on every Bloch sector? compare spectra of (W+W^dagger)/2
    c = np.sort(np.linalg.eigvalsh((W + W.conj().T) / 2))
    out[f"eps{eps}"]["cos_dev"] = float(np.abs(c - np.sort(np.cos(pred))).max())
    print(eps, out[f"eps{eps}"], flush=True)

# long-wavelength speed along the axis: box (64, 2, 2), smallest nonzero k
for eps in (0.25, 0.05):
    L = 64
    W = step_matrix((L, 2, 2), eps)
    th = np.sort(np.abs(np.angle(np.linalg.eigvals(W))))
    k = 2 * np.pi / L
    pos = th[th > 1e-9]
    out[f"speed_eps{eps}"] = dict(k=k, theta_min=float(pos[0]), speed=float(pos[0] / (eps * k)),
                                  naive=float(np.sin(k) / k))
    print("speed", eps, out[f"speed_eps{eps}"], flush=True)
json.dump(out, open("spec975.json", "w"), indent=1)

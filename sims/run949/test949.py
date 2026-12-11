"""Engine checks (code tests, not results): unitarity, free speed, rest packet, 2D vs 3D gates, hermiticity."""
import time
import numpy as np
from walk949 import Walk, apply_alpha, apply_beta


def anticomm():
    for dim, nc in ((2, 2), (3, 4)):
        mats = []
        for ax in range(dim):
            M = np.zeros((nc, nc), complex)
            for j in range(nc):
                e = np.zeros((nc, 1), complex); e[j] = 1
                M[:, j] = apply_alpha(dim, ax, e)[:, 0]
            mats.append(M)
        B = np.zeros((nc, nc), complex)
        for j in range(nc):
            e = np.zeros((nc, 1), complex); e[j] = 1
            B[:, j] = apply_beta(dim, e)[:, 0]
        mats.append(B)
        worst = 0
        for i, A in enumerate(mats):
            worst = max(worst, np.abs(A - A.conj().T).max(), np.abs(A @ A - np.eye(nc)).max())
            for j, C in enumerate(mats[:i]):
                worst = max(worst, np.abs(A @ C + C @ A).max())
        print(f"dim {dim}: Clifford relations max error {worst:.1e}")


def free_speed(dim=2, k0=0.5, w=8, eps=0.25, T=60, Q=1.2, mode="free", ticked=False):
    shape = (160, 64) if dim == 2 else (128, 40, 40)
    lo = (-40, -32) if dim == 2 else (-30, -20, -20)
    wk = Walk(lo, shape, Q, mode=mode, m=0.0, eps=eps, ticked=ticked)
    c = (0, 0) if dim == 2 else (0, 0, 0)
    k = (k0, 0) if dim == 2 else (k0, 0, 0)
    wk.packet(c, w, k)
    mesh = np.meshgrid(*wk.coords, indexing="ij")
    def mean_x():
        p = wk.probs(); return (p * mesh[0]).sum() / p.sum()
    x0 = mean_x(); n0 = wk.probs().sum()
    t0 = time.time()
    nst = int(T / eps)
    wk.step(nst)
    dt = time.time() - t0
    v = (mean_x() - x0) / (nst * eps)
    print(f"dim {dim} k0={k0} eps={eps} mode={mode} ticked={ticked}: v={v:.5f} (cos k0 = {np.cos(k0):.5f}), "
          f"norm drift {wk.probs().sum() - n0:+.1e}, {dt / nst * 1e3:.2f} ms/step on {np.prod(shape)} cells")


def rest(dim=2, m=1.0, w=4, eps=0.25, T=40):
    shape = (64, 64) if dim == 2 else (40, 40, 40)
    lo = tuple(-s // 2 for s in shape)
    wk = Walk(lo, shape, 1.2, mode="free", m=m, eps=eps)
    wk.packet((0,) * dim, w, (0,) * dim)
    mesh = np.meshgrid(*wk.coords, indexing="ij")
    xs = []
    for _ in range(int(T / eps)):
        p = wk.probs(); xs.append([(p * mesh[i]).sum() / p.sum() for i in range(dim)])
        wk.step()
    xs = np.array(xs)
    print(f"dim {dim} rest packet m={m}: max |<x>| drift {np.abs(xs).max():.2e} over T={T}")


if __name__ == "__main__":
    anticomm()
    for k0 in (0.3, 0.5, 0.8):
        free_speed(k0=k0)
    free_speed(k0=0.5, eps=0.1)
    free_speed(k0=0.5, mode="full")
    free_speed(k0=0.5, ticked=True)
    rest()
    free_speed(dim=3, k0=0.5)
    rest(dim=3)

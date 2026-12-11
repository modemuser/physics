"""Run 949 full run: extended source (run 934 superposition, carried to the lazy lattice by run 948).
Ball of source cells |s| <= Rs in Z^3, equal strength q per cell, total Q = pi*M.  U(x) = sum_s q G(x - s) on the
plane z = 0, with G from the exact cube table (|d_i| <= 32) and the far field (1/pi)/|d| outside it."""
import numpy as np
from green949 import load_cube

CL = 1 / np.pi


def ball(Rs):
    r = np.arange(-int(Rs), int(Rs) + 1)
    S = np.stack(np.meshgrid(r, r, r, indexing="ij"), -1).reshape(-1, 3)
    return S[(S ** 2).sum(1) <= Rs * Rs]


def U_ext(M, Rs, coords, chunk=64):
    cube = load_cube()
    R = cube.shape[0] - 1
    S = ball(Rs)
    q = np.pi * M / len(S)
    X, Y = np.meshgrid(coords[0], coords[1], indexing="ij")
    P = np.stack([X.ravel(), Y.ravel()], 1)
    U = np.zeros(len(P))
    for j in range(0, len(S), chunk):
        s = S[j:j + chunk]
        d = np.abs(np.stack([P[:, None, 0] - s[None, :, 0], P[:, None, 1] - s[None, :, 1],
                             np.broadcast_to(-s[None, :, 2], (len(P), len(s)))], -1))
        inside = (d <= R).all(-1)
        g = np.empty(inside.shape)
        dd = d[inside]
        g[inside] = cube[dd[:, 0], dd[:, 1], dd[:, 2]]
        r = np.sqrt((d[~inside].astype(float) ** 2).sum(-1))
        g[~inside] = CL / r
        U += q * g.sum(1)
    return U.reshape(X.shape), len(S)


if __name__ == "__main__":
    import time
    t0 = time.time()
    c = [np.arange(-130, 131), np.arange(-130, 131)]
    U, ns = U_ext(2.0, 6, c)
    print(f"{ns} source cells, {time.time() - t0:.1f}s; U(0) = {U[130,130]:.3f}; U*r/M at r=20,60,120 (axis):",
          [round(U[130 + r, 130] * r / 2.0, 5) for r in (20, 60, 120)])

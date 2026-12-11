"""Run 928 box: the run-916 Critters box read through a disjoint tiling of H walls.

Walls: cells (i, 2j) and (i, 2j+1), i = 0..L-1, j = 0..L/2-1 -> L^2/2 disjoint walls, heat = NAND.
Uniform random start (stationary, the rule is a bijection). Reads at origins t0 and t0 + 1 (both parities),
then at t0 + j + k for every lag k. Saved per word (64 replicas): s11, sA, sB, n for each (origin, lag);
the same with the late read taken from the next word (replica-shuffled null); equal-time cross-wall sums per
replica; the conserved alternating-frame particle number N per replica.
"""
import json
import os
import time

import numpy as np

import ca916

LAGS = [1, 2, 3, 4, 5, 6, 7, 8, 11, 12, 16, 17, 23, 24, 32, 33, 45, 46, 64, 65, 90, 91, 128, 129, 181, 182,
        256, 257, 362, 363, 512, 513, 724, 725, 1024, 1025, 1448, 1449, 2048, 2049, 2896, 2897, 4096, 4097]


def walls(S):
    """(L, L, W) -> (L, L/2, W) NAND of (i, 2j), (i, 2j+1)."""
    return ~(S[:, 0::2] & S[:, 1::2])


def per_replica_counts(X):
    """X: (..., W) uint64 bit-sliced -> (64 W,) number of set bits per replica."""
    W = X.shape[-1]
    b = np.unpackbits(X.reshape(-1, W).view(np.uint8).reshape(-1, W, 8)[..., ::-1], axis=2, bitorder="big")
    # b: (cells, W, 64) with bit r of word w at [:, w, 63 - r]; reorder so that index = 64 w + r
    b = b[:, :, ::-1]
    return b.sum(axis=0, dtype=np.int64).reshape(W * 64)


def equal_time(h):
    """Per replica: sum_{a != b} x_a x_b with x = h - 3/4 (h: (L, L/2, W)); and K = sum h."""
    nW = h.shape[0] * h.shape[1]
    K = per_replica_counts(h).astype(np.float64)
    X = K - 0.75 * nW
    sq = K * 0.0625 + (nW - K) * 0.5625       # sum_a x_a^2 per replica
    return X * X - sq, K


def run_job(spec, outdir, progress_path=None):
    L, W, seed, t0 = spec["L"], spec["W"], spec["seed"], spec["t0"]
    lags = spec.get("lags", LAGS)
    rng = np.random.default_rng(seed)
    S = ca916.random_state(L, W, rng)
    nk = len(lags)
    st = np.zeros((2, nk, 4, W), dtype=np.int64)       # s11, sA, sB, n
    nu = np.zeros((2, nk, 4, W), dtype=np.int64)
    snap, eq, Ncons = {}, {}, None
    want = {}
    for j in (0, 1):
        for ik, k in enumerate(lags):
            want.setdefault(t0 + j + k, []).append((j, ik))
    T = t0 + 1 + max(lags)
    nw = L * L // 2
    tstart = time.time()
    for t in range(T + 1):
        if t in (t0, t0 + 1):
            j = t - t0
            snap[j] = walls(S)
            eq[j] = equal_time(snap[j])
            if j == 0:
                Y = S if t % 2 == 0 else ~S
                Ncons = per_replica_counts(Y)
        if t in want:
            hB = walls(S)
            hBn = np.roll(hB, 1, axis=2)
            for (j, ik) in want[t]:
                A = snap[j]
                pa = np.bitwise_count(A).sum(axis=(0, 1))
                st[j, ik] = [np.bitwise_count(A & hB).sum(axis=(0, 1)), pa,
                             np.bitwise_count(hB).sum(axis=(0, 1)), np.full(W, nw * 64)]
                nu[j, ik] = [np.bitwise_count(A & hBn).sum(axis=(0, 1)), pa,
                             np.bitwise_count(hBn).sum(axis=(0, 1)), np.full(W, nw * 64)]
        if t < T:
            S = ca916.step(S, ca916.critters, t % 2)
        if progress_path and (t % 100 == 0 or t == T):
            el = time.time() - tstart
            json.dump({"id": spec["id"], "done": t, "total": T, "elapsed": el,
                       "eta": el / max(t, 1) * (T - t), "status": "running" if t < T else "done"},
                      open(progress_path, "w"))
    path = os.path.join(outdir, spec["id"] + ".npz")
    np.savez_compressed(path, st=st, null=nu, lags=np.array(lags), eq0=eq[0][0], K0=eq[0][1], eq1=eq[1][0],
                        K1=eq[1][1], N=Ncons, nwalls=nw, ncells=L * L, spec=json.dumps(spec),
                        elapsed=time.time() - tstart)
    return path, time.time() - tstart


def self_check():
    """per_replica_counts against a slow bit loop; conserved N check."""
    rng = np.random.default_rng(3)
    S = ca916.random_state(4, 2, rng)
    fast = per_replica_counts(S)
    slow = np.array([sum((int(S[i, j, w]) >> r) & 1 for i in range(4) for j in range(4))
                     for w in range(2) for r in range(64)])
    assert np.array_equal(fast, slow)
    N0 = per_replica_counts(S)
    for t in range(6):
        S = ca916.step(S, ca916.critters, t % 2)
        Y = S if (t + 1) % 2 == 0 else ~S
        assert np.array_equal(per_replica_counts(Y), N0)
    return True


if __name__ == "__main__":
    print(ca916.self_check(), self_check())

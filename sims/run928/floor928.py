"""Run 928: predict the long-lag floor from the conserved quantities (no dynamics).

Law of total covariance (textbook): if the dynamics mixes within each level set of the conserved values C,
the same-wall covariance c(t) -> Var g(C), g(C) = P(heat | C). Both starts are stationary (sphere for the
roof, uniform cells for the box), so g can be estimated from equal-time samples of the start law.

Estimator: regress h_a on a quadratic polynomial in the standardised conserved values on one half of the
samples, predict on the other half, floor = mean over walls of Cov(prediction, h_a) there; two folds averaged.
Error: standard error of the per-sample terms. Box: the same with C = N, plus run 924's exact formula.
"""
import itertools
import json
import os
import sys
import time

import numpy as np
import scipy.sparse as sp

import roof928
import ca916
import box928

RES = os.path.join(roof928.HERE, "results")


def pfaffian(A):
    """Batched Pfaffian of real antisymmetric (N, m, m), m even (Parlett-Reid elimination with pivoting)."""
    A = A.copy()
    N, m, _ = A.shape
    pf = np.ones(N)
    ar = np.arange(N)
    for k in range(0, m - 1, 2):
        kp = k + 1 + np.argmax(np.abs(A[:, k + 1:, k]), axis=1)
        sw = kp != k + 1
        if sw.any():
            i = ar[sw]; p = kp[sw]
            r1 = A[i, k + 1, :].copy(); A[i, k + 1, :] = A[i, p, :]; A[i, p, :] = r1
            c1 = A[i, :, k + 1].copy(); A[i, :, k + 1] = A[i, :, p]; A[i, :, p] = c1
            pf[sw] *= -1
        piv = A[:, k, k + 1]
        pf *= piv
        if k + 2 < m:
            safe = np.where(piv == 0, 1.0, piv)
            tau = A[:, k, k + 2:] / safe[:, None]
            v = A[:, k + 2:, k + 1]
            A[:, k + 2:, k + 2:] += tau[:, :, None] * v[:, None, :] - v[:, :, None] * tau[:, None, :]
    return pf


def check_pfaffian():
    rng = np.random.default_rng(0)
    X = rng.standard_normal((50, 8, 8)); A = X - X.transpose(0, 2, 1)
    pf = pfaffian(A)
    err = np.abs(pf ** 2 - np.linalg.det(A)).max() / np.abs(np.linalg.det(A)).max()
    B = np.zeros((1, 4, 4)); B[0, 0, 1], B[0, 2, 3] = 2.0, 3.0; B -= B.transpose(0, 2, 1)
    return float(err), float(pfaffian(B)[0])          # expect ~1e-15, 6.0


def so_features(M, m):
    idx = list(itertools.combinations(range(m), 2))
    N = M.shape[0]
    A = np.zeros((N, m, m))
    for k, (i, j) in enumerate(idx):
        A[:, i, j] = M[:, k]; A[:, j, i] = -M[:, k]
    S = A @ A.transpose(0, 2, 1)                 # = -A^2, eigenvalues lambda_k^2 (twice each)
    S2 = S @ S
    f = {"p4": np.einsum("nij,nji->n", S, S), "p6": np.einsum("nij,nji->n", S2, S)}
    if m >= 16:
        f["p8"] = np.einsum("nij,nji->n", S2, S2)
    f["pf"] = pfaffian(A)
    return f


class E8Ad:
    """ad_M for compact E8 as a dense (N, 248, 248) batch via one sparse product."""

    def __init__(self):
        alg = roof928.algebra("e8")
        a, b, c, f = alg["a"], alg["b"], alg["c"], alg["f"]
        D = 248
        # (ad_M)_{c b} = sum_a M_a f_abc
        self.F = sp.csr_matrix((f, (a, c * D + b)), shape=(D, D * D))

    def casimirs(self, M):
        A = np.asarray(self.F.T @ M.T).T.reshape(-1, 248, 248)
        A2 = A @ A
        A4 = A2 @ A2
        A6 = A4 @ A2
        return {"t8": np.einsum("nij,nij->n", A4, A4), "t12": np.einsum("nij,nij->n", A6, A6),
                "t2": -np.einsum("nij,nij->n", A, A)}


def design(feats, keys):
    Z = np.stack([feats[k] for k in keys], 1)
    Z = (Z - Z.mean(0)) / Z.std(0)
    cols = [np.ones(len(Z))] + [Z[:, i] for i in range(Z.shape[1])]
    cols += [Z[:, i] * Z[:, j] for i in range(Z.shape[1]) for j in range(i, Z.shape[1])]
    return np.stack(cols, 1)


def crossfit_floor(X, H, Hpair=None):
    """X: (N, p) design; H: (N, W) bits. Returns floor estimate and its standard error.
    floor = mean over walls of Cov(ghat_a(C), h_a); with Hpair: Cov(ghat_a(C) fitted on H, h'_a) (box odd)."""
    N = len(X)
    half = N // 2
    terms = []
    for tr, te in ((slice(0, half), slice(half, N)), (slice(half, N), slice(0, half))):
        beta, *_ = np.linalg.lstsq(X[tr], H[tr].astype(float) - 0.75, rcond=None)
        G = X[te] @ beta                                          # predicted g - 3/4, (n, W)
        Y = (H if Hpair is None else Hpair)[te].astype(float) - 0.75
        Gc = G - G.mean(0)
        terms.append((Gc * (Y - Y.mean(0))).mean(1))             # per-sample term, averaged over walls
    t = np.concatenate(terms)
    return float(t.mean()), float(t.std() / np.sqrt(len(t)))


def roof_samples(alg, seed, N, chunk=20000, rng_seed=0):
    D = roof928.algebra(alg)["n"]
    I = roof928.inertia(D, seed)
    pairs = roof928.pairings(alg, D)
    q = roof928.share_threshold(D)
    rng = np.random.default_rng(50_000 + 97 * seed + rng_seed)
    Hs, F = {}, {}
    for s in range(0, N, chunk):
        n = min(chunk, N - s)
        M = rng.standard_normal((n, D)); M /= np.linalg.norm(M, axis=1, keepdims=True)
        ro = roof928.readouts(M, pairs, q)
        f = {"e": np.sum(M * M / I, axis=1)}
        if alg.startswith("so"):
            f.update(so_features(M, int(alg[2:])))
        for k, v in ro.items():
            Hs.setdefault(k, []).append(v)
        for k, v in f.items():
            F.setdefault(k, []).append(v)
    return {k: np.concatenate(v) for k, v in Hs.items()}, {k: np.concatenate(v) for k, v in F.items()}


def roof_predict(alg, seed, N, Ncas=0):
    t = time.time()
    H, F = roof_samples(alg, seed, N)
    out = {"N": N}
    sets = {"energy": ["e"]}
    if alg.startswith("so"):
        sets["energy+casimirs"] = ["e"] + [k for k in ("p4", "p6", "p8", "pf") if k in F]
        sets["casimirs"] = [k for k in ("p4", "p6", "p8", "pf") if k in F]
    for name, keys in sets.items():
        X = design(F, keys)
        for rd, Hr in H.items():
            out[f"{rd}|{name}"] = crossfit_floor(X, Hr)
    if alg == "e8" and Ncas:
        # Casimir features on a sub-sample (dense ad matrices)
        ad = E8Ad()
        D = 248
        I = roof928.inertia(D, seed)
        pairs = roof928.pairings(alg, D)
        q = roof928.share_threshold(D)
        rng = np.random.default_rng(60_000 + seed)
        Hc, Fc = {}, {}
        for s in range(0, Ncas, 500):
            M = rng.standard_normal((500, D)); M /= np.linalg.norm(M, axis=1, keepdims=True)
            for k, v in roof928.readouts(M, pairs, q).items():
                Hc.setdefault(k, []).append(v)
            f = {"e": np.sum(M * M / I, axis=1), **ad.casimirs(M)}
            for k, v in f.items():
                Fc.setdefault(k, []).append(v)
        Hc = {k: np.concatenate(v) for k, v in Hc.items()}
        Fc = {k: np.concatenate(v) for k, v in Fc.items()}
        out["t2_spread"] = float(Fc["t2"].std() / abs(Fc["t2"].mean()))      # check: Killing -> constant
        for name, keys in {"energy(sub)": ["e"], "energy+casimirs(sub)": ["e", "t8", "t12"],
                           "casimirs(sub)": ["t8", "t12"]}.items():
            X = design(Fc, keys)
            for rd, Hr in Hc.items():
                out[f"{rd}|{name}"] = crossfit_floor(X, Hr)
        out["Ncas"] = Ncas
    out["seconds"] = time.time() - t
    return out


def box_floor(L, words=1600, seed=5):
    rng = np.random.default_rng(seed)
    S = ca916.random_state(L, words, rng)
    h = box928.walls(S)
    nw = L * L // 2
    Kbar = box928.per_replica_counts(h) / nw
    N = box928.per_replica_counts(S).astype(float)
    n = L * L

    def cf(Xfit, Xuse):
        Nn = len(N); half = Nn // 2; terms = []
        for tr, te in ((slice(0, half), slice(half, Nn)), (slice(half, Nn), slice(0, half))):
            beta, *_ = np.linalg.lstsq(Xfit[tr], Kbar[tr] - 0.75, rcond=None)
            G = Xuse[te] @ beta
            terms.append((G - G.mean()) * (Kbar[te] - Kbar[te].mean()))
        t = np.concatenate(terms)
        return float(t.mean()), float(t.std() / np.sqrt(len(t)))
    # even lag: Var g(N) ~ Cov(ghat(N), h); odd lag: Cov(g(n - N), h) with g fitted on N, applied to n - N
    Zs = lambda v: np.stack([np.ones_like(v), v, v * v], 1)
    mu, sd = N.mean(), N.std()
    Xe = Zs((N - mu) / sd)
    Xo = Zs((n - N - mu) / sd)
    exact_even = (2 * n - 1) / (8 * n * (n - 1))
    exact_odd = -(2 * n - 3) / (8 * n * (n - 1))
    return {"L": L, "samples": int(len(N)), "pipeline_even": cf(Xe, Xe), "pipeline_odd": cf(Xe, Xo),
            "exact_even": exact_even, "exact_odd": exact_odd}


def main():
    which = sys.argv[1:] or ["box", "so8", "so16", "e8"]
    path = os.path.join(RES, "floorpred.json")
    out = json.load(open(path)) if os.path.exists(path) else {}
    out["pfaffian_check"] = check_pfaffian()
    if "box" in which:
        out["box"] = {str(L): box_floor(L) for L in (8, 16, 32, 64, 128)}
        print(json.dumps(out["box"]), flush=True)
    plan = {"so8": (400_000, 0), "so16": (200_000, 0), "e8": (200_000, 100_000)}
    for alg in [w for w in which if w in plan]:
        N, Nc = plan[alg]
        out[alg] = {str(s): roof_predict(alg, s, N, Nc) for s in (1, 2, 3, 4)}
        print(alg, json.dumps(out[alg]["1"]), flush=True)
        json.dump(out, open(path, "w"), indent=1)
    json.dump(out, open(path, "w"), indent=1)


if __name__ == "__main__":
    main()

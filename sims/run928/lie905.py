"""Run 905: Lie algebras from scratch, with checks.

E8: Cartan matrix -> roots -> Chevalley basis (Frenkel-Kac cocycle) -> Jacobi check
    -> Cartan involution theta, automorphism check -> compact real form,
    orthonormal basis with totally antisymmetric structure constants f_abc.
so(n): basis L_ij = E_ij - E_ji, orthonormal for P(X,Y) = -1/2 tr(XY).

Structure constants are stored sparse as arrays (a, b, c, f) with [X_a, X_b] = sum_c f_abc X_c,
listing every ordered (a, b) with a nonzero bracket.
"""
import itertools
import time

import numpy as np
import scipy.sparse as sp

TOL = 1e-12


# ----------------------------------------------------------------------------- E8 roots
def e8_cartan():
    """Bourbaki labelling: chain 1-3-4-5-6-7-8, node 2 attached to 4 (0-based below)."""
    A = 2 * np.eye(8, dtype=int)
    for i, j in [(1, 3), (3, 4), (4, 5), (5, 6), (6, 7), (7, 8), (2, 4)]:
        A[i - 1, j - 1] = A[j - 1, i - 1] = -1
    return A


def roots_from_cartan(A):
    """Positive roots (simple-root coefficients) by alpha_i-strings, built up by height."""
    r = len(A)
    simple = [tuple(int(i == k) for i in range(r)) for k in range(r)]
    pos = set(simple)
    layer = list(simple)
    while layer:
        nxt = []
        for beta in layer:
            b = np.array(beta)
            for i in range(r):
                # p = how far the string goes down from beta
                p = 0
                v = b.copy()
                while True:
                    v = v.copy(); v[i] -= 1
                    if tuple(v) in pos:
                        p += 1
                    else:
                        break
                pairing = int(b @ A[:, i])  # <beta, alpha_i^vee>
                q = p - pairing
                if q > 0:
                    new = b.copy(); new[i] += 1
                    t = tuple(int(x) for x in new)
                    if t not in pos:
                        pos.add(t); nxt.append(t)
        layer = nxt
    pos = sorted(pos, key=lambda t: (sum(t), t))
    P = np.array(pos, dtype=int)
    return np.vstack([P, -P])


# ----------------------------------------------------------------------------- generic tools
def coo_from_dict(d):
    keys = np.array(list(d.keys()), dtype=np.int64).reshape(-1, 3)
    vals = np.array(list(d.values()))
    keep = np.abs(vals) > TOL
    return keys[keep, 0], keys[keep, 1], keys[keep, 2], vals[keep]


def ad_matrices(a, b, c, f, n):
    """ad_x (sparse n x n) for each basis x: (ad_a)_{c,b} = f_abc."""
    out = []
    order = np.argsort(a, kind="stable")
    a, b, c, f = a[order], b[order], c[order], f[order]
    starts = np.searchsorted(a, np.arange(n + 1))
    for x in range(n):
        s, e = starts[x], starts[x + 1]
        out.append(sp.csr_matrix((f[s:e], (c[s:e], b[s:e])), shape=(n, n)))
    return out


def bracket(a, b, c, f, n, x, y):
    """[x, y] for coefficient vectors x, y (real or complex)."""
    return np.bincount(c, weights=None, minlength=n) * 0 + _bilinear(a, b, c, f, n, x, y)


def _bilinear(a, b, c, f, n, x, y):
    v = f * x[a] * y[b]
    if np.iscomplexobj(v):
        return np.bincount(c, v.real, minlength=n) + 1j * np.bincount(c, v.imag, minlength=n)
    return np.bincount(c, v, minlength=n)


def jacobi_exhaustive(a, b, c, f, n):
    """max over basis pairs (x, y) of |[ad_x, ad_y] - ad_[x,y]|  (== Jacobi on all basis triples)."""
    ads = ad_matrices(a, b, c, f, n)
    # F[x] = sparse row-vector of [x, y] coefficients for each y: [x,y] = sum_z F_x[y, z] z
    worst = 0.0
    order = np.lexsort((b, a))
    a2, b2, c2, f2 = a[order], b[order], c[order], f[order]
    starts = np.searchsorted(a2, np.arange(n + 1))
    for x in range(n):
        s, e = starts[x], starts[x + 1]
        for y in range(x + 1, n):
            lhs = ads[x] @ ads[y] - ads[y] @ ads[x]
            sel = b2[s:e] == y
            rhs = sp.csr_matrix((n, n))
            for z, val in zip(c2[s:e][sel], f2[s:e][sel]):
                rhs = rhs + val * ads[z]
            d = lhs - rhs
            if d.nnz:
                m = np.abs(d.data).max()
                worst = max(worst, m)
    return worst


def jacobi_random(a, b, c, f, n, trials=200, seed=0):
    rng = np.random.default_rng(seed)
    worst = 0.0
    for _ in range(trials):
        x, y, z = rng.standard_normal((3, n))
        br = lambda u, v: _bilinear(a, b, c, f, n, u, v)
        J = br(br(x, y), z) + br(br(y, z), x) + br(br(z, x), y)
        worst = max(worst, np.abs(J).max() / (np.linalg.norm(x) * np.linalg.norm(y) * np.linalg.norm(z)))
    return worst


def killing(a, b, c, f, n):
    """B_xy = tr(ad_x ad_y) = sum f_x u w f_y w u."""
    ads = ad_matrices(a, b, c, f, n)
    B = np.zeros((n, n))
    for x in range(n):
        for y in range(x, n):
            B[x, y] = B[y, x] = (ads[x].multiply(ads[y].T)).sum()
    return B


def antisym_error(a, b, c, f, n):
    """max |f_abc + f_bac| and |f_abc + f_cba| over all entries (total antisymmetry)."""
    key = lambda i, j, k: (i * n + j) * n + k
    d = dict(zip(key(a, b, c).tolist(), f.tolist()))
    worst = 0.0
    for (i, j, k, v) in zip(a, b, c, f):
        for (p, q, r) in [(j, i, k), (k, j, i), (i, k, j)]:
            worst = max(worst, abs(v + d.get(int(key(p, q, r)), 0.0)))
    return worst


# ----------------------------------------------------------------------------- E8 build
def build_e8(verbose=True, exhaustive=True):
    log = {}
    t0 = time.time()
    A = e8_cartan()
    R = roots_from_cartan(A)
    assert len(R) == 240, len(R)
    npos = 120
    log["n_roots"] = len(R)
    log["highest_root"] = R[npos - 1].tolist()
    L = np.linalg.cholesky(A.astype(float))          # simple root i = row i of L, (a_i,a_j) = A_ij
    Rv = R @ L                                      # roots in orthonormal Cartan coordinates
    norms = np.einsum("ij,ij->i", Rv, Rv)
    log["root_len2_range"] = [float(norms.min()), float(norms.max())]
    idx = {tuple(r): i for i, r in enumerate(R.tolist())}
    neg = np.array([idx[tuple((-r).tolist())] for r in R])

    # Frenkel-Kac cocycle eps(alpha, beta) = (-1)^{a^T U b}, U = upper triangle of A mod 2 + diag
    U = np.triu(np.abs(A) % 2, 1) + np.eye(8, dtype=int)
    eps = lambda x, y: -1 if (x @ U @ y) % 2 else 1
    # sanity: eps(a,b) eps(b,a) = (-1)^{(a,b)}
    G = R @ A @ R.T
    for i in range(0, 240, 7):
        for j in range(0, 240, 5):
            assert eps(R[i], R[j]) * eps(R[j], R[i]) == (-1) ** (G[i, j] % 2)

    n = 248
    H = lambda k: k            # Cartan basis H_k, k = 0..7 (orthonormal coordinates)
    E = lambda i: 8 + i        # root vector e_alpha
    d = {}
    for i in range(240):
        for k in range(8):
            if abs(Rv[i, k]) > TOL:
                d[(H(k), E(i), E(i))] = Rv[i, k]
                d[(E(i), H(k), E(i))] = -Rv[i, k]
        for j in range(240):
            if G[i, j] == -1:                      # alpha + beta is a root
                kidx = idx[tuple((R[i] + R[j]).tolist())]
                d[(E(i), E(j), E(kidx))] = eps(R[i], R[j])
            elif j == neg[i]:                       # [e_a, e_-a] = eps(a,-a) h_a
                s = eps(R[i], R[j])
                for k in range(8):
                    if abs(Rv[i, k]) > TOL:
                        d[(E(i), E(j), H(k))] = s * Rv[i, k]
    ca, cb, cc, cf = coo_from_dict(d)
    log["chevalley_nnz"] = int(len(cf))
    log["eps_alpha_minus_alpha"] = sorted({eps(R[i], R[neg[i]]) for i in range(240)})
    if verbose:
        print(f"roots {len(R)}, chevalley nnz {len(cf)}, {time.time()-t0:.1f}s", flush=True)
    log["jacobi_random_chevalley"] = jacobi_random(ca, cb, cc, cf, n)
    if exhaustive:
        t1 = time.time()
        log["jacobi_exhaustive_chevalley"] = jacobi_exhaustive(ca, cb, cc, cf, n)
        log["jacobi_exhaustive_seconds"] = time.time() - t1
    if verbose:
        print("jacobi chevalley", log.get("jacobi_exhaustive_chevalley"), log["jacobi_random_chevalley"], flush=True)

    # Cartan involution theta: e_a -> e_-a, H -> -H (signs justified in lab notes; checked here)
    T = np.zeros((n, n))
    for k in range(8):
        T[H(k), H(k)] = -1
    for i in range(240):
        T[E(neg[i]), E(i)] = 1
    worst = 0.0
    for x in range(n):            # theta[x,y] == [theta x, theta y] for all basis pairs
        ex = np.zeros(n); ex[x] = 1
        for y in range(x + 1, n):
            ey = np.zeros(n); ey[y] = 1
            lhs = T @ _bilinear(ca, cb, cc, cf, n, ex, ey)
            rhs = _bilinear(ca, cb, cc, cf, n, T @ ex, T @ ey)
            worst = max(worst, np.abs(lhs - rhs).max())
    log["theta_automorphism_err"] = worst
    log["theta_squared_is_id"] = bool(np.allclose(T @ T, np.eye(n)))
    evals = np.linalg.eigvalsh((T + T.T) / 2)
    log["theta_plus_dim"] = int((evals > 0.5).sum())
    log["theta_minus_dim"] = int((evals < -0.5).sum())

    # compact basis: X_a = (e_a + e_-a)/sqrt2, Y_a = i(e_a - e_-a)/sqrt2 (a > 0), Z_k = i H_k
    P = np.zeros((n, n), dtype=complex)
    labels = []
    col = 0
    for i in range(npos):
        P[E(i), col] = P[E(neg[i]), col] = 1 / np.sqrt(2); labels.append(("X", i)); col += 1
    for i in range(npos):
        P[E(i), col] = 1j / np.sqrt(2); P[E(neg[i]), col] = -1j / np.sqrt(2); labels.append(("Y", i)); col += 1
    for k in range(8):
        P[H(k), col] = 1j; labels.append(("Z", k)); col += 1
    Pinv = np.linalg.inv(P)
    dd = {}
    maximag = 0.0
    for x in range(n):
        for y in range(n):
            if x == y:
                continue
            v = Pinv @ _bilinear(ca, cb, cc, cf, n, P[:, x], P[:, y])
            maximag = max(maximag, np.abs(v.imag).max())
            for z in np.nonzero(np.abs(v) > TOL)[0]:
                dd[(x, y, int(z))] = v[z].real
    a, b, c, f = coo_from_dict(dd)
    log["compact_max_imag"] = maximag
    log["compact_nnz"] = int(len(f))
    log["compact_f_values"] = sorted({round(abs(v), 9) for v in f.tolist()})
    log["compact_antisym_err"] = antisym_error(a, b, c, f, n)
    log["jacobi_random_compact"] = jacobi_random(a, b, c, f, n)
    if exhaustive:
        log["jacobi_exhaustive_compact"] = jacobi_exhaustive(a, b, c, f, n)
    B = killing(a, b, c, f, n)
    log["killing_diag_range"] = [float(np.diag(B).min()), float(np.diag(B).max())]
    log["killing_offdiag_max"] = float(np.abs(B - np.diag(np.diag(B))).max())
    # k = span X (theta-fixed, 120), p = span Y, Z (128): grading check and so(16) Killing ratio
    kset = np.array([lab[0] == "X" for lab in labels])
    grade = kset.astype(int)  # 1 for k, 0 for p
    gx, gy, gz = grade[a], grade[b], grade[c]
    expect = (gx == gy).astype(int)             # [k,k]->k, [p,p]->k, [k,p]->p
    log["grading_violations"] = int((gz != expect).sum())
    sel = kset[a] & kset[b] & kset[c]
    remap = -np.ones(n, dtype=int); remap[kset] = np.arange(kset.sum())
    Bk = killing(remap[a[sel]], remap[b[sel]], remap[c[sel]], f[sel], int(kset.sum()))
    log["k_killing_diag"] = [float(np.diag(Bk).min()), float(np.diag(Bk).max())]
    log["k_over_e8_killing_ratio"] = float(np.diag(Bk).mean() / np.diag(B).mean())
    log["build_seconds"] = time.time() - t0
    return dict(a=a, b=b, c=c, f=f, n=n, labels=labels, roots=R, log=log)


# ----------------------------------------------------------------------------- so(n)
def build_so(m, checks=True):
    pairs = list(itertools.combinations(range(m), 2))
    n = len(pairs)
    X = np.zeros((n, m, m))
    for k, (i, j) in enumerate(pairs):
        X[k, i, j], X[k, j, i] = 1, -1
    # P(X,Y) = -1/2 tr(XY) is the identity on this basis, so f_xyz = P([X_x, X_y], X_z).
    # Only generators sharing exactly one index have a nonzero bracket; compute those commutators.
    pidx = {p: k for k, p in enumerate(pairs)}
    d = {}
    for x, (i, j) in enumerate(pairs):
        for y, (k, l) in enumerate(pairs):
            if x == y or len({i, j} & {k, l}) != 1:
                continue
            C = X[x] @ X[y] - X[y] @ X[x]
            p, q = np.nonzero(np.triu(C, 1))
            for pp, qq in zip(p, q):
                d[(x, y, pidx[(int(pp), int(qq))])] = C[pp, qq]   # coefficient of L_pq
    a, b, c, f = coo_from_dict(d)
    log = {"dim": n, "nnz": int(len(f))}
    if checks:
        log["antisym_err"] = antisym_error(a, b, c, f, n)
        log["jacobi_random"] = jacobi_random(a, b, c, f, n, trials=50)
        if n <= 120:
            B = killing(a, b, c, f, n)
            log["killing_diag_range"] = [float(np.diag(B).min()), float(np.diag(B).max())]
            log["killing_expected"] = -2.0 * (m - 2)
            log["killing_offdiag_max"] = float(np.abs(B - np.diag(np.diag(B))).max())
    return dict(a=a, b=b, c=c, f=f, n=n, m=m, mats=X, log=log)


if __name__ == "__main__":
    import json
    import sys
    t = time.time()
    e8 = build_e8(exhaustive="--quick" not in sys.argv)
    print(json.dumps(e8["log"], indent=1, default=float))
    np.savez("results/e8_compact.npz", a=e8["a"], b=e8["b"], c=e8["c"], f=e8["f"],
             labels=np.array([f"{s}{i}" for s, i in e8["labels"]]), roots=e8["roots"])
    json.dump(e8["log"], open("results/e8_checks.json", "w"), indent=1, default=float)
    print(f"total {time.time()-t:.1f}s")

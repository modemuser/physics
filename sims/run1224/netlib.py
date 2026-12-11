"""Shared by runs 1224 and 1225: nets, the body's rule, the field at rest and in time. Uses only links."""
import numpy as np
from scipy.spatial import cKDTree
from scipy.sparse import coo_matrix, diags
from scipy.sparse.linalg import cg
rng = np.random.default_rng(1)
def lattice(n):
    g = np.stack(np.meshgrid(*[np.arange(n)] * 3, indexing='ij'), -1).reshape(-1, 3)
    pos = np.concatenate([2 * g, 2 * g + 1]).astype(float); L = 2.0 * n
    idx = {tuple(p): i for i, p in enumerate(pos.astype(int))}
    src, dst = [], []
    for i, p in enumerate(pos.astype(int)):
        for s in [(a, b, c) for a in (1, -1) for b in (1, -1) for c in (1, -1)]:
            src.append(i); dst.append(idx[tuple((p + s) % int(L))])
    return pos, L, np.array(src), np.array(dst)
def liquid(n, k=7):
    L = float(n); pos = rng.random((n ** 3, 3)) * L
    _, nb = cKDTree(pos, boxsize=L).query(pos, k + 1)
    pairs = set()
    for i in range(len(pos)):
        for j in nb[i, 1:]:
            pairs.add((i, int(j))); pairs.add((int(j), i))
    a = np.array(sorted(pairs)); return pos, L, a[:, 0], a[:, 1]
class Net:
    def __init__(self, pos, L, src, dst, c):
        self.pos, self.L, self.src, self.dst, self.c = pos, L, src, dst, c
        P = self.P = len(pos); key = src.astype(np.int64) * P + dst
        order = np.argsort(key); self.rev = order[np.searchsorted(key[order], dst.astype(np.int64) * P + src)]
        self.q = np.bincount(dst, minlength=P).astype(float)
        self.A = coo_matrix((np.ones(len(src)), (dst, src)), shape=(P, P)).tocsr()
    def rel(self, centre):
        d = self.pos - centre; d -= self.L * np.round(d / self.L); return d
    def nearest(self, point):
        return int(np.argmin((self.rel(point) ** 2).sum(1)))
    def mean_nb(self, u): return (self.A @ u) / self.q
    def rest_field(self, s, g=1.0):
        """u - mean over neighbours of u = g*(s - its weighted mean); lowest value set to nothing."""
        c0 = (self.q * s).sum() / self.q.sum(); rhs = self.q * g * (s - c0)
        u, info = cg(diags(self.q) - self.A, rhs, rtol=1e-10, maxiter=4000)
        return u - u.min(), c0
    def packet(self, centre, w):
        d = self.rel(centre); return (np.exp(-(d ** 2).sum(1) / (4 * w * w))[self.src]).astype(complex)
    def density(self, f):
        e = np.bincount(self.dst, weights=np.abs(f) ** 2, minlength=self.P); return e / e.sum()
    def step_body(self, f, th):
        S = np.bincount(self.dst, weights=f.real, minlength=self.P) + 1j * np.bincount(self.dst, weights=f.imag, minlength=self.P)
        return (2 * np.cos(th)[self.src] / self.q[self.src]) * S[self.src] - np.exp(1j * th)[self.src] * f[self.rev]
def clock(u): return (1 - u) / (1 + u)

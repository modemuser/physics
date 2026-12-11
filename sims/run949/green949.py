"""Run 949: the lazy-lattice field (runs 942/948).

Lazy walk on Z^3: each coordinate independently -1, 0, +1 with prob 1/4, 1/2, 1/4, so
P^n(0,x) = prod_i p(n, x_i), p(n,k) = C(2n, n+k)/4^n.  G(x) = sum_n P^n(0,x);  G_lazy(x) = G_BCC(2x) (run 948).
Plane z = 0 table for |x|,|y| <= R: G[i,j] = sum_n A[i,n] A[j,n] A[0,n], n < NS exact; tail n >= NS from the
Gaussian limit p ~ (pi n)^(-1/2) exp(-k^2/n):  int_{NS-1/2}^inf (pi n)^(-3/2) exp(-r^2/n) dn = erf(r/sqrt(n0))/(pi r)
(-> 2 pi^(-3/2) / sqrt(n0) at r = 0), n0 = NS - 1/2.
U = Q*G, M = Q/pi.  Clock N(U) = (1-U/2)/(1+U/2), ruler L(U) = (1+U/2)^2.
"""
import os, sys, time
import numpy as np
from scipy.special import gammaln, erf

HERE = os.path.dirname(os.path.abspath(__file__))
RES = os.path.join(HERE, "results")
CL = 1 / np.pi


def p_lazy(ks, n):
    n = np.asarray(n, dtype=np.float64)
    out = np.zeros((len(ks), len(n)))
    for a, k in enumerate(ks):
        ok = n >= k
        m = n[ok]
        out[a, ok] = np.exp(gammaln(2 * m + 1) - gammaln(m + k + 1) - gammaln(m - k + 1) - 2 * m * np.log(2))
    return out


def tail(r, NS):
    n0 = NS - 0.5
    r = np.asarray(r, dtype=np.float64)
    out = np.full(r.shape, 2 * np.pi ** -1.5 / np.sqrt(n0))
    nz = r > 0
    out[nz] = erf(r[nz] / np.sqrt(n0)) / (np.pi * r[nz])
    return out


def build_plane(R, NS, chunk=20000):
    ks = np.arange(R + 1)
    G = np.zeros((R + 1, R + 1))
    for n0 in range(0, NS, chunk):
        n = np.arange(n0, min(NS, n0 + chunk))
        A = p_lazy(ks, n)
        G += (A * A[0]) @ A.T
    ii, jj = np.meshgrid(ks, ks, indexing="ij")
    G += tail(np.sqrt(ii ** 2 + jj ** 2), NS)
    return G


def load_plane():
    return np.load(os.path.join(RES, "Gplane949.npy"))


def load_cube():
    """3D table |x_i| <= 32 from run 935's exact BCC table: G_lazy(x) = G_BCC(2x)."""
    Gb = np.load(os.path.join(HERE, "..", "run935", "results", "G935.npy"))
    return Gb[0::2, 0::2, 0::2].copy()


def Nclock(U):
    return (1 - U / 2) / (1 + U / 2)


def Lruler(U):
    return (1 + U / 2) ** 2


def U_grid(Q, coords, table):
    """U at integer sites. coords: list of 1D integer arrays (one per axis, relative to the source).
    table: plane table (2D) or cube table (3D) indexed by |x_i|; outside it the far field (1/pi)/|x|."""
    mesh = np.meshgrid(*coords, indexing="ij")
    ax = [np.abs(c) for c in mesh]
    R = table.shape[0] - 1
    inside = np.ones(mesh[0].shape, bool)
    for a in ax:
        inside &= a <= R
    r = np.sqrt(sum(c.astype(np.float64) ** 2 for c in mesh))
    out = np.empty(mesh[0].shape)
    with np.errstate(divide="ignore"):
        out[~inside] = CL / r[~inside]
    idx = tuple(a[inside] for a in ax)
    out[inside] = table[idx]
    return Q * out


if __name__ == "__main__":
    os.makedirs(RES, exist_ok=True)
    R = int(sys.argv[1]) if len(sys.argv) > 1 else 256
    NS = int(sys.argv[2]) if len(sys.argv) > 2 else 400_000
    t0 = time.time()
    G = build_plane(R, NS)
    print(f"plane R={R} NS={NS} built in {time.time() - t0:.1f}s")
    Gb = np.load(os.path.join(HERE, "..", "run935", "results", "G935.npy"))
    print("G(0) = %.10f (Watson 1.3932039297)" % G[0, 0])
    d = [abs(G[i, j] - Gb[2 * i, 2 * j, 0]) / Gb[2 * i, 2 * j, 0] for i in range(0, 33, 4) for j in range(0, 33, 4)]
    print("max rel diff vs G_BCC(2x) on |x|,|y|<=32: %.2e" % max(d))
    for x in [(8, 0), (16, 0), (32, 0), (64, 0), (128, 0), (256, 0), (20, 20), (90, 90), (180, 180)]:
        if max(x) > R:
            continue
        r = np.hypot(*x)
        print(x, "G=%.8f  G*r*pi - 1 = %+.3e" % (G[x], G[x] * r / CL - 1))
    if len(sys.argv) <= 1:
        np.save(os.path.join(RES, "Gplane949.npy"), G)
        print("saved results/Gplane949.npy")

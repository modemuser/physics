"""Run 935: exact BCC Green's function table and the counts' field.

BCC in cubic coords: hops (±1,±1,±1), each 1/8. The walk is three independent 1D simple walks, so
P^n(0,x) = prod_i p1(n, x_i), p1(n,k) = C(n,(n+k)/2)/2^n (run 933). G(x) = sum_n P^n(0,x).
Table for |x_i| <= R via G[i,j,k] = sum_n A[i,n] A[j,n] A[k,n] (matrix products), n < NS exact,
tail n >= NS from the Gaussian limit: (1/2) * int_NS^inf 8 (2 pi n)^(-3/2) exp(-r^2/2n) dn
= 4 (2pi)^(-3/2) sqrt(pi/a) erf(sqrt(a/NS)), a = r^2/2 (-> 4 (2pi)^(-3/2) 2/sqrt(NS) at r = 0).
"""
import os, sys, time
import numpy as np
from scipy.special import gammaln, erf

HERE = os.path.dirname(os.path.abspath(__file__))
R = 64
NS = 400_000
CBCC = 2 / np.pi


def p1_matrix(R, NS):
    n = np.arange(NS, dtype=np.float64)
    A = np.zeros((R + 1, NS))
    for k in range(R + 1):
        ok = (n >= k) & ((n - k) % 2 == 0)
        m = n[ok]
        A[k, ok] = np.exp(gammaln(m + 1) - gammaln((m + k) / 2 + 1) - gammaln((m - k) / 2 + 1) - m * np.log(2))
    return A


def tail(r2, NS):
    a = np.asarray(r2, dtype=np.float64) / 2
    out = np.full(a.shape, 4 * (2 * np.pi) ** -1.5 * 2 / np.sqrt(NS))
    nz = a > 0
    out[nz] = 4 * (2 * np.pi) ** -1.5 * np.sqrt(np.pi / a[nz]) * erf(np.sqrt(a[nz] / NS))
    return out


def build(R=R, NS=NS):
    t0 = time.time()
    A = p1_matrix(R, NS)
    G = np.empty((R + 1, R + 1, R + 1))
    for i in range(R + 1):
        G[i] = (A[i] * A) @ A.T
    ii, jj, kk = np.meshgrid(np.arange(R + 1), np.arange(R + 1), np.arange(R + 1), indexing="ij")
    par = ((ii % 2) == (jj % 2)) & ((jj % 2) == (kk % 2))
    G += tail(ii ** 2 + jj ** 2 + kk ** 2, NS) * par
    G[~par] = 0.0
    return G, time.time() - t0


def load():
    return np.load(os.path.join(HERE, "results", "G935.npy"))


class Field:
    """U = Q*G on BCC sites (integer cubic coords), with clock N(U) and ruler L(U).
    Inside the table (all |x_i| <= R) the exact G; outside, the far field (2/pi)/|x|."""

    def __init__(self, Q, G=None):
        self.Q = Q
        self.G = load() if G is None else G
        self.R = self.G.shape[0] - 1
        self.M = CBCC * Q

    def U(self, x):
        x = np.asarray(x)
        ax = np.abs(x)
        inside = (ax <= self.R).all(axis=-1)
        out = np.empty(x.shape[:-1])
        if inside.any():
            a = ax[inside]
            out[inside] = self.G[a[:, 0], a[:, 1], a[:, 2]]
        if (~inside).any():
            r = np.sqrt((x[~inside].astype(np.float64) ** 2).sum(-1))
            out[~inside] = CBCC / r
        return self.Q * out

    @staticmethod
    def N(U):
        return (1 - U / 2) / (1 + U / 2)

    @staticmethod
    def L(U):
        return (1 + U / 2) ** 2


if __name__ == "__main__":
    os.makedirs(os.path.join(HERE, "results"), exist_ok=True)
    Rr = int(sys.argv[1]) if len(sys.argv) > 1 else R
    ns = int(sys.argv[2]) if len(sys.argv) > 2 else NS
    G, dt = build(Rr, ns)
    print(f"R={Rr} NS={ns} built in {dt:.1f}s")
    print("G(0) = %.10f  (Watson 1.3932039297)" % G[0, 0, 0])
    for x in [(2, 0, 0), (1, 1, 1), (8, 0, 0), (4, 4, 4), (16, 0, 0), (10, 10, 10), (32, 0, 0), (20, 20, 20),
              (64, 0, 0), (36, 36, 36), (64, 64, 64)]:
        if max(x) > Rr:
            continue
        r = np.sqrt(sum(t * t for t in x))
        print(x, "G=%.8f  G*r/(2/pi) - 1 = %+.3e" % (G[x], G[x] * r / CBCC - 1))
    if Rr == R and ns == NS:
        np.save(os.path.join(HERE, "results", "G935.npy"), G)
        print("saved results/G935.npy")

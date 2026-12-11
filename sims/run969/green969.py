"""Run 969: exact lazy-walk Green's function table Gz(x) = sum_n prod_i C(2n, n+x_i)/4^n  (runs 950, 967).

Table |x_i| <= T0, exact partial sum n < NS by stable recursions (no gammaln):
  p_n(0) = prod (2m+1)/(2m+2),  p_n(k)/p_n(0) = prod_{j=1..k} (n-j+1)/(n+j).
Series tail n >= NS from f(n) = (pi n)^{-3/2} exp(-r^2/n) (1 - 3/(8n) + r^2/(2n^2) + O(r^4/n^3)),
integrated from NS - 1/2 (midpoint rule) with incomplete gamma functions.
Beyond the table: run 968's expansion Gz = (1/pi)/r + (3 - 5 s4)/(16 pi r^3), s4 = sum x_i^4 / r^4
(+ optional r^-5 term fitted to the table, labelled as fitted).
"""
import os, sys, time
import numpy as np
from scipy.special import gammainc, gamma

HERE = os.path.dirname(os.path.abspath(__file__))
RES = os.path.join(HERE, "results")


def p_block(T0, n):
    """p_n(k) for k = 0..T0 and an array of consecutive n (float64), shape (T0+1, len(n))."""
    n = n.astype(np.float64)
    # p_n(0) via log-free cumulative product computed by caller-supplied start; here direct ratio from start
    return n


def build_table(T0, NS, chunk=4000, log=print):
    ks = np.arange(T0 + 1)
    L = T0 + 1
    G = np.zeros((L, L * L))
    p0 = 1.0  # p_0(0)
    t0 = time.time()
    for a in range(0, NS, chunk):
        n = np.arange(a, min(NS, a + chunk), dtype=np.float64)
        # p_n(0) for this block: p_{n+1}(0) = p_n(0) (2n+1)/(2n+2)
        r = (2 * n + 1) / (2 * n + 2)
        c = np.concatenate([[p0], p0 * np.cumprod(r)])
        P0 = c[:-1]
        p0 = c[-1]
        # ratios (n-j+1)/(n+j), j = 1..T0 ; zero when j > n (n-j+1 <= 0)
        j = ks[1:, None].astype(np.float64)
        rat = np.clip(n[None, :] - j + 1, 0, None) / (n[None, :] + j)
        A = np.vstack([np.ones((1, len(n))), np.cumprod(rat, axis=0)]) * P0[None, :]
        B = (A[:, None, :] * A[None, :, :]).reshape(L * L, len(n))
        G += A @ B.T
        if a == 0:
            dt = time.time() - t0
            log(f"  first chunk {dt:.2f}s -> est {dt * NS / chunk:.0f}s")
    G = G.reshape(L, L, L)
    x, y, z = np.meshgrid(ks, ks, ks, indexing="ij")
    r2 = (x ** 2 + y ** 2 + z ** 2).astype(np.float64)
    G += tail(r2, NS)
    return G


def tail(r2, NS):
    n0 = NS - 0.5
    r2 = np.asarray(r2, dtype=np.float64)
    out = np.empty(r2.shape)
    z = r2 == 0
    # r = 0: int t^{-3/2-m} = n0^{-1/2-m}/(m+1/2)
    I0z, I1z = n0 ** -0.5 / 0.5, n0 ** -1.5 / 1.5
    out[z] = np.pi ** -1.5 * (I0z - 3 / 8 * I1z)
    rr = r2[~z]
    r = np.sqrt(rr)
    U = rr / n0

    def I(m):
        a = m + 0.5
        return r ** (-1 - 2 * m) * gamma(a) * gammainc(a, U)

    out[~z] = np.pi ** -1.5 * (I(0) - 3 / 8 * I(1) + rr / 2 * I(2))
    return out


def expansion(x, y, z, c5=None):
    x = np.asarray(x, np.float64); y = np.asarray(y, np.float64); z = np.asarray(z, np.float64)
    r2 = x * x + y * y + z * z
    r = np.sqrt(r2)
    s4 = (x ** 4 + y ** 4 + z ** 4) / (r2 * r2)
    out = 1 / (np.pi * r) + (3 - 5 * s4) / (16 * np.pi * r * r2)
    if c5 is not None:
        s6 = (x ** 6 + y ** 6 + z ** 6) / (r2 ** 3)
        out += (c5[0] + c5[1] * s4 + c5[2] * s4 * s4 + c5[3] * s6) / (r * r2 * r2)
    return out


def fit_c5(G, rmin, rmax):
    """Fit the r^-5 coefficient polynomial in (1, s4, s4^2, s6) to table - expansion on rmin <= r <= rmax."""
    L = G.shape[0]
    ks = np.arange(L)
    x, y, z = np.meshgrid(ks, ks, ks, indexing="ij")
    r = np.sqrt(x ** 2 + y ** 2 + z ** 2)
    m = (r >= rmin) & (r <= rmax) & (x <= y) & (y <= z)
    xs, ys, zs, rs = x[m], y[m], z[m], r[m]
    res = (G[m] - expansion(xs, ys, zs)) * rs ** 5
    s4 = (xs ** 4 + ys ** 4 + zs ** 4) / rs ** 4
    s6 = (xs ** 6 + ys ** 6 + zs ** 6) / rs ** 6
    X = np.stack([np.ones_like(s4), s4, s4 * s4, s6], 1)
    c, *_ = np.linalg.lstsq(X, res, rcond=None)
    return c


def kernel_value(dx, dy, dz, G, c5):
    """Gz at integer offsets (arrays): table inside |x_i| <= T0, expansion (+ fitted r^-5) outside."""
    T0 = G.shape[0] - 1
    ax, ay, az = np.abs(dx), np.abs(dy), np.abs(dz)
    inside = (ax <= T0) & (ay <= T0) & (az <= T0)
    out = np.empty(np.broadcast(ax, ay, az).shape)
    ax, ay, az = np.broadcast_arrays(ax, ay, az)
    out[inside] = G[ax[inside], ay[inside], az[inside]]
    o = ~inside
    out[o] = expansion(ax[o], ay[o], az[o], c5)
    return out


def load(T0=128):
    G = np.load(os.path.join(RES, f"Gz969_T{T0}.npy"))
    c5 = np.load(os.path.join(RES, f"c5_969_T{T0}.npy"))
    return G, c5


if __name__ == "__main__":
    os.makedirs(RES, exist_ok=True)
    T0 = int(sys.argv[1]) if len(sys.argv) > 1 else 64
    NS = int(sys.argv[2]) if len(sys.argv) > 2 else 400_000
    t0 = time.time()
    G = build_table(T0, NS)
    print(f"table T0={T0} NS={NS} built in {time.time() - t0:.1f}s")
    print("Gz(0) = %.13f   (BCC Watson 1.3932039296856...)" % G[0, 0, 0])
    tag = sys.argv[3] if len(sys.argv) > 3 else ""
    np.save(os.path.join(RES, f"Gz969_T{T0}{tag}.npy"), G)
    for rmin in (16, 24, 32):
        c = fit_c5(G, rmin, T0)
        print(f"fit r^-5 on [{rmin},{T0}]: c = {c}")
    c = fit_c5(G, 24, T0)
    np.save(os.path.join(RES, f"c5_969_T{T0}{tag}.npy"), c)
    ks = np.arange(T0 + 1)
    x, y, z = np.meshgrid(ks, ks, ks, indexing="ij")
    r = np.sqrt(x ** 2 + y ** 2 + z ** 2)
    for lo, hi in [(8, 16), (16, 24), (24, 32), (32, 48), (48, 64), (64, 112)]:
        m = (r >= lo) & (r < hi)
        if m.sum() == 0:
            continue
        e2 = np.abs(G[m] - expansion(x[m], y[m], z[m]))
        e3 = np.abs(G[m] - expansion(x[m], y[m], z[m], c))
        print(f"r in [{lo},{hi}): max|table - 2-term| = {e2.max():.2e} (x r^5: {(e2 * r[m] ** 5).max():.3f});"
              f" with fitted r^-5: {e3.max():.2e}")

"""run2131 rules. Part A: one body at rest, a test body reading INTEGER counts on its eight links.
Part B: two-body rules B-u, B-phi, B-phi-N, D2 (run2128 structure: each body rides the other's static modem field
Lorentz-boosted with the other's velocity, plus the source-acceleration term +4 U_j A_j), EIH.
Geodesic of ds^2 = -N^2 dt^2 + psi^4 dx^2, N = (1-u)/(1+u), psi = 1+u; u is given with its gradient gu."""
import numpy as np, itertools
from batch2128 import boostmat, eih_acc
S8 = np.array(list(itertools.product((1, -1), repeat=3)), float) / np.sqrt(3)   # eight cube-corner links

def geo_static(u, gu, v):
    """coordinate acceleration of a body with coordinate velocity v in the static isotropic modem metric
    with field u (n,) and gradient gu (n,3) (same formula as run2128 static_acc, u and gu supplied)"""
    N = (1 - u) / (1 + u); psi = 1 + u; gN = -2 * gu / ((1 + u) ** 2)[:, None]
    vg = (v * gu).sum(1); v2 = (v * v).sum(1)
    gam = (2 / psi)[:, None] * (2 * v * vg[:, None] - v2[:, None] * gu)
    return -(N / psi ** 4)[:, None] * gN - gam + v * (2 * (v * gN).sum(1) / N)[:, None]

# ---------------- Part A ----------------
def read_links(x, m, K, ell):
    """x (n,3) test positions, source m at the origin at rest. K (n,) counts per unit rapidity (np.inf = no rounding),
    ell (n,) link length. Count on link k: n_k = round(K phi(x + ell s_k)), phi = artanh(m/(2r)).
    The place reads phi_hat = mean_k n_k/K (its clock N = e^{-2 phi_hat}) and the slope
    g_hat = (3/(8 ell)) sum_k (n_k/K) s_k  (sum_k s_k s_k = (8/3) I)."""
    ends = x[:, None, :] + ell[:, None, None] * S8[None]
    r = np.linalg.norm(ends, axis=2); ph = np.arctanh(m / (2 * r))
    fin = np.isfinite(K)
    q = ph.copy(); q[fin] = np.round(K[fin, None] * ph[fin]) / K[fin, None]
    phat = q.mean(1); ghat = (3 / (8 * ell))[:, None] * (q @ S8)
    return phat, ghat

def accA(x, v, m, K, ell, exact=False):
    if exact:      # the smooth point field, no links
        r = np.linalg.norm(x, axis=1); p = m / (2 * r); u = p
        gu = -(m / 2)[:, None] * x / r[:, None] ** 3 if np.ndim(m) else -(m / 2) * x / r[:, None] ** 3
        return geo_static(u, gu, v)
    phat, ghat = read_links(x, m, K, ell)
    u = np.tanh(phat); gu = (1 - u * u)[:, None] * ghat
    return geo_static(u, gu, v)

# ---------------- Part B ----------------
def field(xr, m, fmode):
    """rest-frame field of a source m at relative position xr (n,3). fmode 0: counts harmonic in u (u = m/2r);
    fmode 1: counts harmonic in phi (phi = m/2r, u = tanh phi)."""
    r = np.linalg.norm(xr, axis=1); p = m / (2 * r); gp = -(m / 2)[:, None] * xr / r[:, None] ** 3
    u = np.where(fmode == 1, np.tanh(p), p)
    gu = np.where((fmode == 1)[:, None], (1 - u * u)[:, None] * gp, gp)
    return u, gu

def src_factor(mi, r, smode):
    """strength factor of source j sitting in i's background at distance r.
    0: none (c = 0); 1: D2's 1 - m_i/r = 1 - 2u_i; 2: slide -2 in phi: exp(-2 phi_i(x_j)) = exp(-m_i/r)"""
    w = mi / (2 * r)
    return np.select([smode == 0, smode == 1, smode == 2], [np.ones_like(r), 1 - 2 * w, np.exp(-2 * w)])

def B_acc(x, v, m, fmode, smode, gm_dot=True):
    K = len(x); a = np.zeros_like(x); z = np.zeros((K, 1))
    for i, j in ((0, 1), (1, 0)):
        V = np.hstack([v[:, j], z]); L = boostmat(V); Li = boostmat(-V)
        d = np.hstack([np.zeros((K, 1)), x[:, i] - x[:, j], z]); xr = np.einsum('kab,kb->ka', L, d)[:, 1:]
        U = np.einsum('kab,kb->ka', L, np.hstack([np.ones((K, 1)), v[:, i], z])); vr = U[:, 1:] / U[:, :1]
        r = np.linalg.norm(x[:, i] - x[:, j], axis=1)
        mj = m[:, j] * src_factor(m[:, i], r, smode)
        u, gu = field(xr, mj, fmode); ar = geo_static(u, gu, vr)
        D1 = np.einsum('kab,kb->ka', Li, np.hstack([np.ones((K, 1)), vr])); D2 = np.einsum('kab,kb->ka', Li, np.hstack([z, ar]))
        a[:, i] = ((D2[:, 1:] * D1[:, :1] - D1[:, 1:] * D2[:, :1]) / D1[:, :1] ** 3)[:, :2]
        if gm_dot:
            dd = x[:, i] - x[:, j]; a[:, i] += (4 * (m[:, j] / r) * m[:, i] / r ** 3)[:, None] * dd
    return a

def composite_acc(xt, vt, srcs, fmode):
    """test body at xt (n,3), velocity vt, in the static field of several sources AT REST: list of (pos (n,3), m (n,)).
    fmode 0: u adds (u = sum m/2r); 1: phi adds (phi = sum m/2r, u = tanh phi)."""
    p = 0; gp = 0
    for (y, mm) in srcs:
        d = xt - y; r = np.linalg.norm(d, axis=1); p = p + mm / (2 * r); gp = gp - (mm / 2)[:, None] * d / r[:, None] ** 3
    if fmode == 0: u, gu = p, gp
    else: u = np.tanh(p); gu = (1 - u * u)[:, None] * gp
    return geo_static(u, gu, vt)

def P1pn(x, v, m):
    """EIH 1PN momentum (harmonic gauge; as run2130). x, v (..., 2, 2), m (..., 2)"""
    d = x[..., 0, :] - x[..., 1, :]; r = np.linalg.norm(d, axis=-1); n = d / r[..., None]
    m1, m2 = m[..., 0], m[..., 1]; v1, v2 = v[..., 0, :], v[..., 1, :]
    P = (m1 * (1 + (v1 * v1).sum(-1) / 2 - m2 / (2 * r)))[..., None] * v1 + (m2 * (1 + (v2 * v2).sum(-1) / 2 - m1 / (2 * r)))[..., None] * v2
    P -= (m1 * m2 / (2 * r) * ((n * v1).sum(-1) + (n * v2).sum(-1)))[..., None] * n
    return P

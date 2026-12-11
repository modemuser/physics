"""run2131 copy of run2129/geo.py, with fmode (0: u = m/2r; 1: u = tanh(m/2r)) and the source slide smode (rules.src_factor).
run2129: true geodesic of body i in the time-dependent metric of source j (no explicit gm_dot term).
Metric g(t,x) = eta + h(x - x_j(t), V(t), m_j), V = v_j. Arms:
  0 = A : exact static modem metric (isotropic) of the rescaled source, Lorentz-boosted with V
  1 = B1: A + U*[links(D = gamma(1+V.s)) - linboost],  U = m_j / r_rest
  2 = B2: A + U*[links(D = 1/(gamma(1-V.s))) - linboost]
d_t h = -V . grad_x h + A_j . d_V h, A_j = m_i (x_i - x_j)/r^3 (Newtonian; enough at 1PN).
Christoffels by central differences of h (h, not g, so no cancellation against eta).
Motion is in the plane z = 0; by z -> -z symmetry the (t,x,y) block is exact there.
Source strength m_j(1 - c m_i/(2r)) as in run2128's batch.py: a number per evaluation, not differentiated."""
import numpy as np, itertools
from batch2128 import boostmat, eih_acc
S = np.array([s for s in itertools.product((1, -1), repeat=3)]) / np.sqrt(3)       # 8 BCC links
NL = np.hstack([-np.ones((8, 1)), S]); NN = np.einsum('sa,sb->sab', NL, NL)          # n_s n_s, index lowered
ETA4 = np.diag([-1., 1, 1, 1]); ETA3 = np.diag([-1., 1, 1])

def link_delta(V3, arm):
    """Delta(V) = [h_links - h_linboost]/U (4x4); zero rows for arm 0."""
    N = len(V3); out = np.zeros((N, 4, 4)); sel = arm > 0
    if not sel.any(): return out
    V = V3[sel]; g = 1 / np.sqrt(1 - (V * V).sum(1)); Vs = V @ S.T                    # (n,8)
    D = np.where((arm[sel] == 1)[:, None], g[:, None] * (1 + Vs), 1 / (g[:, None] * (1 - Vs)))
    hl = ETA4 + (3 / 8) * np.einsum('ns,sab->nab', D ** 4, NN)
    u = g[:, None] * np.hstack([-np.ones((len(V), 1)), V])
    hb = 2 * (ETA4 + 2 * np.einsum('na,nb->nab', u, u))
    out[sel] = hl - hb; return out

def hmet(d, V, m, arm, fmode=None):
    """h_ab in lab coords (t,x,y) at separation d (N,2) from a source of strength m moving with V (N,2)."""
    N = len(d); z = np.zeros((N, 1))
    V3 = np.hstack([V, z]); L = boostmat(V3)                                           # lab -> rest
    xr = np.einsum('kab,kb->ka', L, np.hstack([z, d, z]))[:, 1:]
    rr = np.linalg.norm(xr, axis=1); u = m / (2 * rr)
    if fmode is not None: u = np.where(fmode == 1, np.tanh(u), u)
    hr = np.zeros((N, 4, 4)); hr[:, 0, 0] = 4 * u / (1 + u) ** 2
    s = (1 + u) ** 4 - 1; hr[:, 1, 1] = s; hr[:, 2, 2] = s; hr[:, 3, 3] = s
    h = np.einsum('kai,kab,kbj->kij', L, hr, L)                                       # L^T h_rest L
    h = h + (m / rr)[:, None, None] * link_delta(V3, arm)
    return h[:, :3, :3]

def geo_acc(x, v, m, fmode, smode, arm, hrel=1e-4, dV=1e-4, vdot=True):
    from rules import src_factor
    """x,v (K,2,2); m (K,2); c (K,), arm (K,) int. Returns (K,2,2) coordinate accelerations."""
    K = len(x); a = np.zeros_like(x)
    for i, j in ((0, 1), (1, 0)):
        d = x[:, i] - x[:, j]; r = np.linalg.norm(d, axis=1)
        mj = m[:, j] * src_factor(m[:, i], r, smode); V = v[:, j]
        Aj = (m[:, i] / r ** 3)[:, None] * d * (1.0 if vdot else 0.0)
        hx = hrel * r; E = np.eye(2)
        D = [d] + [d + sg * hx[:, None] * E[k] for k in (0, 1) for sg in (1, -1)] + [d] * 4
        VV = [V] * 5 + [V + sg * dV * E[k] for k in (0, 1) for sg in (1, -1)]
        H = hmet(np.concatenate(D), np.concatenate(VV), np.tile(mj, 9), np.tile(arm, 9), np.tile(fmode, 9)).reshape(9, K, 3, 3)
        dh_x = (H[1] - H[2]) / (2 * hx)[:, None, None]; dh_y = (H[3] - H[4]) / (2 * hx)[:, None, None]
        dV_x = (H[5] - H[6]) / (2 * dV); dV_y = (H[7] - H[8]) / (2 * dV)
        dh_t = -(V[:, 0, None, None] * dh_x + V[:, 1, None, None] * dh_y) + Aj[:, 0, None, None] * dV_x + Aj[:, 1, None, None] * dV_y
        dg = np.stack([dh_t, dh_x, dh_y], 1)                                            # (K, mu, a, b)
        gi = np.linalg.inv(ETA3 + H[0])
        w = np.hstack([np.ones((K, 1)), v[:, i]])
        t1 = np.einsum('ka,kadb,kb->kd', w, dg, w); t2 = np.einsum('kdab,ka,kb->kd', dg, w, w)
        G = np.einsum('kcd,kd->kc', gi, t1 - 0.5 * t2)
        a[:, i] = -G[:, 1:] + v[:, i] * G[:, :1]
    return a

def run(accf, m1, m2, a, e, norb=8, spo=20000, progress=None):
    """as run2128's batch.run, with any acceleration function accf(x,v,m)"""
    m1, m2, a, e = [np.atleast_1d(np.asarray(z, float)) for z in (m1, m2, a, e)]
    K = len(m1); m = np.stack([m1, m2], 1); M = m1 + m2
    ra = a * (1 + e); vrel = np.sqrt(M * (1 - e) / (a * (1 + e)))
    x = np.zeros((K, 2, 2)); v = np.zeros((K, 2, 2))
    x[:, 0, 0] = -m2 / M * ra; x[:, 1, 0] = m1 / M * ra; v[:, 0, 1] = -m2 / M * vrel; v[:, 1, 1] = m1 / M * vrel
    dt = 2 * np.pi * np.sqrt(a ** 3 / M) / spo
    acc = lambda x, v: accf(x, v, m)
    n = int(norb * spo); R = np.empty((n, K)); A = np.empty((n, K)); D = dt[:, None, None]
    for s in range(n):
        k1x, k1v = v, acc(x, v)
        k2x, k2v = v + D / 2 * k1v, acc(x + D / 2 * k1x, v + D / 2 * k1v)
        k3x, k3v = v + D / 2 * k2v, acc(x + D / 2 * k2x, v + D / 2 * k2v)
        k4x, k4v = v + D * k3v, acc(x + D * k3x, v + D * k3v)
        x = x + D / 6 * (k1x + 2 * k2x + 2 * k3x + k4x); v = v + D / 6 * (k1v + 2 * k2v + 2 * k3v + k4v)
        rel = x[:, 1] - x[:, 0]; R[s] = np.hypot(rel[:, 0], rel[:, 1]); A[s] = np.arctan2(rel[:, 1], rel[:, 0])
        if progress and s % 2000 == 0: progress(s / n)
    A = np.unwrap(A, axis=0); out = []
    for k in range(K):
        r = R[:, k]; ang = A[:, k]; i = np.where((r[1:-1] < r[:-2]) & (r[1:-1] <= r[2:]))[0] + 1
        y0, y1, y2 = r[i - 1], r[i], r[i + 1]; o = 0.5 * (y0 - y2) / (y0 - 2 * y1 + y2); p = ang[i] + o * (ang[i + 1] - ang[i - 1]) / 2
        out.append(np.mean(np.diff(p) - 2 * np.pi))
    return np.array(out)

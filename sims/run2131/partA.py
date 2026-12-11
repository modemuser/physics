"""Part A: test body around a source at rest, integer link counts. Vectorised over cases (K, ell, eps)."""
import numpy as np, sys, json, time
from rules import accA, read_links
import dash

def orbit(K, ell, M, a, e, norb, spo, exact=None, tag='A', rec=False):
    K, ell, a, e = [np.atleast_1d(np.asarray(z, float)) for z in (K, ell, a, e)]
    n = len(K); ra = a * (1 + e); vap = np.sqrt(M * (1 - e) / (a * (1 + e)))
    x = np.zeros((n, 3)); v = np.zeros((n, 3)); x[:, 0] = ra; v[:, 1] = vap
    ex = np.zeros(n, bool) if exact is None else np.asarray(exact)
    def acc(x, v):
        out = np.empty_like(x)
        if (~ex).any(): out[~ex] = accA(x[~ex], v[~ex], M, K[~ex], ell[~ex])
        if ex.any(): out[ex] = accA(x[ex], v[ex], M, K[ex], ell[ex], exact=True)
        return out
    dt = 2 * np.pi * np.sqrt(a ** 3 / M) / spo; D = dt[:, None]
    ns = int(norb * spo); R = np.empty((ns, n)); A = np.empty((ns, n)); EL = []
    for s in range(ns):
        k1x, k1v = v, acc(x, v)
        k2x, k2v = v + D / 2 * k1v, acc(x + D / 2 * k1x, v + D / 2 * k1v)
        k3x, k3v = v + D / 2 * k2v, acc(x + D / 2 * k2x, v + D / 2 * k2v)
        k4x, k4v = v + D * k3v, acc(x + D * k3x, v + D * k3v)
        x = x + D / 6 * (k1x + 2 * k2x + 2 * k3x + k4x); v = v + D / 6 * (k1v + 2 * k2v + 2 * k3v + k4v)
        R[s] = np.hypot(x[:, 0], x[:, 1]); A[s] = np.arctan2(x[:, 1], x[:, 0])
        if rec and s % 200 == 0: EL.append(integrals(x, v, M, K, ell, ex))
        if s % 4000 == 0: dash.update(tag, s / ns)
    dash.update(tag, 1.0)
    A = np.unwrap(A, axis=0); adv = []
    for k in range(n):
        r = R[:, k]; ang = A[:, k]; i = np.where((r[1:-1] < r[:-2]) & (r[1:-1] <= r[2:]))[0] + 1
        y0, y1, y2 = r[i - 1], r[i], r[i + 1]; o = 0.5 * (y0 - y2) / (y0 - 2 * y1 + y2); p = ang[i] + o * (ang[i + 1] - ang[i - 1]) / 2
        adv.append(np.diff(p) - 2 * np.pi)
    return adv, (np.array(EL) if rec else None)

def integrals(x, v, M, K, ell, ex):
    """E = N^2 dt/dtau, L = psi^4 (x cross v)_z dt/dtau, N, psi from what the body reads (exact field where ex)"""
    phat, _ = read_links(x, M, np.where(ex, np.inf, K), np.where(ex, 1e-9, ell))
    r = np.linalg.norm(x, axis=1); phat = np.where(ex, np.arctanh(M / (2 * r)), phat)
    u = np.tanh(phat); N = (1 - u) / (1 + u); psi = 1 + u
    g = 1 / np.sqrt(N ** 2 - psi ** 4 * (v * v).sum(1))
    return np.stack([N ** 2 * g, psi ** 4 * (x[:, 0] * v[:, 1] - x[:, 1] * v[:, 0]) * g], 1)

if __name__ == '__main__' and sys.argv[1] == 'probe':
    t = time.time(); adv, _ = orbit([64], [0.02], 1.0, [100.], [0.3], 1.2, 20000, tag='probe K=64')
    dt = time.time() - t
    print('K=64, eps=0.01, one orbit: advance', adv, ' time %.2f s for %d steps (%.3f ms/step, 1 case)' % (dt, 24000, dt / 24 ))
    for n in (1, 8, 32):
        x = np.random.rand(n, 3) * 100; x[:, 2] = 0; v = np.random.rand(n, 3) * 0.1; v[:, 2] = 0
        t = time.time()
        for _ in range(200): accA(x, v, 1.0, np.full(n, 64.), np.full(n, 2.))
        print('acc eval n=%d: %.3f ms' % (n, (time.time() - t) / 200 * 1e3))

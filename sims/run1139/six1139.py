"""Run 1139: six events in the exact one-body field; the fifteenth link, the gap, the curvature."""
import numpy as np, json, os
from scipy.integrate import solve_ivp
from scipy.optimize import fsolve
HERE = os.path.dirname(os.path.abspath(__file__))
ETA = np.diag([-1.0, 1, 1, 1])

def metric(x, m):
    r = np.linalg.norm(x[1:]); u = m / (2 * r); N = (1 - u) / (1 + u); ps = 1 + u
    return np.diag([-N * N, ps**4, ps**4, ps**4])

def dmetric(x, m):
    r = np.linalg.norm(x[1:]); u = m / (2 * r); N = (1 - u) / (1 + u); ps = 1 + u
    dudx = -u / r * x[1:] / r
    dN2 = 2 * N * (-2 / (1 + u)**2) * dudx; dp4 = 4 * ps**3 * dudx
    dg = np.zeros((4, 4, 4))            # dg[c, a, b] = d_c g_ab
    for i in range(3):
        dg[i + 1, 0, 0] = -dN2[i]
        for k in range(1, 4): dg[i + 1, k, k] = dp4[i]
    return dg

def gamma(x, m):
    gi = np.linalg.inv(metric(x, m)); dg = dmetric(x, m)
    t = dg.transpose(1, 0, 2) + dg.transpose(1, 2, 0) - dg   # [d, b, c] = d_b g_dc + d_c g_db - d_d g_bc
    return 0.5 * np.einsum('ad,dbc->abc', gi, t)

def riemann(x, m, h=1e-4):
    G = gamma(x, m); dG = np.zeros((4, 4, 4, 4))            # dG[c, a, d, b] = d_c Gamma^a_db
    for c in range(1, 4):
        e = np.zeros(4); e[c] = h
        dG[c] = (gamma(x + e, m) - gamma(x - e, m)) / (2 * h)
    R = (np.einsum('cadb->abcd', dG) - np.einsum('dacb->abcd', dG)
         + np.einsum('ace,edb->abcd', G, G) - np.einsum('ade,ecb->abcd', G, G))
    return np.einsum('ae,ebcd->abcd', metric(x, m), R)

def expmap(p, v, m):
    def f(_, y):
        G = gamma(y[:4], m); return np.concatenate([y[4:], -np.einsum('abc,b,c->a', G, y[4:], y[4:])])
    return solve_ivp(f, (0, 1), np.concatenate([p, v]), rtol=1e-12, atol=1e-14, method='DOP853').y[:4, -1]

def interval(p, q, m):
    v = fsolve(lambda v: expmap(p, v, m) - q, q - p, xtol=1e-14)
    return float(v @ metric(p, m) @ v)

def cm(s):
    n = len(s); B = np.ones((n + 1, n + 1)); B[0, 0] = 0; B[1:, 1:] = s; return np.linalg.det(B)

def mismatch(s, i=4, j=5):
    """the link's squared interval minus the value the other fourteen fix"""
    s0 = s[i, j]; sc = abs(s).max(); vals = []
    for d in (-sc * 1e-2, 0, sc * 1e-2):
        t = s.copy(); t[i, j] = t[j, i] = s0 + d; vals.append(cm(t))
    c2 = (vals[0] + vals[2] - 2 * vals[1]) / (2 * (sc * 1e-2)**2); c1 = (vals[2] - vals[0]) / (2 * sc * 1e-2); c0 = vals[1]
    roots = np.roots([c2, c1, c0]); roots = roots[np.abs(roots.imag) < 1e-9 * sc + 1e-30].real
    return -roots[np.argmin(np.abs(roots))]

def perp(s, p, q):
    G = lambda u, v: 0.5 * (s[0, u] + s[0, v] - s[u, v])
    idx = [1, 2, p, q]; M = np.array([[G(u, v) for v in idx] for u in idx])
    return M[2:, 2:] - M[:2, 2:].T @ np.linalg.inv(M[:2, :2]) @ M[:2, 2:]

def gap(s):
    tot = 0
    for p, q in ((3, 4), (4, 5), (5, 3)):
        S = perp(s, p, q); tot += np.arccos(S[0, 1] / np.sqrt(S[0, 0] * S[1, 1]))
    return 2 * np.pi - tot

XI = np.array([[-0.9, 0.1, -0.05, -0.4], [1.0, -0.1, 0.1, -0.3], [0.1, 0.05, -0.1, 1.1],
               [0.1, 1.0, 0.1, 0.1], [-0.1, -0.5, 0.9, 0.0], [0.05, -0.6, -0.8, 0.15]])
P0 = np.array([0.0, 6.0, 5.0, 4.0])

def case(m, s):
    g0 = metric(P0, m); E = np.diag(1 / np.sqrt(np.abs(np.diag(g0))))
    xi = s * XI; pts = [expmap(P0, E @ x, m) for x in xi]
    n = 6; sig = np.zeros((n, n)); mid = np.zeros((n, n)); flat = np.zeros((n, n)); dR = np.zeros((n, n))
    Rf = np.einsum('abcd,ai,bj,ck,dl->ijkl', riemann(P0, m), E, E, E, E) if m else np.zeros((4,) * 4)
    for i in range(n):
        for j in range(i + 1, n):
            sig[i, j] = sig[j, i] = interval(pts[i], pts[j], m)
            d = pts[j] - pts[i]; mid[i, j] = mid[j, i] = d @ metric((pts[i] + pts[j]) / 2, m) @ d
            dx = xi[i] - xi[j]; flat[i, j] = flat[j, i] = dx @ ETA @ dx
            dR[i, j] = dR[j, i] = -np.einsum('abcd,a,b,c,d', Rf, xi[i], xi[j], xi[i], xi[j]) / 3
    out = dict(m=m, s=s, mis=mismatch(sig), mis_R=mismatch(flat + dR), mis_mid=mismatch(mid), mis_flat=mismatch(flat),
               gap=gap(sig), gap_R=gap(flat + dR), gap_flat=gap(flat), link=sig[4, 5])
    h = 1e-6 * abs(sig).max(); t = sig.copy(); t[4, 5] = t[5, 4] = sig[4, 5] + h; u = sig.copy(); u[4, 5] = u[5, 4] = sig[4, 5] - h
    out['gap_from_mis'] = (gap(t) - gap(u)) / (2 * h) * out['mis']
    # exploratory: area of d-e-f across the hinge (flat arrows), curvature of the plane across the hinge
    A = xi[1] - xi[0]; B = xi[2] - xi[0]; Gm = np.array([[A @ ETA @ A, A @ ETA @ B], [A @ ETA @ B, B @ ETA @ B]])
    def off(v):
        c = np.linalg.solve(Gm, np.array([A @ ETA @ v, B @ ETA @ v])); return v - c[0] * A - c[1] * B
    w = [off(xi[k] - xi[0]) for k in (3, 4, 5)]
    n1 = w[0] / np.sqrt(w[0] @ ETA @ w[0]); t2 = w[1] - (w[1] @ ETA @ n1) * n1; n2 = t2 / np.sqrt(t2 @ ETA @ t2)
    c2 = [np.array([v @ ETA @ n1, v @ ETA @ n2]) for v in w]
    area = 0.5 * abs(np.cross(c2[1] - c2[0], c2[2] - c2[0]))
    out['area'] = area; out['K'] = float(np.einsum('abcd,a,b,c,d', Rf, n1, n2, n1, n2))
    return out

res = []
c = case(0.0, 0.5); res.append(c)
print(f"S0 control, no body, s = 0.5: fifteenth link off by {c['mis']:.2e} (link {c['link']:.4f}); gap {c['gap']:.2e}")
for s in (1.0, 0.5, 0.25):
    c = case(1.0, s); res.append(c)
    print(f"s = {s}: link e-f {c['link']:.6f}")
    print(f"   fifteenth link off by {c['mis']:+.6e}; from the curvature {c['mis_R']:+.6e}; ratio {c['mis'] / c['mis_R']:.4f}")
    print(f"   gap round a-b-c {c['gap']:+.6e}; from the curvature {c['gap_R']:+.6e} (ratio {c['gap'] / c['gap_R']:.4f}); "
          f"from the link's disagreement {c['gap_from_mis']:+.6e} (ratio {c['gap'] / c['gap_from_mis']:.5f})")
    print(f"   cheap link lengths: off by {c['mis_mid']:+.6e}; over the true disagreement {c['mis_mid'] / c['mis']:.3f}")
    print(f"   exploratory: gap / area {c['gap'] / c['area']:+.5e}; curvature of the plane across the hinge {c['K']:+.5e}; ratio {c['gap'] / c['area'] / c['K']:.3f}")
json.dump(res, open(os.path.join(HERE, 'res.json'), 'w'), indent=1)

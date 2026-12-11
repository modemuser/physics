"""Cheap probe, no orbits: accelerations at random two-body states, separation r = M/eps, speeds ~ sqrt(M/r)."""
import numpy as np, json, warnings; warnings.filterwarnings('ignore')
import geo, batch2128 as b
rng = np.random.default_rng(2129)
# 0. link_delta sanity: zero at V=0; B2's h_00, h_0i mismatch O(V^3), B1's h_00 = 8 V^2
V = np.array([[0.03, -0.02]]); V3 = np.hstack([V, [[0.]]])
for arm in (1, 2):
    dl = geo.link_delta(V3, np.array([arm]))[0]
    print(f"arm {arm}: Delta_00/V^2 = {dl[0,0]/(V3**2).sum():.4f}, max|Delta_0i|/|V|^3 = {np.abs(dl[0,1:]).max()/np.sqrt((V3**2).sum())**3:.3f}, max|Delta_ij|/V^2 = {np.abs(dl[1:,1:]).max()/(V3**2).sum():.3f}")
print("Delta at V=0:", np.abs(geo.link_delta(np.zeros((1, 3)), np.array([1]))).max(), np.abs(geo.link_delta(np.zeros((1, 3)), np.array([2]))).max())

def states(eps, n=400):
    q = rng.uniform(0.2, 1, n); m1 = 1 / (1 + q); m = np.stack([m1, 1 - m1], 1); r = 1 / eps
    ph = rng.uniform(0, 2 * np.pi, n); x = np.zeros((n, 2, 2))
    x[:, 1] = r * np.stack([np.cos(ph), np.sin(ph)], 1)
    v = rng.normal(size=(n, 2, 2)); v /= np.linalg.norm(v, axis=2, keepdims=True)
    v *= rng.uniform(0.3, 1.3, (n, 2, 1)) * np.sqrt(eps)
    return x, v, m, r

def rel(a1, a2, m, r):   # |a1 - a2| / (Newtonian m_j / r^2), max over states and bodies
    newt = m[:, ::-1] / r ** 2
    return (np.linalg.norm(a1 - a2, axis=2) / newt).max(), (np.linalg.norm(a1 - a2, axis=2) / newt).mean()

out = {}
EPS = [0.01, 0.005, 0.0025]
for name, f in [
    ("A, V held (A_j=0) vs B_acc(c=2, gm_dot=False)", lambda x, v, m, c, arm: (geo.geo_acc(x, v, m, c, 0 * arm, vdot=False), b.B_acc(x, v, m, 2., False))),
    ("A vs D = B_acc(c=2, gm_dot=True)", lambda x, v, m, c, arm: (geo.geo_acc(x, v, m, c, 0 * arm), b.B_acc(x, v, m, 2., True))),
    ("B1 vs D", lambda x, v, m, c, arm: (geo.geo_acc(x, v, m, c, 0 * arm + 1), b.B_acc(x, v, m, 2., True))),
    ("B2 vs D", lambda x, v, m, c, arm: (geo.geo_acc(x, v, m, c, 0 * arm + 2), b.B_acc(x, v, m, 2., True))),
    ("B2 vs A", lambda x, v, m, c, arm: (geo.geo_acc(x, v, m, c, 0 * arm + 2), geo.geo_acc(x, v, m, c, 0 * arm))),
    ("A: step hrel=dV=1e-4 vs halved", lambda x, v, m, c, arm: (geo.geo_acc(x, v, m, c, 0 * arm), geo.geo_acc(x, v, m, c, 0 * arm, hrel=5e-5, dV=5e-5))),
    ("B1: step 1e-4 vs halved", lambda x, v, m, c, arm: (geo.geo_acc(x, v, m, c, 0 * arm + 1), geo.geo_acc(x, v, m, c, 0 * arm + 1, hrel=5e-5, dV=5e-5))),
]:
    row = []
    for eps in EPS:
        x, v, m, r = states(eps); n = len(x)
        a1, a2 = f(x, v, m, np.full(n, 2.), np.zeros(n, int))
        row.append(rel(a1, a2, m, r))
    sl = [np.log2(row[k][0] / row[k + 1][0]) for k in range(2)]
    print(f"{name:48s} max rel: " + "  ".join(f"{z[0]:.3e}" for z in row) + f"   mean: " + "  ".join(f"{z[1]:.3e}" for z in row) + f"   slope(log2 ratio) {sl[0]:.2f} {sl[1]:.2f}")
    out[name] = dict(eps=EPS, max=[z[0] for z in row], mean=[z[1] for z in row], slope=sl)
# B1's extra force against the predicted form: -grad(1/2 * 8 U V^2) piece => 4 V^2 grad U (attractive extra ~ 4 V_j^2 m_j/r^2)
x, v, m, r = states(0.0025)
d1 = geo.geo_acc(x, v, m, np.full(len(x), 2.), np.ones(len(x), int)) - geo.geo_acc(x, v, m, np.full(len(x), 2.), np.zeros(len(x), int))
for i, j in ((0, 1), (1, 0)):
    dd = x[:, i] - x[:, j]; rr = np.linalg.norm(dd, axis=1)
    pred = -(4 * (v[:, j] ** 2).sum(1) * m[:, j] / rr ** 3)[:, None] * dd
    print(f"B1-A on body {i}: radial part / (-4 V_j^2 m_j/r^2): median {np.median((d1[:, i]*dd).sum(1)/rr / (-4*(v[:,j]**2).sum(1)*m[:,j]/rr**2)):.3f}; |B1-A - pred|/|pred| median {np.median(np.linalg.norm(d1[:,i]-pred,axis=1)/np.linalg.norm(pred,axis=1)):.3f}")
json.dump(out, open('probe.json', 'w'), indent=1)

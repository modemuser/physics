"""Run 1137: gaps on the lattice of solids for two bodies held at rest (see lab_notes.md)."""
import itertools, math, numpy as np
n = 40; G = np.indices((n,) * 3).astype(float); ax0 = 19.5; XX, YY, ZZ = G[0] - ax0, G[1] - ax0, G[2]; RHO = np.sqrt(XX ** 2 + YY ** 2)
sh = lambda f, o: np.roll(f, shift=(-o[0], -o[1], -o[2]), axis=(0, 1, 2))
TYPES = [d for d in itertools.product((0, 1), repeat=3) if any(d)]; TETS = []
for perm in itertools.permutations(range(3)):
    v = [np.zeros(3, int)]
    for a in perm: w = v[-1].copy(); w[a] = 1; v.append(w)
    TETS.append([tuple(int(q) for q in x) for x in v])
EDG = list(itertools.combinations(range(4), 2))
def Ugrad(rho, z, rods):
    U = 0.0; Ur = 0.0; Uz = 0.0
    for m_, zc in rods:
        z1, z2 = zc - m_, zc + m_; R1 = np.sqrt(rho ** 2 + (z - z1) ** 2); R2 = np.sqrt(rho ** 2 + (z - z2) ** 2); S = R1 + R2
        U = U + 0.5 * np.log((S - 2 * m_) / (S + 2 * m_)); f = 2 * m_ / (S ** 2 - 4 * m_ ** 2); Ur = Ur + f * rho * (1 / R1 + 1 / R2); Uz = Uz + f * ((z - z1) / R1 + (z - z2) / R2)
    return U, Ur, Uz
tq, wq = np.polynomial.legendre.leggauss(300); tq = 0.5 * (tq + 1); wq = 0.5 * wq
def kfun(rho, z, rods, c=6.0):
    """k = - integral from rho to infinity of s (U_rho^2 - U_z^2) ds, by s = rho + c t/(1-t)"""
    out = np.zeros_like(rho)
    for t, w_ in zip(tq, wq):
        s = rho + c * t / (1 - t); _, Ur, Uz = Ugrad(s, z, rods); out -= w_ * c / (1 - t) ** 2 * s * (Ur ** 2 - Uz ** 2)
    return out
def metric(rods):
    U, _, _ = Ugrad(RHO, ZZ, rods); k = kfun(RHO, ZZ, rods); e = np.exp(-2 * U); q = np.exp(2 * k) - 1; rx, ry = XX / RHO, YY / RHO
    g = np.zeros((3, 3, n, n, n)); P = [[rx * rx, rx * ry, 0 * rx], [rx * ry, ry * ry, 0 * rx], [0 * rx, 0 * rx, 1 + 0 * rx]]
    for i in range(3):
        for j in range(3): g[i, j] = e * ((1.0 if i == j else 0.0) + q * P[i][j])
    return g, U, k
def gapsum(g):
    def length(oi, oj):
        dv = np.array(oj) - np.array(oi); gm = 0.5 * (sh(g, oi) + sh(g, oj)) if False else 0.5 * (np.roll(g, shift=(-oi[0], -oi[1], -oi[2]), axis=(2, 3, 4)) + np.roll(g, shift=(-oj[0], -oj[1], -oj[2]), axis=(2, 3, 4)))
        return np.sqrt(sum(dv[a] * dv[b] * gm[a, b] for a in range(3) for b in range(3)))
    tot = {d: np.zeros((n,) * 3) for d in TYPES}
    for v in TETS:
        l = {(i, j): length(v[i], v[j]) for i, j in EDG}; L = lambda i, j: l[(min(i, j), max(i, j))]
        for i, j in EDG:
            kk, ll = [q_ for q_ in range(4) if q_ not in (i, j)]
            ca = (L(i, j) ** 2 + L(i, kk) ** 2 - L(j, kk) ** 2) / (2 * L(i, j) * L(i, kk)); cb = (L(i, j) ** 2 + L(i, ll) ** 2 - L(j, ll) ** 2) / (2 * L(i, j) * L(i, ll)); cg = (L(i, kk) ** 2 + L(i, ll) ** 2 - L(kk, ll) ** 2) / (2 * L(i, kk) * L(i, ll))
            th = np.arccos(np.clip((cg - ca * cb) / np.sqrt((1 - ca ** 2) * (1 - cb ** 2)), -1, 1)); d = tuple(np.array(v[j]) - np.array(v[i])); tot[d] += np.roll(th, shift=v[i], axis=(0, 1, 2))
    out = {}
    for d in TYPES: out[d] = ((2 * math.pi - tot[d]) * length((0, 0, 0), d))
    return out
def tube(K, cx, cy, zlo, zhi, rad):
    s_ = 0.0
    for d, arr in K.items():
        mx, my, mz = G[0] + d[0] / 2 - cx, G[1] + d[1] / 2 - cy, G[2] + d[2] / 2; sel = (np.sqrt(mx ** 2 + my ** 2) < rad) & (mz >= zlo) & (mz < zhi); s_ += float(arr[sel].sum())
    return s_
m1, m2, zc1, zc2 = 0.8, 0.6, 14.0, 26.0; d = zc2 - zc1; F = m1 * m2 / (d ** 2 - (m1 + m2) ** 2); ks = math.log((d ** 2 - (m1 + m2) ** 2) / (d ** 2 - (m1 - m2) ** 2))
both = [(m1, zc1), (m2, zc2)]; rt = np.array([0.3]); print("W1. k near the axis (rho = 0.3): between the bodies (z = 20) %.6f, formula %.6f; beyond the heavier one (z = 6) %.2e; beyond the lighter (z = 34) %.2e" % (kfun(rt, np.array([20.0]), both)[0], ks, kfun(rt, np.array([6.0]), both)[0], kfun(rt, np.array([34.0]), both)[0]), flush=True)
Ks = {}
for name, rods in (("both", both), ("A", [both[0]]), ("B", [both[1]])):
    g, U, k = metric(rods); Ks[name] = gapsum(g); print("   %s: metric and gaps done" % name, flush=True)
    if name == "both": Uax, kax = Ugrad(np.array([0.3] * 5), np.arange(17.5, 22.5) + 0.5, rods)[0], kfun(np.array([0.3] * 5), np.arange(17.5, 22.5) + 0.5, rods)
length_mid = float(np.exp(-Uax + kax).sum())          # proper length of the 5 cells of the line
def pairpart(*a): return tube(Ks["both"], *a) - tube(Ks["A"], *a) - tube(Ks["B"], *a)
mid = pairpart(ax0, ax0, 17.5, 22.5, 3.0); print("W2. tube round the line between the bodies (5 cells, radius 3): sum(gap x length): both %.4f, A alone %.4f, B alone %.4f; pair's part %.4f; over the line's length %.3f: %.5f; -8 pi F = %.5f; ratio %.3f" % (tube(Ks["both"], ax0, ax0, 17.5, 22.5, 3.0), tube(Ks["A"], ax0, ax0, 17.5, 22.5, 3.0), tube(Ks["B"], ax0, ax0, 17.5, 22.5, 3.0), mid, length_mid, mid / length_mid, -8 * math.pi * F, mid / length_mid / (-8 * math.pi * F)))
for rad in (2.0, 4.0, 5.0): print("    the same with radius %.0f: pair's part over length %.5f (ratio %.3f)" % (rad, pairpart(ax0, ax0, 17.5, 22.5, rad) / length_mid, pairpart(ax0, ax0, 17.5, 22.5, rad) / length_mid / (-8 * math.pi * F)))
o1 = pairpart(ax0, ax0, 4.5, 9.5, 3.0); o2 = pairpart(ax0 + 8, ax0, 17.5, 22.5, 3.0); o3 = pairpart(ax0, ax0, 30.5, 35.5, 3.0)
print("W3. pair's part elsewhere, as a fraction of the middle tube's: on the axis beyond the heavier body %.3f; beyond the lighter %.3f; 8 cells off to the side %.3f" % (o1 / mid, o3 / mid, o2 / mid))

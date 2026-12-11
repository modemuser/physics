"""Run 1135: gaps round the links of a lattice cut into solids of four cells (see lab_notes.md)."""
import itertools, math, numpy as np
n = 32; G = np.indices((n,) * 3).astype(float); X = [G[i] - n / 2 for i in range(3)]; r = np.sqrt(sum(x * x for x in X))
k = 2 * np.pi * np.fft.fftfreq(n); k2 = k.reshape(n, 1, 1) ** 2 + k.reshape(1, n, 1) ** 2 + k.reshape(1, 1, n) ** 2
rho = np.exp(-r ** 2 / (2 * 2.5 ** 2)); rho *= 1.2 / rho.sum(); k2s = k2.copy(); k2s[0, 0, 0] = 1; uh = 2 * np.pi * np.fft.fftn(rho) / k2s; uh[0, 0, 0] = 0; u = np.real(np.fft.ifftn(uh)); u = u - u.min()
sh = lambda f, o: np.roll(f, shift=(-o[0], -o[1], -o[2]), axis=(0, 1, 2))            # value at x + o
TYPES = [d for d in itertools.product((0, 1), repeat=3) if any(d)]
TETS = []
for perm in itertools.permutations(range(3)):
    v = [np.zeros(3, int)]
    for a in perm: w = v[-1].copy(); w[a] = 1; v.append(w)
    TETS.append(v)
def gaps(scale_fn):
    """scale_fn(o) = the ruler's factor at x + o (a length is |step| x factor at one end x factor at the other)"""
    fac = {o: scale_fn(o) for o in itertools.product((0, 1), repeat=3)}
    def length(oi, oj): return np.linalg.norm(np.array(oj) - np.array(oi)) * fac[tuple(oi)] * fac[tuple(oj)]
    tot = {d: np.zeros((n,) * 3) for d in TYPES}
    for v in TETS:
        l = {(i, j): length(v[i], v[j]) for i in range(4) for j in range(i + 1, 4)}; L = lambda i, j: l[(min(i, j), max(i, j))]
        for i, j in itertools.combinations(range(4), 2):
            kk, ll = [q for q in range(4) if q not in (i, j)]
            ca = (L(i, j) ** 2 + L(i, kk) ** 2 - L(j, kk) ** 2) / (2 * L(i, j) * L(i, kk)); cb = (L(i, j) ** 2 + L(i, ll) ** 2 - L(j, ll) ** 2) / (2 * L(i, j) * L(i, ll)); cg = (L(i, kk) ** 2 + L(i, ll) ** 2 - L(kk, ll) ** 2) / (2 * L(i, kk) * L(i, ll))
            th = np.arccos(np.clip((cg - ca * cb) / np.sqrt((1 - ca ** 2) * (1 - cb ** 2)), -1, 1)); d = tuple(int(q) for q in (v[j] - v[i])); o = tuple(int(q) for q in v[i])
            tot[d] += np.roll(th, shift=o, axis=(0, 1, 2)) if False else sh(th, tuple(-q for q in o)) * 0 + np.roll(th, shift=o, axis=(0, 1, 2))          # the angle of the solid based at x belongs to the link based at x + o
    eps = {d: 2 * math.pi - tot[d] for d in TYPES}; Kd = sum(eps[d] * np.linalg.norm(d) * fac[(0, 0, 0)] * sh(fac[(0, 0, 0)], d) for d in TYPES); return eps, Kd
one = np.ones((n,) * 3); eps, Kd = gaps(lambda o: one); print("G0. flat space: largest gap over the seven kinds of link %.1e" % max(np.abs(e).max() for e in eps.values()))
psi = 1 + u; eps, Kd = gaps(lambda o: sh(psi, o)); want = 8 * math.pi * float((psi * rho).sum()); out = r > 9
print("G1. paper one's ruler: total of gap x length %.4f; 8 pi sum(psi rho) = %.4f; ratio %.4f (u at the centre %.3f)" % (Kd.sum(), want, Kd.sum() / want, u.max()))
print("G2. beyond 9 cells: gaps add to %.4f (%.2f%% of the total); largest single gap there %.1e, at the centre %.1e" % (Kd[out].sum(), 100 * Kd[out].sum() / Kd.sum(), max(np.abs(e[out]).max() for e in eps.values()), max(np.abs(e[r < 3]).max() for e in eps.values())))
psi1 = (1 + 4 * u) ** 0.25; eps1, Kd1 = gaps(lambda o: sh(psi1, o)); print("G3. ruler right to first order only: beyond 9 cells the gaps add to %.4f (%.1f times G2's); total %.4f" % (Kd1[out].sum(), Kd1[out].sum() / Kd[out].sum(), Kd1.sum()))
# by hand for G3: half the integral of R sqrt(g) outside = -4 sum psi1 lap(psi1) there
lap = lambda f: np.real(np.fft.ifftn(-k2 * np.fft.fftn(f))); print("    continuum's figure for the same region: paper one's ruler %.4f; first-order ruler %.4f" % (float((-4 * psi * lap(psi))[out].sum()), float((-4 * psi1 * lap(psi1))[out].sum())))

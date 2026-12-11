"""Run 1135: gaps round the links of a lattice cut into solids of four cells (see lab_notes.md)."""
import itertools, math, numpy as np
n = 32; G = np.indices((n,) * 3).astype(float); X = [G[i] - n / 2 for i in range(3)]; r = np.sqrt(sum(x * x for x in X))
k = 2 * np.pi * np.fft.fftfreq(n); k2 = k.reshape(n, 1, 1) ** 2 + k.reshape(1, n, 1) ** 2 + k.reshape(1, 1, n) ** 2
mb, Rb = 1.2, 4.0; rs = np.maximum(r, 1e-9); u = np.where(r < Rb, mb / (4 * Rb) * (3 - r ** 2 / Rb ** 2), mb / (2 * rs)); rho = np.where(r < Rb, 3 * mb / (4 * math.pi * Rb ** 3), 0.0)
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
one = np.ones((n,) * 3); eps, Kd = gaps(lambda o: one); print("G0. flat space: largest gap %.1e" % max(np.abs(e).max() for e in eps.values()))
psi = 1 + u; eps, Kd = gaps(lambda o: sh(psi, o)); inn = r < 5.5; mid = (r >= 5.5) & (r < 13); want = 8 * math.pi * float((psi * rho).sum())
print("G4. paper one's ruler: gaps within 5.5 cells add to %.4f; 8 pi sum(psi rho) = %.4f; ratio %.4f (u at the centre %.3f, at the ball's edge %.3f)" % (Kd[inn].sum(), want, Kd[inn].sum() / want, u.max(), mb / (2 * Rb)))
print("G5. between 5.5 and 13 cells: gaps add to %+.4f (%.2f%% of the inner total); largest single gap there %.1e, inside %.1e" % (Kd[mid].sum(), 100 * Kd[mid].sum() / Kd[inn].sum(), max(np.abs(e[mid]).max() for e in eps.values()), max(np.abs(e[inn]).max() for e in eps.values())))
psi1 = (1 + 4 * u) ** 0.25; eps1, Kd1 = gaps(lambda o: sh(psi1, o)); gu2 = (mb / (2 * rs ** 2)) ** 2; cont = float((12 * (1 + 4 * u) ** -1.5 * gu2)[mid].sum())
print("G6. ruler right to first order only: between 5.5 and 13 cells the gaps add to %+.4f; continuum's figure %+.4f (ratio %.3f); that is %.1f%% of the inner total; largest single gap there %.1e" % (Kd1[mid].sum(), cont, Kd1[mid].sum() / cont, 100 * Kd1[mid].sum() / Kd[inn].sum(), max(np.abs(e[mid]).max() for e in eps1.values())))
shells = [(5.5, 7), (7, 9), (9, 11), (11, 13)]
print("    shell by shell (paper one's ruler / first-order ruler / continuum for the latter): " + "; ".join("%g-%g: %+.4f / %+.4f / %+.4f" % (lo, hi, Kd[(r >= lo) & (r < hi)].sum(), Kd1[(r >= lo) & (r < hi)].sum(), float((12 * (1 + 4 * u) ** -1.5 * gu2)[(r >= lo) & (r < hi)].sum())) for lo, hi in shells))

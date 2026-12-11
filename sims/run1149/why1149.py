"""Run 1149: the table of second slopes of sum(gap x length) for uniform changes of the seven kinds of link."""
import itertools, math, numpy as np
TYPES = [d for d in itertools.product((0, 1), repeat=3) if any(d)]; IDX = {d: i for i, d in enumerate(TYPES)}
TETS = []
for perm in itertools.permutations(range(3)):
    v = [np.zeros(3, int)]
    for a in perm: w = v[-1].copy(); w[a] = 1; v.append(w)
    TETS.append(v)
def gaps(sig):
    """sig: seven squared lengths, the same in every cell. Returns the seven gaps."""
    tot = np.zeros(7)
    for v in TETS:
        s2 = lambda i, j: sig[IDX[tuple(int(q) for q in (v[max(i, j)] - v[min(i, j)]))]]; L = lambda i, j: math.sqrt(s2(i, j))
        for i, j in itertools.combinations(range(4), 2):
            kk, ll = [q for q in range(4) if q not in (i, j)]
            ca = (s2(i, j) + s2(i, kk) - s2(j, kk)) / (2 * L(i, j) * L(i, kk)); cb = (s2(i, j) + s2(i, ll) - s2(j, ll)) / (2 * L(i, j) * L(i, ll)); cg = (s2(i, kk) + s2(i, ll) - s2(kk, ll)) / (2 * L(i, kk) * L(i, ll))
            tot[IDX[tuple(int(q) for q in (v[j] - v[i]))]] += math.acos((cg - ca * cb) / math.sqrt((1 - ca ** 2) * (1 - cb ** 2)))
    return 2 * math.pi - tot
sig0 = np.array([float(np.dot(d, d)) for d in TYPES]); print("flat: largest gap %.1e" % np.abs(gaps(sig0)).max())
grad = lambda s: gaps(s) / (2 * np.sqrt(s)); h = 1e-5; H = np.zeros((7, 7))
for j in range(7):
    e = np.zeros(7); e[j] = h; H[:, j] = (grad(sig0 + e) - grad(sig0 - e)) / (2 * h)
big = np.abs(H).max(); print("V1. largest entry of H %.4f; largest asymmetry over it %.1e" % (big, np.abs(H - H.T).max() / big))
rulers = [np.array([d[a] * d[b] * (1 if a == b else 2) for d in TYPES], float) for a in range(3) for b in range(a, 3)]
print("V2. H on the six ruler directions, largest entry over H's: %.1e" % (max(np.abs(H @ v).max() for v in rulers) / big))
sv = np.linalg.svd(H, compute_uv=False); print("V3. singular values of H over the largest:", np.round(sv / sv[0], 8))
m = np.array([{1: 1.0, 2: -1.0, 3: 1.0}[sum(d)] for d in TYPES]); m[[i for i, d in enumerate(TYPES) if sum(d) == 1]] = 1.0
print("    the seventh direction m on the ruler directions:", [float(m @ v) for v in rulers])
w = H @ m; print("    H m is along m: |H m - (m.Hm/m.m) m| over |H m| = %.1e" % (np.linalg.norm(w - (m @ w) / (m @ m) * m) / np.linalg.norm(w)))
eps = gaps(sig0 + 1e-3 * m) ; l = np.sqrt(sig0 + 1e-3 * m)
T = -np.array([[sum(eps[i] * TYPES[i][a] * TYPES[i][b] / l[i] for i in range(7)) for b in range(3)] for a in range(3)])
print("V4. a change of 1e-3 in the seventh direction: gaps", np.round(eps, 6))
print("    six numbers of the cell over the gaps' size: %.1e; sum gap x length over it: %.1e" % (np.abs(T).max() / np.abs(eps).max(), abs((eps * l).sum()) / np.abs(eps).max()))

"""Run 1091: delay of rays through the tilts a resting field lays down (see lab_notes.md)."""
import numpy as np, itertools, json
N = 64; G = np.indices((N,) * 3).astype(float); k1 = 2 * np.pi * np.fft.fftfreq(N); K = [k1.reshape([N if i == a else 1 for i in range(3)]) for a in range(3)]
k2 = K[0] ** 2 + K[1] ** 2 + K[2] ** 2; k2[0, 0, 0] = 1.0
F = np.fft.fftn; IF = lambda f: np.real(np.fft.ifftn(f)); D = lambda f, a: IF(1j * K[a] * F(f))
def invlap(f): h = -F(f) / k2; h[0, 0, 0] = 0; return IF(h)
r2 = lambda c: sum((G[i] - c[i]) ** 2 for i in range(3))
U = 0.3 * np.exp(-r2((26, 30, 32)) / 98.0) + 0.2 * np.exp(-r2((38, 35, 30)) / 72.0)
Lam = invlap(U * U); dU = [D(U, a) for a in range(3)]
chi = [[4 * invlap(dU[a] * dU[b]) for b in range(3)] for a in range(3)]
gau = [[-2 * D(D(Lam, a), b) for b in range(3)] for a in range(3)]
def delay(h, n, start, offdiag):
    t = np.arange(N); idx = tuple((start[i] + n[i] * t) % N for i in range(3)); s = 0.0
    for a in range(3):
        for b in range(3):
            if offdiag and a == b: continue
            s += n[a] * n[b] * h[a][b][idx].sum()
    return -0.5 * s / float(np.dot(n, n))
rs = np.random.default_rng(3); rows = []
for n in ((1, 1, 0), (0, 1, 1), (1, 0, 1), (1, 1, 1), (1, -1, 1), (1, 3, 0), (3, 1, 5)):
    c, gf, gt = [], [], []
    for _ in range(40):
        st = rs.integers(20, 44, 3); c.append(delay(chi, n, st, True)); gf.append(delay(gau, n, st, False)); gt.append(delay(gau, n, st, True))
    c, gf, gt = map(np.array, (c, gf, gt)); rows.append((n, np.abs(c).max(), np.abs(gf).max(), np.abs(gt).max()))
    print("line %-10s largest delay: from the 4 chi tilts %.3e; full relabelling table %.1e; its tilts alone %.3e (%.2f of the first)" % (n, rows[-1][1], rows[-1][2], rows[-1][3], rows[-1][3] / rows[-1][1]))
E = [e for e in itertools.product((-1, 1), repeat=3) if e[0] == 1]
A = np.array([[e[a] * e[b] for (a, b) in ((0, 0), (1, 1), (2, 2), (0, 1), (1, 2), (2, 0))] for e in E])
print("R3. rank of what the four pairs of links see of the six entries: %d; the three lengths enter only as %s" % (np.linalg.matrix_rank(A), A[:, :3].tolist()))
json.dump([[list(map(int, r[0]))] + [float(x) for x in r[1:]] for r in rows], open("res.json", "w"))

"""Run 1044: one doubling up; flips along the momentum directions (see lab_notes.md)."""
import os, json
import numpy as np
HERE = os.path.dirname(os.path.abspath(__file__))
src = open(os.path.join(HERE, "..", "run1042", "octo1042.py")).read().split("# O1")[0]
exec(src)
HERE = os.path.dirname(os.path.abspath(__file__)); OUT = {}
rng = np.random.default_rng(45)
oc = lambda x: x * np.array([1, -1, -1, -1, -1, -1, -1, -1])


def sm(x, y):
    """the same doubling once more: (a, b)(c, d) = (a c - d conj(b), conj(a) d + c b) with octonions"""
    a, b, c, d = x[:8], x[8:], y[:8], y[8:]
    return np.concatenate([om(a, c) - om(d, oc(b)), om(oc(a), d) + om(c, b)])


worst = 0.0; smallest = 1.0
for _ in range(2000):
    x, y = rng.standard_normal(16), rng.standard_normal(16); x /= np.linalg.norm(x); y /= np.linalg.norm(y); n = np.linalg.norm(sm(x, y))
    worst = max(worst, abs(n - 1)); smallest = min(smallest, n)
e = np.eye(16); z = sm(e[3] + e[10], e[6] - e[15])
Ls = np.array([sm((e[3] + e[10]) / np.sqrt(2), e[i]) for i in range(16)]).T
OUT["D1"] = dict(norm_off=float(worst), smallest=float(smallest), zero_divisor=float(np.abs(z).max()), rank=int(np.linalg.matrix_rank(Ls)))
print("D1: 16 numbers, unit times unit: size off by up to %.2f (smallest product %.2f); (e3 + e10)(e6 - e15) = %.1e; multiplying by (e3 + e10)/sqrt2 has rank %d of 16" % (worst, smallest, np.abs(z).max(), np.linalg.matrix_rank(Ls)))
I8 = np.eye(8); U = [Lm(I8[n]) for n in range(1, 8)]; w = 0.0
for a in range(7):
    w = max(w, np.abs(U[a] @ U[a] + I8).max())
    for b in range(a):
        w = max(w, np.abs(U[a] @ U[b] + U[b] @ U[a]).max())
OUT["D2"] = float(w); print("D2: the seven flips square to -1 and anticommute: %.1e" % w)
weyl = lambda p: qm(qm(np.array([np.cos(p[0]), -np.sin(p[0]), 0, 0]), np.array([np.cos(p[1]), 0, -np.sin(p[1]), 0])), np.array([np.cos(p[2]), 0, 0, -np.sin(p[2])]))
emb = lambda q: np.concatenate([q, np.zeros(4)])
body = lambda p: np.cos(p).prod() + np.sin(p).prod()
names = "ijk"
for ax in range(3):
    w3 = 0.0; w4 = 0.0; w4b = 0.0; second = []
    for _ in range(300):
        p = rng.uniform(-1.5, 1.5, 3); b = rng.uniform(-1, 1); mu = rng.uniform(0.1, 1.4); g = np.cos(b) * I8[0] + np.sin(b) * I8[1 + ax]
        ps = p.copy(); ps[ax] -= b
        ph = np.abs(np.angle(np.linalg.eigvals(Lm(g) @ Lm(emb(weyl(p)))))); w3 = max(w3, np.abs(ph - np.arccos(body(ps))).max())
        S = Lm(np.cos(mu) * I8[0] + np.sin(mu) * I8[4]) @ Lm(g) @ Lm(emb(weyl(p))); ph = np.abs(np.angle(np.linalg.eigvals(S)))
        w4 = max(w4, np.abs(ph - np.arccos(np.cos(mu) * body(ps))).max())
        w4b = max(w4b, np.abs(ph - np.arccos(np.cos(mu) * om(g, emb(weyl(p)))[0])).max())
    OUT["D3_" + names[ax]] = float(w3); OUT["D4_" + names[ax]] = (float(w4), float(w4b))
    print("D3: flip along %s, no mass: phases against the body's law at the shifted momentum: %.1e" % (names[ax], w3))
    print("D4: with a mass: against cos(mu) x that law: %.1e; against cos(mu) Re(g w): %.1e" % (w4, w4b))
# the flip along j: how far from a shift
for b in (0.01, 0.1):
    d = []
    for _ in range(200):
        p = rng.uniform(-1, 1, 3); g = np.cos(b) * I8[0] + np.sin(b) * I8[2]; ps = p.copy(); ps[1] -= b
        d.append(abs(np.arccos(om(g, emb(weyl(p)))[0]) - np.arccos(body(ps))))
    print("    flip %.2f along j: phase against the shifted law, largest difference %.1e" % (b, max(d)))
# D5: speeds
print("D5: speed along x of a wave of the body with mass mu (from the law, cos E = cos(mu) (ccc + sss at the shifted momentum)), with and without a flip b along i")
E = lambda p, mu, b: np.arccos(np.cos(mu) * body(p - np.array([b, 0, 0])))
for mu, b in ((0.3, 0.03), (0.3, -0.03), (1.0, 0.1), (1e-9, 0.03)):
    row = []
    for px in (0.0, 0.05, 0.3):
        p = np.array([px, 0.02, 0.01]); h = 1e-6; v = lambda bb: (E(p + [h, 0, 0], mu, bb) - E(p - [h, 0, 0], mu, bb)) / (2 * h); row.append((v(0.0), v(b)))
    print("    mass %.3g, flip %+.2f: speed without / with at p_x = 0, 0.05, 0.3: %s;  -b/tan(mu) = %+.4f" % (mu, b, "  ".join("%+.4f / %+.4f" % r for r in row), -b / np.tan(mu)))
json.dump(OUT, open(os.path.join(HERE, "res_flow.json"), "w"), indent=1)

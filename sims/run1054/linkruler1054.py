"""Run 1054: a ruler for each of the four link directions (see lab_notes.md). Arithmetic only."""
import itertools, json, os
import numpy as np
HERE = os.path.dirname(os.path.abspath(__file__)); OUT = {}
n4 = np.array([(1, 1, 1), (1, -1, -1), (-1, 1, -1), (-1, -1, 1)], float) / np.sqrt(3)
rng = np.random.default_rng(54)


def H(p, m, U):
    L = (1 + U / 2) ** 2; return np.sqrt(m * m + 0.75 * (((n4 @ p) / L) ** 2).sum())


w1 = w2 = 0.0
for _ in range(200):
    p = rng.uniform(-1, 1, 3); m = rng.uniform(0.1, 1); E = H(p, m, np.zeros(4)); v = p / E; h = 1e-6
    s = np.array([-(H(p, m, h * np.eye(4)[a]) - H(p, m, -h * np.eye(4)[a])) / (2 * h) for a in range(4)])
    w1 = max(w1, abs(s.sum() - p @ v), np.abs(s - 0.75 * (n4 @ p) * (n4 @ v)).max())
    # the four numbers against trace and off-diagonals of T_ij = p_i v_j
    T = np.outer(p, v); want = np.array([(T.trace() + sum(n4[a, i] * n4[a, j] * 3 * T[i, j] for i in range(3) for j in range(3) if i != j)) / 4 for a in range(4)])
    w2 = max(w2, np.abs(s - want).max())
OUT["R1"] = float(w1); OUT["R2"] = float(w2)
print("R1: the four link amounts add up to p.v and each is (3/4)(p.n)(v.n): %.1e" % w1)
print("R2: each link amount = (trace + off-diagonal parts along its link) / 4, nothing else: %.1e" % w2)
# which trace-free parts do the four directions see?
basis = {"xy": np.array([[0, 1, 0], [1, 0, 0], [0, 0, 0.]]) / np.sqrt(2), "xz": np.array([[0, 0, 1], [0, 0, 0], [1, 0, 0.]]) / np.sqrt(2), "yz": np.array([[0, 0, 0], [0, 0, 1], [0, 1, 0.]]) / np.sqrt(2),
         "xx-yy": np.diag([1, -1, 0.]) / np.sqrt(2), "2zz-xx-yy": np.diag([-1, -1, 2.]) / np.sqrt(6)}
for k, Bm in basis.items():
    print("   part %-10s seen on the four link directions: %s" % (k, np.round([n @ Bm @ n for n in n4], 4)))
# radiation: share of a circular orbit's trace-free Q''':Q''' in the three off-diagonal parts
def share(Rm):
    t = np.linspace(0, 2 * np.pi, 400, endpoint=False); tot = off = 0.0
    for tt in t:
        x = Rm @ np.array([np.cos(tt), np.sin(tt), 0.0]); dq = Rm @ np.array([-np.sin(tt), np.cos(tt), 0.0])
        Q3 = -4 * (np.outer(x, dq) + np.outer(dq, x))          # third derivative of x_i x_j on a circle, up to a constant
        Q3 = Q3 - np.eye(3) * np.trace(Q3) / 3; tot += (Q3 ** 2).sum(); off += (Q3 ** 2).sum() - (np.diag(Q3) ** 2).sum()
    return off / tot
s_plane = share(np.eye(3)); ss = []
for _ in range(2000):
    A = rng.standard_normal((3, 3)); Qm, _ = np.linalg.qr(A); ss.append(share(Qm))
OUT["R3"] = dict(plane=float(s_plane), mean=float(np.mean(ss)), lo=float(np.min(ss)), hi=float(np.max(ss)))
f = lambda sh: 1 / 6 - 5 / 3 + 2.5 * sh
print("R3: share of the stress's radiation that the three off-diagonal parts carry: orbit in the xy plane %.4f; over 2000 random orientations mean %.4f (between %.3f and %.3f)" % (s_plane, np.mean(ss), np.min(ss), np.max(ss)))
print("    total power over general relativity's: none written %.4f; xy plane %.4f; mean over orientations %.4f (between %.3f and %.3f); all five %.4f" %
      (f(0), f(s_plane), f(np.mean(ss)), f(np.min(ss)), f(np.max(ss)), f(1)))
json.dump(OUT, open(os.path.join(HERE, "res_linkruler.json"), "w"), indent=1)

"""Run 1134: the body's table as a tetrahedron in spin space (see lab_notes.md)."""
import math, numpy as np
rng = np.random.default_rng(23)
def law_table(th, Nf, b):
    """long-wave table from the law with a frame: cos^2 th (n_a.n_b - sin^2 beta (n_a.bh)(n_b.bh))"""
    beta = np.linalg.norm(b); bh = b / beta if beta > 0 else b; return math.cos(th) ** 2 * (Nf @ Nf.T - math.sin(beta) ** 2 * np.outer(Nf @ bh, Nf @ bh))
w1 = w2 = 0.0
for _ in range(200):
    Nf = np.eye(3) + 0.4 * rng.normal(size=(3, 3)); Nf /= np.linalg.norm(Nf, axis=1)[:, None]; b = rng.normal(size=3) * rng.uniform(0.05, 0.8); th = rng.uniform(0, 0.8); beta = np.linalg.norm(b); bh = b / beta
    K = law_table(th, Nf, b); Ns = Nf - (1 - math.cos(beta)) * np.outer(Nf @ bh, bh); G = math.cos(th) ** 2 * Ns @ Ns.T; w1 = max(w1, np.abs(K - G).max())
    for a_, b_ in ((0, 1), (1, 2), (0, 2)):
        la, lb, lab = Ns[a_] @ Ns[a_], Ns[b_] @ Ns[b_], (Ns[a_] - Ns[b_]) @ (Ns[a_] - Ns[b_]); w2 = max(w2, abs(K[a_, b_] - math.cos(th) ** 2 * 0.5 * (la + lb - lab)))
print("V1. 200 random frames, directions, dwells: table against the squashed arrows' products %.1e; off-diagonal entries against the law of cosines %.1e" % (w1, w2))
# V2: from a table to three arrows, then to dwell + unit frame + direction
def from_table(K):
    c2 = np.linalg.eigvalsh(K)[-1] * (1 + 1e-9) + 0.0; c2 = max(c2, np.diag(K).max()); c2 = min(1.0, c2 * 1.0) if c2 <= 1 else c2      # the dwell takes the largest stretch
    G = K / c2; Ns = np.linalg.cholesky(G)                    # rows: three arrows with products G
    # the arrows are unit arrows squashed along one direction bh by cos(beta): Ns = Nf (1 - (1 - cos) bh bh^T), |rows of Nf| = 1
    # so Nf = Ns (1 + (1/cos - 1) bh bh^T): find bh, cos with unit rows
    from scipy.optimize import least_squares
    def unpack(v): bh = v[:3] / np.linalg.norm(v[:3]); return bh, v[3]
    def res(v): bh, cs = unpack(v); Nf = Ns @ (np.eye(3) + (1 / cs - 1) * np.outer(bh, bh)); return (Nf * Nf).sum(1) - 1
    best = None
    for st in range(20):
        v0 = np.concatenate([rng.normal(size=3), [rng.uniform(0.5, 0.99)]]); sol = least_squares(res, v0, bounds=([-np.inf] * 3 + [0.05], [np.inf] * 3 + [1.0]), xtol=1e-15, ftol=1e-15, gtol=1e-15)
        if best is None or np.abs(sol.fun).max() < np.abs(best.fun).max(): best = sol
        if np.abs(best.fun).max() < 1e-12: break
    bh, cs = unpack(best.x); Nf = Ns @ (np.eye(3) + (1 / cs - 1) * np.outer(bh, bh)); return math.acos(math.sqrt(c2)), Nf, bh * math.acos(cs), np.abs(best.fun).max()
ok = 0; worst = 0.0
for _ in range(50):
    R, _ = np.linalg.qr(rng.normal(size=(3, 3))); K = R @ np.diag(1 - rng.uniform(0.02, 0.3, 3)) @ R.T; th, Nf, b, miss = from_table(K); err = np.abs(law_table(th, Nf, b) - K).max(); ok += err < 1e-9; worst = max(worst, err)
print("V2. 50 random positive tables -> three arrows -> dwell, unit frame, direction -> the law: %d of 50 give the table back to 1e-9; worst %.1e" % (ok, worst))

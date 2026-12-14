"""Run 2441: version (P) on arrays, thirty ticks; two slits; three turn phases; a moving start."""
import sys
import numpy as np
from physics import e8, particles as P
from physics.e8 import Root
from physics.machine import tick

Wm = tick.tick_matrix(); ROW = np.array(e8.THETA) @ np.array(e8.CARTAN)
N, TS, D, M = 30, 6, 1.0, 31
XJ = np.array([0.5, 0.5, -0.5, -0.5])
idx = np.indices((M, M, M, M))
X = 0.5 * (idx[0] + idx[1] - idx[2] - idx[3])
SUMC = idx.sum(0)


def bits(r, n):
    x = np.array(r, dtype=np.int64); out = []
    for _ in range(n):
        x = Wm @ x; out.append(int(ROW @ x))
    return out


def factor(rule):
    F = np.ones((4, 4), complex)
    for l in range(4):
        for j in range(4):
            if l != j:
                F[l, j] = {"U": 1j, "Q": 1j ** ((l - j) % 4), "C": 1.0}[rule]
    return F


def run(g, rule, slits, k=0.0):
    F = factor(rule)
    a = np.zeros((4, M, M, M, M), complex); a[0, 0, 0, 0, 0] = 1.0
    for t in range(N):
        b = np.empty_like(a)
        for j in range(4):
            b[j] = a[j] if g[t] == 0 else sum(F[l, j] * a[l] for l in range(4))
            b[j] = np.roll(b[j], 1, axis=j) * np.exp(1j * k * XJ[j]) * 0.5
        a = b
        if t + 1 == TS:
            a = a * np.isin(X, slits)[None]
    return a.sum(0)


def profile(psi_a, psi_b):
    cross = 2 * (psi_a * np.conj(psi_b)).real
    xs = np.arange(-N / 2, N / 2 + 0.5, 0.5)
    prof = np.array([cross[(X == x) & (SUMC == N)].sum() for x in xs])
    tot = (np.abs(psi_a + psi_b) ** 2).sum()
    keep = np.abs(prof) > 1e-4 * max(tot, 1e-300)
    s = np.sign(prof[keep]); xk = xs[keep]
    changes = int(np.sum(np.diff(s) != 0))
    spacing = float((xk[-1] - xk[0]) / changes) if changes else float("nan")
    dshare = float(-cross[cross < 0].sum() / max(np.abs(cross).sum(), 1e-300))
    return changes, spacing, dshare


def fringe(g, rule, k=0.0):
    A, B = run(g, rule, [-D], k), run(g, rule, [D], k)
    return profile(A, B)


if __name__ == "__main__":
    part = sys.argv[1]
    kinds = {}
    for r in e8.ROOTS:
        kinds.setdefault(P.particle(Root(r)).name, r)
    if part == "omega":
        print("kind  omega | (changes, spacing, destructive share) for U  Q  C")
        for nm, r in sorted(kinds.items(), key=lambda kv: sum(1 for v in bits(kv[1], 30) if v)):
            g = bits(r, N); om = sum(1 for v in g if v) / N
            res = [fringe(g, rule) for rule in ("U", "Q", "C")]
            print(f"{nm:6s} {om:.3f} | " + "  ".join(f"({c:2d}, {s:5.2f}, {d:.2f})" for c, s, d in res), flush=True)
    else:
        for nm in ("e", "Q", "W"):
            g = bits(kinds[nm], N)
            for rule in ("U", "Q"):
                row = [fringe(g, rule, k) for k in (0.0, np.pi / 4, np.pi / 2, 3 * np.pi / 4)]
                print(f"{nm:3s} {rule}: k = 0, pi/4, pi/2, 3pi/4 -> " + "  ".join(f"({c:2d}, {s:5.2f})" for c, s, _ in row), flush=True)

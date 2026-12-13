"""run2355: free filling by the swap's binding from a deuteron; no order of places, no sign."""
import collections, json, math, time
import numpy as np
from physics import e8
from physics.matter import slots as S
t0 = time.time()
R = [tuple(r) for r in e8.ROOTS]; N = len(R); idx = {r: i for i, r in enumerate(R)}
A = np.array(R, dtype=np.int64); C8 = np.array(e8.CARTAN, dtype=np.int64)
IP = A @ C8 @ A.T
# g(a, b): paths along r stay in the roots; with contents all roots a step a -> a - r needs <a, r> = 1
def g(i, j):
    a, b = A[i], A[j]; tot = 0.0
    for k in range(N):
        r = A[k]; L = 1
        for s in (1, -1):
            x, y = a, b
            while True:
                x2, y2 = x - s * r, y + s * r
                if tuple(x2) in idx and tuple(y2) in idx:
                    L += 1; x, y = x2, y2
                    if L > 10: break
                else: break
        tot += 2 * math.cos(math.pi / (L + 1))
    return tot
# F1: by pairing class, from a sample, then the full table from the class values (checked on the sample)
byp = collections.defaultdict(set)
rng = np.random.default_rng(0)
for _ in range(400):
    i, j = rng.integers(N, size=2); byp[int(IP[i, j])].add(round(g(i, j), 9))
print(f"F1: g by pairing (sample of 400 pairs, {time.time()-t0:.0f}s):", {k: sorted(v) for k, v in sorted(byp.items())}, flush=True)
assert all(len(v) == 1 for v in byp.values())
f = {k: next(iter(v)) for k, v in byp.items()}
G = np.vectorize(lambda p: f[int(p)])(IP)
p0, n0 = next((p, n) for p in S.protons() for n in S.neutrons() if tuple(x + y for x, y in zip(p, n)) in S.places())
filled = [idx[p0], idx[n0]]; levels = [(2, None)]; tot = 2
while tot < N:
    rest = [i for i in range(N) if i not in set(filled)]
    E = G[np.ix_(rest, filled)].sum(1)
    top = E.max(); cls = [rest[k] for k in range(len(rest)) if abs(E[k] - top) < 1e-9]
    filled += cls; tot += len(cls); levels.append((len(cls), float(top / len(filled[:-len(cls)]))))
    print(f"  level {len(levels):2d}: +{len(cls):3d} -> {tot:3d}; binding per filled partner {top/ (tot-len(cls)):.4f} (total {top:.1f})", flush=True)
MEAS = [2, 8, 20, 28, 50, 82, 126, 184]
run = list(np.cumsum([l[0] for l in levels]))
print("running counts:", [int(x) for x in run], " measured among them:", [m for m in MEAS if m in run], flush=True)
json.dump({"g_by_pairing": {str(k): v for k, v in f.items()}, "levels": levels, "running": [int(x) for x in run]},
          open("sims/run2355/results.json", "w"), indent=1)

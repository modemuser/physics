"""Run 1288 part B: wall at ONE place, firing only once every P ticks (P = 3L is one lap of a wire). One damaged copy, two clean copies (majority = clean)."""
import numpy as np, json
import importlib.util, sys
sys.argv=['x']
exec(open('sims/run1288/run.py').read().split("R = {}")[0])   # step, back, wall helpers only
rng = np.random.default_rng(12880)
out = {}
for L in (4, 8, 16, 32):
    n = 3 * L
    for P in (1, L, 3 * L, 6 * L):
        Hz = 60 * 3 * L if P <= 3*L else 30*3*L
        res = []
        for X in rng.integers(0, 2, (6, L, 3), dtype=np.uint8):
            B = n; C = X.copy(); D = np.repeat(X[None], B, 0); D.reshape(B, -1)[np.arange(B), np.arange(B)] ^= 1
            healed = np.full(B, -1)
            for t in range(1, Hz + 1):
                C = step(C); D = step(D)
                if t % P == 0: D[:, 0, :] = C[0, :]
                eq = (D == C[None]).reshape(B, -1).all(1); nw = eq & (healed < 0); healed[nw] = t
                if (healed >= 0).all(): break
            res.append(healed)
        h = np.concatenate(res); ok = h >= 0
        out[f"L{L}_P{P}"] = {"flips": int(len(h)), "healed": int(ok.sum()), "horizon": Hz, "median_heal": (float(np.median(h[ok])) if ok.any() else None)}
        print(L, P, out[f"L{L}_P{P}"], flush=True)
json.dump(out, open('sims/run1288/results_b.json', 'w'), indent=1)

# T5d: are the zero-quasi-energy sets of the ring's cycle surfaces? Count zero crossings along random lines (a point set is
# missed by a random line almost surely; a surface is crossed O(1) times). One hand at m = 0 and both hands with m = 0.01.
import sys, json, numpy as np
sys.path.insert(0, '<local-path>')
from t5c import cycle, rings, GAIN   # reuses the batch cycle (t5c's module-level scan is guarded below)
rng = np.random.default_rng(5)
t = np.linspace(0, 1, 4001)
res = {}
for ri in (2, 6, 13, 16, 0, 12, 22):
    rec = []
    for case in ('L m=0', 'both m=0.01'):
        cross = []; mins = []
        for _ in range(6):
            a = rng.uniform(0, 4*np.pi, 3); d = rng.normal(size=3); d /= np.linalg.norm(d)
            K = a[None] + (t[:, None])*4*np.pi*d[None]
            if case == 'L m=0': D, gs = cycle(ri, K, 0.0, hands='L')
            else: D, gs = cycle(ri, K, 0.01)
            p = np.min(np.abs(np.angle(np.linalg.eigvals(D))), axis=1)
            # local minima below 2e-3 with V shape (neighbours larger)
            lm = [i for i in range(1, len(t)-1) if p[i] < p[i-1] and p[i] < p[i+1] and p[i] < 2e-3]
            cross.append(len(lm)); mins.append(float(p.min()))
        rec.append((case, cross, [round(x, 6) for x in mins]))
        print(f"ring {ri:2d} {case:12s}: zero touchings per random line {cross}; min |omega| per line {[f'{x:.1e}' for x in mins]}")
    res[ri] = rec
json.dump(res, open('<local-path>', 'w'), indent=1)

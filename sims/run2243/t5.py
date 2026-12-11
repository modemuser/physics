# T5: the day of each ring of the turn (thirty ticks, the lagged combined step of CRY-1104/1130) at the node classes.
import sys, json, numpy as np
sys.path.insert(0, '<local-path>')
from ringsetup import *
classes = [(0,0,0),(0,0,2),(0,1,1),(0,1,3),(1,0,1),(1,0,3),(1,1,0),(1,1,2)]
rng = np.random.default_rng(7)
qs = [rng.normal(size=3) for _ in range(3)]; qs = [1e-3*q/np.linalg.norm(q) for q in qs]
def phases(M): return np.angle(np.linalg.eigvals(M))
tol = 1e-7
out = {}
# W^30 check (equal ticks, ring 22-like but a plain tick): nodes kept trivially
for ri in range(23):
    row = {}
    for c in classes:
        k0 = np.pi*np.array(c, float)
        D0, gs = day(ri, k0, 0.0)
        n0 = int(np.sum(np.abs(phases(D0)) < tol))
        # count near-zero phases at k0+q, and the largest such |phase|/|q| among those that moved
        nq = []; sl = []
        for q in qs:
            ph = phases(day(ri, k0+q, 0.0)[0])
            nq.append(int(np.sum(np.abs(ph) < tol)))
            small = np.sort(np.abs(ph))[:n0]
            sl.append(float(small.max()/np.linalg.norm(q)) if n0 else 0.0)
        disp = n0 - min(nq)   # dispersive bands touching 0 at k0
        Dm, _ = day(ri, k0, 0.01)
        wmin = float(np.min(np.abs(phases(Dm))))
        row[str(c)] = dict(mult0=n0, flat_near=min(nq), dispersive_touching=disp, max_slope_per_day=max(sl), rest_min_omega_m001=wmin)
    out[ri] = dict(L=len(gs), gains=gs, classes=row)
    s = ' '.join(f"{row[str(c)]['dispersive_touching']:2d}/{row[str(c)]['rest_min_omega_m001']:.4f}" for c in classes)
    print(f"ring {ri:2d} L={len(gs):2d} | per class (disp. bands touching 0 at m=0 / smallest |omega| per day at m=0.01): {s}")
json.dump(out, open('<local-path>', 'w'), indent=1, default=float)

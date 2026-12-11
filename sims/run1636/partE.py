"""run1636 part E: bodies of several places, every tick marked (q=1): total mass vs size; horizon radius M/2 vs the body's own radius."""
import sys, json, numpy as np
sys.path.insert(0, '<local-path>')
from partA import *
out = []
def ball(rho2):   # all lattice sites with |x|^2 <= rho2 (doubled coords: |c|^2/4 cubes^2)
    pts = []
    for a in range(-12, 13):
        for b in range(-12, 13):
            for c in range(-12, 13):
                if a % 2 == b % 2 == c % 2 and (a*a + b*b + c*c) <= 4 * rho2: pts.append((a, b, c))
    return pts
for rho in (0.0, 0.9, 1.0, 1.5, 2.0, 2.5, 3.0):
    pts = ball(rho * rho) if rho > 0 else [(0, 0, 0)]
    for q in (1.0, 0.5):
        if len(pts) > 130 and q != 1.0: continue
        sol = cluster_solve(pts, q)
        mtot = sum(q * sol['In'][sol['ix'][p]] for p in pts)
        M = 12 * mtot / np.pi
        V = len(pts) / 2; rv = (3 * V / (4 * np.pi)) ** (1 / 3)
        # far-field check at an axis point
        x = (2 * 40, 0, 0); u = 1 - 2 * field(sol, x)
        out.append(dict(rho=rho, places=len(pts), q=q, m_total=mtot, M=M, horizon_radius_M_over_2=M / 2, radius_of_equal_volume=rv,
                        ratio=M / 2 / rv, far_check_U_over_M_over_r=2 * u / (M / 40)))
        print(out[-1], flush=True)
json.dump(out, open('<local-path>', 'w'), indent=1, default=float)

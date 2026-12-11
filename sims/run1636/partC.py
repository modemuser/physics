"""run1636 part C: relaxation in time. Mean-field (expected counts) dynamics of the walker rule, body switched on at t=0 from the uniform state.
A[s,c] = ticks arriving at place s from neighbour direction c. Update: leaving along z: O = s_y (In/16 + A[:,z]/2); arrives at nb[s,z] from direction REV[z].
Bits the same with source q*(tick arrivals)(In_a/16 + A_a/2)."""
import sys, json, time, numpy as np
sys.path.insert(0, '<local-path>')
from lib import *
R = int(sys.argv[1]) if len(sys.argv) > 1 else 24
q = 1.0; T = 1.0
sites, idx, nb = build(R); N = len(sites)
iB = idx[R, R, R]
Ta = np.full((N, 8), T / 16); Tb = np.full((N, 8), T / 16)
valid = [nb[:, z] >= 0 for z in range(8)]
sa = np.ones(N); sa[iB] = 1 - q
def step(A, Bb):
    In = A.sum(1); Ib = Bb.sum(1)
    Anew = np.full((N, 8), T / 16); Bnew = np.full((N, 8), T / 16)
    for z in range(8):
        Oa = sa * (In / 16 + A[:, z] / 2)
        Ob = (Ib / 16 + Bb[:, z] / 2) + (1 - sa) * (In / 16 + A[:, z] / 2)      # bits scatter + converted ticks scatter as bits
        v = valid[z]
        Anew[nb[v, z], REV[z]] = Oa[v]; Bnew[nb[v, z], REV[z]] = Ob[v]
    return Anew, Bnew
# probe places on the axis at r = 1,2,3,4,6,8 cubes
probes = {r: idx[R + 2 * r, R, R] for r in (1, 2, 3, 4, 6, 8) if 2 * r < R - 1}
steady_idx = idx
import scipy.sparse.linalg as spl
A_, rhs, s_, *_ = solve_static(R, [(0, 0, 0)], q, sites=sites, idx=idx, nb=nb)
Inf = spl.spsolve(A_.tocsc(), rhs)
tmax = int(sys.argv[2]) if len(sys.argv) > 2 else 6000
rec = {r: [] for r in probes}; ts = []; tot_dev = []
t0 = time.time()
for t in range(tmax + 1):
    if t % 5 == 0:
        ts.append(t)
        In = Ta.sum(1)
        for r, i in probes.items(): rec[r].append(1 - 2 * In[i] / T)       # u from arrivals (ordinary places)
    Ta, Tb = step(Ta, Tb)
print('time', time.time() - t0)
Ineq = Ta.sum(1)
res = dict(R=R, tmax=tmax, ts=ts, u_final_box={r: float(1 - 2 * Inf[i] / T) for r, i in probes.items()},
           u_end={r: rec[r][-1] for r in probes}, rec={str(r): rec[r] for r in probes},
           max_dev_from_box_solution=float(np.abs(Ineq - Inf)[np.arange(N) != iB].max()),
           total_arrivals_minus_T_max=float(np.abs(Ta.sum(1) + Tb.sum(1) - T).max()), In_B_end=float(Ta.sum(1)[iB]), In_B_box=float(Inf[iB]))
json.dump(res, open(f'<local-path>', 'w'))
print({k: v for k, v in res.items() if k not in ('ts', 'rec')})

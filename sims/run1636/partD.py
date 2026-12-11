"""run1636 part D: stochastic walker simulation, R=8 (side 8 cubes), q=1 body at centre; compare time-averaged arrival counts with the exact sparse box solution.
Integer walkers. Reservoir injects Poisson(lam) walkers per boundary link per tick per species, lam = Tscale/16 (Tscale = total n at reservoir). """
import sys, json, time, numpy as np
sys.path.insert(0, '<local-path>')
from lib import *
import scipy.sparse.linalg as spl
R = 8; q = float(sys.argv[1]) if len(sys.argv) > 1 else 1.0
Tscale = float(sys.argv[2]) if len(sys.argv) > 2 else 320.0
nt = int(sys.argv[3]) if len(sys.argv) > 3 else 40000
burn = 3000
rng = np.random.default_rng(12345)
sites, idx, nb = build(R); N = len(sites); iB = idx[R, R, R]
valid = [nb[:, z] >= 0 for z in range(8)]
lam = Tscale / 16
A = rng.poisson(lam, (N, 8)); Bb = rng.poisson(lam, (N, 8))
P8 = np.full(8, 1 / 8)
def scatter(arr):
    """arr[N,8] arrivals (by arrival direction z) -> leaving counts along each direction: extra-back Bin(arr, 1/2), rest uniform over 8."""
    back = rng.binomial(arr, 0.5)
    rest = arr - back
    out = rng.multinomial(rest.reshape(-1), P8).reshape(N, 8, 8).sum(1)      # sum over arrival directions of uniform draws
    out = out + back                                                     # extra back along the arrival link
    return out
sumA = np.zeros(N); sumB = np.zeros(N); sumA2 = np.zeros(N); cnt = 0; marks = 0
t0 = time.time(); blocks = []
for t in range(nt):
    # body conversion on arrival: each arriving tick converted with chance q (before scattering)
    conv = rng.binomial(A[iB], q)
    if t >= burn: marks += conv.sum()
    A[iB] -= conv; Bb[iB] += conv
    Oa = scatter(A); Ob = scatter(Bb)
    Anew = rng.poisson(lam, (N, 8)); Bnew = rng.poisson(lam, (N, 8))
    for z in range(8):
        v = valid[z]
        Anew[nb[v, z], REV[z]] = Oa[v, z]; Bnew[nb[v, z], REV[z]] = Ob[v, z]
    A, Bb = Anew, Bnew
    if t >= burn:
        ia = A.sum(1); ib = Bb.sum(1)
        sumA += ia; sumB += ib; cnt += 1
        if (t - burn) % 2000 == 1999: blocks.append((sumA / cnt).copy())
print('time', time.time() - t0)
meanA = sumA / cnt; meanB = sumB / cnt
# exact solution (T = Tscale): arrivals In (ticks) of ordinary places; bits = T - ... ; at body arrivals In=exact
Aex, rhs, s, *_ = solve_static(R, [(0, 0, 0)], q, T=Tscale, sites=sites, idx=idx, nb=nb)
Inx = spl.spsolve(Aex.tocsc(), rhs)
# per-place error from block variation
bl = np.array(blocks); err = bl.std(0, ddof=1) / np.sqrt(len(bl)) + 1e-12
z = (meanA - Inx) / err
shell = np.abs(sites).max(1)
res = dict(R=R, q=q, Tscale=Tscale, nt=nt, burn=burn, blocks=len(bl),
           In_B_sim=float(meanA[iB]), In_B_exact=float(Inx[iB]), In_B_over_T_exact=float(Inx[iB] / Tscale),
           marks_per_tick_sim=float(marks / (nt - burn)), marks_per_tick_exact=float(q * Inx[iB]),
           total_mean_dev=float(np.abs(meanA + meanB - Tscale).mean()), total_mean_dev_max=float(np.abs(meanA + meanB - Tscale)[shell < R - 1].max()),
           z_rms=float(np.sqrt((z ** 2).mean())), z_max=float(np.abs(z).max()),
           rel_dev_rms=float(np.sqrt((((meanA - Inx) / Inx) ** 2).mean())),
           shells=[dict(maxcoord=int(c), n=int((shell == c).sum()), sim=float(meanA[shell == c].mean()), exact=float(Inx[shell == c].mean())) for c in range(1, R, 2)])
print(json.dumps({k: v for k, v in res.items() if k != 'shells'}, indent=0))
for sh in res['shells']: print(sh)
json.dump(res, open(f'<local-path>', 'w'), indent=1)

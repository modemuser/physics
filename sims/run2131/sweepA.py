import numpy as np, json, time
from partA import orbit
from rules import accA
import dash
M = 1.0; Ks = [256, 1024, 4096, 2**14, 2**16, 2**18, 2**20, 2**22, 2**24]
cases = []
for eps in (0.01, 0.005):
    for K in Ks: cases.append((eps, K, 0.02, False))
    cases += [(eps, np.inf, 0.02, False), (eps, np.inf, 0.005, False), (eps, np.inf, 0.0, True)]
eps_, K_, ellf, ex = map(np.array, zip(*cases)); a = M / eps_; e = 0.3
t = time.time()
adv, EL = orbit(K_, np.maximum(ellf, 1e-9) * a, M, a, np.full(len(a), e), 8, 20000, exact=ex, tag='A orbits', rec=True)
res = []
for k, c in enumerate(cases):
    pred = 6 * np.pi * M / (a[k] * (1 - e * e)); ad = adv[k]
    E, L = EL[:, k, 0], EL[:, k, 1]
    res.append(dict(eps=c[0], K=('inf' if np.isinf(c[1]) else int(c[1])), ell=c[2], point=bool(c[3]), n_peri=len(ad),
                    adv=float(np.mean(ad)) if len(ad) else None, adv_sd=float(np.std(ad)) if len(ad) > 1 else None, pred_6pi=pred,
                    E_span=float(E.max() - E.min()), E_drift=float(E[-1] - E[0]), L_span_rel=float((L.max() - L.min()) / L[0]), L_drift_rel=float((L[-1] - L[0]) / L[0])))
print('orbits %.1f s' % (time.time() - t))
# Newton's fall: from rest at r0 = a to a/2
fall = []
for eps in (0.01, 0.005):
    av = M / eps; KK = np.array([1024, 4096, 2**14, 2**16, 2**18, 2**20, 2**22, 2**24, np.inf, np.inf]); exf = np.zeros(len(KK), bool); exf[-1] = True
    n = len(KK); x = np.zeros((n, 3)); x[:, 0] = av; v = np.zeros((n, 3)); ell = np.full(n, 0.02 * av)
    tN = np.pi / 2 * np.sqrt(av ** 3 / (2 * M)) * (1 + 2 / np.pi * np.sqrt(0.5 * 0.5))  # placeholder, replaced below
    # Newton's time from r0 to r0/2 from rest: t = sqrt(r0^3/(2M)) (acos(sqrt(1/2)) + sqrt(1/2 * 1/2))
    tN = np.sqrt(av ** 3 / (2 * M)) * (np.arccos(np.sqrt(0.5)) + 0.5)
    dt = tN / 20000; tcross = np.full(n, np.nan); tt = 0.0; rprev = np.full(n, av)
    def acc(x, v):
        o = np.empty_like(x); o[~exf] = accA(x[~exf], v[~exf], M, KK[~exf], ell[~exf]); o[exf] = accA(x[exf], v[exf], M, None, None, exact=True); return o
    for s in range(30000):
        k1x, k1v = v, acc(x, v); k2x, k2v = v + dt / 2 * k1v, acc(x + dt / 2 * k1x, v + dt / 2 * k1v)
        k3x, k3v = v + dt / 2 * k2v, acc(x + dt / 2 * k2x, v + dt / 2 * k2v); k4x, k4v = v + dt * k3v, acc(x + dt * k3x, v + dt * k3v)
        x = x + dt / 6 * (k1x + 2 * k2x + 2 * k3x + k4x); v = v + dt / 6 * (k1v + 2 * k2v + 2 * k3v + k4v); tt += dt
        r = np.linalg.norm(x, axis=1); hit = np.isnan(tcross) & (r <= av / 2)
        tcross[hit] = tt - dt * (av / 2 - r[hit]) / (rprev[hit] - r[hit]); rprev = r
        if not np.isnan(tcross).any(): break
    for k in range(n):
        fall.append(dict(eps=eps, K=('inf' if np.isinf(KK[k]) else int(KK[k])), point=bool(exf[k]), t_fall=float(tcross[k]), t_newton=float(tN)))
json.dump(dict(orbits=res, fall=fall), open('resA.json', 'w'), indent=1)
dash.update('A fall', 1.0, {'note': 'done'})
print(json.dumps(res, indent=0)[:200]); print('done')

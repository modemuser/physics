"""(a) Secular drift of EIH's 1PN momentum P and of Q = G - int P dt, for EIH, D2, B0, static.
12 binaries: q in {0.25, 0.5} x e in {0.3, 0.5} x eps in {0.01, 0.005, 0.0025}; 10 orbits; 8000 steps/orbit."""
import json, sys, time, numpy as np
from rules import *
from dash import Dash

QS = (0.25, 0.5); ES = (0.3, 0.5); EPS = (0.01, 0.005, 0.0025); NORB = 10; SPO = 8000; EVERY = 4
grid = [(q, e, eps) for eps in EPS for q in QS for e in ES]
m1 = np.array([1 / (1 + q) for q, e, eps in grid]); m2 = 1 - m1
aa = np.array([1 / eps for q, e, eps in grid]); ee = np.array([e for q, e, eps in grid])
x0, v0, m = initial(m1, m2, aa, ee); T = 2 * np.pi * aa ** 1.5; dt = T / SPO
mu = m1 * m2; vN = np.sqrt(1 / aa)
RUN = sys.argv[1].split(',') if len(sys.argv) > 1 else ['EIH', 'D2', 'B0', 'static_nodt']
TAG = sys.argv[2] if len(sys.argv) > 2 else ''
D = Dash('run2130 (a): is the 1PN momentum kept?' + TAG, RUN,
         'Prediction: D2 drifts no more than EIH (eps^2); B0 and static drift at 1PN (eps^1).', fn=f'progress{TAG}.json', page=f'dashboard{TAG}.html')

def cumtrap(y, t):  # y (T,...), t (T,)
    c = np.zeros_like(y); c[1:] = np.cumsum((y[1:] + y[:-1]) / 2 * np.diff(t)[(slice(None),) + (None,) * (y.ndim - 1)], 0); return c

def orbit_drift(t, Y, tp, wp):
    """Y (T,2): orbit averages over windows [tp_k, tp_k+1]; increments rotated by -varpi; returns
    |mean rotated increment| per orbit, |lab linear-fit slope| per orbit, and the averages."""
    C = cumtrap(Y, t); Ci = np.stack([np.interp(tp, t, C[:, j]) for j in (0, 1)], 1)
    avg = np.diff(Ci, axis=0) / np.diff(tp)[:, None]; inc = np.diff(avg, axis=0)
    w = wp[1:-1]  # the periastron between the two windows
    c, s = np.cos(-w), np.sin(-w); rot = np.stack([c * inc[:, 0] - s * inc[:, 1], s * inc[:, 0] + c * inc[:, 1]], 1)
    k = np.arange(len(avg)); slope = np.array([np.polyfit(k, avg[:, j], 1)[0] for j in (0, 1)])
    return np.linalg.norm(rot.mean(0)), np.linalg.norm(slope), avg

res = {}
for rule in RUN:
    t0 = time.time()
    X, V, t = integrate(RULES[rule], x0, v0, m, dt, NORB * SPO, every=EVERY, progress=D.prog(rule))
    D.timing(rule, time.time() - t0)
    c = conserved(X, V, m); Pint = None; rows = []
    for k, (q, e, eps) in enumerate(grid):
        tt = t[:, k]; tp, wp = periastra(tt, c['rel'][:, k])
        P = c['P'][:, k]; PN = c['PN'][:, k]
        Q = c['G'][:, k] - cumtrap(P, tt)          # centre of mass minus the integral of P: constant if dG/dt = P
        norm = mu[k] * vN[k]
        dP, sP, _ = orbit_drift(tt, P, tp, wp); dN, sN, _ = orbit_drift(tt, PN, tp, wp)
        dQ, sQ, _ = orbit_drift(tt, Q, tp, wp)
        E = c['E'][:, k]; EN = mu[k] / (2 * aa[k])
        Cn = cumtrap(E, tt); Eav = np.diff(np.interp(tp, tt, Cn)) / np.diff(tp)
        dE = np.polyfit(np.arange(len(Eav)), Eav, 1)[0] / EN
        prec = np.mean(np.diff(wp) - 2 * np.pi)
        rows.append(dict(rule=rule, q=q, e=e, eps=eps, DP=dP / norm, DP_fit=sP / norm, DPN=dN / norm,
                         DQ=dQ / (norm * T[k]), DQ_fit=sQ / (norm * T[k]), dE=dE,
                         Posc=float(np.ptp(P, 0).max() / norm), norbits=len(tp) - 1, prec_over_GR=prec / (6 * np.pi * eps / (1 - e * e))))
    res[rule] = rows; D.rows(rule, rows)
    print(rule, f"{time.time()-t0:.0f}s", flush=True)
json.dump(res, open(f'drift{TAG}.json', 'w'), indent=1)

# exponent fits: D ~ eps^p over the three eps
print("\nD_P = |secular Delta P per orbit| / (mu vN)  [orbit frame]; D_Q likewise for Q = G - int P; fitted power of eps")
out = []
for rule in res:
    for q in QS:
        for e in ES:
            rr = [r for r in res[rule] if r['q'] == q and r['e'] == e]; ep = np.array([r['eps'] for r in rr])
            line = dict(rule=rule, q=q, e=e)
            for key in ('DP', 'DQ', 'DPN', 'dE'):
                y = np.abs(np.array([r[key] for r in rr])); line[key] = list(y)
                line['p_' + key] = float(np.polyfit(np.log(ep), np.log(y), 1)[0])
            line['prec_over_GR'] = [r['prec_over_GR'] for r in rr]
            out.append(line)
            print(f"{rule:6} q={q:<4} e={e}: D_P = " + ", ".join(f"{v:.2e}" for v in line['DP']) + f" (p={line['p_DP']:.2f});  D_Q = "
                  + ", ".join(f"{v:.2e}" for v in line['DQ']) + f" (p={line['p_DQ']:.2f});  Newtonian D_PN p={line['p_DPN']:.2f};  "
                  + "prec/GR " + ", ".join(f"{v:.4f}" for v in line['prec_over_GR']), flush=True)
json.dump(out, open(f'drift_fits{TAG}.json', 'w'), indent=1)
D.done(out)

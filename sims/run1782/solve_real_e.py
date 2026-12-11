"""Run 1782 part B, real amounts with the charged leptons tied (e takes the down type's amounts, on its own base (sqrt2, 2/9)).
(1) R8h+e, either branch: hop, (A, delta) free per quark sector, split t = 1/s_d free: 9 unknowns, 10 targets (8 quark + the electron's two
    mass ratios at 1e-4).  Started from every R8h solution (solve_real.json) and from random points.
(2) R8h+e on the electron's Koide branch (+++), where Q = (3 + 2S)/9 is the hop share: the electron's (S, R) held to an absolute
    tolerance eps; the theorem of exact.py says eps -> 0 forces the down amounts equal; the scan eps = 1e-1 ... 1e-6 shows the cost
    (min quark chi^2), by continuation from loose to tight.
(3) R8w+e: whole weighting; the electron's table Mwhole(sqrt2, 2/9, h_d) is fixed by h_d (the scale of h drops out): 8 unknowns, 10
    targets; started from every R8w solution and random points.
Output solve_real_e_output.txt, solve_real_e.json."""
import sys, json, numpy as np
from scipy.optimize import least_squares
from lib import *
out = []
def say(*a):
    s = " ".join(str(x) for x in a); print(s); sys.stdout.flush(); out.append(s)
rng = np.random.default_rng(17821)
NST = int(sys.argv[1]) if len(sys.argv) > 1 else 300
R = json.load(open('<local-path>'))
RES = {}
def sp(z): return float(np.max(np.abs(np.abs(z)/np.mean(np.abs(z)) - 1)))
def tabs_h(x):
    au, du, ad, dd, t = x[0:3], x[3], x[4:7], x[7], x[8]
    return Mz(au*np.exp(-1j*du)), Mz(ad*np.exp(-1j*dd)), zhop(*KOIDE, t*ad)

# (1)
def res1(x, js):
    Mu, Md, ze = tabs_h(x); return np.r_[quark_res(mix(Mu, Md), js), lepton_res(lb(Mz(ze))[1])]
starts = [(np.r_[s['x'], 1/0.81], s['js']) for s in R['R8h']['sols']]
for k in range(NST):
    su, sd = rng.uniform(0.3, 1.0, 2)
    starts.append((np.r_[su*(1 + 0.4*rng.normal(size=3)), rng.uniform(-np.pi, np.pi), sd*(1 + 0.4*rng.normal(size=3)),
                         rng.uniform(-np.pi, np.pi), rng.uniform(0.6, 2.0)], (1, -1)[k % 2]))
mins = []
for x0, js in starts:
    r = least_squares(lambda x: res1(x, js), x0, method='trf', max_nfev=3000)
    mins.append((2*r.cost, r.x, js, r.fun))
mins.sort(key=lambda m: m[0])
say(f"(1) R8h+e (either sign of the electron's eigenvalues): {len(starts)} starts; lowest chi^2: {[round(m[0], 4) for m in mins[:8]]}")
for c2, x, js, f in mins[:3]:
    Mu, Md, ze = tabs_h(x); Me = Mz(ze); me = lb(Me)[1]
    say(f"   chi^2 {c2:.4f}: {summary(mix(Mu, Md))}; quark residuals {np.round(f[:8], 3)}; electron log errors {np.round(f[8:]*SIGL, 7)};"
        f" Q_e {koideQ(me):.8f}; electron eigenvalues {np.round(np.linalg.eigvalsh(Me), 5)}; down eigenvalues {np.round(np.linalg.eigvalsh(Md), 5)};"
        f" spreads up {sp(np.diag(Mu, 1).tolist() + [Mu[2, 0]]):.3f} down {sp(np.diag(Md, 1).tolist() + [Md[2, 0]]):.3f}; s_d = {1/x[8]:.4f}")
RES['R8h+e'] = [dict(chi2=m[0], x=m[1].tolist(), js=m[2], res=m[3].tolist()) for m in mins[:5]]

# (2) Koide branch of the electron, scan eps
say("(2) electron on its Koide branch (+++): S_e = 3/2 and R_e = R_E0 held to an absolute eps; min quark chi^2 (continuation loose -> tight):")
x = np.array(mins[0][1]); js = mins[0][2]
scan = []
for eps in (1e-1, 3e-2, 1e-2, 3e-3, 1e-3, 3e-4, 1e-4, 1e-5, 1e-6):
    def res2(y):
        Mu, Md, ze = tabs_h(y); S, Rr = SR(ze)
        return np.r_[quark_res(mix(Mu, Md), js), (S - S_E0)/eps, (Rr - R_E0)/eps]
    best = None
    for x0 in [x] + [x*(1 + 0.02*rng.normal(size=9)) for _ in range(6)]:
        r = least_squares(res2, x0, method='trf', max_nfev=4000)
        if best is None or r.cost < best.cost: best = r
    x = best.x; Mu, Md, ze = tabs_h(x); q = float(np.sum(best.fun[:8]**2))
    ad = x[4:7]; g = np.prod(np.abs(ad))/np.mean(ad**2)**1.5
    say(f"   eps {eps:.0e}: min total chi^2 {2*best.cost:.4g}, quark part {q:.4g}; down amounts spread {sp(ad):.4f} (g = {g:.6f});"
        f" {summary(mix(Mu, Md))}; electron eigenvalues {np.round(np.linalg.eigvalsh(Mz(ze)), 5)}")
    scan.append(dict(eps=eps, chi2=2*best.cost, chi2q=q, spread_d=sp(ad), g=g))
RES['koide_branch_scan'] = scan

# (3) whole weighting
def tabs_w(x):
    hu = np.r_[1, x[0:2]]; hd = np.r_[1, x[4:6]]
    return Mwhole(2*np.sin(x[2]), x[3], hu), Mwhole(2*np.sin(x[6]), x[7], hd), Mwhole(*KOIDE, hd)
def res3(x, js):
    Mu, Md, Me = tabs_w(x); return np.r_[quark_res(mix(Mu, Md), js), lepton_res(lb(Me)[1])]
starts = [(np.array(s['x']), s['js']) for s in R['R8w']['sols']]
for k in range(NST):
    starts.append((np.r_[1 + 0.4*rng.normal(size=2), rng.uniform(0.2, 1.4), rng.uniform(-np.pi, np.pi),
                         1 + 0.4*rng.normal(size=2), rng.uniform(0.2, 1.4), rng.uniform(-np.pi, np.pi)], (1, -1)[k % 2]))
mins = []
for x0, js in starts:
    r = least_squares(lambda x: res3(x, js), x0, method='trf', max_nfev=3000)
    mins.append((2*r.cost, r.x, js, r.fun))
mins.sort(key=lambda m: m[0])
say(f"(3) R8w+e: {len(starts)} starts; lowest chi^2: {[round(m[0], 3) for m in mins[:8]]}")
for c2, x, js, f in mins[:3]:
    Mu, Md, Me = tabs_w(x); me = lb(Me)[1]
    say(f"   chi^2 {c2:.4g}: {summary(mix(Mu, Md))}; quark residuals {np.round(f[:8], 2)}; electron log errors {np.round(f[8:]*SIGL, 6)};"
        f" Q_e {koideQ(me):.7f}; h_d = {np.round(np.r_[1, x[4:6]], 4)}")
RES['R8w+e'] = [dict(chi2=m[0], x=m[1].tolist(), js=m[2], res=m[3].tolist()) for m in mins[:5]]
json.dump(RES, open('<local-path>', 'w'), indent=1)
open('<local-path>', 'w').write("\n".join(out) + "\n")

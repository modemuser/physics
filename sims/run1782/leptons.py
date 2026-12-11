"""Run 1782: complex amounts shared with the leptons, everything at once.
Unknowns: the quark hops z^u, z^d (12 reals, 2 a rephasing) and the neutrinos' base (r_nu, psi_nu): z^nu = r_nu e^{i psi_nu} z^u.
The electron: z^e = r e^{i psi} z^d with (r, psi) solved exactly for the electron's Koide branch (S = 3/2, R = R_E0); both roots of psi tried.
Targets: 8 quark numbers, the neutrinos' ratio of splittings (m2^2 - m1^2)/(m3^2 - m1^2) = 0.0296 (memory; mass = sigma^2), the three
PMNS angles (memory: 0.31, 0.55, 0.022).  12 unknowns that the observables see, 12 targets: square.
Output leptons_output.txt."""
import sys, numpy as np
from scipy.optimize import least_squares
from lib import *
out = []
def say(*a):
    s = " ".join(str(x) for x in a); print(s); sys.stdout.flush(); out.append(s)
rng = np.random.default_rng(17826)
NST = int(sys.argv[1]) if len(sys.argv) > 1 else 300
SIGP = dict(s12=0.04, s23=0.04, s13=0.03, dm=0.03); DM = 0.0296
def zs(x): return x[0:3]*np.exp(1j*x[3:6]), x[6:9]*np.exp(1j*x[9:12])
def electron(zd, branch):
    S = np.sum(np.abs(zd)**2); r = np.sqrt(S_E0/S); P = np.prod(zd); rho = r**3*abs(P)
    if rho < abs(R_E0): return None, rho - abs(R_E0)
    ang = branch*np.arccos(R_E0/rho); psi = (ang - np.angle(P))/3
    return r*np.exp(1j*psi)*zd, 0.0
def res(x, js, branch):
    zu, zd = zs(x[:12]); q = quark_res(mix(Mz(zu), Mz(zd)), js)
    ze, short = electron(zd, branch)
    if ze is None: return np.r_[q, np.full(4, 1e3*(1 - short))]
    zn = x[12]*np.exp(1j*x[13])*zu
    p = pmns(Mz(ze), Mz(zn)); mn = p['mn']
    dm = (mn[1]**2 - mn[0]**2)/(mn[2]**2 - mn[0]**2)
    return np.r_[q, np.log(p['s12']/PMNS['s12'])/SIGP['s12'], np.log(p['s23']/PMNS['s23'])/SIGP['s23'],
                 np.log(max(p['s13'], 1e-12)/PMNS['s13'])/SIGP['s13'], np.log(max(dm, 1e-12)/DM)/SIGP['dm']]
mins = []
for k in range(NST):
    js = (1, -1)[k % 2]; br = (1, -1)[(k//2) % 2]
    x0 = np.r_[rng.uniform(0.6, 1.1, 3), rng.uniform(-np.pi, np.pi, 3), rng.uniform(0.6, 1.1, 3), rng.uniform(-np.pi, np.pi, 3),
               rng.uniform(0.5, 1.5), rng.uniform(-np.pi, np.pi)]
    r = least_squares(lambda x: res(x, js, br), x0, method='trf', max_nfev=4000)
    mins.append((2*r.cost, r.x, js, br, r.fun))
mins.sort(key=lambda m: m[0])
say(f"{NST} starts; lowest chi^2 (12 residuals in tolerances): {[round(m[0], 3) for m in mins[:10]]}")
def wrap(a): return (a + np.pi) % (2*np.pi) - np.pi
for c2, x, js, br, f in mins[:4]:
    zu, zd = zs(x[:12]); ze, _ = electron(zd, br); zn = x[12]*np.exp(1j*x[13])*zu
    p = pmns(Mz(ze), Mz(zn)); mn = p['mn']
    th = wrap(np.angle(zu) - np.angle(zd)); thm = np.angle(np.sum(np.exp(1j*th)))
    spm = lambda z: float(np.max(np.abs(np.abs(z)/np.mean(np.abs(z)) - 1)))
    say(f"  chi^2 {c2:.4g}: {summary(mix(Mz(zu), Mz(zd)))}; PMNS {p['s12']:.4f} {p['s23']:.4f} {p['s13']:.5f};"
        f" splitting ratio {(mn[1]**2-mn[0]**2)/(mn[2]**2-mn[0]**2):.4f}; residuals {np.round(f, 2)}")
    say(f"     moduli spread up {spm(zu):.3f} down {spm(zd):.3f}, relative phase spread {np.max(np.abs(wrap(th-thm))):.3f};"
        f" electron Q {koideQ(lb(Mz(ze))[1]):.8f}, ratio errors {np.round(lepton_res(lb(Mz(ze))[1])*SIGL, 9)}; neutrino masses/m3 {np.round(mn/mn[2], 4)}")
open('<local-path>', 'w').write("\n".join(out) + "\n")

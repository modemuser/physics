"""Run 1783 part C: is the needed amount a SMOOTH function of the frames a day, with the electron held too?
The rule phi(F) is taken in absolute phase (the electron's form (sqrt2, 2/9) is fixed, so the quark gauge b, gamma is physical for it);
each quark sector keeps (s, delta). Targets: 8 quark numbers + the electron's (S, R) on its Koide branch (+++), 1e-5 absolute (equivalent to the two mass ratios on that branch).
Classes: L0 1 + cF; L1 p(1 + cF); Q0 1 + c1 F + c2 F^2; Q1 p(...); H2 1 + i k F + q F^2 (phi(-F) = conj phi(F));
H3 1 + i k F + q F^2 + i k3 F^3; C0 1 + c1 F + c2 F^2 + c3 F^3 (square: 10 for 10).
Output polyfits_koide_output.txt, polyfits.json."""
import sys, json, numpy as np, multiprocessing as mp
from scipy.optimize import least_squares
from lib83 import *
SIGL = 1e-4
def phi_of(cls, p):
    if cls == 'L0': return (lambda F: 1 + (p[0] + 1j*p[1])*F), 2
    if cls == 'L1': return (lambda F: p[2]*(1 + (p[0] + 1j*p[1])*F)), 3
    if cls == 'Q0': return (lambda F: 1 + (p[0] + 1j*p[1])*F + (p[2] + 1j*p[3])*F**2), 4
    if cls == 'Q1': return (lambda F: p[4]*(1 + (p[0] + 1j*p[1])*F + (p[2] + 1j*p[3])*F**2)), 5
    if cls == 'H2': return (lambda F: 1 + 1j*p[0]*F + p[1]*F**2), 2
    if cls == 'H3': return (lambda F: 1 + 1j*p[0]*F + p[1]*F**2 + 1j*p[2]*F**3), 3
    if cls == 'C0': return (lambda F: 1 + (p[0] + 1j*p[1])*F + (p[2] + 1j*p[3])*F**2 + (p[4] + 1j*p[5])*F**3), 6
NP = dict(L0=2, L1=3, Q0=4, Q1=5, H2=2, H3=3, C0=6)
def model(cls, x):
    n = NP[cls]; ph, _ = phi_of(cls, x[:n]); su, du, sd, dd = x[n:n+4]
    pu = ph(F_U); pd = ph(F_D)
    zu = zs(su, du, pu); zd = zs(sd, dd, pd); ze = (1/np.sqrt(2))*np.exp(-2j/9)*pd
    return zu, zd, ze
def res(cls, x, with_e=True):
    zu, zd, ze = model(cls, x); r = quark_res(mix(Mz(zu), Mz(zd)))
    if not with_e: return r
    S, R = SR(ze)          # the electron on its KOIDE branch (+++): its (S, R) held, 1e-5 absolute
    return np.r_[r, (S - SR_E[0])/1e-5, (R - SR_E[1])/1e-5]
def run(args):
    cls, seed, with_e = args; rng = np.random.default_rng(seed); n = NP[cls]; best = []
    for k in range(40):
        p0 = 0.3*rng.normal(size=n)
        if cls in ('L1', 'Q1'): p0[-1] = rng.uniform(0.8, 1.2)
        if cls in ('L0', 'L1', 'Q0', 'Q1', 'C0') and k % 2 == 0: p0[1] = rng.choice([0.25, -0.25, 0.28, -0.28]) + 0.03*rng.normal()
        x0 = np.r_[p0, rng.uniform(0.6, 1.2), rng.uniform(-np.pi, np.pi), rng.uniform(0.6, 1.2), rng.uniform(-np.pi, np.pi)]
        try:
            r = least_squares(lambda x: res(cls, x, with_e), x0, method='trf', max_nfev=2500)
        except Exception:
            continue
        best.append((float(np.sum(r.fun**2)), r.x.tolist()))
    best.sort(key=lambda t: t[0]); return best[:5]
if __name__ == '__main__':
    jobs = [(cls, s, True) for cls in ('L0', 'L1', 'Q0', 'Q1', 'H2', 'H3', 'C0') for s in range(10)]
    with mp.Pool(10) as P: R = P.map(run, jobs)
    out = []
    def say(*a):
        s = " ".join(str(v) for v in a); print(s); out.append(s)
    J = {}
    for (cls, s, _), r in zip(jobs, R): J.setdefault(cls, []).extend(r)
    store = {}
    for cls in ('L0', 'L1', 'Q0', 'Q1', 'H2', 'H3', 'C0'):
        L = sorted(J[cls], key=lambda t: t[0]); n = NP[cls]
        say(f"\n== {cls}: unknowns {n + 4} for 10 targets (8 quark, 2 electron); 400 starts; lowest distinct minima:")
        seen = []; store[cls] = []
        for c2, x in L:
            if any(abs(c2 - t) < 1e-3 for t in seen): continue
            seen.append(c2)
            x = np.array(x); f = res(cls, x); zu, zd, ze = model(cls, x); r = mix(Mz(zu), Mz(zd)); ev = np.linalg.eigvalsh(Mz(ze))
            ph, _ = phi_of(cls, x[:n]); tab = ph(np.array([-1, 0, 1, 2, 3.]))
            say(f"  chi^2 {c2:10.3f}: params {np.round(x[:n], 4)}; A_u^2 {(2*x[n])**2:.3f} d_u {x[n+1]:+.3f} A_d^2 {(2*x[n+2])**2:.3f} d_d {x[n+3]:+.3f}")
            say(f"      quark residuals {np.round(f[:8], 2)}; electron (S, R) residuals {np.round(f[8:]*1e-5, 7)}; electron eigenvalues {np.round(ev, 4)}")
            say(f"      |V| {r['Vus']:.4f} {r['Vcb']:.4f} {r['Vub']:.5f} J {r['J']:+.3e}; phi(-1..3) = {[complex(round(v.real, 4), round(v.imag, 4)) for v in tab]}")
            store[cls].append(dict(chi2=c2, x=x.tolist(), res=f.tolist()))
            if len(seen) >= 4: break
    json.dump(store, open('polyfits_koide.json', 'w'), indent=1)
    open('polyfits_koide_output.txt', 'w').write("\n".join(out) + "\n")

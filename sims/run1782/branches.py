"""Run 1782: the sign branches.  Masses are squares of the eigenvalues, so a table can keep the masses with an eigenvalue of
either sign.  In the hop weighting the spectrum is fixed by (S, R) exactly (exact.py), and for each sign pattern of the
eigenvalues (trace 3 > 0) the measured ratios give one (S, R).  Four patterns per sector: (+++), (-++) lightest negative,
(+-+) middle negative, (--+) both light negative.  Koide's Q = (3 + 2S)/9 is the hop share only on (+++).
For every pair of branches (up, down): solve the 4 mixing targets with (S, R) of both sectors held EXACTLY (as 4 equations):
  real amounts ((A, delta) free): 8 unknowns, 8 equations;  complex amounts: 12 unknowns (2 a rephasing), 8 equations, then
  the point nearest to equal amounts.
Also: where the solutions of solve_real (R8h) and complex_class sit.  Output branches_output.txt, branches.json."""
import sys, json, itertools, numpy as np
from scipy.optimize import least_squares, minimize
from lib import *
out = []
def say(*a):
    s = " ".join(str(x) for x in a); print(s); sys.stdout.flush(); out.append(s)
rng = np.random.default_rng(17823)
NST = int(sys.argv[1]) if len(sys.argv) > 1 else 200

def SR_from(ratios_light_mid, signs):
    sig = np.sqrt(np.r_[ratios_light_mid, 1.0])*np.array(signs, float)
    lam = 3*sig/sig.sum(); S = (np.sum(lam**2) - 3)/2; R = (np.prod(lam) - 1 + S)/2
    return S, R, lam
BR = {'+++': (1, 1, 1), '-++': (-1, 1, 1), '+-+': (1, -1, 1), '--+': (-1, -1, 1)}
UP = (MQ['u'], MQ['c']); DN = (MQ['d'], MQ['s']); EL = ratios(ME0)
say("(S, R) for each branch (exact given the ratios; the ratios are the guide values):")
TAB = {}
for nm, rr in (('up', UP), ('down', DN), ('e', EL)):
    for b, sg in BR.items():
        S, R, lam = SR_from(rr, sg); TAB[(nm, b)] = (S, R)
        say(f"   {nm:4s} {b}: S = {S:.6f}, R = {R:.6f}, eigenvalues {np.round(lam, 5)}; g = R/(cos-free) |prod| bound: needs |R| <= (S/3)^1.5 = {(S/3)**1.5:.5f}")
say(f"   check: e (+++) gives S = 3/2, R = R_E0 = {R_E0:.6f}: {abs(TAB[('e','+++')][0]-1.5) < 1e-9 and abs(TAB[('e','+++')][1]-R_E0) < 1e-9}")

def sr_res(z, S0, R0):
    S, R = SR(z); return np.array([(S - S0)/1e-3, (R - R0)/1e-3])     # held to 1e-9 in the end
def ckm_res(zu, zd, js):
    r = mix(Mz(zu), Mz(zd)); return quark_res(r, js)[4:]
def real_z(x): return x[0:3]*np.exp(-1j*x[3]), x[4:7]*np.exp(-1j*x[7])
def cplx_z(x): return x[0:3]*np.exp(1j*x[3:6]), x[6:9]*np.exp(1j*x[9:12])
def full_res(zf, x, bu, bd, js):
    zu, zd = zf(x)
    return np.r_[sr_res(zu, *TAB[('up', bu)]), sr_res(zd, *TAB[('down', bd)]), ckm_res(zu, zd, js)]
def wrap(a): return (a + np.pi) % (2*np.pi) - np.pi
def nonuni(x):
    zu, zd = cplx_z(x)
    m = lambda z: np.sum((np.abs(z)/np.mean(np.abs(z)) - 1)**2)
    th = wrap(np.angle(zu) - np.angle(zd)); thm = np.angle(np.sum(np.exp(1j*th)))
    return m(zu) + m(zd) + np.sum(wrap(th - thm)**2)
def spreads(zu, zd):
    th = wrap(np.angle(zu) - np.angle(zd)); thm = np.angle(np.sum(np.exp(1j*th)))
    sp = lambda z: float(np.max(np.abs(np.abs(z)/np.mean(np.abs(z)) - 1)))
    return sp(zu), sp(zd), float(np.max(np.abs(wrap(th - thm))))

RES = {}
for bu, bd in itertools.product(BR, BR):
    # real
    nreal = 0; best = None; rsols = []
    for k in range(NST):
        js = (1, -1)[k % 2]
        Su, Ru = TAB[('up', bu)]; Sd, Rd = TAB[('down', bd)]
        x0 = np.r_[np.sqrt(Su/3)*(1 + 0.3*rng.normal(size=3)), rng.uniform(-np.pi, np.pi),
                   np.sqrt(Sd/3)*(1 + 0.3*rng.normal(size=3)), rng.uniform(-np.pi, np.pi)]
        r = least_squares(lambda x: full_res(real_z, x, bu, bd, js), x0, method='trf', max_nfev=2000, xtol=1e-15, ftol=1e-15, gtol=1e-15)
        c = float(np.sum(r.fun**2))
        if best is None or c < best[0]: best = (c, r.x, js)
        if np.max(np.abs(r.fun)) < 1e-6:
            zu, zd = real_z(r.x); key = tuple(np.round(np.sort(np.abs(zu)), 4)) + tuple(np.round(np.sort(np.abs(zd)), 4))
            if key not in [q[0] for q in rsols]: rsols.append((key, r.x, js))
    # complex
    csols = []
    for k in range(NST//2):
        js = (1, -1)[k % 2]
        Su, Ru = TAB[('up', bu)]; Sd, Rd = TAB[('down', bd)]
        x0 = np.r_[np.sqrt(Su/3)*(1 + 0.2*rng.normal(size=3)), rng.uniform(-np.pi, np.pi, 3),
                   np.sqrt(Sd/3)*(1 + 0.2*rng.normal(size=3)), rng.uniform(-np.pi, np.pi, 3)]
        r = least_squares(lambda x: full_res(cplx_z, x, bu, bd, js), x0, method='trf', max_nfev=2000, xtol=1e-15, ftol=1e-15, gtol=1e-15)
        if np.max(np.abs(r.fun)) < 1e-6: csols.append((r.x, js))
    cbest = None
    for x0, js in csols[:25]:
        cons = {'type': 'eq', 'fun': lambda x, js=js: full_res(cplx_z, x, bu, bd, js)*1e-3}
        try:
            r = minimize(nonuni, x0, constraints=[cons], method='SLSQP', options=dict(maxiter=400, ftol=1e-13))
        except Exception:
            continue
        if np.max(np.abs(full_res(cplx_z, r.x, bu, bd, js))) < 1e-4 and (cbest is None or r.fun < cbest[0]): cbest = (r.fun, r.x, js)
    line = f"up {bu} down {bd}: real: {len(rsols)} solutions (min chi^2 {best[0]:.3g})"
    entry = dict(real_n=len(rsols), real_chi2=best[0], real=[], complex_n=len(csols))
    for key, x, js in rsols:
        zu, zd = real_z(x); su, sd, _ = spreads(zu, zd)
        entry['real'].append(dict(x=x.tolist(), js=js, spread=[su, sd]))
    if rsols:
        line += "; spreads (up, down) " + ", ".join(f"({e['spread'][0]:.3f}, {e['spread'][1]:.3f})" for e in entry['real'])
    line += f" | complex: {len(csols)} of {NST//2} starts solved"
    if cbest:
        zu, zd = cplx_z(cbest[1]); su, sd, sth = spreads(zu, zd)
        line += f"; nearest to equal: U = {cbest[0]:.4f}, moduli spread up {su:.3f} down {sd:.3f}, phase spread {sth:.3f}"
        entry['complex_best'] = dict(U=cbest[0], x=cbest[1].tolist(), js=cbest[2], spreads=[su, sd, sth])
    say(line)
    RES[bu + '|' + bd] = entry

# where do the earlier solutions sit?
def branch_of(M):
    ev = np.linalg.eigvalsh(M); o = np.argsort(np.abs(ev)); s = np.sign(ev[o])
    if s[2] < 0: s = -s
    return ''.join('+' if v > 0 else '-' for v in s)
try:
    R = json.load(open('<local-path>'))
    bs = []
    for s in R['R8h']['sols']:
        x = np.array(s['x']); zu, zd = x[0:3]*np.exp(-1j*x[3]), x[4:7]*np.exp(-1j*x[7])
        bs.append((branch_of(Mz(zu)), branch_of(Mz(zd))))
    say("branches of solve_real's R8h solutions (up, down):", bs)
except Exception as e:
    say("solve_real.json not read:", e)
json.dump(RES, open('<local-path>', 'w'), indent=1)
open('<local-path>', 'w').write("\n".join(out) + "\n")

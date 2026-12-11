"""Run 1782: the one overdetermined sub-class that came close (found in extra.py, not predicted): amounts linear in the frames a day
with a COMPLEX slope, h = 1 + c F, (A, delta) free per sector (6 unknowns, 8 targets).
(a) many starts: the distinct minima (c, A, delta, chi^2, residuals);
(b) c purely imaginary (5 unknowns): h(-F) = conj h(F), the opposite root carries the conjugate amount;
(c) the pure phase h = e^{i k F}: exact by hand: F_d - F_u = 2 on every side, so the relative phase pattern is uniform and each
    sector's pattern is a rephasing plus a shift of delta: V is a permutation (checked numerically);
(d) with the charged leptons tied: h_e = p (1 + c F_d) on the electron's base (sqrt2, 2/9), p real free (the normalisation the quarks
    do not see); 7 unknowns, 10 targets (electron's two ratios at 1e-4);
(e) the neutrinos then: h_nu = p (1 + c F_u) on (sqrt2, 0.4783): PMNS.
Output lead_output.txt, lead.json."""
import sys, json, numpy as np
from scipy.optimize import least_squares
from lib import *
out = []
def say(*a):
    s = " ".join(str(x) for x in a); print(s); sys.stdout.flush(); out.append(s)
rng = np.random.default_rng(17825)
NST = int(sys.argv[1]) if len(sys.argv) > 1 else 600

def tabs(x, imag_only=False):
    c = (1j*x[0]) if imag_only else (x[0] + 1j*x[1]); o = 1 if imag_only else 2
    return Mz(zhop(2*x[o], x[o+1], 1 + c*F_U)), Mz(zhop(2*x[o+2], x[o+3], 1 + c*F_D)), c
def fit(imag_only, nst):
    mins = []
    for k in range(nst):
        js = (1, -1)[k % 2]
        n0 = [] if imag_only else [0.3*rng.normal()]
        x0 = np.r_[0.3*rng.normal(), n0, rng.uniform(0.3, 1.1), rng.uniform(-np.pi, np.pi), rng.uniform(0.3, 1.1), rng.uniform(-np.pi, np.pi)]
        r = least_squares(lambda x: quark_res(mix(*tabs(x, imag_only)[:2]), js), x0, method='trf', max_nfev=3000)
        c2 = float(np.sum(r.fun**2))
        Mu, Md, c = tabs(r.x, imag_only)
        key = (round(c2, 2), round(abs(c.real), 3), round(abs(c.imag), 3))
        if key not in [m[0] for m in mins]: mins.append((key, c2, r.x, js, r.fun))
    mins.sort(key=lambda m: m[1])
    return mins
RES = {}
for imag_only, lab in ((False, '(a) h = 1 + c F, c complex'), (True, '(b) h = 1 + i k F, k real')):
    mins = fit(imag_only, NST if not imag_only else NST//2)
    say(f"{lab}, (A, delta) free: {NST if not imag_only else NST//2} starts; the lowest distinct minima:")
    RES[lab] = []
    for key, c2, x, js, f in mins[:6]:
        Mu, Md, c = tabs(x, imag_only); rr = mix(Mu, Md)
        o = 1 if imag_only else 2
        zu = np.diag(Mu, 1); zd = np.diag(Md, 1)
        say(f"   chi^2 {c2:.3f}: c = {c.real:+.4f}{c.imag:+.4f}i; A_u^2 {(2*x[o])**2:.3f}, delta_u {x[o+1]:+.4f}; A_d^2 {(2*x[o+2])**2:.3f},"
            f" delta_d {x[o+3]:+.4f}; J sign {js:+d}")
        say(f"      {summary(rr)}; residuals {np.round(f, 2)}")
        say(f"      |h_u| on (12),(13),(23) {np.round(np.abs(1 + c*np.array([1, 0, -1])), 4)}, arg {np.round(np.angle(1 + c*np.array([1, 0, -1])), 4)};"
            f" |h_d| {np.round(np.abs(1 + c*np.array([3, 2, 1])), 4)}, arg {np.round(np.angle(1 + c*np.array([3, 2, 1])), 4)}")
        RES[lab].append(dict(chi2=c2, c=[c.real, c.imag], x=x.tolist(), js=js, res=f.tolist()))

# (c) pure phase
worst = 0
for _ in range(200):
    k = rng.uniform(-2, 2); Au, Ad = rng.uniform(0.5, 2, 2); du, dd = rng.uniform(-np.pi, np.pi, 2)
    rr = mix(Mz(zhop(Au, du, np.exp(1j*k*F_U))), Mz(zhop(Ad, dd, np.exp(1j*k*F_D))))
    V = np.abs(rr['V']); worst = max(worst, np.min([np.max(np.abs(V - np.eye(3)[list(p)])) for p in
                                                   [(0, 1, 2), (0, 2, 1), (1, 0, 2), (1, 2, 0), (2, 0, 1), (2, 1, 0)]]))
say(f"(c) pure phase h = e^(i k F): |V| differs from a permutation by at most {worst:.2e} over 200 random (k, A, delta): no mixing (as by hand)")

# (d) leptons tied, from the best minima of (a)
lab = '(a) h = 1 + c F, c complex'
say("(d) charged leptons tied: h_e = p (1 + c F_d) on (sqrt2, 2/9), p free; quarks and electron fitted together (7 unknowns, 10 targets)")
best = None
seeds = RES[lab][:6]
for sd in seeds:
    for p0 in (0.8, 1.0, 1.2):
        x0 = np.r_[sd['x'], p0]; js = sd['js']
        def res(x):
            Mu, Md, c = tabs(x[:6]); me = lb(Mz(zhop(*KOIDE, x[6]*(1 + c*F_D))))[1]
            return np.r_[quark_res(mix(Mu, Md), js), lepton_res(me)]
        r = least_squares(res, x0, method='trf', max_nfev=4000)
        if best is None or r.cost < best[0]: best = (r.cost, r.x, js, r.fun)
x = best[1]; Mu, Md, c = tabs(x[:6]); Me = Mz(zhop(*KOIDE, x[6]*(1 + c*F_D))); me = lb(Me)[1]
say(f"   min chi^2 {2*best[0]:.4g}: c = {c:.4f}, p = {x[6]:.4f}; {summary(mix(Mu, Md))}; quark residuals {np.round(best[3][:8], 2)};"
    f" electron log errors {np.round(best[3][8:]*SIGL, 6)}, Q_e {koideQ(me):.7f}, electron eigenvalues {np.round(np.linalg.eigvalsh(Me), 4)}")
# electron alone given the quark best (no refit): best p
x0 = RES[lab][0]['x']; c0 = RES[lab][0]['c'][0] + 1j*RES[lab][0]['c'][1]
r = least_squares(lambda p: lepton_res(lb(Mz(zhop(*KOIDE, p[0]*(1 + c0*F_D))))[1]), [1.0])
say(f"   (quark best unchanged, p alone fitted to the electron: log errors {np.round(r.fun*SIGL, 5)})")
# (e) neutrinos
for p in (x[6],):
    Mn = Mz(zhop(*NU, p*(1 + c*F_U))); pm = pmns(Me, Mn)
    say(f"(e) neutrinos h_nu = p (1 + c F_u) on (sqrt2, 0.4783): PMNS sin^2 {pm['s12']:.4f} {pm['s23']:.4f} {pm['s13']:.5f} (guide 0.31, 0.55, 0.022);"
        f" neutrino masses / m3 {np.round(pm['mn']/pm['mn'][2], 5)}")
json.dump(RES, open('<local-path>', 'w'), indent=1)
open('<local-path>', 'w').write("\n".join(out) + "\n")

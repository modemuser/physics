"""Run 1782 part B, complex amounts (hop weighting; (A, delta) absorbed: only z_b = s conj(u) h_b matter for the quarks).
(1) solutions of the 8 quark targets (12 real unknowns, 2 of them a rephasing): random starts;
(2) the point of the solution set nearest to equal amounts: minimise U = sum_X sum_b (|z^X_b|/mean_X - 1)^2 + sum_b (theta_b - mean)^2,
    theta_b = arg z^u_b - arg z^d_b (rephasing-invariant up to a common shift), with the 8 targets as equality constraints (SLSQP);
(3) the electron on its POSITIVE branch (all eigenvalues >= 0, so Q = (3 + 2S)/9 is Koide by the hop share): with the split free,
    z^e = r e^{i psi} z^d; S_e = 3/2 fixes r, R_e = R_E0 fixes psi when g' = |z0 z1 z2|/(S/3)^{3/2} >= cos(2/3) (exact, by hand);
(4) neutrinos: z^nu = r_nu e^{i psi_nu} z^u holding the dossier's neutrino spectrum (S = 3/2, R = R_N0) the same way; PMNS.
Output complex_output.txt, complex.json."""
import sys, json, numpy as np
from scipy.optimize import least_squares, minimize
from lib import *
out = []
def say(*a):
    s = " ".join(str(x) for x in a); print(s); sys.stdout.flush(); out.append(s)
rng = np.random.default_rng(17822)
NST = int(sys.argv[1]) if len(sys.argv) > 1 else 300

def zs(x):
    return x[0:3]*np.exp(1j*x[3:6]), x[6:9]*np.exp(1j*x[9:12])     # moduli, phases per sector
def qres(x, js):
    zu, zd = zs(x); return quark_res(mix(Mz(zu), Mz(zd)), js)
def wrap(a): return (a + np.pi) % (2*np.pi) - np.pi
def nonuni(x):
    zu, zd = zs(x)
    m = lambda z: np.sum((np.abs(z)/np.mean(np.abs(z)) - 1)**2)
    th = wrap(np.angle(zu) - np.angle(zd)); thm = np.angle(np.sum(np.exp(1j*th)))
    return m(zu) + m(zd) + np.sum(wrap(th - thm)**2)
def spreads(x):
    zu, zd = zs(x)
    th = wrap(np.angle(zu) - np.angle(zd)); thm = np.angle(np.sum(np.exp(1j*th)))
    return (float(np.max(np.abs(np.abs(zu)/np.mean(np.abs(zu)) - 1))), float(np.max(np.abs(np.abs(zd)/np.mean(np.abs(zd)) - 1))),
            float(np.max(np.abs(wrap(th - thm)))))
def gprime(z): return float(np.abs(np.prod(z))/(np.sum(np.abs(z)**2)/3)**1.5)

def lepton_positive(z, S0, R0, base_flux):
    """z' = r e^{i psi} z with S' = S0, R' = R0: r from S, psi from R (two branches); returns list of (r, psi, z')."""
    S = np.sum(np.abs(z)**2); r = np.sqrt(S0/S); P = np.prod(z); rho = r**3*abs(P)
    if rho < abs(R0): return []
    out = []
    for sgn in (+1, -1):
        ang = sgn*np.arccos(R0/rho)              # arg(P) + 3 psi = ang
        psi = (ang - np.angle(P))/3
        out.append((r, psi, r*np.exp(1j*psi)*z))
    return out

# (1) solutions
sols = []
for k in range(NST):
    js = (+1, -1)[k % 2]
    x0 = np.r_[rng.uniform(0.4, 1.1, 3), rng.uniform(-np.pi, np.pi, 3), rng.uniform(0.4, 1.1, 3), rng.uniform(-np.pi, np.pi, 3)]
    r = least_squares(lambda x: qres(x, js), x0, method='trf', max_nfev=3000, xtol=1e-14, ftol=1e-14, gtol=1e-14)
    if np.max(np.abs(r.fun)) < 1e-6: sols.append((r.x, js))
say(f"(1) complex amounts, 12 real unknowns (2 a rephasing): solutions of all 8 targets from {NST} random starts: {len(sols)}")
sp = np.array([spreads(x) for x, _ in sols])
if len(sp):
    say(f"    at the raw solutions: spread of moduli up median {np.median(sp[:, 0]):.3f}, down {np.median(sp[:, 1]):.3f};"
        f" relative phase spread median {np.median(sp[:, 2]):.3f} rad")

# (2) nearest to equal amounts
best = []
for x0, js in sols[:120]:
    cons = {'type': 'eq', 'fun': lambda x, js=js: qres(x, js)}
    try:
        r = minimize(nonuni, x0, constraints=[cons], method='SLSQP', options=dict(maxiter=500, ftol=1e-12))
    except Exception:
        continue
    if np.max(np.abs(qres(r.x, js))) < 1e-5: best.append((r.fun, r.x, js))
best.sort(key=lambda t: t[0])
say(f"(2) minimised non-uniformity U from {min(len(sols), 120)} solutions: converged {len(best)}; the five lowest U:")
RES = dict(nsol=len(sols), nearest=[])
for U, x, js in best[:5]:
    zu, zd = zs(x); su, sd, sth = spreads(x); rr = mix(Mz(zu), Mz(zd))
    say(f"   U = {U:.4f}: moduli spread up {su:.3f}, down {sd:.3f}, relative phase spread {sth:.3f} rad; |z_u| on (12),(13),(23)"
        f" {np.round(np.abs(edges_to_sides(zu)), 4)}, |z_d| {np.round(np.abs(edges_to_sides(zd)), 4)};"
        f" fluxes arg(z0z1z2) up {np.angle(np.prod(zu)):.4f}, down {np.angle(np.prod(zd)):.4f}; J sign {js:+d}")
    say(f"      {summary(rr)}; g' up {gprime(zu):.4f}, down {gprime(zd):.4f} (positive-branch electron needs g'_d >= cos(2/3) = {np.cos(2/3):.4f})")
    # (3), (4)
    E = lepton_positive(zd, S_E0, R_E0, None); N = lepton_positive(zu, S_N0, R_N0, None)
    lep = []
    for (re_, pe, ze) in E:
        me = lb(Mz(ze))[1]; ev = np.linalg.eigvalsh(Mz(ze))
        for (rn, pn, zn) in N:
            p = pmns(Mz(ze), Mz(zn))
            lep.append((re_, pe, rn, pn, p['s12'], p['s23'], p['s13'], koideQ(me), lepton_res(me)*SIGL, ev.min()))
    for L in lep:
        say(f"      leptons: s_d = s_e/r = {(1/np.sqrt(2))/L[0]:.4f}, psi = delta_d - delta_e = {L[1]:.4f}; electron Q {L[7]:.8f},"
            f" ratio errors {np.round(L[8], 10)}, lowest eigenvalue {L[9]:.4f}; PMNS sin^2 {L[4]:.4f} {L[5]:.4f} {L[6]:.5f}")
    RES['nearest'].append(dict(U=U, x=x.tolist(), js=js, spreads=[su, sd, sth],
                               leptons=[[float(v) for v in L[:8]] for L in lep]))

# (2b) U along the real solutions for comparison (relative phase zero)
try:
    R = json.load(open('<local-path>'))
    for s in R['R8h']['sols'][:8]:
        x = np.array(s['x']); zu = x[0:3]*np.exp(-1j*x[3]); zd = x[4:7]*np.exp(-1j*x[7])
        xx = np.r_[np.abs(zu), np.angle(zu), np.abs(zd), np.angle(zd)]
        say(f"   (real solution for comparison) U = {nonuni(xx):.4f}, spreads {np.round(spreads(xx), 3)}")
except Exception as e:
    say("   (no real solutions file yet)", e)
json.dump(RES, open('<local-path>', 'w'), indent=1)
open('<local-path>', 'w').write("\n".join(out) + "\n")

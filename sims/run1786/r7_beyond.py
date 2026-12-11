"""Run 1786, reading 7 (the thirty tick phases at modulus 1/sqrt12, and the modulus variants), the covariance form, and beyond the
fit: the second-order term the electron needs with c0 fixed; lepton mixing with the neutrinos on the up type's amounts (numeric)."""
import sys, math, cmath, json
sys.path.insert(0, '<local-path>'); sys.path.insert(0, '<local-path>')
sys.path.insert(0, '<local-path>')
import numpy as np
from scipy.optimize import least_squares
from scipy.integrate import quad
from lib84 import both, score, electron_checks, F_U, F_D, SR_E, res
from lib83 import SR_U, SR_D, sector_solutions, zs, RAT_E
from lib import Mz, lb, mix, pmns, SR, ratios
out = []
def say(*a):
    s = " ".join(str(x) for x in a); print(s, flush=True); out.append(s)
s12 = 1/math.sqrt(12); tau = 2*math.pi/30
c0 = 1j*s12*cmath.exp(-1j*math.pi/30)

say("=== 7a. the thirty tick phases e^{2 pi i m/30}/sqrt12 (W and P; c and conj c equivalent) ===")
E8EXP = {1, 7, 11, 13, 17, 19, 23, 29}
rows = []
for m in range(30):
    c = s12*cmath.exp(2j*math.pi*m/30)
    W, P = both(1 + c*F_U, 1 + c*F_D)
    rows.append((m, W['chi2'], P['chi2'], P['maxres'], P['delta']))
    say(f"  m = {m:2d}{' (E8 exponent)' if m in E8EXP else ''}: c = {c.real:+.5f}{c.imag:+.5f}i  W chi2 {W['chi2']:10.2f}  P chi2 {P['chi2']:10.2f} max {P['maxres']:7.2f} delta {P['delta']:.3f}")
say("hits under P:", [r[0] for r in rows if r[3] < 2], "; under W (max<2 not stored, chi2 < 8):", [r[0] for r in rows if r[1] < 8])

say("\n=== 7b. modulus variants at angle seven ticks (all numbers the readings give) ===")
K = quad(lambda v: v*math.sin(tau*v), -0.5, 0.5)[0]
sA = math.sqrt(1 - (math.sin(tau/2)/(tau/2))**2)
variants = {
  '1/sqrt12': s12,
  '(1/sqrt12) sinc(pi/30)  [3d]': s12*math.sin(math.pi/30)/(math.pi/30),
  '(1/sqrt12)/sinc(pi/30)  [6b]': s12/(math.sin(math.pi/30)/(math.pi/30)),
  'sqrt(899/900)/sqrt12  [discrete thirty]': math.sqrt(899/900)*s12,
  '-Cov(u, e^{-i tau u})/std(e^{-i tau u}) = K/sigma_A  [covariance form]': K/sA,
  'std(A)/tau': sA/tau,
  '|rho|/(h sqrt8) = sqrt(31/360)  [strange formula with h+1]': math.sqrt(31/360),
  '1/|w| at E12 = 1/sqrt12': s12,
  '|s_i.s_j|/|s| = 1/(2 sqrt3)': 1/(2*math.sqrt(3)),
}
say("K = int_{-1/2}^{1/2} v sin(tau v) dv =", K, "(tau/12 =", tau/12, "); std(A) =", sA, "; arg(-Cov) = pi/2 - pi/30 exactly (by symmetry, by hand)")
for nm, mod in variants.items():
    c = 1j*mod*cmath.exp(-1j*math.pi/30)
    W, P = both(1 + c*F_U, 1 + c*F_D)
    say(f"  {nm}: |c| = {mod:.6f}; P chi2 {P['chi2']:.3f} max {P['maxres']:.2f} delta {P['delta']:.4f}; W chi2 {W['chi2']:.3f}")

say("\n=== 8. the second-order term the electron needs, with c0 fixed: h = p (1 + c0 F + c2 F^2), electron on (sqrt2, 2/9) on its Koide branch ===")
def eres(c2, p):
    hd = p*(1 + c0*F_D + c2*F_D**2); z = (1/math.sqrt(2))*cmath.exp(-2j/9)*hd
    S, R = SR(z); return np.array([(S - SR_E[0])/1e-5, (R - SR_E[1])/1e-5])
def fun(x):
    c2 = x[0] + 1j*x[1]; p = x[2]
    hu = 1 + c0*F_U + c2*F_U**2; hd = 1 + c0*F_D + c2*F_D**2
    P = score(hu, hd, 'P', polish=3)
    return np.concatenate([P['res'], eres(c2, p)])
best = None
rng = np.random.default_rng(1)
starts = [np.array([0.0, 0.0, 0.81]), np.array([0.0022, -0.0021, 0.907]), np.array([0.0275, -0.0137, 0.904]), np.array([-0.01, 0.01, 0.85])]
starts += [np.array([rng.uniform(-0.03, 0.03), rng.uniform(-0.03, 0.03), rng.uniform(0.75, 1.0)]) for _ in range(8)]
for x0 in starts:
    try:
        q = least_squares(fun, x0, method='lm', max_nfev=400)
    except Exception as e:
        continue
    c = float(np.sum(q.fun**2))
    say(f"  start {np.round(x0, 4)} -> c2 = {q.x[0]:+.5f}{q.x[1]:+.5f}i, p = {q.x[2]:.5f}; chi2 (9 quark + 2 electron at 1e-5) = {c:.3f}; quark part {float(np.sum(q.fun[:9]**2)):.3f}")
    if best is None or c < best[0]: best = (c, q.x.copy(), q.fun.copy())
c2b = best[1][0] + 1j*best[1][1]
say(f"best: c2 = {c2b:.5f} (|c2| = {abs(c2b):.5f}, arg {cmath.phase(c2b):+.4f}), p = {best[1][2]:.5f}; chi2 {best[0]:.3f}; residuals {np.round(best[2], 2)}")
say("compare: the second-order terms the readings give: 0 (all linear forms); sinh form +0.0408-0.0087i (with c1 = 0); e^{c0F}: -0.0408+0.0087i = c0^2/2;"
    " -c0^2/2 = (1/24) e^{-i tau} =", complex(-c0**2/2))

say("\n=== 9. lepton mixing on the shared amounts h = 1 + c0 F ===")
hu = 1 + c0*F_U; hd = 1 + c0*F_D
# charged leptons: the electron's own (A, delta) that hold its masses (part 0 c): delta from the exact solve nearest 2/9
SS = float(np.sum(np.abs(hd)**2)); Pp = complex(np.prod(hd)); sE = math.sqrt(SR_E[0]/SS)
xx = SR_E[1]/(sE**3*abs(Pp))
dE = min(((cmath.phase(Pp) - sg*math.acos(xx) + 2*math.pi*k)/3 for sg in (1, -1) for k in range(3)), key=lambda d: abs(((d - 2/9 + math.pi) % (2*math.pi)) - math.pi))
Me = Mz(sE*cmath.exp(-1j*dE)*hd)
say(f"charged leptons on (A, delta) = ({2*sE:.5f}, {dE:.5f}): masses ratios {np.round(ratios(lb(Me)[1]), 8)} (target {np.round(RAT_E, 8)})")
for nm, (A, d) in {"dossier (sqrt2, 0.4783)": (math.sqrt(2), 0.4783), "Koide-like (sqrt2, 2/9)": (math.sqrt(2), 2/9)}.items():
    Mn = Mz((A/2)*cmath.exp(-1j*d)*hu); r = pmns(Me, Mn)
    say(f"  neutrinos {nm}: sin^2 theta12 {r['s12']:.4f}, theta23 {r['s23']:.4f}, theta13 {r['s13']:.5f}; nu mass ratios {np.round(ratios(r['mn']), 5)}")
# scan the neutrino (A, delta): the largest angles reachable
bestL = []
for A in np.linspace(0.2, 1.95, 36):
    for d in np.linspace(-math.pi/3, math.pi/3, 121):
        Mn = Mz((A/2)*cmath.exp(-1j*d)*hu); r = pmns(Me, Mn)
        bestL.append((abs(r['s12'] - 0.31)/0.013 + abs(r['s23'] - 0.55)/0.02 + abs(r['s13'] - 0.022)/0.0007, A, d, r['s12'], r['s23'], r['s13']))
bestL.sort()
say("  scan over the neutrinos' (A, delta) (36 x 121): nearest to (0.31, 0.55, 0.022):", [tuple(round(v, 4) for v in b) for b in bestL[:3]])
say("  largest sin^2 theta23 in the scan:", round(max(b[4] for b in bestL), 4), "; largest sin^2 theta12:", round(max(b[3] for b in bestL), 4),
    "; largest sin^2 theta13:", round(max(b[5] for b in bestL), 5))
open('<local-path>', 'w').write("\n".join(out) + "\n")

"""Run 1782 part B, real amounts.  Classes (hop = amount on the hop; whole = amount on the whole event):
  R8h   real amounts, (A, delta) free per sector, hop:   unknowns a_b = s h_b (3) and delta per sector = 8, targets 8 (square)
  R8w   the same, whole weighting: h = (1, x1, x2), s = sin(th), delta per sector = 8 (square)
  R6h   real amounts, (A, delta) FIXED at the quark fits, hop: 3 + 3 = 6 unknowns
  R6w   the same, whole weighting: 2 + 2 = 4 unknowns (scale drops out)
  K4h   one common Koide form, real amounts with mean one (run 1780): 4 unknowns
  phiL, phiQ  h = phi(F) with phi linear / quadratic in the frames a day, (A, delta) free (5 / 6 unknowns) and fixed (2 / 3)
  phi5fix     h = phi(F) with five free values, (A, delta) fixed (5 unknowns)
Then with the leptons tied: e takes the down amounts on its base (sqrt2, 2/9), nu the up amounts on (sqrt2, 0.4783); in the hop
classes with A free the split h = a/s is one free number per sector (t = 1/s); the electron's two mass ratios are added as targets
(tolerance 1e-4).  Least squares in units of the tolerances; 'solution' = every residual below 1e-6 tolerances.
Output solve_real_output.txt, solve_real.json."""
import json, sys, numpy as np
from scipy.optimize import least_squares
from lib import *
out = []; RES = {}
def say(*a):
    s = " ".join(str(x) for x in a); print(s); sys.stdout.flush(); out.append(s)
rng = np.random.default_rng(1782)
NSTART = int(sys.argv[1]) if len(sys.argv) > 1 else 1500

# ---------------- builders: x -> (z or M for u, d), and the lepton tables given the split
def build_R8h(x):
    au, du, ad, dd = x[0:3], x[3], x[4:7], x[7]
    return Mz(au*np.exp(-1j*du)), Mz(ad*np.exp(-1j*dd))
def build_R8w(x):
    hu = np.r_[1, x[0:2]]; hd = np.r_[1, x[4:6]]
    return Mwhole(2*np.sin(x[2]), x[3], hu), Mwhole(2*np.sin(x[6]), x[7], hd)
def build_R6h(x):
    return Mz(zhop(*QU, x[0:3])), Mz(zhop(*QD, x[3:6]))
def build_R6w(x):
    return Mwhole(*QU, np.r_[1, x[0:2]]), Mwhole(*QD, np.r_[1, x[2:4]])
def build_K4h(x):
    mf = lambda p, q: np.array([p*np.cos(2*np.pi*b/3) + q*np.sin(2*np.pi*b/3) for b in range(3)])
    return Mz(zhop(*KOIDE, 1 + mf(x[0], x[1]))), Mz(zhop(*KOIDE, 1 + mf(x[2], x[3])))
def hphi(F, coef):          # phi(F) = 1 + c1 F + c2 F^2 ...
    return 1 + sum(c*F**(k+1) for k, c in enumerate(coef))
def build_phiL(x):          # free: x = c1, su, du, sd, dd
    return Mz(zhop(2*x[1], x[2], hphi(F_U, x[:1]))), Mz(zhop(2*x[3], x[4], hphi(F_D, x[:1])))
def build_phiQ(x):
    return Mz(zhop(2*x[2], x[3], hphi(F_U, x[:2]))), Mz(zhop(2*x[4], x[5], hphi(F_D, x[:2])))
def build_phiLfix(x):       # phi = p + q F, (A, delta) at the quark fits
    return Mz(zhop(*QU, x[0] + x[1]*F_U)), Mz(zhop(*QD, x[0] + x[1]*F_D))
def build_phiQfix(x):
    return Mz(zhop(*QU, x[0] + x[1]*F_U + x[2]*F_U**2)), Mz(zhop(*QD, x[0] + x[1]*F_D + x[2]*F_D**2))
PHI_IDX = {-1: 0, 0: 1, 1: 2, 2: 3, 3: 4}
def build_phi5fix(x):
    return (Mz(zhop(*QU, np.array([x[PHI_IDX[f]] for f in F_U]))), Mz(zhop(*QD, np.array([x[PHI_IDX[f]] for f in F_D]))))

def start(cls):
    if cls == 'R8h':
        su, sd = rng.uniform(0.3, 1.0, 2)
        return np.r_[su*(1 + 0.5*rng.normal(size=3)), rng.uniform(-np.pi, np.pi), sd*(1 + 0.5*rng.normal(size=3)), rng.uniform(-np.pi, np.pi)]
    if cls == 'R8w':
        return np.r_[1 + 0.5*rng.normal(size=2), rng.uniform(0.2, 1.4), rng.uniform(-np.pi, np.pi),
                     1 + 0.5*rng.normal(size=2), rng.uniform(0.2, 1.4), rng.uniform(-np.pi, np.pi)]
    if cls == 'R6h': return 1 + 0.4*rng.normal(size=6)
    if cls == 'R6w': return 1 + 0.4*rng.normal(size=4)
    if cls == 'K4h': return 0.3*rng.normal(size=4)
    if cls == 'phiL': return np.r_[0.3*rng.normal(), rng.uniform(0.3, 1), rng.uniform(-np.pi, np.pi), rng.uniform(0.3, 1), rng.uniform(-np.pi, np.pi)]
    if cls == 'phiQ': return np.r_[0.3*rng.normal(size=2), rng.uniform(0.3, 1), rng.uniform(-np.pi, np.pi), rng.uniform(0.3, 1), rng.uniform(-np.pi, np.pi)]
    if cls == 'phiLfix': return np.r_[1 + 0.3*rng.normal(), 0.3*rng.normal()]
    if cls == 'phiQfix': return np.r_[1 + 0.3*rng.normal(), 0.3*rng.normal(size=2)]
    if cls == 'phi5fix': return 1 + 0.4*rng.normal(size=5)
BUILD = dict(R8h=build_R8h, R8w=build_R8w, R6h=build_R6h, R6w=build_R6w, K4h=build_K4h, phiL=build_phiL, phiQ=build_phiQ,
             phiLfix=build_phiLfix, phiQfix=build_phiQfix, phi5fix=build_phi5fix)

def resid(cls, x, jsign):
    Mu, Md = BUILD[cls](x)
    return quark_res(mix(Mu, Md), jsign)

def invariants(Mu, Md):
    zu = np.array([Mu[b, (b+1) % 3] for b in range(3)]); zd = np.array([Md[b, (b+1) % 3] for b in range(3)])
    return zu, zd

def amount_spread(a):
    m = np.mean(np.abs(a)); return float(np.max(np.abs(np.abs(a)/m - 1)))

def run_class(cls, nstart, jsigns=(+1, -1)):
    sols = []; best = None
    for k in range(nstart):
        x0 = start(cls)
        js = jsigns[k % len(jsigns)]
        try:
            r = least_squares(lambda x: resid(cls, x, js), x0, method='trf', xtol=1e-14, ftol=1e-14, gtol=1e-14, max_nfev=3000)
        except Exception:
            continue
        c = float(np.sum(r.fun**2))
        if best is None or c < best[0]: best = (c, r.x.copy(), js)
        if np.max(np.abs(r.fun)) < 1e-6:
            Mu, Md = BUILD[cls](r.x); rr = mix(Mu, Md)
            key = tuple(np.round(np.sort(np.r_[np.abs(np.diag(Mu, 1)), abs(Mu[2, 0])]), 4)) + tuple(np.round(np.sort(np.r_[np.abs(np.diag(Md, 1)), abs(Md[2, 0])]), 4))
            if not any(key == s[0] for s in sols): sols.append((key, r.x.copy(), js))
    return sols, best

def report_solution(cls, x, js):
    Mu, Md = BUILD[cls](x); r = mix(Mu, Md)
    zu, zd = invariants(Mu, Md)
    line = f"   {summary(r)} (J sign convention {js:+d})"
    su = edges_to_sides(zu); sd = edges_to_sides(zd)
    line2 = (f"     hops on sides (12),(13),(23): up |z| {np.round(np.abs(su), 4)}, down |z| {np.round(np.abs(sd), 4)};"
             f" spread of moduli up {amount_spread(zu):.3f}, down {amount_spread(zd):.3f}; x = {np.round(x, 5)}")
    return line, line2, r, zu, zd

# ---------------- leptons from a real hop solution: choose the split to hold the electron as well as possible
def lepton_from_real_hop(zu, zd, du, dd):
    """real amounts: h_d = a_d / s_d with a_d = z_d e^{i dd}; e gets zhop(sqrt2, 2/9, t a_d); choose t (= 1/s_d)."""
    ad = np.real(zd*np.exp(1j*dd)); au = np.real(zu*np.exp(1j*du))
    best = None
    for t0 in np.linspace(0.6, 3.0, 25):
        r = least_squares(lambda t: lepton_res(lb(Mz(zhop(*KOIDE, t[0]*ad)))[1]), [t0])
        if best is None or r.cost < best.cost: best = r
    t = best.x[0]; me = lb(Mz(zhop(*KOIDE, t*ad)))[1]
    # Koide alone: t with sum (t a)^2 = 3
    tk = np.sqrt(3/np.sum(ad**2)); mk = lb(Mz(zhop(*KOIDE, tk*ad)))[1]
    # neutrino: split chosen to hold the neutrino base's S (Koide-like norm), then PMNS
    tn = np.sqrt(3/np.sum(au**2)); Mn = Mz(zhop(*NU, tn*au))
    p = pmns(Mz(zhop(*KOIDE, tk*ad)), Mn)
    return dict(t_best=t, s_d=1/t, me_best=me, err_best=lepton_res(me)*SIGL, tK=tk, me_K=mk, QK=koideQ(mk),
                errK=lepton_res(mk)*SIGL, pmns=p, hd_rel=tk*ad)

classes = [('R8h', 'real, (A, delta) free, hop', NSTART), ('R8w', 'real, (A, delta) free, whole', NSTART),
           ('R6h', 'real, quark fits fixed, hop', NSTART//2), ('R6w', 'real, quark fits fixed, whole', NSTART//2),
           ('K4h', 'one common Koide form, real, mean one (run 1780)', NSTART//3),
           ('phiL', 'h = 1 + c F (linear in the frames), (A, delta) free', NSTART//2),
           ('phiQ', 'h = 1 + c1 F + c2 F^2, (A, delta) free', NSTART//2),
           ('phiLfix', 'h = p + q F, quark fits fixed', NSTART//3), ('phiQfix', 'h = p + q F + r F^2, quark fits fixed', NSTART//3),
           ('phi5fix', 'h = phi(F), five values, quark fits fixed', NSTART//2)]
for cls, lab, n in classes:
    sols, best = run_class(cls, n)
    say(f"\n[{cls}] {lab}: {n} starts; distinct solutions (all 8 targets to 1e-6 tolerances, J of either sign): {len(sols)};"
        f" least chi^2 (sum of squared residuals in tolerances) = {best[0]:.4g}")
    RES[cls] = dict(label=lab, nsol=len(sols), chi2min=best[0], sols=[])
    if not sols:
        l1, l2, r, zu, zd = report_solution(cls, best[1], best[2])
        say("  best point:", l1); say(l2)
        res = resid(cls, best[1], best[2])
        say("     residuals in tolerances (m_u, m_c, m_d, m_s, Vus, Vcb, Vub, J):", np.round(res, 2))
        RES[cls]['best'] = dict(x=best[1].tolist(), res=res.tolist())
    for key, x, js in sols:
        l1, l2, r, zu, zd = report_solution(cls, x, js)
        say(l1); say(l2)
        entry = dict(x=x.tolist(), js=js, zu=[[float(np.real(v)), float(np.imag(v))] for v in zu],
                     zd=[[float(np.real(v)), float(np.imag(v))] for v in zd], spread_u=amount_spread(zu), spread_d=amount_spread(zd))
        if cls == 'R8h':
            L = lepton_from_real_hop(zu, zd, x[3], x[7])
            say(f"     leptons: best split s_d = {L['s_d']:.4f}: electron ratio errors (log) {np.round(L['err_best'], 5)};"
                f" split for Koide exact (sum h^2 = 3): Q = {L['QK']:.8f}, errors {np.round(L['errK'], 4)}, h_d = {np.round(edges_to_sides(L['hd_rel']), 4)};"
                f" PMNS sin^2 {L['pmns']['s12']:.4f} {L['pmns']['s23']:.4f} {L['pmns']['s13']:.5f}")
            entry['lepton'] = dict(s_d=L['s_d'], err_best=L['err_best'].tolist(), QK=L['QK'], errK=L['errK'].tolist(),
                                   pmns=[L['pmns']['s12'], L['pmns']['s23'], L['pmns']['s13']])
        RES[cls]['sols'].append(entry)
json.dump(RES, open('<local-path>', 'w'), indent=1)
open('<local-path>', 'w').write("\n".join(out) + "\n")

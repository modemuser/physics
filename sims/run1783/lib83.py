"""Run 1783 shared numerics. Conventions of run 1782 (lib.py there, imported): hop weighting M = 1 + Z + Z^dagger, z_b on edges
b = (b, b+1); sides (12),(13),(23) = edges 0, 2, 1; masses = squares of eigenvalues; V = U_u^dagger U_d.
New here: targets from the PDG service (masses) and memory (CKM); the exact solve of a sector's (s, delta) for a given shape
(the spectrum depends on S and R only); candidate evaluation with masses held exactly; the electron on its Koide branch from the
PDG lepton masses."""
import sys, itertools
sys.path.insert(0, '<local-path>')
import numpy as np
from lib import Mz, lb, mix, sides_to_edges, edges_to_sides, SIDES, EDGE_OF_SIDE

# ---- targets
MQ = dict(u=2.16e-3/172.60, c=1.2729/172.60, d=4.70/4186.0, s=92.9/4186.0)          # PDG service, mixed scales
SIGQ = dict(u=0.2, c=0.05, d=0.1, s=0.08)                                           # log tolerances (run 1782, memory)
CKM = dict(Vus=0.2243, Vcb=0.0408, Vub=0.00382, J=3.08e-5)                         # memory (PDG 2024)
SIGV = dict(Vus=0.005, Vcb=0.03, Vub=0.05, J=0.05)
ME, MMU, MTAU = 0.51099895069, 105.6583755, 1776.93                                 # brief (PDG)
KAPPA = 2/3

F_U = sides_to_edges([1, 0, -1]).astype(float); F_D = sides_to_edges([3, 2, 1]).astype(float)

def SR_from_masses(m, signs):
    """(S, R) of the hop table whose eigenvalues are signs*sqrt(m) scaled to trace 3 (m ascending)."""
    sq = np.array(signs)*np.sqrt(np.asarray(m, float)); lam = 3*sq/np.sum(sq)
    S = (np.sum(lam**2) - 3)/2; det = np.prod(lam); R = (det - 1 + S)/2
    return S, R, lam
BR = {'+++': (1, 1, 1), '-++': (-1, 1, 1), '+-+': (1, -1, 1), '--+': (-1, -1, 1)}
SR_U = {k: SR_from_masses([MQ['u'], MQ['c'], 1], v)[:2] for k, v in BR.items()}
SR_D = {k: SR_from_masses([MQ['d'], MQ['s'], 1], v)[:2] for k, v in BR.items()}
SR_E = SR_from_masses([ME/MTAU, MMU/MTAU, 1], (1, 1, 1))[:2]                       # Koide branch, exact masses
RAT_E = (ME/MTAU, MMU/MTAU)

def SR(z): return float(np.sum(np.abs(z)**2)), float(np.real(np.prod(z)))
def ratios(m): return m[0]/m[2], m[1]/m[2]

def quark_res(r):
    ru = ratios(r['mu']); rd = ratios(r['md'])
    return np.array([np.log(ru[0]/MQ['u'])/SIGQ['u'], np.log(ru[1]/MQ['c'])/SIGQ['c'],
                     np.log(rd[0]/MQ['d'])/SIGQ['d'], np.log(rd[1]/MQ['s'])/SIGQ['s'],
                     np.log(r['Vus']/CKM['Vus'])/SIGV['Vus'], np.log(max(r['Vcb'], 1e-15)/CKM['Vcb'])/SIGV['Vcb'],
                     np.log(max(r['Vub'], 1e-15)/CKM['Vub'])/SIGV['Vub'],
                     np.log(max(abs(r['J']), 1e-15)/CKM['J'])/SIGV['J']])

def sector_solutions(phi, S0, R0):
    """all (s, delta) with z = s e^{-i delta} phi giving (S, R) = (S0, R0): s from S, 3 delta from R (6 values mod 2 pi);
    if |cos| > 1 the nearest (clipped) values, flagged inexact."""
    phi = np.asarray(phi, complex); s = np.sqrt(S0/np.sum(np.abs(phi)**2)); P = np.prod(phi)
    x = R0/(s**3*abs(P)) if abs(P) > 0 else 9.0
    exact = abs(x) <= 1; x = np.clip(x, -1, 1); a = np.arccos(x)
    out = []
    for sg in (1, -1):
        for k in range(3):
            d = (np.angle(P) - sg*a + 2*np.pi*k)/3            # arg P - 3 delta = sg*a (mod 2 pi)
            out.append((s, d, exact))
    return out

def zs(s, d, phi): return s*np.exp(-1j*d)*np.asarray(phi, complex)

def eval_shapes(phi_u, phi_d, branches=('+++', '-++', '+-+', '--+'), polish=3, want=1):
    """masses held exactly through (s, delta) per sector; returns the best configurations sorted by chi^2 (8 residuals),
    after polishing the best `polish` with free (s_u, d_u, s_d, d_d) by least squares on all 8 residuals."""
    from scipy.optimize import least_squares
    cands = []
    for bu in branches:
        for bd in branches:
            for (su, du, eu) in sector_solutions(phi_u, *SR_U[bu]):
                for (sd, dd, ed) in sector_solutions(phi_d, *SR_D[bd]):
                    r = mix(Mz(zs(su, du, phi_u)), Mz(zs(sd, dd, phi_d))); f = quark_res(r)
                    cands.append((float(np.sum(f**2)), (su, du, sd, dd), bu, bd, eu and ed))
    cands.sort(key=lambda t: t[0])
    out = []
    for c2, x0, bu, bd, ex in cands[:polish]:
        fun = lambda x: quark_res(mix(Mz(zs(x[0], x[1], phi_u)), Mz(zs(x[2], x[3], phi_d))))
        r = least_squares(fun, np.array(x0), method='lm', max_nfev=2000)
        out.append(dict(chi2_exactmass=c2, chi2=float(np.sum(r.fun**2)), x=r.x, res=r.fun, bu=bu, bd=bd, exact=ex))
    out.sort(key=lambda t: t['chi2'])
    return out[:want] if want else out, cands

def electron(phi_d, p=None):
    """the electron on its own form (sqrt2, 2/9) with the down amounts: z_e = p (1/sqrt2) e^{-2i/9} phi_d.
    p None: p fixed by S_e (Koide's Q held as the hop share); returns p, log errors of the two ratios, Q, lowest eigenvalue."""
    phi_d = np.asarray(phi_d, complex)
    base = (1/np.sqrt(2))*np.exp(-2j/9)*phi_d
    if p is None: p = np.sqrt(SR_E[0]/np.sum(np.abs(base)**2))
    z = p*base; M = Mz(z); m = lb(M)[1]; rr = ratios(m); ev = np.linalg.eigvalsh(M)
    err = (np.log(rr[0]/RAT_E[0]), np.log(rr[1]/RAT_E[1]))
    Q = float(np.sum(m)/np.sum(np.sqrt(m))**2)
    return dict(p=float(p), err=err, Q=Q, evmin=float(ev.min()), S=SR(z)[0], R=SR(z)[1])

def invariants(zu, zd):
    """rephasing-invariant description: moduli (sides order (12),(13),(23)), fluxes, relative phases theta_b - mean."""
    def w(a): return (a + np.pi) % (2*np.pi) - np.pi
    mu = np.abs(edges_to_sides(zu)); md = np.abs(edges_to_sides(zd))
    Fu = float(np.angle(np.prod(zu))); Fd = float(np.angle(np.prod(zd)))
    th = edges_to_sides(np.angle(zu) - np.angle(zd)); thm = np.angle(np.sum(np.exp(1j*th)))
    return dict(mu=mu, md=md, flux_u=Fu, flux_d=Fd, theta=w(th - thm))

def phi_class(zu, zd):
    """the needed amount phi(F) at F = -1, 0, 1, 2, 3 from a solution (z_u, z_d): z_u = s_u e^{-i d_u} phi(F_u),
    z_d = s_d e^{-i d_d} phi(F_d) with phi(1) shared; normalised phi(0) = 1; phase gauge a + bF + gamma[F odd] fixed by
    arg phi(0) = 0, arg phi(1) + arg phi(-1) = 0 (gamma) and arg phi(1) - arg phi(-1) = 2 arg phi(1) chosen with b so that
    arg phi(2) = 0? No: b is fixed by requiring the phase invariants only; returned: moduli |phi(F)|/|phi(0)| and the two
    gauge-invariant phase combinations Psi1 = arg phi(2) - arg phi(1) + arg phi(-1), Psi2 = arg phi(3) - 2 arg phi(1) + arg phi(-1),
    and a table in the gauge arg phi(0) = 0, arg phi(-1) = -arg phi(1), arg phi(2) = 0 ... see phi_table."""
    su = edges_to_sides(zu); sd = edges_to_sides(zd)         # up sides (12),(13),(23): F = 1, 0, -1; down: F = 3, 2, 1
    # moduli relative to phi(0) = |z_u(13)|/s_u ; shared phi(1): |z_u(12)|/s_u = |z_d(23)|/s_d
    m = {0: 1.0, 1: abs(su[0])/abs(su[1]), -1: abs(su[2])/abs(su[1])}
    k = m[1]/abs(sd[2]); m[3] = abs(sd[0])*k; m[2] = abs(sd[1])*k
    # phases: up args a_F - d_u, down args a_F - d_d (+ rephasing, common): use the invariants
    def w(a): return (a + np.pi) % (2*np.pi) - np.pi
    au = np.angle(su); ad = np.angle(sd)
    # rephasing-invariant phase data: fluxes and theta_b = arg z_u - arg z_d per side
    th = au - ad                                              # sides: (F_u, F_d) = (1,3), (0,2), (-1,1)
    # Psi2 = A3 - 2A1 + A-1 ; Psi1 = A2 - A1 + A-1, with A_F = arg phi(F) (gauge-invariant)
    # From z: theta_(12) = A1 - A3 + D, theta_(13) = A0 - A2 + D, theta_(23) = A-1 - A1 + D (D = d_d - d_u, mod rephasing: exact,
    # rephasing acts the same on both sectors). Flux_u = A1 + A0 + A-1 - 3 d_u ; Flux_d = A3 + A2 + A1 - 3 d_d.
    # Psi2 = A3 - 2A1 + A-1 = -(theta_(12)) + theta_(23) ... (D cancels)
    Psi2 = w(-th[0] + th[2])
    # Psi1 = A2 - A1 + A-1 = -(theta_(13) - A0 - D) + (theta_(23) - D) ... = -theta_(13) + theta_(23) + A0 ; A0 = 0 gauge
    Psi1 = w(-th[1] + th[2])
    return dict(mod={F: float(m[F]) for F in (-1, 0, 1, 2, 3)}, Psi1=float(Psi1), Psi2=float(Psi2))

def phi_from_class(mod, Psi1, Psi2):
    """a representative table in the gauge arg phi(0) = 0, arg phi(1) = -arg phi(-1) = beta, with beta free: we take the gauge
    where the phase is odd on {-1, 0, 1}: A1 = -A-1 = t; then Psi2 = A3 - 2t - t => A3 = Psi2 + 3t; Psi1 = A2 - t - t => A2 = Psi1 + 2t.
    t is the linear gauge b (shifts A_F by bF and is absorbed by delta): choose t so that the phase is closest to linear in F
    (least squares of A_F - t F over F = 2, 3 vanishes): A2 - 2t = Psi1, A3 - 3t = Psi2: the residual from the line tF is (Psi1, Psi2)
    at F = 2, 3 whatever t: so Psi1, Psi2 ARE the departures of the phase from the odd line at F = 2 and 3."""
    return mod, Psi1, Psi2

def classify_linear(c, p=1.0):
    """phi = p (1 + c F): its class numbers (moduli relative to phi(0), Psi1, Psi2)."""
    F = np.array([-1, 0, 1, 2, 3.]); ph = 1 + c*F; A = np.angle(ph)
    mod = {int(f): float(abs(v)/abs(ph[1])) for f, v in zip(F, ph)}
    Psi1 = A[3] - A[2] + A[0]; Psi2 = A[4] - 2*A[2] + A[0]
    return mod, float(Psi1), float(Psi2)

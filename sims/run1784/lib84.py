"""Run 1784 scoring: run 1783's machinery (lib83, imported, not modified) with the PDG 2026 mixing.
Two modes: 'W' wide tolerances of run 1782 with the new central values (8 residuals); 'P' the review's own errors (asymmetric,
as log tolerances) on the mixing, masses as before, plus delta (9 residuals). Masses held exactly through (S, R) per sector, then
(s_u, d_u, s_d, d_d) polished on the mode's residuals."""
import sys
sys.path.insert(0, '<local-path>')
import numpy as np
from scipy.optimize import least_squares
import lib83
from lib83 import (Mz, lb, mix, sides_to_edges, edges_to_sides, MQ, SIGQ, SR_U, SR_D, SR_E, sector_solutions, zs, ratios,
                   electron, invariants, F_U, F_D)

V0 = dict(Vus=0.22517, Vcb=0.04189, Vub=0.003763, J=3.16e-5)
ERR = dict(Vus=(0.00068, 0.00068), Vcb=(0.00081, 0.00069), Vub=(0.000088, 0.000083), J=(0.13e-5, 0.11e-5))
DELTA0, DELTAERR = 1.154, 0.025
SIGW = dict(Vus=0.005, Vcb=0.03, Vub=0.05, J=0.05)

def ckm_delta(V):
    """delta of the standard parametrisation (in [0, pi], |J| convention): s13 = |Vub|, s12 = |Vus|/c13, s23 = |Vcb|/c13; cos delta
    from |V_cd|^2 = s12^2 c23^2 + c12^2 s23^2 s13^2 + 2 s12 c12 s23 c23 s13 cos delta."""
    a = np.abs(V); s13 = a[0, 2]; c13 = np.sqrt(1 - s13**2); s12 = a[0, 1]/c13; s23 = a[1, 2]/c13
    c12 = np.sqrt(max(1 - s12**2, 0)); c23 = np.sqrt(max(1 - s23**2, 0))
    den = 2*s12*c12*s23*c23*s13
    cd = (a[1, 0]**2 - s12**2*c23**2 - c12**2*s23**2*s13**2)/den if den > 0 else 2.0
    return float(np.arccos(np.clip(cd, -1, 1))), float(cd)

def _lg(x, key, mode):
    r = np.log(max(x, 1e-15)/V0[key])
    if mode == 'W': return r/SIGW[key]
    up, dn = ERR[key]
    return r/np.log(1 + up/V0[key]) if r > 0 else r/(-np.log(1 - dn/V0[key]))

def res(r, mode):
    ru = ratios(r['mu']); rd = ratios(r['md'])
    out = [np.log(ru[0]/MQ['u'])/SIGQ['u'], np.log(ru[1]/MQ['c'])/SIGQ['c'],
           np.log(rd[0]/MQ['d'])/SIGQ['d'], np.log(rd[1]/MQ['s'])/SIGQ['s'],
           _lg(r['Vus'], 'Vus', mode), _lg(r['Vcb'], 'Vcb', mode), _lg(r['Vub'], 'Vub', mode), _lg(abs(r['J']), 'J', mode)]
    if mode == 'P':
        d, _ = ckm_delta(r['V']); out.append((d - DELTA0)/DELTAERR)
    return np.array(out)

BRANCHES = ('+++', '-++', '+-+', '--+')
def score(phi_u, phi_d, mode, polish=6):
    """best configuration for the shapes phi_u, phi_d (edges order) under mode; returns dict."""
    phi_u = np.asarray(phi_u, complex); phi_d = np.asarray(phi_d, complex)
    cands = []
    for bu in BRANCHES:
        for bd in BRANCHES:
            for (su, du, eu) in sector_solutions(phi_u, *SR_U[bu]):
                for (sd, dd, ed) in sector_solutions(phi_d, *SR_D[bd]):
                    r = mix(Mz(zs(su, du, phi_u)), Mz(zs(sd, dd, phi_d))); f = res(r, mode)
                    cands.append((float(np.sum(f**2)), (su, du, sd, dd), bu, bd))
    cands.sort(key=lambda t: t[0])
    best = None
    for c2, x0, bu, bd in cands[:polish]:
        fun = lambda x: res(mix(Mz(zs(x[0], x[1], phi_u)), Mz(zs(x[2], x[3], phi_d))), mode)
        q = least_squares(fun, np.array(x0), method='lm', max_nfev=3000)
        c = float(np.sum(q.fun**2))
        if best is None or c < best['chi2']:
            best = dict(chi2=c, x=q.x, res=q.fun, bu=bu, bd=bd)
    su, du, sd, dd = best['x']
    r = mix(Mz(zs(su, du, phi_u)), Mz(zs(sd, dd, phi_d)))
    best.update(Vus=r['Vus'], Vcb=r['Vcb'], Vub=r['Vub'], J=r['J'], delta=ckm_delta(r['V'])[0], mu=ratios(r['mu']), md=ratios(r['md']),
                maxres=float(np.max(np.abs(best['res']))), hit=bool(np.max(np.abs(best['res'])) < 2))
    return best

def both(phi_u, phi_d): return score(phi_u, phi_d, 'W'), score(phi_u, phi_d, 'P')

def electron_checks(phi_d, n0):
    """run 1783's two conditions with the size fixed by the root at rest (phi(0) = n0 -> 1): S_e and R_e of the electron's
    table z_e = (1/sqrt2) e^{-2i/9} phi_d/n0; and the electron with p fixed by Koide (Q held)."""
    pd = np.asarray(phi_d, complex)/n0
    e1 = electron(pd, p=1.0); e2 = electron(pd)
    return dict(dS=e1['S'] - SR_E[0], dR=e1['R'] - SR_E[1], err_p1=e1['err'], p_koide=e2['p'], err_koide=e2['err'], evmin=e2['evmin'])

def line(nm, W, P):
    return (f"{nm}\n   W: chi2 {W['chi2']:9.2f} max {W['maxres']:6.2f} |V| {W['Vus']:.5f} {W['Vcb']:.5f} {W['Vub']:.6f} J {abs(W['J']):.3e}"
            f" d {W['delta']:.3f} br {W['bu']},{W['bd']} res {np.round(W['res'], 2)}\n"
            f"   P: chi2 {P['chi2']:9.2f} max {P['maxres']:6.2f} |V| {P['Vus']:.5f} {P['Vcb']:.5f} {P['Vub']:.6f} J {abs(P['J']):.3e}"
            f" d {P['delta']:.3f} br {P['bu']},{P['bd']} res {np.round(P['res'], 2)}")

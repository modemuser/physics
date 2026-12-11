"""Dual CKM scorer for Batch 4 Part H (MixingSlope):
1. Exact fixed-mass scoring: solves (s_u, delta_u) and (s_d, delta_d) from sector_solutions
   so the 4 quark mass ratios MQ are held EXACTLY (mass residuals = 0 whenever |R0/(s^3|P|)| <= 1),
   and scores the 5 PDG 2026 CKM observables (|V_us|, |V_cb|, |V_ub|, |J|, delta).
2. lib84.py mode 'P' (polished): least_squares polishing over all 9 residuals (4 MQ with SIGQ + 5 PDG 2026 CKM),
   plus a tolerance-scaling check (SIGQ * 1, 0.1, 0.01) to expose any polishing dependence.
"""
import sys
import math
import numpy as np
from scipy.optimize import least_squares

sys.path.insert(0, '<local-path>')
sys.path.insert(0, '<local-path>')
sys.path.insert(0, '<local-path>')

import lib84
from lib84 import V0, ERR, DELTA0, DELTAERR, BRANCHES, ckm_delta, _lg, score as lib84_score, electron_checks
from lib83 import Mz, lb, mix, MQ, SIGQ, SR_U, SR_D, SR_E, sector_solutions, zs, ratios, F_U, F_D, sides_to_edges, edges_to_sides

def ckm_res_only(r):
    """5 PDG 2026 CKM residuals (asymmetric log for Vus, Vcb, Vub, |J|; linear for delta)."""
    d, _ = ckm_delta(r['V'])
    return np.array([
        _lg(r['Vus'], 'Vus', 'P'),
        _lg(r['Vcb'], 'Vcb', 'P'),
        _lg(r['Vub'], 'Vub', 'P'),
        _lg(abs(r['J']), 'J', 'P'),
        (d - DELTA0) / DELTAERR,
    ])

def score_exact_mass(phi_u, phi_d):
    """Score exact fixed-mass solutions across all branch pairs and (s, delta) roots.
    Returns best overall (preferring exact=True if any exact-mass solution exists) and best_exact."""
    phi_u = np.asarray(phi_u, complex)
    phi_d = np.asarray(phi_d, complex)
    all_cands = []
    exact_cands = []
    for bu in BRANCHES:
        for bd in BRANCHES:
            for (su, du, eu) in sector_solutions(phi_u, *SR_U[bu]):
                for (sd, dd, ed) in sector_solutions(phi_d, *SR_D[bd]):
                    r = mix(Mz(zs(su, du, phi_u)), Mz(zs(sd, dd, phi_d)))
                    f_ckm = ckm_res_only(r)
                    ru = ratios(r['mu']); rd = ratios(r['md'])
                    mass_err = float(max(
                        abs(np.log(ru[0]/MQ['u'])), abs(np.log(ru[1]/MQ['c'])),
                        abs(np.log(rd[0]/MQ['d'])), abs(np.log(rd[1]/MQ['s']))
                    ))
                    chi2 = float(np.sum(f_ckm**2))
                    maxres = float(np.max(np.abs(f_ckm)))
                    entry = dict(
                        chi2=chi2, maxres=maxres, hit=bool(maxres < 2.0 and eu and ed),
                        exact=bool(eu and ed), mass_err=mass_err,
                        bu=bu, bd=bd, x=(su, du, sd, dd), res=f_ckm,
                        Vus=r['Vus'], Vcb=r['Vcb'], Vub=r['Vub'], J=r['J'],
                        delta=ckm_delta(r['V'])[0], mu=ru, md=rd
                    )
                    all_cands.append(entry)
                    if eu and ed:
                        exact_cands.append(entry)
    all_cands.sort(key=lambda t: t['chi2'])
    exact_cands.sort(key=lambda t: t['chi2'])
    if exact_cands:
        return exact_cands[0]
    return all_cands[0]

def score_polished_scaled(phi_u, phi_d, q_scale=1.0, polish=6):
    """Like lib84.score(..., 'P') but scales SIGQ by q_scale to test polishing dependence."""
    phi_u = np.asarray(phi_u, complex)
    phi_d = np.asarray(phi_d, complex)
    def res_scaled(r):
        ru = ratios(r['mu']); rd = ratios(r['md'])
        out = [
            np.log(ru[0]/MQ['u'])/(SIGQ['u']*q_scale),
            np.log(ru[1]/MQ['c'])/(SIGQ['c']*q_scale),
            np.log(rd[0]/MQ['d'])/(SIGQ['d']*q_scale),
            np.log(rd[1]/MQ['s'])/(SIGQ['s']*q_scale),
        ]
        return np.concatenate([out, ckm_res_only(r)])
    cands = []
    for bu in BRANCHES:
        for bd in BRANCHES:
            for (su, du, eu) in sector_solutions(phi_u, *SR_U[bu]):
                for (sd, dd, ed) in sector_solutions(phi_d, *SR_D[bd]):
                    r = mix(Mz(zs(su, du, phi_u)), Mz(zs(sd, dd, phi_d)))
                    f = res_scaled(r)
                    cands.append((float(np.sum(f**2)), (su, du, sd, dd), bu, bd))
    cands.sort(key=lambda t: t[0])
    best = None
    for c2, x0, bu, bd in cands[:polish]:
        fun = lambda x: res_scaled(mix(Mz(zs(x[0], x[1], phi_u)), Mz(zs(x[2], x[3], phi_d))))
        q = least_squares(fun, np.array(x0), method='lm', max_nfev=3000)
        c = float(np.sum(q.fun**2))
        if best is None or c < best['chi2']:
            best = dict(chi2=c, x=q.x, res=q.fun, bu=bu, bd=bd)
    su, du, sd, dd = best['x']
    r = mix(Mz(zs(su, du, phi_u)), Mz(zs(sd, dd, phi_d)))
    best.update(
        Vus=r['Vus'], Vcb=r['Vcb'], Vub=r['Vub'], J=r['J'],
        delta=ckm_delta(r['V'])[0], mu=ratios(r['mu']), md=ratios(r['md']),
        maxres=float(np.max(np.abs(best['res']))),
        hit=bool(np.max(np.abs(best['res'])) < 2.0)
    )
    return best

def score_both_methods(phi_u, phi_d):
    ex = score_exact_mass(phi_u, phi_d)
    p1 = lib84_score(phi_u, phi_d, 'P')
    return ex, p1

"""Run 1784: evaluate one candidate given its six amounts on the sides ((12),(13),(23) up; same down), complex."""
import numpy as np
from lib84 import *

def evaluate(name, up_sides, dn_sides):
    up = np.asarray(up_sides, complex); dn = np.asarray(dn_sides, complex)
    out = dict(name=name, up=[[z.real, z.imag] for z in up], dn=[[z.real, z.imag] for z in dn])
    if np.any(np.abs(up) < 1e-14) or np.any(np.abs(dn) < 1e-14) or not np.all(np.isfinite(np.r_[up, dn])):
        out['skip'] = 'zero or non-finite amount'; return out
    pu = sides_to_edges(up); pd = sides_to_edges(dn)
    W, P = both(pu, pd)
    for k, B in (('W', W), ('P', P)):
        out[k] = dict(chi2=B['chi2'], maxres=B['maxres'], hit=B['hit'], res=B['res'].tolist(), Vus=B['Vus'], Vcb=B['Vcb'], Vub=B['Vub'],
                      J=abs(B['J']), delta=B['delta'], mu=list(B['mu']), md=list(B['md']), bu=B['bu'], bd=B['bd'])
    n0 = up[1]                                                       # the root at rest: up side (13), F = 0
    out['electron'] = {k: (list(v) if isinstance(v, tuple) else float(v)) for k, v in electron_checks(pd, n0).items()}
    # shape: amounts relative to the at-rest root; phi(F) if a function of F: up (12) and down (23) both F = 1
    hu = up/n0; hd = dn/n0
    out['rel_up'] = [[z.real, z.imag] for z in hu]; out['rel_dn'] = [[z.real, z.imag] for z in hd]
    out['F_consistency'] = float(abs(hu[0] - hd[2]))                 # 0 if one function of F
    out['even_up'] = float(abs(abs(hu[0]) - abs(hu[2])))             # |phi(1)| vs |phi(-1)| on the up triangle
    mod = np.abs(np.r_[up/np.mean(up), dn/np.mean(dn)]); ph = np.angle(np.r_[up/np.mean(up), dn/np.mean(dn)])
    out['spread_mod'] = float(np.max(np.abs(mod - 1))); out['spread_phase'] = float(np.max(np.abs(ph)))
    iv = invariants(pu, pd)
    out['inv'] = dict(mu=iv['mu'].tolist(), md=iv['md'].tolist(), flux_u=iv['flux_u'], flux_d=iv['flux_d'], theta=iv['theta'].tolist())
    return out

def report(o):
    if 'skip' in o: return f"{o['name']}: skipped ({o['skip']})"
    W, P, e = o['W'], o['P'], o['electron']
    ru = [complex(*z) for z in o['rel_up']]; rd = [complex(*z) for z in o['rel_dn']]
    fmt = lambda zs: "[" + ", ".join(f"{abs(z):.4f}e^{np.angle(z):+.3f}i" for z in zs) + "]"
    return (f"{o['name']}\n   amounts / at-rest root: up (12),(13),(23) {fmt(ru)}; down {fmt(rd)}\n"
            f"   spread from the sector mean: modulus {o['spread_mod']:.3f}, phase {o['spread_phase']:.3f} rad; one function of F? "
            f"|phi_u(12) - phi_d(23)| = {o['F_consistency']:.3g}; even on the up triangle? ||phi(1)|-|phi(-1)|| = {o['even_up']:.3g}\n"
            f"   W: chi2 {W['chi2']:9.2f} max {W['maxres']:6.2f} |V| {W['Vus']:.4f} {W['Vcb']:.4f} {W['Vub']:.5f} J {W['J']:.2e} d {W['delta']:.3f}"
            f" m {W['mu'][0]:.3g} {W['mu'][1]:.3g} {W['md'][0]:.3g} {W['md'][1]:.3g}\n"
            f"   P: chi2 {P['chi2']:9.2f} max {P['maxres']:6.2f} |V| {P['Vus']:.4f} {P['Vcb']:.4f} {P['Vub']:.5f} J {P['J']:.2e} d {P['delta']:.3f}\n"
            f"   electron (size by the root at rest): dS {e['dS']:+.3f} dR {e['dR']:+.3f}; log errors (e/tau, mu/tau) {np.round(e['err_p1'], 3)};"
            f" with Koide's Q held p = {e['p_koide']:.3f}, errors {np.round(e['err_koide'], 3)}")

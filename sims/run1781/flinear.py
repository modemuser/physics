"""Run 1781: the lead tested in one line: amounts linear in the side root's frames a day, h_b = 1 - t (F_b - mean F), one free t,
quark fits and Koide both, hop and whole; solve |V_us| = 0.225, read the rest."""
import numpy as np, sys
from mixlib import *
from scipy.optimize import brentq
out = []
def say(*a):
    s = " ".join(str(x) for x in a); print(s); out.append(s)
Fu = np.array([1, 0, -1.]); Fd = np.array([3, 2, 1.])
for base in BASES:
    for whole in (False, True):
        for lam in (1.0, 0.65, 1.5):
            def run(t):
                hu = 1 - t*(Fu - Fu.mean()); hd = 1 - lam*t*(Fd - Fd.mean())
                return mixing(table(*BASES[base][0], sides_to_edges(hu), whole), table(*BASES[base][1], sides_to_edges(hd), whole))
            ts = np.linspace(-0.6, 0.6, 1201); v = [run(t)['Vus'] - 0.225 for t in ts]
            sols = [brentq(lambda t: run(t)['Vus'] - 0.225, ts[k], ts[k+1]) for k in range(len(ts)-1) if v[k]*v[k+1] < 0]
            if not sols: say(f"[{base}|{'whole' if whole else 'hop'}|down/up {lam}] no t in [-0.6, 0.6]: max |V_us| {max(v)+0.225:.3f}")
            for t in sols:
                r = run(t)
                say(f"[{base}|{'whole' if whole else 'hop'}|down/up {lam}] t = {t:+.4f}: |V_cb| {r['Vcb']:.4f} |V_ub| {r['Vub']:.5f} J {r['J']:+.1e};"
                    f" m_u/m_t {r['su'][0]**2/r['su'][2]**2:.1e} m_c/m_t {r['su'][1]**2/r['su'][2]**2:.1e} m_d/m_b {r['sd'][0]**2/r['sd'][2]**2:.1e}")
open('flinear_output.txt', 'w').write("\n".join(out) + "\n")

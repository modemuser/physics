"""Run 1784 part 0: run 1783's best five candidates and its two islands, re-scored with the PDG 2026 mixing (W and P);
the islands re-located under each mode (least squares over c with (A, delta) per sector). Output rescore_output.txt."""
import json, numpy as np
from scipy.optimize import least_squares
from lib84 import *
C = json.load(open('<local-path>'))
C.sort(key=lambda r: r['chi2'])
seen = set(); top = []
for r in C:
    key = round(r['chi2'], 2)
    if key in seen: continue
    seen.add(key); top.append(r)
    if len(top) == 5: break
out = []
def say(s): print(s); out.append(s)
say("== run 1783's best five (distinct; 1 + cF and 1 - cF are conjugates), old chi2 = run 1783's (memory targets)")
for r in top:
    pu = sides_to_edges([complex(a, b) for a, b in r['amounts_up']]); pd = sides_to_edges([complex(a, b) for a, b in r['amounts_dn']])
    W, P = both(pu, pd)
    say(line(f"{r['name']}  [old chi2 {r['chi2']:.2f}]", W, P))
def lin(c): return 1 + c*F_U, 1 + c*F_D
say("\n== the two islands of the linear class 1 + cF")
for nm, c in (('c1', -0.0110 + 0.2525j), ('c2', 0.0298 + 0.2843j)):
    W, P = both(*lin(c)); say(line(f"{nm} = {c} (run 1783's centre)", W, P))
    for mode in ('W', 'P'):
        # re-locate: free c and (s, delta) per sector, start from the best configuration at the old centre
        b = score(*lin(c), mode)
        def fun(y):
            cc = y[0] + 1j*y[1]; pu, pd = lin(cc)
            return res(mix(Mz(zs(y[2], y[3], pu)), Mz(zs(y[4], y[5], pd))), mode)
        q = least_squares(fun, np.r_[c.real, c.imag, b['x']], method='lm', max_nfev=5000)
        cn = q.x[0] + 1j*q.x[1]; B = score(*lin(cn), mode)
        say(f"   re-located under {mode}: c = {cn.real:+.5f}{cn.imag:+.5f}i, chi2 {B['chi2']:.3f}, max {B['maxres']:.2f}, |V| {B['Vus']:.5f} {B['Vcb']:.5f}"
            f" {B['Vub']:.6f} J {abs(B['J']):.3e} d {B['delta']:.3f}")
        # island extent along Re c and Im c at the new centre (where max residual < 2), step 0.0005
        ext = {}
        for ax, dv in (('Re', 1), ('Im', 1j)):
            lo = hi = 0.0
            for sgn in (1, -1):
                t = 0.0
                while True:
                    t += 0.0005
                    if t > 0.05: break
                    S = score(*lin(cn + sgn*t*dv), mode, polish=3)
                    if S['maxres'] >= 2: break
                if sgn > 0: hi = t - 0.0005
                else: lo = -(t - 0.0005)
            ext[ax] = (lo, hi)
        say(f"   extent (max residual < 2) along Re c {ext['Re']}, along Im c {ext['Im']}" + ("" if B['maxres'] < 2 else "  [centre itself not a hit]"))
open('rescore_output.txt', 'w').write("\n".join(out) + "\n")

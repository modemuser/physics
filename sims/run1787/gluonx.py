"""Run 1787, added after part A (not in the list written before): the matter-step paths (r1, r2 matter roots, x a gauge root).
Quarks have x = gluon where leptons have x = leptoquark. Tables and sums (exact), then the rules of score.py on the gluon paths only."""
import sys, json, math, cmath
from collections import Counter
sys.path.insert(0, '<local-path>'); sys.path.insert(0, '<local-path>')
sys.path.insert(0, '<local-path>'); sys.path.insert(0, '<local-path>')
import numpy as np
import sympy as sp
from lib84 import both, electron_checks
from lib import sides_to_edges
from base import pair8
D = json.load(open('<local-path>'))
Tp = [5, 6, 10, 15, 10, 6, 3, 1]
def fp(v): return int(pair8(Tp, tuple(v)))
out = []
def say(*a):
    s = " ".join(str(x) for x in a); print(s); out.append(s)
SD = ['(1, 2)', '(1, 3)', '(2, 3)']
for X in ('u', 'd', 'e', 'nu'):
    for sd in SD:
        for key, v in D.items():
            x, s, col = key.split('|')
            if x != X or s != sd: continue
            R = [q for q in v['rows'] if not q['boson']]
            say(f"{X:3s} {sd} col {col:8s} F={v['F']:+d}: matter-step {len(R)}; x kinds {dict(Counter(q['x'] for q in R))}")
            g = [q for q in R if q['x'] == 'gluon']
            if g: say("        gluon-x paths (f1,f2) day f:", [(q['f1'], q['f2']) for q in g], " day f':", [(fp(q['r1']), fp(q['r2'])) for q in g])
tau = 2*math.pi/30
PH = {'tick': lambda f: cmath.exp(-1j*tau*f), 'half': lambda f: cmath.exp(-1j*tau/2*f), 'kappa': lambda f: cmath.exp(-1j*(2/3)*f)}
VV = {'prod': lambda p, a, b: p(a)*p(b), 'first': lambda p, a, b: p(a), 'second': lambda p, a, b: p(b), 'diff': lambda p, a, b: p(a - b),
      'resolvent': lambda p, a, b: (1/(1 - p(a)) if abs(1 - p(a)) > 1e-12 else 0.0)}
def gsum(X, sd, day, g):
    tot = []; 
    for key, v in D.items():
        x, s, col = key.split('|')
        if x != X or s != sd: continue
        P = [((q['f1'], q['f2']) if day == 'f' else (fp(q['r1']), fp(q['r2']))) for q in v['rows'] if (not q['boson']) and q['x'] == 'gluon']
        tot.append(sum(g(a, b) for a, b in P))
    return sum(tot)/len(tot), tot
say("\nexact sums over gluon-x paths per member (colour average; per colour), f1, f1^2, f1 f2, f1-f2:")
for day in ('f', "f'"):
    for X in ('u', 'd'):
        for nm, g in (('f1', lambda a, b: sp.Integer(a)), ('f1^2', lambda a, b: sp.Integer(a)**2), ('f1f2', lambda a, b: sp.Integer(a*b)), ('f1-f2', lambda a, b: sp.Integer(a - b))):
            vals = [gsum(X, sd, day, g) for sd in SD]
            say(f"  day {day:2s} {X} {nm:5s}: avg {[sp.nsimplify(v[0]) for v in vals]} per colour {[v[1] for v in vals]}")
say("\nscores, gluon-x paths only (leptons have none: they keep (sqrt2, 2/9) exactly):")
rows = []
for day in ('f', "f'"):
    for a_n, a in (('1/2', 0.5), ('1/12', 1/12)):
        for vn in VV:
            for ph in PH:
                g = lambda x, y, p=PH[ph], vf=VV[vn]: vf(p, x, y)
                hu = np.array([1 + a*gsum('u', sd, day, g)[0] for sd in SD], complex)
                hd = np.array([1 + a*gsum('d', sd, day, g)[0] for sd in SD], complex)
                try:
                    W, P = both(sides_to_edges(list(hu)), sides_to_edges(list(hd))); pc, pm, wc = P['chi2'], P['maxres'], W['chi2']
                except Exception:
                    pc = pm = wc = float('nan')
                rows.append((np.nan_to_num(pc, nan=1e9), day, a_n, vn, ph, pm, wc, hu, hd))
rows.sort(key=lambda r: r[0])
for r in rows:
    say(f"  {r[1]:2s} a={r[2]:4s} {r[3]:9s} {r[4]:5s}: P {r[0]:10.2f} (max {r[5]:7.2f}) W {r[6]:9.2f}  h_u {np.round(r[7], 4)} h_d {np.round(r[8], 4)}")
say(f"hits (P max < 2): {sum(1 for r in rows if r[5] < 2)} of {len(rows)}")
open('<local-path>', 'w').write("\n".join(out) + "\n")

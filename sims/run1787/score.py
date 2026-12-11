"""Run 1787 parts B and C (numeric scoring of the definite rules listed in lab_notes.md BEFORE scoring).
amount_X(side) = 1 + a * sum_paths v(f1, f2), per member; quarks colour-averaged (day as it is) or per member (colour-blind day f').
Family S: the sector's own paths. Family D: quark minus its lepton (leptons see exactly 1 by construction).
Scorer: run 1784's lib84.both (imported, unmodified); electron: lib84.electron_checks at size 1 on (sqrt2, 2/9)."""
import sys, json, math, cmath, itertools
sys.path.insert(0, '<local-path>'); sys.path.insert(0, '<local-path>')
sys.path.insert(0, '<local-path>')
import numpy as np
from lib84 import both, electron_checks
from lib import sides_to_edges, SIDES as LSIDES
sys.path.insert(0, '<local-path>')
from base import pair8
from common import C8
assert [tuple(s) for s in LSIDES] == [(1, 2), (1, 3), (2, 3)], LSIDES
D = json.load(open('<local-path>'))
Tp = [5, 6, 10, 15, 10, 6, 3, 1]
def fp(v): return int(pair8(Tp, tuple(v)))
out = []
def say(*a):
    s = " ".join(str(x) for x in a); print(s); sys.stdout.flush(); out.append(s)

SD = ['(1, 2)', '(1, 3)', '(2, 3)']
def paths(X, sd, day, which):
    """list of lists (one per colour member) of (f1, f2)."""
    res = []
    for key, v in D.items():
        x, s, col = key.split('|')
        if x != X or s != sd: continue
        R = [q for q in v['rows'] if q['boson']]
        if which == 'coloured': R = [q for q in R if q['k1'] in ('leptoquark', 'triplet')]
        res.append([(q['f1'], q['f2']) if day == 'f' else (fp(q['r1']), fp(q['r2'])) for q in R])
    return res
tau = 2*math.pi/30
PH = {'tick': lambda f: cmath.exp(-1j*tau*f), 'half': lambda f: cmath.exp(-1j*tau/2*f), 'kappa': lambda f: cmath.exp(-1j*(2/3)*f)}
def V(vn, ph):
    p = PH[ph]
    return {'prod': lambda a, b: p(a)*p(b), 'first': lambda a, b: p(a), 'second': lambda a, b: p(b), 'diff': lambda a, b: p(a - b),
            'resolvent': lambda a, b: (1/(1 - p(a)) if abs(1 - p(a)) > 1e-12 else 0.0)}[vn]
def Ssum(X, sd, day, which, g):
    P = paths(X, sd, day, which)
    return sum(sum(g(a, b) for a, b in pm) for pm in P)/len(P)
def amounts(X, day, which, g, fam, a):
    L = {'u': 'nu', 'd': 'e', 'nu': 'nu', 'e': 'e'}[X]
    h = []
    for sd in SD:
        s = Ssum(X, sd, day, which, g)
        if fam == 'D': s -= Ssum(L, sd, day, which, g)
        h.append(1 + a*s)
    return np.array(h, complex)
F_side = {'u': [1, 0, -1], 'd': [3, 2, 1]}
c0 = 1j/math.sqrt(12)*cmath.exp(-1j*math.pi/30)
def linfit(h, F):
    A = np.vstack([np.ones(3), F]).T.astype(complex); coef, *_ = np.linalg.lstsq(A, h, rcond=None)
    resid = float(np.max(np.abs(A @ coef - h))); return coef[1]/coef[0], resid
rows = []
cands = []
for day in ('f', "f'"):
    for fam in ('S', 'D'):
        for which in ('boson', 'coloured'):
            for a_n, a in (('1/2', 0.5), ('1/12', 1/12)):
                for vn in ('prod', 'first', 'second', 'diff', 'resolvent'):
                    for ph in ('tick', 'half', 'kappa'):
                        cands.append((day, fam, which, a_n, a, vn, ph))
say(f"{len(cands)} candidates (listed in lab_notes before scoring)")
for (day, fam, which, a_n, a, vn, ph) in cands:
    g = V(vn, ph)
    hu = amounts('u', day, which, g, fam, a); hd = amounts('d', day, which, g, fam, a)
    he = amounts('e', day, which, g, fam, a)
    cu, ru = linfit(hu, F_side['u']); cd, rd = linfit(hd, F_side['d'])
    try:
        W, P = both(sides_to_edges(list(hu)), sides_to_edges(list(hd)))
        pc, pm, wc = P['chi2'], P['maxres'], W['chi2']
    except Exception as ex:
        pc, pm, wc = float('nan'), float('nan'), float('nan')
    ec = electron_checks(sides_to_edges(list(he)), 1.0)
    rows.append(dict(day=day, fam=fam, which=which, a=a_n, v=vn, ph=ph, P=pc, Pmax=pm, W=wc, cu=cu, cd=cd, ru=ru, rd=rd,
                     dS=ec['dS'], dR=ec['dR'], hu=hu, hd=hd, he=he))
rows.sort(key=lambda r: (np.nan_to_num(r['P'], nan=1e9)))
say("\nall candidates, sorted by P chi2 (P = review's errors, 9 numbers; W = wide); linear reading c = slope/intercept per sector, its max residual;"
    " electron at size 1 on (sqrt2, 2/9): dS, dR (0 for family D by construction)")
for r in rows:
    say(f"{r['day']:2s} {r['fam']} {r['which']:8s} a={r['a']:4s} {r['v']:9s} {r['ph']:5s} | P {r['P']:10.2f} (max {r['Pmax']:7.2f}) W {r['W']:10.2f} |"
        f" c_u {r['cu'].real:+.4f}{r['cu'].imag:+.4f}i (res {r['ru']:.1e}) c_d {r['cd'].real:+.4f}{r['cd'].imag:+.4f}i (res {r['rd']:.1e}) |"
        f" e: dS {r['dS']:+.3f} dR {r['dR']:+.3f}")
say(f"\nc0 = {c0.real:+.4f}{c0.imag:+.4f}i; hits (P max < 2): {sum(1 for r in rows if r['Pmax'] < 2)} of {len(rows)}")
say("nearest linear readings to c0 (both sectors): ")
for r in sorted(rows, key=lambda r: abs(r['cu'] - c0) + abs(r['cd'] - c0))[:8]:
    say(f"   {r['day']} {r['fam']} {r['which']} a={r['a']} {r['v']} {r['ph']}: c_u {r['cu']:.4f}, c_d {r['cd']:.4f}; P {r['P']:.1f}")
open('<local-path>', 'w').write("\n".join(out) + "\n")

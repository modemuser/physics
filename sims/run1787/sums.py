"""Run 1787 part B (exact): sums over the boson-step paths of functions of the frames, per sector, side, colour;
quark (colour average) minus lepton; also with the colour-blind frames f' (the day with its colour part removed)."""
import sys, json
sys.path.insert(0, '<local-path>')
from collections import Counter, defaultdict
from fractions import Fraction as Fr
import sympy as sp
from base import *
from common import C8

out = []
def say(*a):
    s = " ".join(str(x) for x in a); print(s); out.append(s)
D = json.load(open('<local-path>'))

# colour-blind day: T' = T - (a alpha_1 + b alpha_3) (nodes 1, 3 in 1-indexing = indices 0, 2) with <T', alpha_0> = <T', alpha_2> = 0
a, b = sp.symbols('a b')
T = [sp.Rational(x) for x in Tvec]
Tp = [T[i] - (a if i == 0 else 0) - (b if i == 2 else 0) for i in range(8)]
sol = sp.solve([sum(C8[0][j]*Tp[j] for j in range(8)), sum(C8[2][j]*Tp[j] for j in range(8))], [a, b])
Tp = [sp.nsimplify(x.subs(sol)) for x in Tp]
say("colour part removed: a, b =", sol, "; T' =", Tp)
def fp(v): return sum(Tp[i]*C8[i][j]*v[j] for i in range(8) for j in range(8) if C8[i][j])

z = sp.exp(2*sp.pi*sp.I/30)
G = {'f1': lambda p, q: p, 'f1^2': lambda p, q: p**2, 'f1*f2': lambda p, q: p*q, '(f1-f2)': lambda p, q: p - q,
     '(f1-f2)^2': lambda p, q: (p - q)**2, 'f1^3': lambda p, q: p**3}
SECT = ('u', 'd', 'e', 'nu')
SIDES = ['(1, 2)', '(1, 3)', '(2, 3)']
rows = defaultdict(dict)
for key, v in D.items():
    X, sd, col = key.split('|')
    R = [q for q in v['rows'] if q['boson']]
    rows[(X, sd)][col] = (v['F'], R)

def stats(R, use_fp=False):
    res = {}
    for gn, g in G.items():
        if use_fp: res[gn] = sum(g(fp(tuple(q['r1'])), fp(tuple(q['r2']))) for q in R)
        else: res[gn] = sum(g(sp.Integer(q['f1']), sp.Integer(q['f2'])) for q in R)
    return res

for use_fp in (False, True):
    say(f"\n=== sums over the 12 boson-step paths per member, frames {'f (colour-blind projection)' if use_fp else 'f (the day as it is)'} ===")
    tab = {}
    for X in SECT:
        for sd in SIDES:
            cols = rows[(X, sd)]
            per = {c: stats(R, use_fp) for c, (F, R) in cols.items()}
            F = list(cols.values())[0][0]
            avg = {gn: sp.nsimplify(sum(p[gn] for p in per.values())/len(per)) for gn in G}
            cb = all(len(set(sp.nsimplify(p[gn]) for p in per.values())) == 1 for gn in G)
            tab[(X, sd)] = (F, avg)
            say(f"  {X:3s} {sd} F={F:+d}: colour-blind per member: {cb};  " + ", ".join(f"{gn}={avg[gn]}" for gn in G))
            if not cb:
                say("       per colour: " + "; ".join(f"{c}: f1={p['f1']}, f1^2={p['f1^2']}" for c, p in per.items()))
    say("  quark (colour average) minus lepton, as functions of F:")
    Fs = sp.symbols('F')
    for Q, L in (('u', 'nu'), ('d', 'e')):
        for gn in G:
            pts = [(tab[(Q, sd)][0], sp.nsimplify(tab[(Q, sd)][1][gn] - tab[(L, sd)][1][gn])) for sd in SIDES]
            poly = sp.interpolate(pts, Fs)
            say(f"    {Q}-{L} {gn:10s}: values {[p[1] for p in pts]} at F {[p[0] for p in pts]} -> {sp.expand(poly)}")
    say("  lepton (and quark) sums as functions of F, the same polynomial for both sectors? (six points)")
    for gn in G:
        for grp in (('u', 'd'), ('nu', 'e')):
            pts = [(tab[(X, sd)][0], tab[(X, sd)][1][gn]) for X in grp for sd in SIDES]
            pu = sp.interpolate(pts[:3], Fs); ok = all(sp.simplify(pu.subs(Fs, F) - val) == 0 for F, val in pts[3:])
            say(f"    {grp} {gn:10s}: {sp.expand(pu)} from {grp[0]}; holds for {grp[1]}: {ok}")

# the swapped paths: which paths of the quark (colour sum) are the lepton's with the order reversed
say("\n=== which paths differ: quark (three colours) against lepton x3, ordered (f1,f2), kinds ===")
for Q, L in (('u', 'nu'), ('d', 'e')):
    for sd in SIDES:
        cq = Counter(); [cq.update((q['f1'], q['f2'], q['k1'], q['k2'], q['x']) for q in R) for (F, R) in rows[(Q, sd)].values()]
        cl = Counter(); [cl.update({(q['f1'], q['f2'], q['k1'], q['k2'], q['x']): 3 for q in R}) for (F, R) in rows[(L, sd)].values()]
        cqf = Counter({(k[0], k[1]): 0 for k in cq});
        say(f"  {Q}/{L} {sd}: quark-only {sorted((k, n) for k, n in (cq - cl).items())}")
        say(f"           lepton-only {sorted((k, n) for k, n in (cl - cq).items())}")
open('<local-path>', 'w').write("\n".join(out) + "\n")

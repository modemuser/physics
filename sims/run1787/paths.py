"""Run 1787 part A: all two-step paths e1 -> x -> -e2 with r1 + r2 = r (the side's join root), x = e1 - r1 a root or 0.
Exact integer arithmetic on the 240 roots. Labels and kinds from run 1780's base.py (imported, unmodified)."""
import sys, json
sys.path.insert(0, '<local-path>')
from collections import Counter, defaultdict
from fractions import Fraction as Fr
from base import *

out = []
def say(*a):
    s = " ".join(str(x) for x in a); print(s); out.append(s)

def f(v):
    x = pair8(Tvec, v); assert x.denominator == 1; return int(x)
ZERO = (0,)*8
def kindx(v):
    if v == ZERO: return 'cartan'
    k = kind(v)
    return k
def lab(v):
    if v == ZERO: return 'H'
    if v in Mpset: return name(v)
    if neg(v) in Mpset: return '-' + name(neg(v))
    return kindx(v)

def partner(e1, b):
    X = name(e1)
    c = [w for w in Mp if copy_of(w) == b and name(w) == PARTNER[X] and add(e1, w) in Hset and Q3(add(e1, w)) == 0]
    assert len(c) == 1; return c[0]

def all_paths(e1, e2):
    r = add(e1, e2); P = []
    for r1 in roots:
        r2 = sub(r, r1)
        if r2 not in RS: continue
        x = sub(e1, r1)
        if x == ZERO or x in RS:
            P.append((r1, r2, x))
    return P

# check F
for X in LEFT:
    say(X, "side roots f:", {sd: f(SIDE_ROOT[X][sd]) for sd in SIDES})
DATA = {}
say("\n=== A. paths per member (ordered: r1 is the step at e1's end), sides (12),(13),(23) ===")
for X in LEFT:
    for (a, b) in SIDES:
        for e1 in [v for v in Mp if name(v) == X and copy_of(v) == a]:
            e2 = partner(e1, b); r = add(e1, e2)
            P = all_paths(e1, e2)
            rows = []
            for r1, r2, x in P:
                boson = (r1 not in Mpset and neg(r1) not in Mpset and r2 not in Mpset and neg(r2) not in Mpset)
                rows.append(dict(k1=kindx(r1), k2=kindx(r2), x=lab(x), f1=f(r1), f2=f(r2), boson=boson,
                                 col1=colour(r1), col2=colour(r2), colx=colour(x) if x != ZERO else (0, 0), r1=r1, r2=r2))
            DATA[(X, (a, b), colour(e1))] = dict(F=f(r), rows=rows)
            say(f"{X:3s} side {a}{b} colour {colour(e1)} F={f(r):+d}: all {len(rows)}, boson-step {sum(q['boson'] for q in rows)}")
            if X in ('u', 'nu') and (a, b) == (1, 2) or (X in ('d', 'e') and (a, b) == (1, 2)):
                for q in sorted(rows, key=lambda q: (not q['boson'], q['k1'], q['k2'], q['f1'])):
                    say(f"      {'B' if q['boson'] else 'm'} {q['k1']:>16s} -> x={q['x']:>16s} -> {q['k2']:16s} f=({q['f1']:+d},{q['f2']:+d}) col1={q['col1']} col2={q['col2']}")

say("\n=== A2. ordered kind multisets (boson-step), per member; equal across colours and to the lepton? ===")
def kms(rows, boson=True):
    return Counter((q['k1'], q['k2']) for q in rows if q['boson'] == boson or not boson)
for (Q, L) in (('u', 'nu'), ('d', 'e')):
    for sd in SIDES:
        ks = {k[2]: kms(v['rows']) for k, v in DATA.items() if k[0] == Q and k[1] == sd}
        kl = [kms(v['rows']) for k, v in DATA.items() if k[0] == L and k[1] == sd][0]
        say(f"  {Q} vs {L} side {sd}: quark colours alike: {len(set(map(lambda c: tuple(sorted(c.items())), ks.values()))) == 1};"
            f" quark = lepton: {all(c == kl for c in ks.values())}")
    k0 = [kms(v['rows']) for k, v in DATA.items() if k[0] == Q and k[1] == (1, 2)][0]
    say("   ordered kinds", Q, dict(k0))
    k0 = [kms(v['rows']) for k, v in DATA.items() if k[0] == L and k[1] == (1, 2)][0]
    say("   ordered kinds", L, dict(k0))

say("\n=== A3. frames (f1, f2) multisets, boson-step, per sector, side, colour ===")
FT = {}
for X in LEFT:
    for sd in SIDES:
        for k, v in DATA.items():
            if k[0] == X and k[1] == sd:
                ms = sorted((q['f1'], q['f2'], q['k1'][:4] + '/' + q['k2'][:4]) for q in v['rows'] if q['boson'])
                FT[(X, sd, k[2])] = ms
                say(f"  {X:3s} {sd} col {k[2]} F={v['F']:+d}: " + " ".join(f"({a:+d},{b:+d}){t}" for a, b, t in ms))
say("\n  same (f1,f2) multiset across the three colours of a quark?")
for X in ('u', 'd'):
    for sd in SIDES:
        s = [tuple((a, b) for a, b, t in FT[k]) for k in FT if k[0] == X and k[1] == sd]
        say(f"   {X} {sd}: distinct over colours {len(set(s))}")
say("  colour-averaged quark multiset (each colour weight 1/3) equal to the lepton's?")
for (Q, L) in (('u', 'nu'), ('d', 'e')):
    for sd in SIDES:
        cq = Counter(); [cq.update(Counter((a, b) for a, b, t in FT[k])) for k in FT if k[0] == Q and k[1] == sd]
        cl = Counter((a, b) for a, b, t in [FT[k] for k in FT if k[0] == L and k[1] == sd][0])
        cl3 = Counter({k: 3*v for k, v in cl.items()})
        say(f"   {Q}/{L} {sd}: equal: {cq == cl3}; quark-only (x3): {dict(cq - cl3)}; lepton-only (x3): {dict(cl3 - cq)}")
json.dump({f"{k[0]}|{k[1]}|{k[2]}": dict(F=v['F'], rows=[{kk: (list(vv) if isinstance(vv, tuple) else vv) for kk, vv in q.items()} for q in v['rows']])
           for k, v in DATA.items()}, open('<local-path>', 'w'))
open('<local-path>', 'w').write("\n".join(out) + "\n")

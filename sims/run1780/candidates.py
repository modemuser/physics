"""Run 1780 part C: forced candidates for the side amounts, no fitted number (then a one-scale reverse test,
said as such). mpmath 30 digits. Output candidates_output.txt, candidates.json.

Amount on the side's root from its frames a day F and its ring r (ticks to come back), per order of the mirrors.
"""
import json, sys
from collections import Counter
import mpmath as mp
from numlib import *
out = []; OUT = {}
def say(*a):
    s = " ".join(str(x) for x in a); print(s); sys.stdout.flush(); out.append(s)

OBJ = json.load(open('<local-path>'))
pats = Counter()
for o in OBJ['orders']:
    pats[(tuple(o['Fu']), tuple(o['ru']), tuple(o['Fd']), tuple(o['rd']))] += 1
pats = sorted(pats.items())
HUB = ((1, 0, -1), (30, 2, 30), (3, 2, 1), (10, 15, 30))
assert any(p == HUB for p, n in pats)

BIG = mp.mpf(10)**6
CANDS = {
    'ring r': lambda F, r: mp.mpf(r),
    '1/r': lambda F, r: 1/mp.mpf(r),
    '1/|F| (rest -> 1e6)': lambda F, r: BIG if F == 0 else 1/mp.mpf(abs(F)),
    'F^2': lambda F, r: mp.mpf(F*F),
    '|F| (added)': lambda F, r: mp.mpf(abs(F)),
}
NULL = ['lines joining X through the root (6 quark, 2 lepton, every side)', 'hub pairing squared (9 every side)',
        'steady counts (steady.py: equal on the three sides by P)']
say("candidates evaluated:", list(CANDS), "; null by symmetry (exactly equal on the three sides):", NULL)
BASES = {'Koide both': (KOIDE, KOIDE), 'quark fits': (QU, QD)}

def amounts(cand, F, r, whole):
    h = [CANDS[cand](f, rr) for f, rr in zip(F, r)]
    m = sum(h)/3
    if m == 0: return None
    return [x/m for x in h]          # mean one (equal amounts give back the triangle)

def evaluate(cand, base, whole, pat, t=None):
    Fu, ru, Fd, rd = pat
    hu = amounts(cand, Fu, ru, whole); hd = amounts(cand, Fd, rd, whole)
    if hu is None or hd is None: return None
    if t is not None:
        hu = [1 + t*(x - 1) for x in hu]; hd = [1 + t*(x - 1) for x in hd]
    (bu, bd) = BASES[base]
    r, _ = mixing(table(*bu, sides_to_edges(hu), whole), table(*bd, sides_to_edges(hd), whole))
    r0, _ = mixing(table(*bu, [1, 1, 1], whole), table(*bd, [1, 1, 1], whole))
    r['hu'] = hu; r['hd'] = hd
    r['ratios'] = [r['su'][0]**2/r['su'][2]**2, r['su'][1]**2/r['su'][2]**2, r['sd'][0]**2/r['sd'][2]**2, r['sd'][1]**2/r['sd'][2]**2]
    r['ratios0'] = [r0['su'][0]**2/r0['su'][2]**2, r0['su'][1]**2/r0['su'][2]**2, r0['sd'][0]**2/r0['sd'][2]**2, r0['sd'][1]**2/r0['sd'][2]**2]
    r['Qd'] = koideQ(r['sd'])
    return r

say("\n=== C1. hub orientation (b = Tvec): F_u = (1, 0, -1), rings (30, 2, 30); F_d = (3, 2, 1), rings (10, 15, 30) ===")
prim = []
for cand in CANDS:
    for base in BASES:
        for whole in (False, True):
            r = evaluate(cand, base, whole, HUB)
            if r is None: say(f"  {cand} {base}: undefined"); continue
            say(f"  {cand:20s} | {base:10s} | {'whole' if whole else 'hop  '} | h_u = {[mp.nstr(x, 4) for x in r['hu']]}"
                f" h_d = {[mp.nstr(x, 4) for x in r['hd']]} | |V_us| {mp.nstr(r['Vus'], 4)}, |V_cb| {mp.nstr(r['Vcb'], 4)},"
                f" |V_ub| {mp.nstr(r['Vub'], 4)}, J {mp.nstr(r['J'], 3)} | m_d/m_b {mp.nstr(r['ratios'][2], 3)}"
                f" (was {mp.nstr(r['ratios0'][2], 3)}), m_s/m_b {mp.nstr(r['ratios'][3], 3)} (was {mp.nstr(r['ratios0'][3], 3)})"
                f" | score {score(r):.2f}")
            prim.append(dict(cand=cand, base=base, whole=whole, Vus=float(r['Vus']), Vcb=float(r['Vcb']),
                             Vub=float(r['Vub']), J=float(r['J']), score=score(r)))
OUT['hub'] = prim

say("\n=== C2. all 48 patterns over the 256 orders (each pattern weighted by its number of orders) ===")
allr = []
for cand in CANDS:
    for base in BASES:
        for whole in (False, True):
            sc = []
            for pat, n in pats:
                r = evaluate(cand, base, whole, pat)
                if r is None: continue
                sc.append((score(r), n, pat, float(r['Vus']), float(r['Vcb']), float(r['Vub']), float(r['J'])))
                allr.append(dict(cand=cand, base=base, whole=whole, pat=pat, n=n, score=score(r), Vus=float(r['Vus']),
                                 Vcb=float(r['Vcb']), Vub=float(r['Vub']), J=float(r['J'])))
            sc.sort()
            med = sorted(x[0] for x in sc)[len(sc)//2]
            b = sc[0]
            say(f"  {cand:20s} | {base:10s} | {'whole' if whole else 'hop  '} | best score {b[0]:.2f} at F_u={b[2][0]},"
                f" F_d={b[2][2]}: |V| = {b[3]:.4f}, {b[4]:.4f}, {b[5]:.5f}, J {b[6]:+.2e} | median score {med:.2f}")
allr.sort(key=lambda x: x['score'])
say(f"\n  {len(allr)} evaluations; best ten by summed |log ratio| (guide 0.225, 0.041, 0.0037):")
for x in allr[:10]:
    say(f"   {x['score']:.2f} {x['cand']} {x['base']} {'whole' if x['whole'] else 'hop'} F_u={x['pat'][0]} F_d={x['pat'][2]}"
        f" rings {x['pat'][1]} {x['pat'][3]}: {x['Vus']:.4f} {x['Vcb']:.4f} {x['Vub']:.5f} J {x['J']:+.2e}")
near = [x for x in allr if x['score'] < mp.log(2)*3]
say(f"  evaluations within a factor two on all three (score < 3 ln 2 = 2.08 is necessary, not sufficient): "
    f"{sum(1 for x in allr if all(abs(mp.log(x[k]/G[k])) < mp.log(2) for k in ('Vus','Vcb','Vub')))}")
OUT['all'] = allr

say("\n=== C3. reverse test, ONE overall scale t (h = 1 + t (h_cand - 1)), solved for |V_us| = 0.225 (a one-parameter fit) ===")
rev = []
for cand in CANDS:
    for base in BASES:
        for whole in (False, True):
            def g1(t):
                r = evaluate(cand, base, whole, HUB, t)
                return r['Vus'] - G['Vus']
            grid = [mp.mpf(k)/100 for k in range(-300, 301, 3) if k != 0]
            vals = []
            for t in grid:
                try: vals.append(g1(t))
                except Exception: vals.append(None)
            sols = []
            for k in range(len(grid) - 1):
                if vals[k] is not None and vals[k + 1] is not None and vals[k]*vals[k + 1] < 0:
                    try: sols.append(mp.findroot(g1, (grid[k], grid[k + 1]), solver='anderson'))
                    except Exception: pass
            sols = sorted(sols, key=abs)[:2]
            for t in sols:
                r = evaluate(cand, base, whole, HUB, t)
                say(f"  {cand:20s} | {base:10s} | {'whole' if whole else 'hop  '} | t = {mp.nstr(t, 5)}: |V_cb| = {mp.nstr(r['Vcb'], 4)},"
                    f" |V_ub| = {mp.nstr(r['Vub'], 4)}, J = {mp.nstr(r['J'], 3)} | max|eta| = {mp.nstr(max(abs(x - 1) for x in r['hu'] + r['hd']), 3)}")
                rev.append(dict(cand=cand, base=base, whole=whole, t=float(t), Vcb=float(r['Vcb']), Vub=float(r['Vub']), J=float(r['J'])))
            if not sols:
                say(f"  {cand:20s} | {base:10s} | {'whole' if whole else 'hop  '} | no t in [-3, 3] gives 0.225")
OUT['reverse'] = rev
json.dump(OUT, open('<local-path>', 'w'), indent=1, default=str)
open('<local-path>', 'w').write("\n".join(out) + "\n")

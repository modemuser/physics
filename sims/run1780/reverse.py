"""Run 1780: (i) the reverse test: does any forced candidate's PATTERN of side amounts (per order of the mirrors)
match the patterns that give the guide CKM (quark fits, real amounts; familyB part 1), up to one overall scale?
(ii) leptons: the electron shares the down quark's roots and the neutrino the up quark's (run 1779), so the
same side amounts act on the leptons; PMNS from the part-1 solutions. mpmath. Output reverse_output.txt."""
import json, sys
import mpmath as mp
from numlib import *
out = []
def say(*a):
    s = " ".join(str(x) for x in a); print(s); sys.stdout.flush(); out.append(s)
B1 = json.load(open('<local-path>'))['results']
OBJ = json.load(open('<local-path>'))
CANDS = {'ring r': lambda F, r: mp.mpf(r), '1/r': lambda F, r: 1/mp.mpf(r),
         '1/|F|': lambda F, r: mp.mpf(10)**6 if F == 0 else 1/mp.mpf(abs(F)),
         'F^2': lambda F, r: mp.mpf(F*F), '|F|': lambda F, r: mp.mpf(abs(F))}
def mf(h):
    m = sum(h)/3; return [x/m - 1 for x in h]
pats = sorted(set((tuple(o['Fu']), tuple(o['ru']), tuple(o['Fd']), tuple(o['rd'])) for o in OBJ['orders']))
for lab, sols in B1.items():
    say(f"[{lab}] {len(sols)} solutions")
    best = []
    for s in sols:
        target = [mp.mpf(x) for x in s['eta_u'] + s['eta_d']]
        nt = mp.sqrt(sum(x*x for x in target))
        for cn, f in CANDS.items():
            for (Fu, ru, Fd, rd) in pats:
                c = mf([f(a, b) for a, b in zip(Fu, ru)]) + mf([f(a, b) for a, b in zip(Fd, rd)])
                nc = mp.sqrt(sum(x*x for x in c))
                if nc == 0: continue
                cos = sum(a*b for a, b in zip(c, target))/(nc*nt)
                best.append((float(cos), cn, Fu, Fd, [round(float(x), 3) for x in s['eta_u'] + s['eta_d']]))
    best.sort(reverse=True)
    say(f"  {len(best)} comparisons (solutions x 5 candidates x 48 patterns); best cosines (1 = same pattern up to scale):")
    for b in best[:6]: say("   ", b)
    say("  share with cosine > 0.9:", sum(1 for b in best if b[0] > 0.9), "; > 0.95:", sum(1 for b in best if b[0] > 0.95))
    # chance: cosine of a random 4-dim direction (two mean-free 3-vectors) with a fixed one > 0.9
import random
random.seed(3)
n = 200000; hit = 0
for _ in range(n):
    v = [random.gauss(0, 1) for _ in range(4)]
    if v[0]/mp.sqrt(sum(x*x for x in v)) > 0.9: hit += 1
say(f"chance that a random direction in the 4-dim space of mean-free (eta_u, eta_d) has cosine > 0.9 with a fixed one: {hit/n:.4f}")

say("\n(ii) leptons with the same side amounts (e on d's roots, nu on u's): base e Koide (sqrt2, 2/9), nu dossier fit (sqrt2, 0.4783)")
for lab, sols in B1.items():
    whole = 'whole' in lab
    for s in sols[:10]:
        he = [1 + x for x in s['eta_d']]; hn = [1 + x for x in s['eta_u']]
        r = pmns(table(*KOIDE, sides_to_edges(he), whole), table(*NU, sides_to_edges(hn), whole))
        r0 = pmns(table(*KOIDE, [1, 1, 1], whole), table(*NU, [1, 1, 1], whole))
        say(f"  [{'whole' if whole else 'hop'}] sin^2: 12 {mp.nstr(r['s12'], 4)}, 23 {mp.nstr(r['s23'], 4)}, 13 {mp.nstr(r['s13'], 4)}"
            f" (guide 0.31, 0.55, 0.022); electron Koide Q {mp.nstr(koideQ(r['se']), 7)} (unperturbed {mp.nstr(koideQ(r0['se']), 7)});"
            f" m_e/m_tau {mp.nstr(r['se'][0]**2/r['se'][2]**2, 4)} (was {mp.nstr(r0['se'][0]**2/r0['se'][2]**2, 4)})")
open('<local-path>', 'w').write("\n".join(out) + "\n")

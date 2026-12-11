"""Run 1780 part D5: second-order tables for generic amounts that are functions of a root's (f, ring) in the hub
order: do quark colours and the lepton of one join get different tables? (exact rationals)"""
import json, random
from fractions import Fraction as Fr
from base import *
import colour as C
out = []
def say(*a):
    s = " ".join(str(x) for x in a); print(s); out.append(s)
hs = tuple(json.load(open('<local-path>'))['hub_signs'])
FRh = frames_and_rings(order_from_orient(hs), roots)
random.seed(7)
fvals = sorted(set(x[0] for x in FRh.values())); frvals = sorted(set(FRh.values()))
FUN = {
  'random function of f': (lambda tab: (lambda v: tab[FRh[v][0]]))({f: Fr(random.randint(1, 1000)) for f in fvals}),
  'random function of (f, ring)': (lambda tab: (lambda v: tab[FRh[v]]))({k: Fr(random.randint(1, 1000)) for k in frvals}),
  'f + 10': lambda v: Fr(FRh[v][0] + 10),
  '(f + 10)^2': lambda v: Fr((FRh[v][0] + 10)**2),
  '2^f (exponential-linear)': lambda v: Fr(2)**FRh[v][0],
}
for fn, h in FUN.items():
    res = {}
    for X in LEFT:
        for (a, b) in [(1, 2), (1, 3), (2, 3), (1, 1)]:
            vals = []
            for e1 in [v for v in Mp if name(v) == X and copy_of(v) == a]:
                e2 = C.partner_in(e1, b)
                vals.append(sum(h(r1)*h(r2) for (o, ep, r1, r2) in C.paths(e1, e2)))
            res[(X, a, b)] = vals
    qsame = all(len(set(res[(X, a, b)])) == 1 for X in ('u', 'd') for (a, b) in [(1, 2), (1, 3), (2, 3), (1, 1)])
    ql = all(res[('u', a, b)][0] == res[('nu', a, b)][0] and res[('d', a, b)][0] == res[('e', a, b)][0]
             for (a, b) in [(1, 2), (1, 3), (2, 3), (1, 1)])
    say(f"{fn:30s}: colour-blind for quarks: {qsame}; quark (any colour) = lepton on every entry: {ql}")
    say(f"    u row 1 per colour: {[[float(x) for x in res[('u', 1, b)]] for b in (1, 2, 3)]}; nu row 1: {[float(res[('nu', 1, b)][0]) for b in (1, 2, 3)]}")
open('<local-path>', 'w').write("\n".join(out) + "\n")

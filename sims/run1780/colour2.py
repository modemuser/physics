"""Run 1780 part D4: is the multiset of (f, ring) of the two roots on each member's second-order paths the same
for every member of a join (3 colours of the quark and the lepton)? If so, NO amount that depends on a root only
through its frames a day and ring can tell quarks from leptons at second order. Checked in all 256 orders (exact)."""
import sys
from collections import Counter
from base import *
import colour as C   # reuses paths(), partner_in() (re-runs colour.py's prints; cheap)
out = []
def say(*a):
    s = " ".join(str(x) for x in a); print(s); out.append(s)
same_orders = 0; diff_orders = []
for s in ALL_SIGNS:
    FRs = frames_and_rings(order_from_orient(s), roots)
    ok = True
    for (a, b) in [(1, 2), (1, 3), (2, 3), (1, 1)]:
        for pairX in (('u', 'nu'), ('d', 'e')):
            ms = set()
            for X in pairX:
                for e1 in [v for v in Mp if name(v) == X and copy_of(v) == a]:
                    e2 = C.partner_in(e1, b)
                    ms.add(frozenset(Counter(tuple(sorted((FRs[r1], FRs[r2]))) for (o, ep, r1, r2) in C.paths(e1, e2)).items()))
            if len(ms) != 1: ok = False
    if ok: same_orders += 1
    else: diff_orders.append(s)
say("orders in which every member of every join (quark colours and lepton) sees the same multiset of (f, ring) pairs:",
    same_orders, "of 256")
say("orders where they differ (first five):", diff_orders[:5])
# the f values on the six triplet+leptoquark lines of the u side (1,2) root, hub order, by Pati-Salam pair
import json
hs = tuple(json.load(open('<local-path>'))['hub_signs'])
FRh = frames_and_rings(order_from_orient(hs), roots)
r = SIDE_ROOT['u'][(1, 2)]
for a_ in roots:
    b_ = sub(r, a_)
    if b_ in RS and a_ < b_ and 'triplet' in (kind(a_), kind(b_)):
        t, l = (a_, b_) if kind(a_) == 'triplet' else (b_, a_)
        say(f"  u side (1,2): triplet {t} colour {colour(t)} f={FRh[t][0]} ring={FRh[t][1]} | leptoquark {l} colour {colour(l)} f={FRh[l][0]} ring={FRh[l][1]}")
open('<local-path>', 'w').write("\n".join(out) + "\n")

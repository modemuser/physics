"""Run 1780 part D6: the same as D5 with amounts on a chi (a root and its opposite alike).
(a) random functions of (|f|, ring) in all 256 orders; (b) random amounts per chi (any, not from frames)."""
import json, random
from fractions import Fraction as Fr
from base import *
import colour as C
out = []
def say(*a):
    s = " ".join(str(x) for x in a); print(s); out.append(s)
random.seed(11)
PAIRS = [(1, 2), (1, 3), (2, 3), (1, 1)]
pathcache = {}
for X in LEFT:
    for (a, b) in PAIRS:
        for e1 in [v for v in Mp if name(v) == X and copy_of(v) == a]:
            e2 = C.partner_in(e1, b)
            pathcache[(X, a, b, e1)] = [(r1, r2) for (o, ep, r1, r2) in C.paths(e1, e2)]
def tables(h):
    res = {}
    for (X, a, b, e1), P in pathcache.items():
        res.setdefault((X, a, b), []).append(sum(h(r1)*h(r2) for r1, r2 in P))
    qblind = all(len(set(res[(X, a, b)])) == 1 for X in ('u', 'd') for (a, b) in PAIRS)
    ql = all(set(res[('u', a, b)]) == set(res[('nu', a, b)]) and set(res[('d', a, b)]) == set(res[('e', a, b)]) for (a, b) in PAIRS)
    return qblind, ql, res
# (a)
cnt = [0, 0]; bad = []
for s in ALL_SIGNS:
    FR = frames_and_rings(order_from_orient(s), roots)
    keys = sorted(set((abs(x[0]), x[1]) for x in FR.values()))
    tab = {k: Fr(random.randint(1, 10**6)) for k in keys}
    qb, ql, _ = tables(lambda v: tab[(abs(FR[v][0]), FR[v][1])])
    cnt[0] += qb; cnt[1] += ql
    if not (qb and ql): bad.append(s)
say(f"(a) random functions of (|f|, ring), one per order, 256 orders: colour-blind in {cnt[0]}, quark = lepton in {cnt[1]}")
# (b) random amounts per chi
for trial in range(3):
    amt = {}
    for v in roots:
        if v not in amt:
            x = Fr(random.randint(1, 10**6)); amt[v] = x; amt[neg(v)] = x
    qb, ql, res = tables(lambda v: amt[v])
    say(f"(b) random amounts per chi, trial {trial}: colour-blind {qb}, quark = lepton {ql};"
        f" u(1->2) per colour {[float(x) for x in res[('u', 1, 2)]]}, nu(1->2) {[float(x) for x in res[('nu', 1, 2)]]}")
# (c) amounts per chi that are invariant under colour (Weyl group of nodes 1, 3): average over the colour S3
def colour_orbit(v):
    orb = {v}; fr = [v]
    while fr:
        w = fr.pop()
        for i in (0, 2):
            x = refl_node(i, w)
            if x not in orb: orb.add(x); fr.append(x)
    return frozenset(orb)
for trial in range(3):
    amt = {}
    for v in roots:
        if v not in amt:
            x = Fr(random.randint(1, 10**6))
            for w in colour_orbit(v) | colour_orbit(neg(v)): amt[w] = x
    qb, ql, res = tables(lambda v: amt[v])
    say(f"(c) random colour-blind amounts per chi, trial {trial}: colour-blind {qb}, quark = lepton {ql};"
        f" u(1->2) {[float(x) for x in res[('u', 1, 2)]]}, nu(1->2) {[float(x) for x in res[('nu', 1, 2)]]},"
        f" u(1->3) {[float(x) for x in res[('u', 1, 3)]]}, nu(1->3) {[float(x) for x in res[('nu', 1, 3)]]}")
open('<local-path>', 'w').write("\n".join(out) + "\n")
# (d) colour-blind amounts per ROOT (a root and its opposite independent)
for trial in range(3):
    amt = {}
    for v in roots:
        if v not in amt:
            x = Fr(random.randint(1, 10**6))
            for w in colour_orbit(v): amt[w] = x
    qb, ql, res = tables(lambda v: amt[v])
    say(f"(d) random colour-blind amounts per ROOT (r, -r independent), trial {trial}: colour-blind {qb}, quark = lepton {ql};"
        f" u(1->2) {[float(x) for x in res[('u', 1, 2)]]}, nu(1->2) {[float(x) for x in res[('nu', 1, 2)]]}")
# the 12 non-matter lines of a join root r: does every member's path set cover exactly them (as chi pairs)?
def chi(v): return frozenset((v, neg(v)))
cover = True
for (X, a, b, e1), P in pathcache.items():
    if a == b: continue
    r = SIDE_ROOT[X][(a, b)] if (a, b) in SIDE_ROOT[X] else None
    lines_r = set()
    for x in roots:
        y = sub(r, x)
        if y in RS and not (x in Mpset or neg(x) in Mpset):
            lines_r.add(frozenset((chi(x), chi(y))))
    got = set(frozenset((chi(r1), chi(r2))) for r1, r2 in P)
    if got != lines_r or len(P) != 12: cover = False
say("every member's 12 paths between two copies are exactly the 12 non-matter lines of the join root, as chi pairs:", cover)
open('<local-path>', 'w').write("\n".join(out) + "\n")

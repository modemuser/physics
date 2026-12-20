"""Run 2343: the Higgs-type roots and hands, frame A (package) and frame B (old labels, read from the old scripts)."""
import collections
import sys
from fractions import Fraction

import numpy as np

from physics.e8 import ROOTS
from physics.e8 import icosian as I
from physics.particles import particle, _y, _weight, CS5, _Y

R = [tuple(int(c) for c in r) for r in ROOTS]
RS = set(R)
P = {r: particle(r) for r in R}
add = lambda a, b: tuple(x + y for x, y in zip(a, b))
neg = lambda a: tuple(-x for x in a)

print("== frame A (the tick's frame, package labels)")
higgs = [r for r in R if P[r].colour == (0, 0, 0) and abs(P[r].T3) == Fraction(1, 2) and abs(P[r].Y) == Fraction(1, 2)]
print("Higgs-labelled roots:", len(higgs), collections.Counter((P[r].name, P[r].hand) for r in higgs))


def grade_of(v):
    w = _weight(_y(v, CS5))
    g = (2 * sum(w)) % 5
    return (g - 5 if g > 2 else g), w


def Y_of(w):
    return sum((a * b for a, b in zip(w, _Y)), Fraction(0))


# H1: g = 4Y mod 5 on colour singlets, on roots and on random lattice vectors
ok, n = True, 0
rng = np.random.default_rng(0)
vecs = R + [tuple(int(c) for c in rng.integers(-3, 4, size=8)) for _ in range(20000)]
for v in vecs:
    g, w = grade_of(v)
    if len(set(w[:3])) == 1:
        y2 = 2 * Y_of(w)
        assert y2.denominator == 1
        n += 1
        ok &= (g - 2 * int(y2)) % 5 == 0
print(f"H1 g = 4Y = 2(2Y) mod 5 on {n} colourless vectors:", ok)
hp = [r for r in R if P[r].hand == 1]
hm = [r for r in R if P[r].hand == -1]
hs = set(higgs)
opp = sum(1 for a in hp for b in hm if add(a, b) in hs)
same = collections.Counter()
for h in higgs:
    for a in R:
        b = add(neg(h), neg(a))                       # a + b + h = 0
        if b in RS and P[a].hand == P[b].hand != 0:
            same[tuple(sorted((P[a].name, P[b].name))) + (P[h].name,)] += 1
print("H1 opposite-hand pairs of roots summing to a Higgs-type root:", opp)
print("   same-hand meetings a + b + h = 0 (ordered a, b):", dict(same))

# H2: icosian products of (L, Lbar) pairs
orb = I.orbits()
ic = I.Icosians(unit=orb[0][0])
L = [r for r in higgs if P[r].hand == 1]
Lb = [r for r in higgs if P[r].hand == -1]
kinds = collections.Counter()
handless_doublets = 0
for a in L:
    for b in Lb:
        for x, y in ((a, b), (b, a)):
            p = ic.mul(x, y)
            g, w = grade_of(p)
            col0 = len(set(w[:3])) == 1
            yy = Y_of(w)
            t3 = Fraction(w[4] - w[3], 2)
            if p in RS:
                kinds[("root", P[p].name, P[p].hand)] += 1
            else:
                kinds[("not a root", ic.norm(p), g)] += 1
            if g == 0 and col0 and abs(yy) == Fraction(1, 2):
                handless_doublets += 1
print("H2 products of an L and an Lbar (both orders, 800):")
for k, v in sorted(kinds.items(), key=lambda kv: -kv[1]):
    print("   ", k, v)
print("   hand-less with the doublet's charges:", handless_doublets)
sums = collections.Counter((P[add(a, b)].name if add(a, b) in RS else ("zero" if not any(add(a, b)) else "not a root"))
                           for a in L for b in Lb)
print("   sums L + Lbar (400):", dict(sums))

print("== frame B (old labels: so(10) x su(4))")
import os                                                # the old labels live in the archived scripts, outside this tree
sys.path.insert(0, os.environ["OLD_LABELS_PATH"])
import lib_hinge as lh                                   # noqa: E402  (old record, read only)
assert [tuple(r) for r in lh.ROOTS] == R or set(tuple(r) for r in lh.ROOTS) == RS
cls = {r: lh.classify_root(r) for r in R}
print("classes:", collections.Counter(c.split("(")[0] if c.startswith("matter") else c for c in cls.values()))
hB = [r for r in R if cls[r] == "Higgs_10_6"]
handB = {r: (1 if r in lh.M_PLUS_SET else -1 if r in lh.M_MINUS_SET else 0) for r in R}
print("Higgs_10_6 roots:", len(hB), " their hands:", collections.Counter(handB[r] for r in hB))


def nmB(r):
    c = cls[r]
    if c.startswith("matter("):
        nm = c[len("matter("):-1]
        name, cp = nm.split("[")
        return name, int(cp.rstrip("]"))
    return c, 0


hBs = set(hB)
oppB = sum(1 for a in R if handB[a] == 1 for b in R if handB[b] == -1 and add(a, b) in hBs)
print("H3 opposite-hand pairs summing to a Higgs_10_6 root:", oppB)
meet = collections.Counter()
copies = collections.Counter()
for h in hB:
    for a in R:
        b = add(neg(h), neg(a))
        if b in RS and handB[a] == handB[b] != 0:
            na, nb = nmB(a), nmB(b)
            meet[tuple(sorted((na[0].lstrip("-"), nb[0].lstrip("-"))))] += 1
            copies[("same copy" if abs(na[1]) == abs(nb[1]) else "two copies")] += 1
print("   same-hand meetings a + b + h = 0 with h in (10,6) (ordered):", dict(meet))
print("   copies of a and b:", dict(copies))

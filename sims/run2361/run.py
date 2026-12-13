"""run2361: seesaws (root SU(2)s) acting on nucleon roots: isospin, a charge-blind spin, like-pair pulls, exchange."""
import collections, itertools, json
from physics import e8
from physics import particles as P
from physics.particles.feynman import eps
from physics.light import nucleus as LN
from physics.matter import day_split as DS
o = LN.nucleus_objects()
PR = [tuple(x) for x in o["protons"]]; NE = [tuple(x) for x in o["neutrons"]]; NUC = PR + NE
kind = {r: "p" for r in PR} | {r: "n" for r in NE}
R = [tuple(r) for r in e8.ROOTS]; nm = {tuple(p.root): p.name for p in P.all_particles()}
add = lambda a, b: tuple(x + y for x, y in zip(a, b)); neg = lambda a: tuple(-x for x in a)
def doublets(s, same_kind):
    out = []
    for r in NUC:
        if e8.inner(r, s) == -1 and add(r, s) in kind and ((kind[add(r, s)] == kind[r]) == same_kind):
            out.append((r, add(r, s)))
    return out
print("S1 isospin: roots pairing nucleons across kinds, by number of doublets:", flush=True)
iso = sorted(((len(doublets(s, False)), nm[s]) for s in R), reverse=True)[:4]; print("   ", iso, flush=True)
W = max(R, key=lambda s: len(doublets(s, False)))
print("   W used:", nm[W], "pairs", len(doublets(W, False)), "proton -> neutron", flush=True)
print("S2 spin: roots orthogonal to W pairing nucleons within their kind:", flush=True)
best = collections.Counter(); rows = []
for s in R:
    if e8.inner(s, W) != 0: continue
    d = doublets(s, True); dots = collections.Counter(e8.inner(r, s) for r in NUC)
    rows.append((len(d), nm[s], dict(dots)))
rows.sort(key=lambda x: -x[0])
for n, name, dots in rows[:6]: print(f"    {name:6s} doublets {n:2d} of 10 possible; r . s over the 20 nucleons {dots}", flush=True)
print("    roots orthogonal to W with every nucleon at r . s = +-1:", sum(1 for n, _, d in rows if set(d) <= {1, -1}), flush=True)
sbest = next(s for s in R if e8.inner(s, W) == 0 and len(doublets(s, True)) == rows[0][0])
print("S3 like pairs: neighbour gain -2[cc w_c + aa w_a + rr w_r] (negative = push)", flush=True)
for fk, mus in (("A", (0, 0, 0)), ("B", (0, 0.5, 0.5))):
    w = [DS.spread(m, (1, 1, 0)) for m in mus]
    g = lambda a, b: -2 * sum(x * y for x, y in zip(DS.pair_parts(a, b), w))
    like = collections.Counter(); unlike = collections.Counter()
    for a, b in itertools.combinations(NUC, 2):
        (like if kind[a] == kind[b] else unlike)[(e8.inner(a, b), round(g(a, b), 4))] += 1
    dp = sorted({round(g(a, b), 4) for a, b in doublets(sbest, True)})
    print(f"   form {fk}: like (root product, gain): {dict(like)}", flush=True)
    print(f"           unlike: {dict(unlike)}", flush=True)
    print(f"           doublet partners of the best spin root ({nm[sbest]}): gains {dp}", flush=True)
print("S4 exchange sign eps(-s, r+s) eps(s, r) over the doublets:", flush=True)
for s, lab in ((sbest, "best spin root"), (W, "W (isospin)")):
    same = lab.startswith("best")
    print(f"   {lab}: ", collections.Counter(eps(neg(s), add(r, s)) * eps(s, r) for r, _ in doublets(s, same)), flush=True)

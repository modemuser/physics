"""Run 1780 part D: two-meeting paths between copies, by kind, for quarks and leptons (exact counts),
then weighted by the dwell candidates of part C (amounts on EVERY root from its own f and ring, hub order).

A mass hop at first order: e1 (left member X, copy i) + e2 (its partner, copy j) = the side's neutral root.
At second order: e1 -> e' -> e2 through two meetings:
  order A: e1 + e' = rho1 (a join root, (10,6): Higgs-shaped or triplet), then e2 - e' = rho2 (a root between two
           members of M+: a gauge root of SO(10) x SU(4) or a carrier), e' in M+;
  order B: e'' - e1 = rho2 first, then e'' + e2 = rho1.
In both rho1 + rho2 = e1 + e2. Output colour_output.txt, colour.json.
"""
import json, sys
from collections import Counter, defaultdict
import mpmath as mp
from base import *
mp.mp.dps = 30
out = []; OUT = {}
def say(*a):
    s = " ".join(str(x) for x in a); print(s); sys.stdout.flush(); out.append(s)

hs = tuple(json.load(open('<local-path>'))['hub_signs'])
FR = frames_and_rings(order_from_orient(hs), roots)

def partner_in(e1, j):
    X = name(e1)
    c = [w for w in Mp if copy_of(w) == j and name(w) == PARTNER[X] and add(e1, w) in Hset and Q3(add(e1, w)) == 0]
    if copy_of(e1) == j:
        # same copy: the sixteen's own mass partner (colour opposite), joining weight not a root
        c = [w for w in Mp if copy_of(w) == j and name(w) == PARTNER[X] and colour(w) == tuple(-x for x in colour(e1))]
    assert len(c) == 1, (X, j, c)
    return c[0]

def paths(e1, e2):
    P = []
    for ep in Mp:
        r1 = add(e1, ep); r2 = sub(e2, ep)
        if r1 in RS and r2 in RS: P.append(('A', ep, r1, r2))
        r2b = sub(ep, e1); r1b = add(ep, e2)
        if r2b in RS and r1b in RS: P.append(('B', ep, r1b, r2b))
    return P

table_counts = {}
weighted = {}
CANDS = {'count (all amounts 1)': lambda f, r: mp.mpf(1), 'ring r': lambda f, r: mp.mpf(r), '1/r': lambda f, r: 1/mp.mpf(r),
         'F^2': lambda f, r: mp.mpf(f*f), '|F|': lambda f, r: mp.mpf(abs(f))}
for X in LEFT:
    lefts = [v for v in Mp if name(v) == X]
    for i in (1, 2, 3):
        for j in (1, 2, 3):
            kinds = Counter(); per_colour = defaultdict(Counter); wsum = defaultdict(lambda: defaultdict(lambda: mp.mpf(0)))
            for e1 in [v for v in lefts if copy_of(v) == i]:
                e2 = partner_in(e1, j)
                for (o, ep, r1, r2) in paths(e1, e2):
                    k = (o, kind(r1), kind(r2), name(ep))
                    kinds[k] += 1; per_colour[colour(e1)][k] += 1
                    for cn, cf in CANDS.items():
                        wsum[cn][colour(e1)] += cf(*FR[r1])*cf(*FR[r2])
            table_counts[(X, i, j)] = kinds
            weighted[(X, i, j)] = {cn: dict(d) for cn, d in wsum.items()}

say("=== D1. second-order paths, kinds (order, rho1 kind, rho2 kind, middle member), summed over the colours of e1 ===")
for X in LEFT:
    for (i, j) in [(1, 1), (1, 2), (1, 3), (2, 3)]:
        k = table_counts[(X, i, j)]
        say(f"  {X:3s} copies {i}->{j}: {sum(k.values())} paths: " + ", ".join(f"{a}:{b}|{c}|mid {d}={n}" for (a, b, c, d), n in sorted(k.items())))
say("\nsame count on every pair of copies for each sector (P-invariant counts):",
    {X: len(set(sum(table_counts[(X, i, j)].values()) for i in (1, 2, 3) for j in (1, 2, 3) if i != j)) == 1 for X in LEFT})
say("paths through a gluon:", {X: sum(n for (o, a, b, d), n in table_counts[(X, 1, 2)].items() if 'gluon' in (a, b)) for X in LEFT})
say("paths through a leptoquark:", {X: sum(n for (o, a, b, d), n in table_counts[(X, 1, 2)].items() if 'leptoquark' in (a, b)) for X in LEFT})
say("paths through a triplet root:", {X: sum(n for (o, a, b, d), n in table_counts[(X, 1, 2)].items() if 'triplet' in (a, b)) for X in LEFT})
say("paths through a Higgs-shaped neutral root:", {X: sum(n for (o, a, b, d), n in table_counts[(X, 1, 2)].items() if 'higgs0' in (a, b)) for X in LEFT})
ncol = {X: len([v for v in Mp if name(v) == X and copy_of(v) == 1]) for X in LEFT}
say("per left member (divide by the number of colours", ncol, "): total paths 1->2:",
    {X: Fr(sum(table_counts[(X, 1, 2)].values()), ncol[X]) for X in LEFT}, "; same copy 1->1:",
    {X: Fr(sum(table_counts[(X, 1, 1)].values()), ncol[X]) for X in LEFT})

say("\n=== D2. weighted second-order tables M2_X(i, j) (per left member, colour-averaged), amounts on every root from the hub order ===")
res = {}
for cn in CANDS:
    say(f" candidate: {cn}")
    for X in LEFT:
        M = [[None]*3 for _ in range(3)]; coldep = False
        for i in (1, 2, 3):
            for j in (1, 2, 3):
                d = weighted[(X, i, j)][cn]
                vals = list(d.values())
                if max(vals) - min(vals) > 1e-20: coldep = True
                M[i-1][j-1] = sum(vals)/len(vals)
        circ = (abs(M[0][1] - M[1][2]) < 1e-20 and abs(M[1][2] - M[2][0]) < 1e-20 and abs(M[0][0] - M[1][1]) < 1e-20
                and abs(M[1][1] - M[2][2]) < 1e-20)
        sym = all(abs(M[a][b] - M[b][a]) < 1e-20 for a in range(3) for b in range(3))
        say(f"   {X:3s}: M2 = {[[mp.nstr(x, 6) for x in row] for row in M]}  colour-dependent per member: {coldep};"
            f" circulant (commutes with P): {circ}; symmetric: {sym}")
        res[(cn, X)] = M
    # quark vs lepton shapes: normalise by the (1,2) entry
    for a, b in (('u', 'nu'), ('d', 'e')):
        Ma, Mb = res[(cn, a)], res[(cn, b)]
        if Ma[0][1] != 0 and Mb[0][1] != 0:
            na = [[x/Ma[0][1] for x in row] for row in Ma]; nb_ = [[x/Mb[0][1] for x in row] for row in Mb]
            dmax = max(abs(na[r][c] - nb_[r][c]) for r in range(3) for c in range(3))
            say(f"   shape {a} vs {b} (normalised to the (1,2) entry): max difference {mp.nstr(dmax, 5)}")
OUT['counts'] = {f"{X} {i}->{j}": {'|'.join(k): n for k, n in c.items()} for (X, i, j), c in table_counts.items()}
OUT['weighted'] = {f"{cn} {X}": [[float(x) for x in row] for row in M] for (cn, X), M in res.items()}
json.dump(OUT, open('<local-path>', 'w'), indent=1)
open('<local-path>', 'w').write("\n".join(out) + "\n")

# ---- D3: the same line decompositions for every member of a join? (any amounts at all)
say("\n=== D3. which decompositions rho1 + rho2 = r each member uses (sets of unordered root pairs) ===")
same_all = True; rep = {}
for (a, b) in [(1, 2), (1, 3), (2, 3), (1, 1), (2, 2)]:
    for pairX in (('u', 'nu'), ('d', 'e')):
        sets = {}
        for X in pairX:
            for e1 in [v for v in Mp if name(v) == X and copy_of(v) == a]:
                e2 = partner_in(e1, b)
                sets[(X, colour(e1))] = frozenset(frozenset((r1, r2)) for (o, ep, r1, r2) in paths(e1, e2))
        distinct = set(sets.values())
        same_all = same_all and len(distinct) == 1
        rep[(a, b, pairX)] = (len(distinct), [len(s) for s in distinct])
        say(f"  copies {a}->{b}, members {pairX}: distinct decomposition sets over members and colours: {len(distinct)}"
            f" (sizes {[len(s) for s in distinct]})")
say("every member of a join (all colours, quark and lepton) uses the same decompositions:", same_all)
import random
random.seed(1780)
amt = {v: random.random() for v in roots}
for X in LEFT:
    M = [[None]*3 for _ in range(3)]
    for i in (1, 2, 3):
        for j in (1, 2, 3):
            vals = []
            for e1 in [v for v in Mp if name(v) == X and copy_of(v) == i]:
                e2 = partner_in(e1, j)
                vals.append(sum(amt[r1]*amt[r2] for (o, ep, r1, r2) in paths(e1, e2)))
            M[i-1][j-1] = (min(vals), max(vals))
    say(f"  random amounts on all 240 roots, {X}: (min, max over colours) of M2 entries row 1: {[(round(a, 6), round(b, 6)) for a, b in M[0]]}")
open('<local-path>', 'w').write("\n".join(out) + "\n")

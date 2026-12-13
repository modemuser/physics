"""run2356: what one holon holds: nucleon sets that bracket into one root; nucleons as nested quarks."""
import itertools, collections, json
from physics import e8
from physics import particles as P
from physics.light import nucleus as LN
o = LN.nucleus_objects(); pr, ne = o["protons"], o["neutrons"]
R = set(tuple(r) for r in e8.ROOTS)
add = lambda a, b: tuple(x + y for x, y in zip(a, b))
def nests(items):
    """number of ways to bracket the items one pair at a time into one root (each step a . b = -1)"""
    items = list(items)
    if len(items) == 1: return 1
    n = 0
    for i, j in itertools.combinations(range(len(items)), 2):
        if e8.inner(items[i], items[j]) == -1:
            rest = [x for k, x in enumerate(items) if k not in (i, j)] + [add(items[i], items[j])]
            n += nests(rest)
    return n
print("S1: nucleon sets by (Z, N): choices that bracket into one root / choices with total a root / min |total|^2", flush=True)
table = {}
for Z in range(0, 4):
    for N in range(0, 4):
        if Z + N == 0: continue
        one = tot = 0; mn = 99; cnt = 0
        for ps in itertools.combinations(pr, Z):
            for ns in itertools.combinations(ne, N):
                s = tuple(sum(x) for x in zip(*(ps + ns)))
                n2 = e8.inner(s, s); mn = min(mn, n2); cnt += 1
                if s in R:
                    tot += 1
                    if nests(ps + ns) > 0: one += 1
        table[f"{Z},{N}"] = (one, tot, mn, cnt)
        print(f"  Z={Z} N={N}: {one} bracket into one root, {tot} total a root, of {cnt}; min |total|^2 = {mn}", flush=True)
print("S2: nucleon roots as nested quarks", flush=True)
qs = collections.defaultdict(list)
for p in P.all_particles(): qs[p.name].append(tuple(p.root))
for lab, rs, kinds in (("proton", pr, ("u", "u", "d")), ("neutron", ne, ("u", "d", "d"))):
    ways = []
    for r in rs:
        w = 0; trip = 0
        for a in qs[kinds[0]]:
            for b in qs[kinds[1]]:
                for c in qs[kinds[2]]:
                    if add(add(a, b), c) == tuple(r):
                        trip += 1; w += nests([a, b, c]) > 0
        ways.append((trip, w))
    print(f"  {lab}: per root (quark triples summing to it, of them nestable): {sorted(set(ways))}", flush=True)
json.dump(table, open("sims/run2356/results.json", "w"), indent=1)

print("S2b: any coloured roots with charges 2/3, 2/3, -1/3 (proton) or 2/3, -1/3, -1/3 (neutron)", flush=True)
from fractions import Fraction as F
col = [p for p in P.all_particles() if p.colour not in (0, None, (0, 0), "0") and p.name not in ("gluon",)]
by_q = collections.defaultdict(list)
for p in col: by_q[F(p.charge)].append(p)
print("   coloured roots by charge:", {str(k): collections.Counter(x.name for x in v) for k, v in by_q.items()}, flush=True)
for lab, rs, qq in (("proton", pr, (F(2, 3), F(2, 3), F(-1, 3))), ("neutron", ne, (F(2, 3), F(-1, 3), F(-1, 3)))):
    r0 = tuple(rs[0]); found = collections.Counter(); nest = 0; tot = 0
    A, B, C = by_q[qq[0]], by_q[qq[1]], by_q[qq[2]]
    for a in A:
        for b in B:
            if qq[0] == qq[1] and b.root <= a.root: continue
            ab = add(a.root, b.root)
            for c in C:
                if qq[1] == qq[2] and c.root <= b.root: continue
                if add(ab, c.root) == r0:
                    tot += 1; k = nests([a.root, b.root, c.root]) > 0; nest += k
                    found[(a.name, b.name, c.name, k)] += 1
    print(f"   {lab} root {r0}: {tot} triples, {nest} nestable; by names (nestable?): {dict(found)}", flush=True)

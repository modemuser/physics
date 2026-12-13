"""run2349: a linked deuteron core; the other nucleons' slots ordered by the core's field and by hop distance."""
import json
import numpy as np
from physics import e8
from physics.matter import slots as S

pr, ne = S.protons(), S.neutrons(); hs = S.places()
add = lambda a, b: tuple(x + y for x, y in zip(a, b))
cores = [(p, n) for p in pr for n in ne if add(p, n) in hs]
print("1. linked deuterons (p + n a place):", len(cores))
p0, n0 = cores[0]; k = hs.index(add(p0, n0)); Sl, Tl = S.slot(p0), S.slot(n0)
print(f"   core: p on {sorted(Sl)}, n on {sorted(Tl)}, place k = {k}; disjoint {S.disjoint(Sl, Tl)}")
out = {}
def hopdist(roots, start):
    d = {start: 0}; front = [start]; step = 0
    while front:
        step += 1; nxt = []
        for a in front:
            for b in roots:
                if b not in d and e8.inner(a, b) == 0: d[b] = step; nxt.append(b)
        front = nxt
    return d
for lab, roots, own in (("protons", pr, p0), ("neutrons", ne, n0)):
    field = {a: e8.inner(a, add(p0, n0)) for a in roots}
    dist = hopdist(roots, own)
    rows = sorted(roots, key=lambda a: (field[a], dist[a]))
    print(f"2-3. {lab}: slot, contains k, core field <a, h_k>, hop distance from the core's own slot")
    for a in sorted(roots, key=lambda a: (dist[a], field[a])):
        print(f"     {sorted(S.slot(a))}  k in slot: {k in S.slot(a)!s:5s}  field {field[a]:+d}  distance {dist[a]}")
    vals = sorted(set(field.values()))
    sizes_field = [sum(1 for a in roots if field[a] == v) for v in vals]
    sizes_dist = [sum(1 for a in roots if dist[a] == d) for d in sorted(set(dist.values()))]
    both = {}
    for a in roots: both.setdefault((field[a], dist[a]), 0); both[(field[a], dist[a])] += 1
    print(f"   by field (lowest first) {dict(zip(vals, sizes_field))} -> two a slot closures {list(2*np.cumsum(sizes_field))}")
    print(f"   by distance {sizes_dist} -> two a slot closures {list(2*np.cumsum(sizes_dist))}")
    print(f"   by field, then distance: {sorted(both.items())} -> closures {list(2*np.cumsum([v for _, v in sorted(both.items())]))}")
    out[lab] = {"field": sizes_field, "distance": sizes_dist, "both": [[list(kk), v] for kk, v in sorted(both.items())]}
# does every linked core give the same picture?
same = all(sorted(set(e8.inner(a, add(p, n)) for a in pr)) == sorted(set(e8.inner(a, add(p0, n0)) for a in pr)) for p, n in cores)
print("4. every linked core gives the same field values:", same)
json.dump(out, open("sims/run2349/results.json", "w"), indent=1)

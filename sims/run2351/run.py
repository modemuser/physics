"""run2351: links of each new root to the filled shells, by the type of the carrier c = a + b and of the partner b."""
import json, collections, itertools, sys
from physics import e8
from physics.matter import slots as S
T = ("place", "six", "three", "mover")
R = [tuple(r) for r in e8.ROOTS]; Rset = set(R)
out = {}
for si, eight in enumerate(S.eight_places()):
    print(f"=== set of eight {si}", flush=True)
    names = {r: S.root_type(r, eight) for r in R}
    filled = []; rows = []
    for n in range(1, 9):
        Sn = set(eight[:n])
        shell = [r for r in R if r not in filled and names[r][1] <= Sn]
        prof = collections.defaultdict(collections.Counter)
        for a in shell:
            byc = collections.Counter(); byb = collections.Counter()
            for b in filled:
                c = tuple(x + y for x, y in zip(a, b))
                if c in Rset:
                    byc[names[c][0]] += 1; byb[names[b][0]] += 1
            key = ("I" if names[a][0] in ("place", "mover") else "F", tuple(byc[t] for t in T), tuple(byb[t] for t in T))
            prof[names[a][0]][key] += 1
        print(f" n={n} shell {len(shell)}", flush=True)
        for t in T:
            for (grp, vc, vb), m in sorted(prof[t].items()):
                print(f"   {t:6s} ({grp}) x{m:3d}: carriers (place,six,three,mover) = {vc}; partners = {vb}", flush=True)
        rows.append({t: [[list(k[1]), list(k[2]), m] for k, m in prof[t].items()] for t in T})
        filled += shell
    out[si] = rows
json.dump(out, open("sims/run2351/results.json", "w"), indent=1)

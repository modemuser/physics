"""run2353: swap gain of each new root with the filled roots; partner versus not; closures from the binding."""
import collections, json, math, time
import numpy as np
from physics import e8
from physics.matter import slots as S
R = [tuple(r) for r in e8.ROOTS]
A = np.array(R, dtype=np.int64); C8 = np.array(e8.CARTAN, dtype=np.int64)
MEAS = [2, 8, 20, 28, 50, 82, 126, 184]
t0 = time.time()
def gainsum(a, b, C):
    """sum over r of the top eigenvalue of the swap's path through (a, b) along r"""
    tot = 0.0
    for r in R:
        L = 1
        for sgn in (1, -1):  # walk both ways along the path
            x, y = a, b
            while True:
                x2 = tuple(p - sgn * q for p, q in zip(x, r)); y2 = tuple(p + sgn * q for p, q in zip(y, r))
                if x2 in C and y2 in C:
                    L += 1; x, y = x2, y2
                    if L > 12: break
                else:
                    break
        tot += 2 * math.cos(math.pi / (L + 1))
    return tot
out = {}
for si, eight in enumerate(S.eight_places()[:1]):
    names = {r: S.root_type(r, eight) for r in R}
    filled = []; clos = []; tot = 0
    for n in range(1, 9):
        Sn = set(eight[:n]); fset = set(filled)
        shell = [r for r in R if r not in fset and names[r][1] <= Sn]
        C = fset | set(shell)
        hn = eight[n - 1]; mh = tuple(-x for x in hn)
        E = {}; part = collections.defaultdict(list)
        for a in shell:
            e = 0.0
            for b in filled:
                g = gainsum(a, b, C); e += g
                key = "partner" if tuple(x + y for x, y in zip(a, b)) in (hn, mh) else f"pair {e8.inner(a, b):+d}"
                part[(names[a][0], key)].append(round(g, 6))
            E[a] = round(e, 6)
        lev = collections.Counter(E.values())
        bytype = collections.defaultdict(set)
        for a, e in E.items(): bytype[names[a][0]].add(e)
        for e in sorted(lev, reverse=True):
            tot += lev[e]; clos.append(tot)
        print(f"n={n} ({time.time()-t0:.0f}s): shell {len(shell)}; binding by type {dict((t, sorted(v)) for t, v in bytype.items())}", flush=True)
        for (t, key), v in sorted(part.items()):
            print(f"    {t:6s} with filled {key:8s}: gain per pair {sorted(set(v))} ({len(v)} pairs)", flush=True)
        out[n] = {t: sorted(v) for t, v in bytype.items()}
        filled += shell
    print("closures (largest binding first):", clos, f" hit {sum(m in clos for m in MEAS)}/8", flush=True)
    out["closures"] = clos
json.dump(out, open("sims/run2353/results.json", "w"), indent=1)

"""run2350: shells by places added one at a time from the deuteron's place; links of each new root to the filled."""
import json, itertools, collections
import numpy as np
from physics import e8
from physics.matter import slots as S

R = np.array(e8.ROOTS, dtype=np.int64); C8 = np.array(e8.CARTAN, dtype=np.int64)
G = (R @ C8 @ R.T).astype(np.int64)
idx = {tuple(int(t) for t in r): i for i, r in enumerate(R)}
NEG = [idx[tuple(-R[i])] for i in range(240)]
H5 = [idx[h] for h in S.places()]
def grow(Sset): return [r for r in range(240) if r not in Sset and all(G[r, h] == 1 for h in Sset)]
lev = {frozenset(H5)}
for _ in range(3): lev = {s | {r} for s in lev for r in grow(s)}
assert len(lev) == 2 and all(len(s) == 8 and not grow(s) for s in lev)
pr, ne = S.protons(), S.neutrons()
p0, n0 = next((p, n) for p in pr for n in ne if tuple(a + b for a, b in zip(p, n)) in S.places())
k = idx[tuple(a + b for a, b in zip(p0, n0))]
out = {}
for si, E8set in enumerate(sorted(lev, key=lambda s: sorted(s))):
    added = sorted(E8set - set(H5)); five = [h for h in H5 if h != k]
    s = R[sorted(E8set)].sum(0); grade = (R @ C8 @ s) // 3
    def name(r):
        p = {h: int(G[r, h]) for h in E8set}; g = int(grade[r])
        if g == 3: return ("place", frozenset([r]))
        if g == 2: return ("six", frozenset(h for h in E8set if p[h] == 0))
        if g == 1: return ("three", frozenset(h for h in E8set if p[h] == 1))
        if g == 0: return ("mover", frozenset(h for h in E8set if p[h] != 0))
        t, nm = name(NEG[r]); return (t, nm)
    for oname, order in (("A: k, the five, the added three", [k] + five + added), ("B: k, the added three, the five", [k] + added + five)):
        print(f"\n=== set of eight {si}, order {oname}")
        filled = set(); rows = []
        for n in range(1, 9):
            Sn = set(order[:n])
            shell = [r for r in range(240) if r not in filled and name(r)[1] <= Sn]
            byt = collections.defaultdict(list)
            for r in shell:
                L = sum(1 for b in filled if G[r, b] == -1)
                byt[(name(r)[0], L, int(G[r, k]))].append(r)
            summary = sorted(((t, L, f, len(v)) for (t, L, f), v in byt.items()), key=lambda x: (-x[1], x[0]))
            print(f" n={n}: shell {len(shell)} roots; (type, links to filled, core field, count): {summary}")
            rows.append({"n": n, "size": len(shell), "groups": summary})
            filled |= set(shell)
        out[f"set{si}_{oname[0]}"] = rows
json.dump(out, open("sims/run2350/results.json", "w"), indent=1, default=str)

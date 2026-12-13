"""run2351 part 3: every yes/no choice of which carrier (or partner) types count, with its closures (no fit)."""
import json, itertools
import numpy as np
res = json.load(open("sims/run2351/results.json"))["0"]
T = ("place", "six", "three", "mover")
size = {"place": lambda n: 2, "six": lambda n: 2 * (n - 1), "three": lambda n: (n - 1) * (n - 2), "mover": lambda n: 2 * (n - 1)}
MEAS = [2, 8, 20, 28, 50, 82, 126, 184]
for which, lab in ((0, "carriers"), (1, "partners")):
    print(f"=== counting links by {lab}", flush=True)
    for mask in itertools.product((0, 1), repeat=4):
        if not any(mask): continue
        w = np.array(mask); clos = []; tot = 0
        for n in range(1, 9):
            lev = {}
            for t in T:
                v = res[n - 1][t]
                if not v: continue
                e = int(np.array(v[0][which]) @ w)
                lev[e] = lev.get(e, 0) + size[t](n)
            for e in sorted(lev):
                tot += lev[e]; clos.append(tot)
        hit = [m for m in MEAS if m in clos]; extra = [c for c in clos if c not in MEAS]
        tag = "  <== all eight" if len(hit) == 8 else ""
        print(f"  count {'+'.join(t for t, m in zip(T, mask) if m):24s}: closures {clos}; measured hit {len(hit)}/8, extra {extra}{tag}", flush=True)

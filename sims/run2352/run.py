"""run2352: links split by carrier type and by whether the carrier is already filled; closures of each count."""
import collections, json
from physics import e8
from physics.nuclei import slots as S
T = ("place", "six", "three", "mover")
R = [tuple(r) for r in e8.ROOTS]; Rset = set(R)
MEAS = [2, 8, 20, 28, 50, 82, 126, 184]
out = {}
for si, eight in enumerate(S.eight_places()):
    names = {r: S.root_type(r, eight) for r in R}
    prof = []  # per shell: list of (type of a, Counter over (carrier type, filled?))
    filled = []
    for n in range(1, 9):
        Sn = set(eight[:n]); fset = set(filled)
        shell = [r for r in R if r not in fset and names[r][1] <= Sn]
        rows = []
        for a in shell:
            cnt = collections.Counter()
            for b in filled:
                c = tuple(x + y for x, y in zip(a, b))
                if c in Rset:
                    cnt[(names[c][0], c in fset)] += 1
            rows.append((names[a][0], cnt))
        prof.append(rows); filled += shell
    print(f"=== set of eight {si}: per shell, per type of a: links by (carrier type, carrier filled)", flush=True)
    for n, rows in enumerate(prof, 1):
        seen = {}
        for t, cnt in rows:
            seen.setdefault(t, set()).add(tuple(sorted(cnt.items())))
        print(f" n={n}: " + "; ".join(f"{t}: {sorted(v)}" for t, v in seen.items()), flush=True)
    rules = {
        "into a filled root (Pauli)": lambda ct, f: f,
        "into an open root": lambda ct, f: not f,
        "carried by a place (run 2351)": lambda ct, f: ct == "place",
        "into a filled place": lambda ct, f: ct == "place" and f,
        "into the open (new) place": lambda ct, f: ct == "place" and not f,
        "into a filled filler": lambda ct, f: ct in ("six", "three") and f,
        "into a filled place or filler": lambda ct, f: ct != "mover" and f,
    }
    for lab, rule in rules.items():
        clos = []; tot = 0
        for rows in prof:
            lev = collections.Counter()
            for t, cnt in rows:
                lev[sum(m for (ct, f), m in cnt.items() if rule(ct, f))] += 1
            for e in sorted(lev):
                tot += lev[e]; clos.append(tot)
        hit = sum(m in clos for m in MEAS)
        print(f"  {lab:32s}: {clos}  hit {hit}/8", flush=True)
        out[f"{si}:{lab}"] = clos
json.dump(out, open("sims/run2352/results.json", "w"), indent=1)

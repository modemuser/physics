"""run2354: the cross terms of a fold (a + b = a place) on E8's form, the modem's parts and the day."""
import collections, json
from fractions import Fraction as F
from physics import e8
from physics.machine.tick import bits
from physics.modem import modulation as mod
from physics.matter import slots as S
R = [tuple(r) for r in e8.ROOTS]; Rset = set(R)
PARTS = (1, 2, 3, 5)
def cross(a, b):
    fa, fb = tuple(F(x) for x in a), tuple(F(x) for x in b)
    out = {"E8": e8.inner(a, b)}
    for d in PARTS:
        pa, pb = mod.piece(fa, d), mod.piece(fb, d)
        out[f"part{d}"] = (mod.norm(tuple(x + y for x, y in zip(pa, pb))) - mod.norm(pa) - mod.norm(pb)) / 2
    Va, Vb = bits(a), bits(b)
    out["day"] = sum(x * y for x, y in zip(Va, Vb))
    return out
res = {}
for si, eight in enumerate(S.eight_places()):
    names = {r: S.root_type(r, eight) for r in R}
    filled = []
    table = collections.defaultdict(collections.Counter)
    for n in range(1, 9):
        fset = set(filled); hn = eight[n - 1]; mh = tuple(-x for x in hn)
        shell = [r for r in R if r not in fset and names[r][1] <= set(eight[:n])]
        for a in shell:
            for b in filled:
                c = tuple(x + y for x, y in zip(a, b))
                if c not in Rset: continue
                kind = "FOLD onto new place" if c in (hn, mh) else ("meet, sum an old place" if names[c][0] == "place" else f"meet, sum a {names[c][0]}")
                x = cross(a, b)
                table[(n, names[a][0], kind)][tuple((k, str(v)) for k, v in x.items())] += 1
        filled += shell
    print(f"=== set of eight {si}", flush=True)
    for (n, t, kind), cnt in sorted(table.items()):
        if n < 2: continue
        vals = "; ".join(f"x{m}: " + ", ".join(f"{k} {v}" for k, v in key) for key, m in sorted(cnt.items()))
        print(f" n={n} {t:6s} {kind:24s} {vals}", flush=True)
    res[si] = {f"{n}|{t}|{kind}": [[dict(key), m] for key, m in cnt.items()] for (n, t, kind), cnt in table.items()}
json.dump(res, open("sims/run2354/results.json", "w"), indent=1)

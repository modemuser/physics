"""Run 1385, small extra checks (exact). Writes extras.json."""
import sys, json, itertools
sys.path.insert(0, "<local-path>")
from lib import *
COLS = ["first colour", "second colour", "third colour"]
def Rq(k, mem, col, kind="sixteen"):
    for i, r in enumerate(ROWS):
        if r["ck"] == kind and r["mem"] == mem and tuple(r["cp"]) == LAB[k] and r["col"] == col:
            return i
def Rl(k, mem):
    for i, r in enumerate(ROWS):
        if r["ck"] == "sixteen" and r["mem"] == mem and tuple(r["cp"]) == LAB[k]:
            return i
out = {}
# a) proton minus neutron, same copy
rows = []
for k in range(4):
    p = add(*[R[Rq(k, m, COLS[c])] for c, m in enumerate(("d", "u", "u"))])
    n = add(*[R[Rq(k, m, COLS[c])] for c, m in enumerate(("u", "d", "d"))])
    d = tuple(a - b for a, b in zip(p, n))
    rows.append({"copy": k + 1, "sq_of_difference": sq(d), "is_root": d in RS, "difference": rname(RI[d]) if d in RS else None, "Q": str(Q(d))})
out["proton_minus_neutron_same_copy"] = rows
# the difference for all 3x3 colour choices is the same?
ds = set()
for k in range(4):
    for cd in range(3):
        for cn in range(3):
            p = add(*[R[Rq(k, "d" if c == cd else "u", COLS[c])] for c in range(3)])
            n = add(*[R[Rq(k, "u" if c == cn else "d", COLS[c])] for c in range(3)])
            ds.add((k, tuple(a - b for a, b in zip(p, n))))
out["proton_minus_neutron_distinct_over_colour_choices"] = len(ds)
# b) the other charged weak carriers: the root u - d of one colour
q = [i for i, r in enumerate(ROWS) if r["g"] == "carriers" and Q(R[i]) == 1]
out["carrier_roots_of_charge_1"] = [rname(i) for i in q]
# c) uuu and ddd of one copy (three colours)
for nm, m in (("uuu", "u"), ("ddd", "d")):
    xs = {add(*[R[Rq(k, m, COLS[c])] for c in range(3)]) for k in range(4)}
    out[nm] = {"vectors": len(xs), "squares": sorted({sq(x) for x in xs}), "Q": sorted({str(Q(x)) for x in xs})}
# d) hydrogen: the one three-root split
sys.path.insert(0, "<local-path>")
h = []
for k in range(4):
    x = add(R[Rl(k, "e")], *[R[Rq(k, m, COLS[c])] for c, m in enumerate(("d", "u", "u"))])
    sp = splits3(x)
    h.append({"copy": k + 1, "split": [rname(i) for i in sp[0]], "pairings": [int(G[a][b]) for a, b in [(sp[0][0], sp[0][1]), (sp[0][0], sp[0][2]), (sp[0][1], sp[0][2])]]})
out["hydrogen_shaped_three_root_split"] = h
# e) mixed-family square counts
import itertools
from collections import Counter
cnt = Counter()
seen = set()
for ks in itertools.product(range(4), repeat=3):
    for m in (("d", "u", "u"), ("u", "d", "u"), ("u", "u", "d")):
        x = add(*[R[Rq(ks[c], m[c], COLS[c])] for c in range(3)])
        if x not in seen:
            seen.add(x); cnt[sq(x)] += 1
out["proton_shaped_mixed_copies_vectors_by_square"] = dict(cnt)
# f) proton - electron relation: proton + positron? sum of proton-shaped and electron-shaped of the same copy: hydrogen; of proton and positron
x = add(*[R[Rq(0, m, COLS[c])] for c, m in enumerate(("d", "u", "u"))])
out["proton_plus_positron_same_copy_square"] = sq(add(x, R[Rl(0, "e^c")]))
out["proton_minus_positron_same_copy_square_and_Q"] = [sq(tuple(a - b for a, b in zip(x, R[Rl(0, "e^c")]))), str(Q(tuple(a - b for a, b in zip(x, R[Rl(0, "e^c")]))))]
d = tuple(a - b for a, b in zip(x, R[Rl(0, "e^c")]))
out["proton_minus_positron_same_copy_is"] = [kind for kind in ["root" if d in RS else "not a root"]] + [rname(RI[d]) if d in RS else None]

# g) proton- and neutron-shaped triples by how many copies they use
res = {}
for nm, ms in (("proton", (("d", "u", "u"), ("u", "d", "u"), ("u", "u", "d"))), ("neutron", (("u", "d", "d"), ("d", "u", "d"), ("d", "d", "u")))):
    seen = {}
    for ks in itertools.product(range(4), repeat=3):
        for m in ms:
            t = tuple(Rq(ks[c], m[c], COLS[c]) for c in range(3))
            x = add(*[R[i] for i in t])
            seen.setdefault(x, []).append((ks, t))
    by = {}
    for x, v in seen.items():
        by.setdefault(sq(x), []).append((x, v))
    o = {}
    for sqv, l in sorted(by.items()):
        o[str(sqv)] = {"vectors": len(l), "triples_per_vector": sorted({len(v) for x, v in l}),
                       "copies_used": sorted({len(set(ks)) for x, v in l for ks, t in v}),
                       "single_roots": [rname(RI[x]) for x, v in l] if sqv == 2 else None}
        if sqv == 4:
            x, v = l[0]
            o[str(sqv)]["example_ways"] = [[rname(a), rname(b)] for a, b in splits2(x)]
            o[str(sqv)]["example_triple"] = [rname(i) for i in v[0][1]]
            o[str(sqv)]["Q_colour"] = [str(Q(x)), list(colw(x))]
    res[nm] = o
out["triples_by_copies_used"] = res
json.dump(out, open("<local-path>", "w"), indent=1)
print(json.dumps(out, indent=1))

"""Run 1388 extra: matter triples grouped coarsely (sixteen/mirror), and weighted means for big composites. Exact."""
import sys, json
sys.path.insert(0, "<local-path>")
from lib import *
import itertools


def kind(i):
    r = ROWS[i]
    return r["mem"] + ("~" if r["ck"] == "mirror" else "")


def ck(i):
    return ROWS[i]["ck"]


def trs(x):
    return [t for t in splits3(x) if len(set(t)) == 3]


OUT = {}
for label, vecs in (("sum_is_a_root", list(R)), ("sum_square_4", sorted(k for k in N2 if sq(k) == 4))):
    coarse = defaultdict(lambda: Counter())
    s16 = defaultdict(lambda: {"count": 0, "colourless": 0, "charge0": 0, "both": 0, "copies_used": Counter(), "sum_kind": Counter()})
    for x in vecs:
        cl = colw(x) == (0, 0)
        ch = Q(x) == 0
        for t in trs(x):
            if not all(ROWS[i]["g"] == "matter" for i in t):
                continue
            nm = sum(ck(i) == "mirror" for i in t)
            sk = ("mirror" if ROWS[RI[x]]["ck"] == "mirror" else "sixteen") if (x in RS and ROWS[RI[x]]["g"] == "matter") else ("root, not matter" if x in RS else "vector sq 4")
            d = coarse[(3 - nm, nm, sk)]
            d["count"] += 1; d["colourless"] += cl; d["charge0"] += ch; d["both"] += cl and ch
            if nm == 0:
                key = "+".join(sorted(kind(i) for i in t))
                e = s16[key]
                e["count"] += 1; e["colourless"] += cl; e["charge0"] += ch; e["both"] += cl and ch
                e["copies_used"][len(set(cpl(i) for i in t))] += 1
                if x in RS:
                    e["sum_kind"][kind(RI[x]) + ("" if ck(RI[x]) == "sixteen" else "(mirror)")] += 1
    o = {"coarse_(n_sixteen_roots,n_mirror_roots,sum_kind)": {str(k): dict(v) for k, v in sorted(coarse.items())},
         "all_sixteen_triples_by_members": {k: {"count": v["count"], "colourless": v["colourless"], "charge0": v["charge0"], "both": v["both"],
                                                "number_of_distinct_copies:count": dict(sorted(v["copies_used"].items())),
                                                "sum_kind": dict(v["sum_kind"])} for k, v in sorted(s16.items(), key=lambda kv: -kv[1]["count"])}}
    OUT[label] = o
json.dump(OUT, open("<local-path>", "w"), indent=1)

# weighted means from results
r = json.load(open("<local-path>"))
W = {}
for k, v in r["4b_two_and_two"].items():
    tot = v["total"]
    mean = sum(F(d["count"]) * F(d["speed_sq"]) for d in v["values"]) / tot
    W[k] = {"n": v["n"], "total": tot, "mean_speed_sq": str(mean), "mean_dec": float(mean),
            "min": min(d["speed_sq_dec"] for d in v["values"]), "max": max(d["speed_sq_dec"] for d in v["values"]),
            "count_at_1/9": sum(d["count"] for d in v["values"] if d["speed_sq"] == "1/9"),
            "fraction_at_1/9": sum(d["count"] for d in v["values"] if d["speed_sq"] == "1/9") / tot}
json.dump(W, open("<local-path>", "w"), indent=1)
print(json.dumps(W, indent=0))
# print coarse
for lab in OUT:
    print(lab)
    for k, v in OUT[lab]["coarse_(n_sixteen_roots,n_mirror_roots,sum_kind)"].items(): print("  ", k, v)
    print("  all-sixteen:")
    for k, v in OUT[lab]["all_sixteen_triples_by_members"].items(): print("   ", k, v)

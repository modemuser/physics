"""Run 1452: wirings of two bundles into two doubled bundles that keep the sum of count^2/wires.
Exhaustive, no random numbers."""
import itertools, json
from fractions import Fraction
from collections import Counter

def classify(W):
    nin = 2 * W
    starts = list(itertools.product((0, 1), repeat=nin))
    # sources: ('w', i, neg) or ('c', bit); value as sign
    sources = [("w", i, 0) for i in range(nin)] + [("w", i, 1) for i in range(nin)] + [("c", 0), ("c", 1)]
    def sign(src, st):
        if src[0] == "c": return 1 if src[1] == 0 else -1
        s = 1 if st[src[1]] == 0 else -1
        return -s if src[2] else s
    sv = [[sign(src, st) for st in starts] for src in sources]
    nA = [sum(1 if b == 0 else -1 for b in st[:W]) for st in starts]
    nB = [sum(1 if b == 0 else -1 for b in st[W:]) for st in starts]
    target = [Fraction(a * a + b * b, W) for a, b in zip(nA, nB)]
    bags = list(itertools.combinations_with_replacement(range(len(sources)), 2 * W))
    counts = {}
    for bag in bags:
        counts[bag] = tuple(sum(sv[s][k] for s in bag) for k in range(len(starts)))
    # group bags by count vector
    by_vec = Counter(); vec_bags = {}
    for bag, v in counts.items():
        by_vec[v] += 1; vec_bags.setdefault(v, []).append(bag)
    kept = 0; forms = Counter(); examples = []
    vecs = list(by_vec)
    sq = {v: [Fraction(x * x, 2 * W) for x in v] for v in vecs}
    for v1 in vecs:
        for v2 in vecs:
            if all(sq[v1][k] + sq[v2][k] == target[k] for k in range(len(starts))):
                m = by_vec[v1] * by_vec[v2]
                kept += m
                # express as p nA + q nB if possible
                def form(v):
                    for p in (-2, -1, 0, 1, 2):
                        for q in (-2, -1, 0, 1, 2):
                            if all(v[k] == p * nA[k] + q * nB[k] for k in range(len(starts))): return (p, q)
                    return None
                forms[(form(v1), form(v2))] += m
                if len(examples) < 4: examples.append((vec_bags[v1][0], vec_bags[v2][0]))
    return {"wirings": len(bags) ** 2, "bags": len(bags), "kept": kept,
            "forms (p,q),(r,t) of the two counts": {str(k): v for k, v in sorted(forms.items(), key=str)},
            "examples": [[[str(sources[s]) for s in b] for b in ex] for ex in examples]}

out = {}
for W in (1, 2):
    out[f"W={W}"] = classify(W)
    print(W, {k: v for k, v in out[f"W={W}"].items() if k != "examples"})

# bare fan-out: a bundle handed to two links with no doubling
bare = Counter()
for W in (1, 2, 3, 4):
    for st in itertools.product((0, 1), repeat=W):
        n = sum(1 if b == 0 else -1 for b in st)
        bare[(W, Fraction(2 * n * n, W) == Fraction(n * n, W))] += 1
out["bare_fanout_kept"] = {str(k): v for k, v in sorted(bare.items())}
print(out["bare_fanout_kept"])
json.dump(out, open(__file__.replace("run.py", "results.json"), "w"), indent=1)

"""Run 1334: tags between a bag and an order. Exact rational linear algebra. No random numbers."""
import itertools, json
from fractions import Fraction
import numpy as np

class Basis:
    def __init__(self): self.piv = {}
    def reduce(self, r):
        r = {j: Fraction(v) for j, v in r.items() if v != 0}
        while r:
            j = min(r)
            if j not in self.piv: return r
            b = self.piv[j]; f = r[j]
            for k, v in b.items():
                nv = r.get(k, 0) - f * v
                if nv == 0: r.pop(k, None)
                else: r[k] = nv
        return r
    def add(self, r):
        r = self.reduce(r)
        if r:
            j = min(r); f = r[j]
            self.piv[j] = {k: v / f for k, v in r.items()}
    def rank(self): return len(self.piv)

# tag rules: init, f(tag, side, level) with side 0 = A (plus link's bundle), 1 = B
RULES = {
 'bag':    (0, lambda t, s, l: 0),
 'path':   (0, lambda t, s, l: (s, t)),
 'last1':  (0, lambda t, s, l: s),
 'last2':  ((0, 0), lambda t, s, l: (s, t[0])),
 'roundB': (0, lambda t, s, l: l if s else t),
 'rotor':  (0, lambda t, s, l: (l % 3) if s else t),
 'parB2':  (0, lambda t, s, l: (t + s) % 2),
 'parB3':  (0, lambda t, s, l: (t + s) % 3),
 'weightB':(0, lambda t, s, l: t + s),
}

def levels(rule, W0, K):
    init, f = RULES[rule]
    sizes = [{init: W0}]
    for l in range(1, K + 1):
        new = {}
        for t, m in sizes[-1].items():
            for s in (0, 1):
                nt = f(t, s, l); new[nt] = new.get(nt, 0) + m
        sizes.append(new)
    return sizes

def sigs(sz):
    keys = sorted(sz, key=repr)
    return keys, list(itertools.product(*[range(-sz[k], sz[k] + 1, 2) for k in keys]))

def part1(rule, W0, K, cap=40000):
    init, f = RULES[rule]
    sizes = levels(rule, W0, K)
    allsig = [sigs(sizes[l]) for l in range(K + 1)]
    if max(len(s[1]) for s in allsig[:K]) ** 2 > cap * 4 or len(allsig[K][1]) > cap: return None
    idx = {}
    for l in range(K + 1):
        for s in allsig[l][1]: idx[(l, s)] = len(idx)
    rows = []; seen = set()
    for l in range(1, K + 1):
        keys, S = allsig[l - 1]; okeys = allsig[l][0]
        for a in S:
            for b in S:
                outp = {}; outm = {}
                for k, v in zip(keys, a):
                    nt = f(k, 0, l); outp[nt] = outp.get(nt, 0) + v; outm[nt] = outm.get(nt, 0) + v
                for k, v in zip(keys, b):
                    nt = f(k, 1, l); outp[nt] = outp.get(nt, 0) + v; outm[nt] = outm.get(nt, 0) - v
                op = tuple(outp.get(k, 0) for k in okeys); om = tuple(outm.get(k, 0) for k in okeys)
                r = {}
                for j, c in ((idx[(l - 1, a)], 1), (idx[(l - 1, b)], 1), (idx[(l, op)], -1), (idx[(l, om)], -1)):
                    r[j] = r.get(j, 0) + c
                r = {j: c for j, c in r.items() if c}
                t = tuple(sorted(r.items()))
                if r and t not in seen: seen.add(t); rows.append(r)
    nothing = []
    for l in range(K + 1):
        for s in allsig[l][1]:
            if sum(s) == 0: nothing.append({idx[(l, s)]: 1})
    rows += nothing
    B = Basis()
    for r in rows: B.add(r)
    dim = len(idx) - B.rank()
    B2 = Basis()
    for r in rows: B2.add(r)
    for (l, s), j in idx.items():
        if l != K: B2.add({j: 1})
    dim_top = len(idx) - B2.rank()
    # is the square kept
    sq = {j: Fraction(sum(s) ** 2, W0 * 2 ** l) for (l, s), j in idx.items()}
    sq_ok = all(sum(c * sq[j] for j, c in r.items()) == 0 for r in rows)
    return {"unknowns": len(idx), "equations": len(rows), "dimension": dim, "seen_below_top": dim - dim_top,
            "square_kept": sq_ok, "classes_at_top": len(sizes[K])}

out = {"part1": {}}
cases = [(1, 2), (1, 3), (2, 2), (3, 2), (1, 4), (2, 3)]
for rule in RULES:
    for W0, K in cases:
        r = part1(rule, W0, K)
        out["part1"][f"{rule},W0={W0},K={K}"] = r
        print("P1", rule, "W0", W0, "K", K, r, flush=True)

# ---------------- Part 2: eight links, three rounds, six orders, tags
Link = list(itertools.product([0, 1], repeat=3))
def partner(i, k):
    s = Link[i]; return Link.index(tuple(1 - s[m] if m == k else s[m] for m in range(3)))
def rule_tag(name):
    if name == 'axis':
        return (0, None)
    return RULES[name]
def event_round(bun, k, r, f):
    new = [None] * 8
    for i, s in enumerate(Link):
        if s[k] == 0:
            p = partner(i, k)
            A = [(x, n, f(t, 0, r)) for x, n, t in bun[i]]
            B = [(x, n, f(t, 1, r)) for x, n, t in bun[p]]
            new[i] = A + B
            new[p] = A + [(x, not n, t) for x, n, t in B]
    return new
def tagged(order, name, passes=1):
    if name == 'axis': init, f0 = 0, None
    else: init, f0 = RULES[name]
    bun = [[(i, False, init)] for i in range(8)]
    seq = list(order) * passes
    for r, k in enumerate(seq, 1):
        f = (lambda t, s, l, k=k: k if s else t) if name == 'axis' else f0
        bun = event_round(bun, k, r, f)
    D = {}
    for i in range(8):
        for x, n, t in bun[i]:
            v = D.setdefault((i, t), [0] * 8); v[x] += -1 if n else 1
    return {k: tuple(v) for k, v in D.items()}
def cyc(i, c):  # turn the axes by c: coordinate m moves to m+c
    s = Link[i]; t = [0] * 3
    for m in range(3): t[(m + c) % 3] = s[m]
    return Link.index(tuple(t))
def relabel(D, c):
    out = {}
    for (i, t), v in D.items():
        w = [0] * 8
        for j in range(8): w[cyc(j, c)] = v[j]
        out[(cyc(i, c), t)] = tuple(w)
    return out
def pertag(D):  # multiset of per-tag objects (tag names free)
    g = {}
    for (i, t), v in D.items(): g.setdefault(t, []).append((i, v))
    return sorted(tuple(sorted(x)) for x in g.values())
def untagged(D):
    M = {}
    for (i, t), v in D.items():
        w = M.setdefault(i, [0] * 8)
        for j in range(8): w[j] += v[j]
    return M
orders = list(itertools.permutations(range(3)))
p2 = {}
for passes in (1, 2):
    for name in ['bag', 'last1', 'last2', 'roundB', 'rotor', 'parB2', 'parB3', 'weightB', 'path', 'axis']:
        Ds = {o: tagged(o, name, passes) for o in orders}
        unt = len({json.dumps(sorted(untagged(Ds[o]).items())) for o in orders})
        # classes by equality, names exact, no relabel
        def classes(eq):
            cl = []
            for o in orders:
                for c in cl:
                    if eq(Ds[c[0]], Ds[o]): c.append(o); break
                else: cl.append([o])
            return cl
        c_plain = classes(lambda a, b: a == b)
        c_cyc = classes(lambda a, b: any(relabel(a, c) == b for c in range(3)))
        c_cyc_free = classes(lambda a, b: any(pertag(relabel(a, c)) == pertag(b) for c in range(3)))
        c_free = classes(lambda a, b: pertag(a) == pertag(b))
        c_all = classes(lambda a, b: any(relabel(a, c) == b for c in range(3)) or False)
        rec = {"tags_used": len({t for D in Ds.values() for (_, t) in D}),
               "untagged_distinct": unt,
               "classes_exact_names": len(c_plain),
               "classes_exact_names_axes_turned": len(c_cyc),
               "classes_free_names": len(c_free),
               "classes_free_names_axes_turned": len(c_cyc_free),
               "groups_axes_turned_exact": [[''.join(map(str, o)) for o in c] for c in c_cyc]}
        p2[f"{name},passes={passes}"] = rec
        print("P2", name, passes, rec, flush=True)
out["part2"] = p2
json.dump(out, open('<local-path>', 'w'), indent=1, default=str)

"""Run 1358: where periods 3, 6 and 24 live in the clean crystal's machine. Exact integers; numpy int64 only
as a container for 8x8 / 9x9 integer matrices (no floats). Fixed seed for the random-word sample (a sample of
group elements, not chance inside the model). Calculator: tower/e8.py, tower/stack.py."""
import sys, os, json, random, itertools
from collections import Counter
sys.path.insert(0, os.path.dirname(os.path.dirname(os.path.dirname(os.path.abspath(__file__)))))
import numpy as np
from tower import e8, stack as S

C = np.array(e8.CARTAN, dtype=np.int64)
I8 = np.eye(8, dtype=np.int64)
R = [tuple(r) for r in e8.ROOTS]
IDX = {r: i for i, r in enumerate(R)}
RA = np.array(R, dtype=np.int64)
OUT = {"run": 1358}


def Mnode(j):
    M = I8.copy(); M[j, :] -= C[j, :]; return M          # v - (C v)_j e_j


def Mroot(r):
    r = np.array(r, dtype=np.int64); return I8 - np.outer(r, C @ r)   # v - (v,r) r


def word(nodes):                     # nodes 1-based, applied in the order given
    g = I8.copy()
    for n in nodes: g = Mnode(n - 1) @ g
    return g


def order(g, cap=200):
    p = g.copy()
    for k in range(1, cap + 1):
        if (p == I8).all(): return k
        p = p @ g
    return None


def cyc(g, roots):
    """cycle lengths of g on the set `roots` (list of tuples) or None if the set is not carried to itself."""
    st = set(roots); seen = set(); out = []
    for r in roots:
        if r in seen: continue
        n = 0; x = r
        while True:
            seen.add(x); n += 1
            x = tuple(int(a) for a in g @ np.array(x))
            if x not in st: return None
            if x == r: break
        out.append(n)
    return dict(sorted(Counter(out).items()))


def cyc_all(g): return cyc(g, R)


def storey(n): return [r for r in R if e8.top(r) <= n]


# ---- objects: hub direction, the fours, copies, classes
h = np.rint(np.linalg.solve(C, np.eye(8, dtype=np.int64)[3])).astype(np.int64)
assert (C @ h == np.eye(8, dtype=np.int64)[3]).all()
pair = lambda a, b: int(np.array(a) @ C @ np.array(b))
OUT["hub_direction"] = {"h": h.tolist(), "pair(h,h)": pair(h, h)}
F = [r for r in R if r[0] == 0 and r[5] == r[6] == r[7] == 0]
Fn = [e8.node(j) for j in (1, 2, 3, 4)]
B = [r for r in R if all(pair(r, n) == 0 for n in Fn)]
assert len(F) == 24 and len(B) == 24
Fs, Bs = set(F), set(B)
rest = [r for r in R if r not in Fs and r not in Bs]
# simple system of B by a generic functional
fn = np.array([1, 7, 13, 29, 53, 101, 211, 409], dtype=np.int64)
pos = [r for r in B if int(fn @ np.array(r)) > 0]
posset = set(pos)
simple = [r for r in pos if not any(tuple(np.array(r) - np.array(s)) in posset for s in pos if s != r)]
assert len(simple) == 4
Bgram = [[pair(a, b) for b in simple] for a in simple]
OUT["second_four_simple_roots"] = [list(s) for s in simple]
OUT["second_four_cartan_is_D4"] = sorted(sum(1 for b in row if b == -1) for row in Bgram) == [1, 1, 1, 3]
# classes of 64
par = {r: r for r in rest}
def find(x):
    while par[x] != x: par[x] = par[par[x]]; x = par[x]
    return x
fourroots = F + B
for v in rest:
    for r in fourroots:
        w = tuple(int(a) for a in Mroot(r) @ np.array(v))
        if w in par: par[find(v)] = find(w)
comps = {}
for v in rest: comps.setdefault(find(v), []).append(v)
cl = sorted(comps.values(), key=lambda c: (0 if e8.node(0) in c else 1, sorted(c)[0]))
assert [len(c) for c in cl] == [64, 64, 64]
CLS = {v: i for i, c in enumerate(cl) for v in c}
# copies of the sixteen
trip = {}
for r in R: trip.setdefault((r[5], r[6], r[7]), []).append(r)
COPIES = {t: frozenset(v) for t, v in trip.items() if len(v) == 16}
assert len(COPIES) == 8
CL = sorted(COPIES)                         # fixed order of the eight copies
OUT["eight_copies_triples"] = [list(t) for t in CL]

# ---- the day's shift beta (control: all eight nodes then the closing node, thirty times)
C9 = np.array(S.C9, dtype=np.int64)
D9 = np.array(S.DELTA, dtype=np.int64)
def M9(): M = np.eye(9, dtype=np.int64); M[8, :] -= C9[8, :]; return M
def lift(g):
    L = np.eye(9, dtype=np.int64); L[:8, :8] = g; L[:8, 8] = (I8 - g) @ D9[:8]; return L
def classify_nine(g, cap=400):
    N = M9() @ lift(g); P = np.eye(9, dtype=np.int64)
    for k in range(1, cap + 1):
        P = P @ N
        if (P == np.eye(9, dtype=np.int64)).all(): return {"kind": "finite", "k": k}
        D = P - np.eye(9, dtype=np.int64)
        # pure shift: every column of D is a multiple of delta
        f = []
        ok = True
        for j in range(9):
            col = D[:, j]
            if not col.any(): f.append(0); continue
            nz = [i for i in range(9) if D9[i] != 0 and col[i] % D9[i] == 0]
            c = col[0] // D9[0] if D9[0] else None
            if (col == c * D9).all(): f.append(int(c))
            else: ok = False; break
        if ok:
            f = np.array(f, dtype=np.int64)
            beta = np.rint(np.linalg.solve(C, f[:8])).astype(np.int64)
            assert (C @ beta == f[:8]).all() and f[8] == -int(D9[:8] @ f[:8])   # f is v -> pair(w_of v, beta)
            return {"kind": "pure shift", "k": k, "beta": beta.tolist(), "norm": pair(beta, beta)}
    return {"kind": "neither a pure shift nor identity up to %d turns" % cap}

ctrl = classify_nine(word(range(1, 9)))
OUT["control_nine_turn"] = ctrl
BETA = np.array(ctrl["beta"], dtype=np.int64)
OUT["control_beta_vs_h"] = {"pair(beta,h)": pair(BETA, h)}

# ---- signature of an element's action on the objects
def vec_sig(g, v):
    w = g @ v
    if (w == v).all(): return "fixed"
    if (w == -v).all(): return "negated"
    return "moved(pair with itself %d of %d)" % (pair(v, w), pair(v, v))
def perm_sig(g):
    # copies
    def img(S_): return frozenset(tuple(int(a) for a in g @ np.array(x)) for x in S_)
    cp = []
    for t in CL:
        im = img(COPIES[t]); hit = [i for i, u in enumerate(CL) if COPIES[u] == im]
        cp.append(hit[0] if hit else None)
    if None in cp: copies = "not a permutation of the eight copies"
    else: copies = "permutes copies as " + cycstr(cp)
    # classes
    cc = []
    for c in range(3):
        ims = Counter(CLS.get(tuple(int(a) for a in g @ np.array(v))) for v in cl[c])
        cc.append(dict(ims))
    if all(len(d) == 1 and None not in d for d in cc): classes = "permutes classes as " + cycstr([list(d)[0] for d in cc])
    else: classes = "does not keep the classes whole: " + str([{str(k): v for k, v in d.items()} for d in cc])
    fi = Counter(("F" if tuple(int(a) for a in g @ np.array(r)) in Fs else "B" if tuple(int(a) for a in g @ np.array(r)) in Bs else "rest") for r in F)
    bi = Counter(("F" if tuple(int(a) for a in g @ np.array(r)) in Fs else "B" if tuple(int(a) for a in g @ np.array(r)) in Bs else "rest") for r in B)
    return {"h": vec_sig(g, h), "beta": vec_sig(g, BETA), "first_four_goes_to": dict(fi), "second_four_goes_to": dict(bi),
            "copies": copies, "classes": classes}
def cycstr(p):
    seen = set(); out = []
    for i in range(len(p)):
        if i in seen: continue
        c = [i]; seen.add(i); j = p[i]
        while j != i: c.append(j); seen.add(j); j = p[j]
        out.append("(" + " ".join(map(str, c)) + ")" if len(c) > 1 else "")
    s = "".join(out); return s if s else "identity"

# ============ 1. storey turns, fours, arms
res1 = []
for n in range(1, 9):
    g = word(range(1, n + 1))
    res1.append({"storey": n, "nodes": list(range(1, n + 1)), "order": order(g), "trace": int(np.trace(g)),
                 "cycles_on_own_%d_roots" % len(storey(n)): cyc(g, storey(n)), "cycles_on_all_240": cyc_all(g),
                 "h": vec_sig(g, h)})
OUT["1_storey_turns"] = res1
cF = word([2, 3, 4, 5]); cB = np.eye(8, dtype=np.int64)
for s in simple: cB = Mroot(s) @ cB
four = {"first_four": {"turn": "nodes 2,3,4,5", "order": order(cF), "cycles_on_24": cyc(cF, F), "cycles_on_240": cyc_all(cF),
                        "cube_is_minus_identity_on_span": all(tuple(int(a) for a in np.linalg.matrix_power(cF, 3) @ np.array(r)) == tuple(-x for x in r) for r in F),
                        "hub_direction": vec_sig(cF, h)},
        "second_four": {"turn": "its four simple roots in one order", "order": order(cB), "cycles_on_24": cyc(cB, B), "cycles_on_240": cyc_all(cB),
                        "cube_is_minus_identity_on_span": all(tuple(int(a) for a in np.linalg.matrix_power(cB, 3) @ np.array(r)) == tuple(-x for x in r) for r in B),
                        "hub_direction": vec_sig(cB, h)}}
cFB = cF @ cB
four["both_fours"] = {"order": order(cFB), "cube_is_minus_identity_on_all_8": bool((np.linalg.matrix_power(cFB, 3) == -I8).all()),
                      "commute": bool((cF @ cB == cB @ cF).all()), "cycles_on_240": cyc_all(cFB), "nine": classify_nine(cFB)}
OUT["3_fours"] = four
arms = {}
for nm, nodes in (("arm of two (nodes 3,1)", [3, 1]), ("arm of one (node 2)", [2]), ("arm of four (nodes 5..8)", [5, 6, 7, 8])):
    g = word(nodes); own = [r for r in R if all(r[j] == 0 for j in range(8) if (j + 1) not in nodes)]
    arms[nm] = {"order": order(g), "trace": int(np.trace(g)), "own_roots": len(own), "cycles_on_own": cyc(g, own), "cycles_on_240": cyc_all(g), "h": vec_sig(g, h)}
OUT["1_arms"] = arms

# ============ 2. all subsets, orders, signatures
rng = random.Random(1358)
subs = {}
for m in range(1, 256):
    nodes = [i + 1 for i in range(8) if m >> i & 1]
    g = word(nodes)
    for sign in (1, -1):
        gg = sign * g; o = order(gg)
        subs[(tuple(nodes), sign)] = (gg, o)
byorder = {}
for (nodes, sign), (gg, o) in subs.items(): byorder.setdefault(o, []).append((nodes, sign))
OUT["2_subset_orders_found"] = {str(o): len(v) for o, v in sorted(byorder.items())}
# sampled orders in the whole mirror group
orders_sample = Counter(); example = {}
for _ in range(30000):
    w = [rng.randint(1, 8) for _ in range(rng.randint(8, 80))]
    g = word(w); o = order(g, 40)
    orders_sample[o] += 1; example.setdefault(o, w)
OUT["2_sample_orders_of_random_words"] = {str(o): c for o, c in sorted(orders_sample.items(), key=lambda t: (t[0] is None, t[0]))}
TEXTBOOK = [1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 12, 14, 15, 18, 20, 24, 30]
OUT["2_textbook_orders_W(E8)_from_memory"] = TEXTBOOK
OUT["2_textbook_orders_missing_from_sample"] = [o for o in TEXTBOOK if o not in orders_sample]
detail = {}
for o in (3, 6, 24):
    groups = {}
    for nodes, sign in byorder.get(o, []):
        gg = subs[(nodes, sign)][0]
        sg = perm_sig(gg); cn = classify_nine(gg)
        key = json.dumps({"sig": sg, "nine": {k: v for k, v in cn.items()}}, sort_keys=True)
        groups.setdefault(key, []).append(("-" if sign < 0 else "+") + "".join(map(str, nodes)))
    detail[str(o)] = [{"elements": v if len(v) <= 12 else v[:12] + ["... %d in all" % len(v)], "count": len(v), **json.loads(k)} for k, v in groups.items()]
OUT["2_orders_3_6_24_by_action"] = detail
# order 24 elements: which subsets
OUT["2_order24_subsets"] = [("-" if s < 0 else "+") + "".join(map(str, n)) for n, s in byorder.get(24, [])]
OUT["2_order3_minimal_subsets"] = [("-" if s < 0 else "+") + "".join(map(str, n)) for n, s in byorder.get(3, []) if len(n) == 2]
# D5 + A2: all orderings give 24 and do they fit the closing mirror
key24 = [1, 2, 3, 4, 5, 7, 8]
ords = Counter(); nines = Counter()
for p in itertools.permutations(key24):
    g = word(p); ords[order(g)] += 1
OUT["2_D5_plus_A2_all_5040_orders_give_orders"] = dict(ords)
# the same rule on the clock side: storey 3 (6) and storey 5 (8)
# Tm
Tm = np.array([[1,0,0,0,0,1,-2,0],[0,0,1,0,0,1,-3,0],[1,0,0,0,1,1,-4,0],[1,0,0,1,0,2,-6,0],[1,1,0,0,0,2,-5,0],[1,0,0,0,0,2,-4,0],[0,0,0,0,0,2,-3,0],[0,0,0,0,0,1,-2,1]], dtype=np.int64)
assert (Tm.T @ C @ Tm == C).all()
OUT["Tm"] = {"order": order(Tm), "trace": int(np.trace(Tm)), "cycles_on_240": cyc_all(Tm), "roots_to_roots": all(tuple(int(a) for a in Tm @ np.array(r)) in IDX for r in R), "sig": perm_sig(Tm), "nine": classify_nine(Tm)}
OUT["order3_classes_trace_reference"] = {"A2": int(np.trace(word([3, 1]))), "2A2 (nodes 1,3 and 6,7... orth.)": int(np.trace(word([3, 1, 6, 7]))), "3A2": int(np.trace(word([1, 3, 5, 6, 8]) @ np.eye(8, dtype=np.int64))) , "note": "Tm trace compared with these; traces of order-3 classes of W(E8) A2, 2A2, 3A2, 4A2 are 5, 2, -1, -4"}

# ============ 4. nine-turns for all subsets (+ and -), counts by kind
tab = Counter(); shifts = []
for (nodes, sign), (gg, o) in subs.items():
    cn = classify_nine(gg)
    tab[(cn["kind"])] += 1
    if cn["kind"] == "pure shift": shifts.append({"g": ("-" if sign < 0 else "+") + "".join(map(str, nodes)), "order_of_g": o, **cn})
OUT["4_nine_turn_kinds_over_255_subsets_x_2_signs"] = dict(tab)
OUT["4_pure_shifts"] = shifts
# targeted
tgt = {}
for nm, g in (("ring tick -T3 (T3 = nodes 3,1)", -word([3, 1])), ("T3", word([3, 1])), ("D5+A2 nodes 1,2,3,4,5,7,8", word(key24)), ("minus D5+A2", -word(key24)),
              ("storey 3 nodes 1,2,3", word([1, 2, 3])), ("minus storey 3", -word([1, 2, 3])), ("storey 5", word([1, 2, 3, 4, 5])), ("minus storey 5", -word([1, 2, 3, 4, 5])),
              ("first four", cF), ("minus first four", -cF), ("both fours", cFB), ("full E8 turn", word(range(1, 9))), ("minus full E8 turn", -word(range(1, 9))),
              ("full E8 turn squared", word(range(1, 9)) @ word(range(1, 9)))):
    tgt[nm] = {"order_g": order(g), "nine": classify_nine(g)}
OUT["4_targeted"] = tgt
# all orders of the eight node mirrors for the D5+A2 set with +- : any pure shift?
anysh = Counter()
for p in itertools.permutations(key24):
    anysh[classify_nine(word(p))["kind"]] += 1
OUT["4_D5_plus_A2_all_orders_nine_kind"] = dict(anysh)

# sampled elements of orders 3, 6, 24 (random words, seed 1358): the nine-turn kind for g and for minus g
rng2 = random.Random(13580)
samp = {3: [], 6: [], 24: []}
tries = 0
while any(len(v) < 150 for v in samp.values()) and tries < 60000:
    tries += 1
    w = [rng2.randint(1, 8) for _ in range(rng2.randint(8, 80))]
    g = word(w); o = order(g, 40)
    if o in samp and len(samp[o]) < 150: samp[o].append(g)
sk = {}
for o, gl in samp.items():
    for sign in (1, -1):
        t = Counter()
        for g in gl:
            cn = classify_nine(sign * g)
            t[(cn["kind"], cn.get("k"), cn.get("norm"))] += 1
        sk["order %d, %s g" % (o, "plus" if sign > 0 else "minus")] = {str(k): v for k, v in sorted(t.items(), key=lambda x: str(x[0]))}
OUT["4_sampled_elements_nine_kind"] = {"sample_sizes": {str(o): len(v) for o, v in samp.items()}, "table (kind,k,norm of beta)": sk}

# a wider sample: does any g (or minus g) give a pure shift after exactly 3, 6 or 24 nine-turns? (20000 random words, seed 13581)
rng3 = random.Random(13581)
kt = Counter(); ex = {}
for _ in range(20000):
    w = [rng3.randint(1, 8) for _ in range(rng3.randint(8, 80))]
    g = word(w)
    for sign in (1, -1):
        cn = classify_nine(sign * g, cap=60)
        if cn["kind"] == "pure shift":
            kt[(cn["k"], cn["norm"])] += 1
            if cn["k"] in (3, 6, 24): ex.setdefault((cn["k"], cn["norm"]), {"word": w, "sign": sign, "order_g": order(g, 40), "beta": cn["beta"]})
OUT["4_wide_sample_pure_shifts_k_norm_counts"] = {str(k): v for k, v in sorted(kt.items())}
OUT["4_wide_sample_examples_k_3_6_24"] = {str(k): v for k, v in ex.items()}
json.dump(OUT, open(os.path.join(os.path.dirname(os.path.abspath(__file__)), "results.json"), "w"), indent=1, default=str)
print(json.dumps({k: OUT[k] for k in OUT if k not in ("2_orders_3_6_24_by_action",)}, indent=1, default=str)[:14000])

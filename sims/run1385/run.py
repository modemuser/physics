"""Run 1385: composites in the web (our picture CRY-237). Exact; integers and fractions. See lab_notes.md."""
import sys, json, itertools, time
sys.path.insert(0, "<local-path>")
from lib import *

OUT = {}
t0 = time.time()
CW = {"first colour": 0, "second colour": 1, "third colour": 2}


def lat_vectors(s):
    if s in (4, 6):
        return sorted(k for k in N2 if sq(k) == s)
    if s == 8:
        out = set()
        for k in N2:
            for r in R:
                v = add(k, r)
                if sq(v) == 8:
                    out.add(v)
        return sorted(out)


def names(idx):
    return [rname(i) for i in idx]


def kind_of_root(i):
    r = ROWS[i]
    if r["mem"] and r["ck"]:
        return r["mem"] + ("~" if r["ck"] == "mirror" else "")
    return r["g"]


# =========================================================== 1. the dictionary
dic = {}
V4 = lat_vectors(4)
V6 = lat_vectors(6)
V8 = lat_vectors(8)
dic["counts"] = {"4": len(V4), "6": len(V6), "8": len(V8)}
# splits into 2 and 3 roots
n2 = Counter(len(splits2(x)) for x in V4)
dic["sq4_two_root_splits_per_vector"] = dict(n2)
n2_6 = Counter(len(splits2(x)) for x in V6)
dic["sq6_two_root_splits_per_vector"] = dict(n2_6)
n3_4 = Counter(len(splits3(x)) for x in V4)
n3_6 = Counter(len(splits3(x)) for x in V6)
dic["sq4_three_root_splits_per_vector"] = dict(n3_4)
dic["sq6_three_root_splits_per_vector"] = dict(n3_6)
n2_8 = Counter(len(splits2(x)) for x in V8)
dic["sq8_two_root_splits_per_vector"] = dict(n2_8)
# the 14 roots of one square-4 vector and how they pair with all 240
x0 = V4[0]
pd = Counter(pr(x0, r) for r in R)
dic["sq4_pairing_with_the_240"] = {str(k): v for k, v in sorted(pd.items())}
x6 = V6[0]
dic["sq6_pairing_with_the_240"] = {str(k): v for k, v in sorted(Counter(pr(x6, r) for r in R).items())}
# the structure of the 7 ways: pairings among the 14 roots
st = Counter()
for x in V4[:200]:
    sp = splits2(x)
    ra = [a for p in sp for a in p]
    st[tuple(sorted(Counter(int(G[a][b]) for a in ra for b in ra if a < b).items()))] += 1
dic["sq4_pairings_among_the_14_roots_of_a_vector"] = [[list(map(list, k)), v] for k, v in st.items()]
# the 7 pairs: do two different pairs of one vector share a root? (no: 14 distinct roots); pair of pairs: pairing between r_i and r_j (i!=j) vs r_i and x-r_i
# copy content of the ways
share = Counter()
kind_share = Counter()
kinds_distinct = Counter()
copy_sets_distinct = Counter()
for x in V4:
    sp = splits2(x)
    cc = [tuple(sorted((cpl(a), cpl(b)))) for a, b in sp]
    kc = [tuple(sorted((kind_of_root(a), kind_of_root(b)))) for a, b in sp]
    copy_sets_distinct[len(set(cc))] += 1
    kinds_distinct[len(set(kc))] += 1
dic["sq4_distinct_copy_contents_among_the_7_ways"] = dict(sorted(copy_sets_distinct.items()))
dic["sq4_distinct_kind_pairs_among_the_7_ways"] = dict(sorted(kinds_distinct.items()))
# union of parts across ways: all 14 roots: copies they come from
union_copies = Counter()
for x in V4:
    sp = splits2(x)
    cs = set(cpl(a) for p in sp for a in p)
    union_copies[len(cs)] += 1
dic["sq4_number_of_distinct_copies_among_the_14_roots"] = dict(sorted(union_copies.items()))
# check: total labels the same across the 7 ways
bad = 0
for x in V4:
    labs = set()
    for a, b in splits2(x):
        labs.add((Q(R[a]) + Q(R[b]), tuple(u + v for u, v in zip(colw(R[a]), colw(R[b]))), R[a][3] + R[b][3]))
    bad += len(labs) != 1
dic["sq4_ways_with_different_total_labels"] = bad
# examples
ex = []
for x in (V4[0], V4[500], V4[1500]):
    ex.append({"x": list(x), "Q": str(Q(x)), "colour_weight": list(colw(x)),
               "ways": [[rname(a), rname(b)] for a, b in splits2(x)]})
dic["sq4_examples"] = ex
# the first vector with a mixed copy content: the three kinds: all 7 ways inside one copy? count vectors with a way inside copies of one sixteen
inone = Counter()
for x in V4:
    c = 0
    for a, b in splits2(x):
        ca, cb = cpl(a), cpl(b)
        if ca != "-" and ca == cb:
            c += 1
    inone[c] += 1
dic["sq4_ways_with_both_roots_in_one_copy_per_vector"] = dict(sorted(inone.items()))
OUT["dictionary"] = dic
print("dictionary done", time.time() - t0)

# =========================================================== 2. named composites
def Rq(k, mem, col, kind="sixteen"):
    for i, r in enumerate(ROWS):
        if r["ck"] == kind and r["mem"] == mem and tuple(r["cp"]) == LAB[k] and r["col"] == col:
            return i
    raise KeyError((k, mem, col))


def Rl(k, mem, kind="sixteen"):
    for i, r in enumerate(ROWS):
        if r["ck"] == kind and r["mem"] == mem and tuple(r["cp"]) == LAB[k]:
            return i
    raise KeyError


COLS = ["first colour", "second colour", "third colour"]
ACOLS = ["first anticolour", "second anticolour", "third anticolour"]
fams = {}   # name -> list of (tuple of root indices)


def fam_add(name, lst):
    fams[name] = lst


def triple(k, mems):
    """quarks of one copy, mems = flavours in colour order (first, second, third colour)"""
    return tuple(Rq(k, m, COLS[c]) for c, m in enumerate(mems))


proton = [triple(k, m) for k in range(4) for m in (("d", "u", "u"), ("u", "d", "u"), ("u", "u", "d"))]
neutron = [triple(k, m) for k in range(4) for m in (("u", "d", "d"), ("d", "u", "d"), ("d", "d", "u"))]
fam_add("proton-shaped (u,u,d three colours, one copy)", proton)
fam_add("neutron-shaped (u,d,d three colours, one copy)", neutron)
# mixed copies
pm, nm = [], []
for ks in itertools.product(range(4), repeat=3):
    for m in (("d", "u", "u"), ("u", "d", "u"), ("u", "u", "d")):
        pm.append(tuple(Rq(ks[c], m[c], COLS[c]) for c in range(3)))
    for m in (("u", "d", "d"), ("d", "u", "d"), ("d", "d", "u")):
        nm.append(tuple(Rq(ks[c], m[c], COLS[c]) for c in range(3)))
fam_add("proton-shaped, copies mixed (three colours)", pm)
fam_add("neutron-shaped, copies mixed (three colours)", nm)
# quark + antiquark of one copy, colourless (same colour c and anticolour c)
qa = {"up + anti-down (Q 1)": [], "down + anti-up (Q -1)": [], "up + anti-up (conjugate member, Q 0)": [], "down + anti-down (conjugate member, Q 0)": []}
for k in range(4):
    for c in range(3):
        u, d = Rq(k, "u", COLS[c]), Rq(k, "d", COLS[c])
        uc, dc = Rq(k, "u^c", ACOLS[c]), Rq(k, "d^c", ACOLS[c])
        qa["up + anti-down (Q 1)"].append((u, dc))
        qa["down + anti-up (Q -1)"].append((d, uc))
        qa["up + anti-up (conjugate member, Q 0)"].append((u, uc))
        qa["down + anti-down (conjugate member, Q 0)"].append((d, dc))
for k, v in qa.items():
    fam_add("quark + antiquark: " + k, v)
# a root with its opposite
fam_add("a root with its opposite (a chi): u quark + its opposite", [(Rq(k, "u", COLS[c]), RI[e8.neg(R[Rq(k, "u", COLS[c])])]) for k in range(4) for c in range(3)])
# electron (sixteen member e, Q -1) + proton-shaped
els = [Rl(k, "e") for k in range(4)]
fam_add("hydrogen-shaped, same copy (e + uud, charge 0)", [(els[k],) + p for p in proton for k in range(4) if tuple(ROWS[p[0]]["cp"]) == LAB[k]])
fam_add("hydrogen-shaped, any copy of the electron", [(e,) + p for p in proton for e in els])
# helium-shaped: two protons + two neutrons, 12 distinct roots, each triple in one copy
helium = []
for P2 in itertools.combinations(range(len(proton)), 2):
    rp = set(proton[P2[0]]) | set(proton[P2[1]])
    if len(rp) < 6:
        continue
    for N2_ in itertools.combinations(range(len(neutron)), 2):
        rn = set(neutron[N2_[0]]) | set(neutron[N2_[1]])
        if len(rn) < 6 or (rp & rn):
            continue
        helium.append(proton[P2[0]] + proton[P2[1]] + neutron[N2_[0]] + neutron[N2_[1]])
fam_add("helium-shaped (2 uud + 2 udd, 12 distinct roots, each triple in one copy)", helium)
# for reference: electrons and positrons
fam_add("electron (single root, for reference)", [(e,) for e in els])
fam_add("positron (single root e^c)", [(Rl(k, "e^c"),) for k in range(4)])

web_dist = {}  # filled later
FAM = {}
for name, lst in fams.items():
    vecs = {}
    for t in lst:
        x = add(*[R[i] for i in t])
        vecs.setdefault(x, []).append(t)
    FAM[name] = vecs
print("families", {k: (len(v), len(fams[k])) for k, v in FAM.items()}, time.time() - t0)

# ---------------------------------------------------------------- analysis of each family
S3 = None


def get_S3():
    global S3
    if S3 is None:
        S3 = set()
        for k in N2:
            for r in R:
                S3.add(add(k, r))
    return S3


def in_S(x, k):
    x = tuple(x)
    if k == 1:
        return x in RS
    if k == 2:
        return x in N2
    if k == 3:
        return x in get_S3()
    if k == 4:
        return any(tuple(a - b for a, b in zip(x, s)) in N2 for s in N2)
    if k == 5:
        return any(in_S(tuple(a - b for a, b in zip(x, r)), 4) for r in R)
    if k == 6:
        s3 = get_S3()
        return any(tuple(a - b for a, b in zip(x, s)) in s3 for s in s3)


def min_k(x):
    if all(c == 0 for c in x):
        return 0
    for k in range(1, 7):
        if in_S(x, k):
            return k
    return 99


def web_vec(x, l, n):
    """ten-node vector of the web root with E8 part x, level l, frame n"""
    v8 = n + l
    v = tuple(x[i] + v8 * stack.DELTA[i] for i in range(8)) + (v8, l)
    return v


def check_web(x, l, n):
    v = web_vec(x, l, n)
    assert level_of(v) == l and frame_of(v) == n and stack.xpart(v) == tuple(x)
    return stack.nrm_formula(v)


def level_of(v): return stack.level(v)
def frame_of(v): return stack.frame10(v)


def kindset(t):
    return tuple(sorted(kind_of_root(i) for i in t))


FA = {}
for name, vecs in FAM.items():
    rows = []
    for x, ts in sorted(vecs.items()):
        s = sq(x)
        rec = {"x": list(x), "square": s, "Q": str(Q(x)), "colour_weight": list(colw(x)), "n_tuples": len(ts),
               "copies_of_parts": sorted({cpl(i) for i in ts[0]}),
               "constituents_example": names(ts[0])}
        # pairings among the constituents (over all tuples for this vector)
        pp = Counter()
        for t in ts:
            pp[tuple(sorted(Counter(int(G[a][b]) for a, b in itertools.combinations(t, 2)).items()))] += 1
        rec["pairings_among_constituents"] = [[list(map(list, k)), v] for k, v in pp.items()]
        # placements
        if s >= 4:
            rec["placements_level_frame"] = placements(s)
            rec["least_level"] = placements(s)[0]
            rec["least_frame"] = placements(s)[-1]
            for (l, n) in placements(s):
                assert check_web(x, l, n) == 2
        elif s == 2:
            rec["placements_level_frame"] = "a root: level 0 at any frame, or any level at frame 0"
        else:
            rec["placements_level_frame"] = [(1, -1)]
            assert check_web(x, 1, -1) == 2
        # splits
        if s <= 8 and s >= 2:
            rec["two_root_splits"] = len(splits2(x))
        mk = min_k(x) if s > 0 else 0
        rec["least_number_of_roots"] = mk
        if s > 0 and s <= 24:
            rec["three_root_splits"] = len(splits3(x))
            if mk <= 4:
                rec["four_root_splits"] = len(splits4(x))
        rec["speed_squared_taking_constituents_in_turn"] = str(F(s, 2 * len(ts[0]) ** 2))
        rec["speed_squared_in_least_split"] = str(F(s, 2 * mk ** 2)) if mk else "rest (zero)"
        rows.append(rec)
    FA[name] = rows
OUT["families"] = FA
print("families analysed", time.time() - t0)
for name, rows in FA.items():
    print(name, [(r["square"], r["Q"], r["colour_weight"], r["least_number_of_roots"], r.get("two_root_splits"), r.get("three_root_splits"), r.get("four_root_splits")) for r in rows][:3])

# ---------------------------------------------------------------- what is the same vector as what
ALLVEC = defaultdict(list)
for name, vecs in FAM.items():
    for x in vecs:
        ALLVEC[x].append(name)
same = {x: v for x, v in ALLVEC.items() if len(v) > 1}
OUT["same_vector_across_families"] = [{"x": list(x), "square": sq(x), "Q": str(Q(x)), "families": v} for x, v in same.items()]
print("same-vector across families:", len(same))
for x, v in list(same.items())[:12]:
    print(sq(x), v)

# ---------------------------------------------------------------- the splits of the named vectors, by kinds
def describe_splits(x, k):
    sp = splits2(x) if k == 2 else splits3(x) if k == 3 else splits4(x)
    sp = [t for t in sp]
    kinds = Counter("+".join(kindset(t)) for t in sp)
    one_copy = [t for t in sp if len({cpl(i) for i in t}) == 1 and cpl(t[0]) != "-"]
    one_copy_kinds = Counter("+".join(kindset(t)) for t in one_copy)
    with_pos = sum(1 for t in sp if any(ROWS[i]["mem"] == "e^c" and ROWS[i]["ck"] == "sixteen" for i in t))
    with_el = sum(1 for t in sp if any(ROWS[i]["mem"] == "e" and ROWS[i]["ck"] == "sixteen" for i in t))
    return {"k": k, "splits": len(sp), "inside_one_copy": len(one_copy), "inside_one_copy_by_kinds": dict(one_copy_kinds),
            "with_a_positron_root": with_pos, "with_an_electron_root": with_el, "all_kinds": dict(kinds)}


NAMED = {}
for name in ["proton-shaped (u,u,d three colours, one copy)", "neutron-shaped (u,d,d three colours, one copy)",
             "quark + antiquark: up + anti-down (Q 1)", "quark + antiquark: down + anti-up (Q -1)",
             "quark + antiquark: up + anti-up (conjugate member, Q 0)", "quark + antiquark: down + anti-down (conjugate member, Q 0)",
             "hydrogen-shaped, same copy (e + uud, charge 0)"]:
    out = []
    for x in sorted(FAM[name]):
        mk = min_k(x)
        d = describe_splits(x, mk)
        d["x"] = list(x)
        d["copy"] = sorted({cpl(i) for i in FAM[name][x][0]})
        out.append(d)
    NAMED[name] = out
OUT["named_splits"] = NAMED
for name, out in NAMED.items():
    d = out[0]
    print(name, "k", d["k"], "splits", d["splits"], "in one copy", d["inside_one_copy"], d["inside_one_copy_by_kinds"], "pos", d["with_a_positron_root"], "el", d["with_an_electron_root"])
# the mixed-copy sq-4 vectors of the proton shape: what they are
mx = []
for x, ts in sorted(FAM["proton-shaped, copies mixed (three colours)"].items()):
    if sq(x) == 4:
        mx.append({"x": list(x), "copies_of_triples": sorted({",".join(cpl(i) for i in t) for t in ts}), "n_tuples": len(ts)})
OUT["mixed_copy_proton_sq4"] = {"count": len(mx), "examples": mx[:5]}
print("mixed copy proton sq4:", len(mx), mx[:2])
# the 16 sq 4 mixed vectors: are they equal to a quark-antiquark vector of some pair of copies? (any copies)
qa_any = defaultdict(set)
for k1 in range(4):
    for k2 in range(4):
        for c in range(3):
            for qm, am in (("u", "d^c"), ("d", "u^c"), ("u", "u^c"), ("d", "d^c")):
                q_, a_ = Rq(k1, qm, COLS[c]), Rq(k2, am, ACOLS[c])
                qa_any[add(R[q_], R[a_])].add((qm, am, k1 + 1, k2 + 1))
meq = [x for x in (tuple(m["x"]) for m in mx) if x in qa_any]
OUT["mixed_copy_proton_sq4_equal_a_quark_antiquark_vector_of_two_copies"] = len(meq)
print("mixed proton sq4 equal to some q-qbar (any copies):", len(meq), "of", len(mx))
# =========================================================== 3. charge two
c2 = [x for x in V4 if Q(x) == 2]
c2m = [x for x in V4 if Q(x) == -2]
CH2 = {"charge_plus2_count": len(c2), "charge_minus2_count": len(c2m)}
rows2 = []
kindpairs = Counter()
copyc = Counter()
colourless = 0
for x in c2:
    sp = splits2(x)
    if colw(x) == (0, 0):
        colourless += 1
    ks = Counter("+".join(sorted((kind_of_root(a), kind_of_root(b)))) for a, b in sp)
    qs = Counter(tuple(sorted((str(Q(R[a])), str(Q(R[b]))))) for a, b in sp)
    cps = Counter(tuple(sorted((cpl(a), cpl(b)))) for a, b in sp)
    rows2.append({"x": list(x), "colour_weight": list(colw(x)), "kinds_of_the_7_ways": dict(ks),
                  "charges_of_the_7_ways": {"%s|%s" % k: v for k, v in qs.items()},
                  "copy_labels_of_the_7_ways": {"%s|%s" % k: v for k, v in cps.items()},
                  "ways": [[rname(a), rname(b)] for a, b in sp]})
    for k, v in ks.items():
        kindpairs[k] += v
CH2["colourless_by_weight"] = colourless
CH2["kind_pairs_over_all_ways"] = dict(kindpairs)
CH2["vectors"] = rows2
# pairings of the two roots in each way
CH2["pairing_of_the_two_roots_in_ways"] = dict(Counter(int(G[a][b]) for x in c2 for a, b in splits2(x)))
# the roots of charge 1 involved
roots_q1 = [i for i in range(240) if Q(R[i]) == 1]
CH2["roots_of_charge_one"] = len(roots_q1)
CH2["roots_of_charge_one_by_kind"] = dict(Counter(kind_of_root(i) for i in roots_q1))
# charge 2 vectors at sq 6, 8 counts
CH2["charge2_count_sq6"] = sum(1 for x in V6 if Q(x) == 2)
CH2["charge2_count_sq8"] = sum(1 for x in V8 if Q(x) == 2)
# as sums of three: which charge-2 vectors of sq 4 are a sum of 3 roots in a way all three inside one copy
OUT["charge_two"] = CH2
print("charge 2:", len(c2), len(c2m), "colourless", colourless, kindpairs)
print(rows2[0])

# =========================================================== 4. history: shortest chain of mirrors in the web
C10 = stack.C10
CARTAN8 = e8.CARTAN


def dominant(x):
    x = tuple(x)
    while True:
        for i in range(8):
            c = sum(CARTAN8[i][j] * x[j] for j in range(8))
            if c < 0:
                x = e8.mirror_node(i, x)
                break
        else:
            return x


def class_state(v):
    return (dominant(stack.xpart(v)), stack.level(v), stack.frame10(v))


def web_from_state(st):
    x, l, n = st
    return web_vec(x, l, n)


# 0-1 search over whole vectors: the eight mirrors of E8's own nodes cost nothing (they stay in one frame and one level), the mirror of the
# closing node (node 9) and of the tenth node (node 10), the two nodes above E8, cost one each. Start: the 240 roots at level 0 and frame 0.
t1 = time.time()
ZD = {tuple(a) + (0, 0): 0 for a in R}


def e8_closure(vs, d):
    todo = list(vs)
    out = list(vs)
    while todo:
        v = todo.pop()
        for i in range(8):
            w = stack.mirror(C10, i, v)
            if w not in ZD:
                ZD[w] = d
                todo.append(w)
                out.append(w)
    return out


layer = [tuple(a) + (0, 0) for a in R]
ZLAYERS = {}
for d in range(1, 5):
    new = []
    for v in layer:
        for i in (8, 9):
            w = stack.mirror(C10, i, v)
            if w not in ZD:
                ZD[w] = d
                new.append(w)
    layer = e8_closure(new, d)
    ZLAYERS[d] = Counter((stack.level(v), stack.frame10(v)) for v in layer)
    print("0-1 BFS cost", d, "new vectors", len(layer), "total", len(ZD), time.time() - t1, flush=True)
OUT["zero_one_bfs"] = {"costs_run": 4, "states": len(ZD),
                       "new_at_cost": {d: {"%d,%d" % k: v for k, v in c.items() if k in [(1, 1), (1, 2), (2, 1), (1, 3), (3, 1), (1, 5), (5, 1), (1, -1), (1, 0), (0, 1), (0, 2)]} for d, c in ZLAYERS.items()}}


def cdist(x, l, n):
    return ZD.get(web_vec(x, l, n))


# also the plain ten-mirror BFS (all ten node mirrors cost one) up to a state cap
t1 = time.time()
PD = {tuple(a) + (0, 0): 0 for a in R}
fr_ = list(PD)
dd = 0
while fr_ and len(PD) < 1500000:
    dd += 1
    nx = []
    for v in fr_:
        for i in range(10):
            w = stack.mirror(C10, i, v)
            if w not in PD:
                PD[w] = dd
                nx.append(w)
    fr_ = nx
print("plain BFS depth", dd, "states", len(PD), time.time() - t1)
OUT["plain_bfs"] = {"depth_reached": dd, "states": len(PD)}
# the whole BFS completed layer is dd-1 (the last layer may be a full one: fr_ was fully built)
PLAIN_FULL = dd


def pdist(x, l, n):
    v = web_vec(x, l, n)
    return PD.get(v)


HIST = {}
for name in FAM:
    rows = []
    for x, ts in sorted(FAM[name].items()):
        s = sq(x)
        if s < 2:
            continue
        pls = placements(s) if s > 2 else []
        entry = {"x": list(x), "square": s, "class_of_x": list(dominant(x)), "placements": []}
        for (l, n) in pls:
            entry["placements"].append({"level": l, "frame": n, "upper_mirrors_E8_free": cdist(x, l, n), "mirror_steps_all_ten": pdist(x, l, n)})
        # the parts: at level one the moved frame of each part is its pairing with x
        if s >= 4:
            entry["frames_of_the_parts_at_level_one"] = [int(pr(R[i], x)) for i in ts[0]]
        rows.append(entry)
    HIST[name] = rows
OUT["history"] = HIST
for name, rows in HIST.items():
    ds = Counter()
    for r in rows:
        for p in r["placements"]:
            ds[(p["level"], p["frame"], p["upper_mirrors_E8_free"], p["mirror_steps_all_ten"])] += 1
    print(name, dict(ds))
# distances for all vectors of square 4 and 6, at their placements, by class
for s in (4, 6, 8):
    V = {4: V4, 6: V6, 8: V8}[s]
    ds = Counter()
    for x in V:
        for (l, n) in placements(s):
            ds[(l, n, cdist(x, l, n))] += 1
    OUT["history_all_square_%d" % s] = [{"level": k[0], "frame": k[1], "upper_mirrors_E8_free": k[2], "vectors": v} for k, v in sorted(ds.items(), key=str)]
    print("all vectors of square", s, dict(ds))

# =========================================================== 5. interaction
def web_pair(a, b):
    (x, l, n), (y, l2, n2) = a, b
    return pr(x, y) - l * n2 - l2 * n


def at_level_one(x):
    s = sq(x)
    return (x, 1, (s - 2) // 2)


KINDS = {
    "proton-shaped (one copy)": FAM["proton-shaped (u,u,d three colours, one copy)"],
    "neutron-shaped (one copy)": FAM["neutron-shaped (u,d,d three colours, one copy)"],
    "electron": FAM["electron (single root, for reference)"],
    "positron": FAM["positron (single root e^c)"],
    "hydrogen-shaped (e + uud, one copy)": FAM["hydrogen-shaped, same copy (e + uud, charge 0)"],
    "u + anti-d (one copy)": FAM["quark + antiquark: up + anti-down (Q 1)"],
    "helium-shaped": FAM["helium-shaped (2 uud + 2 udd, 12 distinct roots, each triple in one copy)"],
}
INT = []
names_k = list(KINDS)
for i1, k1 in enumerate(names_k):
    for k2 in names_k[i1:]:
        cnt = Counter()
        for x in KINDS[k1]:
            for y in KINDS[k2]:
                if k1 == k2 and x == y:
                    continue
                if k1 == k2 and x > y:
                    continue
                d2 = sq(tuple(a - b for a, b in zip(x, y)))
                w = web_pair(at_level_one(x), at_level_one(y))
                cnt[(d2, w, int(pr(x, y)))] += 1
        INT.append({"a": k1, "b": k2, "rows": [{"sq_of_difference": k[0], "web_pairing_at_level_one": k[1], "E8_pairing": k[2], "pairs": v} for k, v in sorted(cnt.items())]})
OUT["interaction_at_level_one"] = INT
# check the formula pairing = 2 - |x-y|^2/2 for two level-one roots (both square-2 conditions)
for k1 in names_k:
    for x in list(KINDS[k1])[:3]:
        for y in list(KINDS[k1])[:3]:
            if x != y:
                pass
ok = True
for x in V4[:50]:
    for y in V4[:50]:
        a, b = (x, 1, 1), (y, 1, 1)
        ok = ok and web_pair(a, b) == 2 - sq(tuple(p - q for p, q in zip(x, y))) // 2
OUT["level_one_formula_checked_on_square4_pairs"] = ok
print("interaction formula ok", ok)
for r in INT:
    print(r["a"], "|", r["b"], r["rows"][:8])

# proton x electron at the proton's own least placements (any levels) and plain E8 pairing
pe = []
for x in FAM["proton-shaped (u,u,d three colours, one copy)"]:
    for y in FAM["electron (single root, for reference)"]:
        pe.append((cpl(FAM["proton-shaped (u,u,d three colours, one copy)"][x][0][0]), cpl(RI[y]), int(pr(x, y)), web_pair(at_level_one(x), at_level_one(y))))
OUT["proton_electron_pairings"] = [list(p) for p in pe]
print("proton-electron (copy of proton, copy of electron, E8 pairing, web pairing level one):", pe)

# =========================================================== 6. the table
TAB = []
for name, rows in FA.items():
    sqs = Counter(r["square"] for r in rows)
    for s, cnt in sorted(sqs.items()):
        rs = [r for r in rows if r["square"] == s]
        r0 = rs[0]
        TAB.append({"kind": name, "vectors": cnt, "square": s, "Q": sorted({r["Q"] for r in rs}),
                    "least_level_frame": r0.get("least_level"), "least_frame_level": r0.get("least_frame"),
                    "least_roots_in_a_split": sorted({r["least_number_of_roots"] for r in rs}),
                    "two_root_splits": sorted({r.get("two_root_splits") for r in rs if r.get("two_root_splits") is not None}),
                    "three_root_splits": sorted({r.get("three_root_splits") for r in rs if r.get("three_root_splits") is not None}),
                    "speed_squared_constituents_in_turn": sorted({r["speed_squared_taking_constituents_in_turn"] for r in rs}),
                    "speed_squared_least_split": sorted({r["speed_squared_in_least_split"] for r in rs})})
OUT["table"] = TAB
for t in TAB:
    print(t)
OUT["runtime_s"] = time.time() - t0
json.dump(OUT, open("<local-path>", "w"), indent=1, default=str)
print("written")

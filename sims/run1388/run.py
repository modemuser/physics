"""Run 1388: where 2/9 comes out among composites. Exact. See lab_notes.md. lib.py is a copy of run 1385's."""
import sys, json, itertools, time
sys.path.insert(0, "<local-path>")
from lib import *

t0 = time.time()
OUT = {}


def fs(x):
    x = F(x)
    return str(x.numerator) if x.denominator == 1 else "%d/%d" % (x.numerator, x.denominator)


def u2(s, n):
    return F(s, 2 * n * n)


def sp(s, n):
    return (1 - u2(s, n)) / 4


def kind_of_root(i):
    r = ROWS[i]
    if r["mem"] and r["ck"]:
        return r["mem"] + ("~" if r["ck"] == "mirror" else "")
    return r["g"]


# ------------------------------------------------------------ 1. exact rule: reachable squares
def dom(v):
    v = np.array(v, dtype=np.int64)
    while True:
        c = C8 @ v
        i = int(np.argmin(c))
        if c[i] >= 0:
            return tuple(int(a) for a in v)
        v = v.copy()
        v[i] -= c[i]


classes = {1: {dom(R[0])}}
cur = classes[1]
NMAX = 14
for n in range(2, NMAX + 1):
    nxt = set()
    for v in cur:
        for r in RM:
            nxt.add(dom(np.array(v) + r))
    classes[n] = nxt
    cur = nxt
    print("classes", n, len(nxt), time.time() - t0, flush=True)


def normc(v):
    v = np.array(v)
    return int(v @ C8 @ v)


T1 = {}
for n in sorted(classes):
    norms = Counter(normc(v) for v in classes[n])
    rows = []
    for m in sorted(norms):
        rows.append({"square_of_sum": m, "speed_sq": fs(u2(m, n)), "share_product": fs(sp(m, n)),
                     "classes_up_to_E8_symmetry": norms[m],
                     "share_product_is_2/9": sp(m, n) == F(2, 9), "speed_sq_is_2/9": u2(m, n) == F(2, 9)})
    T1[str(n)] = {"needed_square_for_share_2/9": fs(F(2 * n * n, 9)), "needed_square_for_speed_sq_2/9": fs(F(4 * n * n, 9)),
                  "possible_squares": sorted(norms), "rows": rows}
OUT["1_reachable_squares_(repeats allowed)"] = T1
# distinct roots for n=2,3 exhaustive
pc = np.zeros((240, 240), dtype=np.int64)
pc[:] = G
d2 = Counter()
for a in range(240):
    for b in range(a + 1, 240):
        d2[4 + 2 * int(G[a, b])] += 1
OUT["1b_n2_distinct_roots_squares_count"] = {str(k): v for k, v in sorted(d2.items())}
d3 = Counter()
for a in range(240):
    for b in range(a + 1, 240):
        gab = G[a, b]
        cs = np.arange(b + 1, 240)
        vals = 6 + 2 * (gab + G[a, cs] + G[b, cs])
        for k, v in zip(*np.unique(vals, return_counts=True)):
            d3[int(k)] += int(v)
OUT["1c_n3_distinct_roots_squares_count"] = {str(k): v for k, v in sorted(d3.items())}
print("part1", time.time() - t0, flush=True)

# ------------------------------------------------------------ 2 and 3. triples
def triples_sum_to(x):
    return [t for t in splits3(x) if len(set(t)) == 3]


def tname(t):
    return "+".join(sorted(kind_of_root(i) for i in t))


def is_matter(i):
    return ROWS[i]["g"] == "matter"


def triple_report(vectors, label):
    allc = 0
    bygroup = Counter()
    matter = Counter()
    mdet = {}
    for x in vectors:
        trs = triples_sum_to(x)
        cl = colw(x) == (0, 0)
        ch = Q(x) == 0
        for t in trs:
            allc += 1
            g = tuple(sorted(ROWS[i]["g"] for i in t))
            bygroup[g] += 1
            if all(is_matter(i) for i in t):
                kd = tuple(sorted(kind_of_root(i) for i in t))
                sk = None
                if x in RS:
                    sk = kind_of_root(RI[x]) + "@" + cpl(RI[x])
                cps = tuple(sorted(cpl(i) for i in t))
                key = (kd, sk)
                d = matter.setdefault(key, {"count": 0, "colourless": 0, "charge0": 0, "both": 0, "copy_patterns": Counter(),
                                              "colour_words": Counter()})
                d["count"] += 1
                d["colourless"] += cl
                d["charge0"] += ch
                d["both"] += cl and ch
                d["copy_patterns"][cps] += 1
                d["colour_words"][tuple(sorted(str(ROWS[i]["col"]) for i in t))] += 1
    return allc, bygroup, matter


def jmatter(matter, top=None):
    out = []
    for (kd, sk), d in sorted(matter.items(), key=lambda kv: (-kv[1]["count"], str(kv[0]))):
        out.append({"kinds": "+".join(kd), "sum": sk, "count": d["count"], "colourless": d["colourless"],
                    "charge_0": d["charge0"], "colourless_and_charge_0": d["both"],
                    "copy_patterns_top": [[list(k), v] for k, v in d["copy_patterns"].most_common(6)],
                    "n_copy_patterns": len(d["copy_patterns"]),
                    "colour_words_top": [[list(k), v] for k, v in d["colour_words"].most_common(4)]})
    return out


# n=3 with a single root as sum (share product 2/9)
allc, bg, mat = triple_report(R, "root")
OUT["2_triples_adding_to_a_root"] = {
    "distinct_triples": allc,
    "by_groups": [[list(k), v] for k, v in bg.most_common()],
    "matter_triples": jmatter(mat),
    "matter_total": sum(d["count"] for d in mat.values()),
    "matter_colourless": sum(d["colourless"] for d in mat.values()),
    "matter_charge0": sum(d["charge0"] for d in mat.values()),
    "matter_both": sum(d["both"] for d in mat.values()),
}
# repeats: (a, a, -a): roots with a repeat
rep = 0
for a in range(240):
    for b in range(240):
        x = add(R[a], R[a], R[b])
        if x in RS and a != b:
            rep += 1
OUT["2_triples_adding_to_a_root"]["with_a_repeated_root_(ordered a,a,b)"] = rep
print("part2", time.time() - t0, flush=True)

# the colour-triples of quarks: one root of each colour, flavour u or d, any copy
COLS = ["first colour", "second colour", "third colour"]


def Rq(k, mem, col, kind="sixteen"):
    for i, r in enumerate(ROWS):
        if r["ck"] == kind and r["mem"] == mem and tuple(r["cp"]) == LAB[k] and r["col"] == col:
            return i
    raise KeyError


def Rl(k, mem, kind="sixteen"):
    for i, r in enumerate(ROWS):
        if r["ck"] == kind and r["mem"] == mem and tuple(r["cp"]) == LAB[k]:
            return i
    raise KeyError


QR = {(k, f, c): Rq(k, f, COLS[c]) for k in range(4) for f in "ud" for c in range(3)}
EL = [Rl(k, "e") for k in range(4)]
colour_triples = defaultdict(Counter)
colour_triples_det = defaultdict(list)
for fl in itertools.product("ud", repeat=3):
    for ks in itertools.product(range(4), repeat=3):
        t = tuple(QR[(ks[c], fl[c], c)] for c in range(3))
        x = add(*[R[i] for i in t])
        s = sq(x)
        ncop = len(set(ks))
        fstr = "".join(sorted(fl, reverse=True))
        key = (fstr, "copies:%d" % ncop, "copy4" if 3 in ks else "no copy4")
        colour_triples[key][s] += 1
        if s in (2, 4) and len(colour_triples_det[(fstr, s)]) < 400:
            sumname = rname(RI[x]) if x in RS else "vector sq %d (Q %s)" % (s, Q(x))
            colour_triples_det[(fstr, s)].append((ks, fl, sumname))
CT = {}
for key, c in sorted(colour_triples.items()):
    CT["|".join(key)] = {str(s): {"count": v, "speed_sq": fs(u2(s, 3)), "share_product": fs(sp(s, 3))} for s, v in sorted(c.items())}
OUT["2b_colour_triples_of_quarks"] = CT
# sums to a root: which
det = {}
for (fstr, s), lst in sorted(colour_triples_det.items()):
    if s == 2:
        c = Counter((tuple(ks), "".join(fl), name) for ks, fl, name in lst)
        det["%s sums to a root" % fstr] = {"n": len(lst), "examples": [[list(k[0]), k[1], k[2]] for k in list(c)[:12]],
                                           "sum_kinds": dict(Counter(name.split("[")[0].split("@")[0] + "@" + name.split("@")[-1] for _, _, name in lst))}
OUT["2c_colour_triples_to_a_root"] = det
# confirm CRY-243 case: u,u,d of three different copies
conf = []
for ks in itertools.permutations(range(4), 3):
    for fl in set(itertools.permutations("uud")):
        t = tuple(QR[(ks[c], fl[c], c)] for c in range(3))
        x = add(*[R[i] for i in t])
        conf.append((ks, "".join(fl), sq(x), rname(RI[x]) if x in RS else None))
OUT["2d_uud_three_different_copies"] = {"n": len(conf), "squares": dict(Counter(c[2] for c in conf)),
                                       "sums_that_are_roots": dict(Counter(c[3] for c in conf if c[3]))}

# n=3, square 4
V4 = sorted(k for k in N2 if sq(k) == 4)
allc4, bg4, mat4 = triple_report(V4, "sq4")
OUT["3_triples_adding_to_square_4"] = {
    "vectors": len(V4), "distinct_triples": allc4,
    "by_groups_top": [[list(k), v] for k, v in bg4.most_common(15)],
    "matter_triples_top": jmatter(mat4)[:40],
    "matter_kinds_count": len(mat4),
    "matter_total": sum(d["count"] for d in mat4.values()),
    "matter_colourless": sum(d["colourless"] for d in mat4.values()),
    "matter_charge0": sum(d["charge0"] for d in mat4.values()),
    "matter_both": sum(d["both"] for d in mat4.values()),
}
print("part3", time.time() - t0, flush=True)

# ------------------------------------------------------------ 4. composites
def nucleons(flav, copies):
    """flav 'uud' -> proton-like: odd flavour 'd'. returns list of (roots tuple, copies tuple)"""
    out = []
    for fl in set(itertools.permutations(flav)):
        for ks in itertools.product(copies, repeat=3):
            out.append(tuple(QR[(ks[c], fl[c], c)] for c in range(3)))
    return out


def bit(i):
    if i in EL:
        return 1 << (24 + EL.index(i))
    k = next(x for x, v in QR.items() if v == i)
    return 1 << (k[0] * 6 + (0 if k[1] == "u" else 3) + k[2])


def sig(roots):
    cps = sorted(set(int(cpl(i)) for i in roots))
    return "%d copies%s" % (len(cps), " incl. copy4" if 4 in cps else "")


def vec(roots):
    return np.array(add(*[R[i] for i in roots]), dtype=np.int64)


def sq_np(v):
    return int(v @ C8 @ v)


def tab_by_key(items, n):
    """items: iterable of (roots tuple) -> {key: {square: count}} with speed values"""
    t = defaultdict(Counter)
    for roots in items:
        if len(set(roots)) < len(roots):
            continue
        t[sig(roots)][sq_np(vec(roots))] += 1
    out = {}
    for k, c in sorted(t.items()):
        out[k] = [{"square": s, "count": v, "speed_sq": fs(u2(s, n)), "speed_sq_dec": round(float(u2(s, n)), 5),
                   "share_product": fs(sp(s, n)), "share_dec": round(float(sp(s, n)), 5)} for s, v in sorted(c.items())]
    return out


ALL = (0, 1, 2, 3)
HUB = (0, 1, 2)
COMP = {}
for tag, copies in (("copies 1-4", ALL),):
    P = nucleons("uud", copies)       # roots: u,u,d in all colour orders
    Nn = nucleons("udd", copies)
    COMP["proton-shaped (3 quarks)"] = tab_by_key(P, 3)
    COMP["neutron-shaped (3 quarks)"] = tab_by_key(Nn, 3)
    COMP["proton-shaped + electron (4)"] = tab_by_key([p + (e,) for p in P for e in EL], 4)
    COMP["neutron-shaped + electron (4)"] = tab_by_key([p + (e,) for p in Nn for e in EL], 4)
    COMP["proton-shaped + neutron-shaped (6)"] = tab_by_key([p + q for p in P for q in Nn], 6)
    COMP["proton-shaped + neutron-shaped + electron (7)"] = tab_by_key([p + q + (e,) for p in P for q in Nn for e in EL], 7)
OUT["4_small_composites_by_copies_used"] = COMP
print("part4a", time.time() - t0, flush=True)

# also the same restricted to copies 1-3 (hub side) : by signature already incl 'incl. copy4' split; and a single-copy table
# 12 and 14 roots: pairs of nucleons
def pair_sets(lst):
    out = {}
    for a, b in itertools.combinations(range(len(lst)), 2):
        ra, rb = lst[a], lst[b]
        if set(ra) & set(rb):
            continue
        roots = ra + rb
        out[(roots)] = None
    return list(out)


def side_arrays(sets, extra=None):
    """sets: list of root tuples; returns vec (m,8), mask (m,), count after dedup of (vec,mask)"""
    d = Counter()
    for roots in sets:
        m = 0
        for i in roots:
            m |= bit(i)
        v = tuple(int(a) for a in vec(roots))
        d[(v, m)] += 1
    ks = list(d)
    V = np.array([k[0] for k in ks], dtype=np.int64)
    M = np.array([k[1] for k in ks], dtype=np.int64)
    W = np.array([d[k] for k in ks], dtype=np.int64)
    return V, M, W


def combine(A, B, chunk=300):
    VA, MA, WA = A
    VB, MB, WB = B
    nA = np.einsum("ij,jk,ik->i", VA, C8, VA)
    nB = np.einsum("ij,jk,ik->i", VB, C8, VB)
    LC = VA @ C8
    res = Counter()
    for s in range(0, len(VA), chunk):
        sl = slice(s, s + chunk)
        cross = LC[sl] @ VB.T
        sqs = nA[sl][:, None] + nB[None, :] + 2 * cross
        ok = (MA[sl][:, None] & MB[None, :]) == 0
        w = WA[sl][:, None] * WB[None, :]
        w = np.where(ok, w, 0)
        vals = sqs.ravel()
        ws = w.ravel()
        nz = ws > 0
        u, inv = np.unique(vals[nz], return_inverse=True)
        cnt = np.bincount(inv, weights=ws[nz]).astype(np.int64)
        for a, b in zip(u, cnt):
            res[int(a)] += int(b)
    return res


def pure_pairs(lst):
    out = []
    for a, b in itertools.combinations(lst, 2):
        if not (set(a) & set(b)):
            out.append(a + b)
    return out


big = {}
for tag, copies in (("nucleon in one copy each? NO: colour roots mixed over copies 1-3", HUB), ("colour roots mixed over copies 1-4", ALL)):
    P = nucleons("uud", copies)
    Nn = nucleons("udd", copies)
    PP = pure_pairs(P)
    NN = pure_pairs(Nn)
    A_pp = side_arrays(PP)
    B_nn = side_arrays(NN)
    big[tag + " : two protons + two neutrons (12)"] = combine(A_pp, B_nn)
    EP = [x for x in itertools.combinations(EL, 2) if all(int(cpl(e)) - 1 in copies for e in x)]
    A_ppe = side_arrays([pp + e for pp in PP for e in EP])
    big[tag + " : two protons + two neutrons + two electrons (14)"] = combine(A_ppe, B_nn)
    print("  big", tag, len(PP), len(NN), len(A_pp[0]), len(A_ppe[0]), time.time() - t0, flush=True)

# nucleon pure: each triple in one copy
for tag, copies in (("each nucleon in one copy, copies 1-3", HUB), ("each nucleon in one copy, copies 1-4", ALL)):
    P = [nucleons("uud", (k,)) for k in copies]
    Nn = [nucleons("udd", (k,)) for k in copies]
    P = [p for l in P for p in l]
    Nn = [p for l in Nn for p in l]
    PP = pure_pairs(P)
    NN = pure_pairs(Nn)
    big[tag + " : two protons + two neutrons (12)"] = combine(side_arrays(PP), side_arrays(NN))
    EP = [x for x in itertools.combinations(EL, 2) if all(int(cpl(e)) - 1 in copies for e in x)]
    big[tag + " : two protons + two neutrons + two electrons (14)"] = combine(side_arrays([pp + e for pp in PP for e in EP]), side_arrays(NN))


def jbig(c, n):
    return [{"square": s, "count": v, "speed_sq": fs(u2(s, n)), "speed_sq_dec": round(float(u2(s, n)), 5),
             "share_product": fs(sp(s, n)), "share_dec": round(float(sp(s, n)), 5)} for s, v in sorted(c.items())]


OUT["4b_two_and_two"] = {k: {"n": (12 if "(12)" in k else 14), "total": sum(c.values()), "values": jbig(c, 12 if "(12)" in k else 14)} for k, c in big.items()}
print("part4b", time.time() - t0, flush=True)

# ------------------------------------------------------------ 5. unit mixes and the limit
def unit_vecs(k):
    U = vec([QR[(k, "u", c)] for c in range(3)])
    D = vec([QR[(k, "d", c)] for c in range(3)])
    E = vec([EL[k]])
    return U, D, E


UV = {}
for k in range(4):
    UV["U%d" % (k + 1)], UV["D%d" % (k + 1)], UV["E%d" % (k + 1)] = unit_vecs(k)
names = list(UV)
Gm = [[int(UV[a] @ C8 @ UV[b]) for b in names] for a in names]
LIM = {"kinds": names, "kind_sum_vectors_note": "U_k = sum of the 3 colours of up in copy k (3 roots), D_k likewise for down, E_k = the electron of copy k (1 root); charge 2, -1, -1; colourless as sets",
       "gram": Gm}
LIM["quadratic_form"] = ("|S|^2 = sum_ab a_a a_b Gram[a][b] for a_j units of kind j; N = 3 sum aU + 3 sum aD + sum aE roots; "
                         "speed_sq = |S|^2/(2 N^2); an equal-number mix scales as a: |S|^2 ~ N^2, speed_sq constant")
sets = {"copy %d" % (k + 1): [k] for k in range(4)}
sets["copies 1-3"] = [0, 1, 2]
sets["copies 1-4"] = [0, 1, 2, 3]


def mixform(copies, a):
    idx = {}
    S = np.zeros(8, dtype=np.int64)
    N = 0
    for j, k in enumerate(copies):
        aU, aD, aE = a[3 * j], a[3 * j + 1], a[3 * j + 2]
        U, D, E = unit_vecs(k)
        S = S + aU * U + aD * D + aE * E
        N += 3 * aU + 3 * aD + aE
    return sq_np(S), N


EQ = {}
for nm, cps in sets.items():
    s, N = mixform(cps, [1] * (3 * len(cps)))
    EQ[nm] = {"roots_per_unit": N, "square": s, "speed_sq": fs(u2(s, N)), "speed_sq_dec": round(float(u2(s, N)), 6), "share_product": fs(sp(s, N)),
              "charge_of_unit": str(sum(Q(R[QR[(k, "u", c)]]) + Q(R[QR[(k, "d", c)]]) for k in cps for c in range(3)) + sum(Q(R[EL[k]]) for k in cps))}
LIM["equal_unit_one_of_each_root"] = EQ
# scan of charge-nought mixes
SC = {}
for nm, cps in sets.items():
    m = len(cps)
    rng = 4 if m == 1 else (3 if m == 2 else 3)
    vals = Counter()
    hits19 = []
    hits29 = []
    best = []
    for a in itertools.product(range(rng + (1 if m == 1 else 0)), repeat=3 * m):
        if not any(a):
            continue
        chg = sum(2 * a[3 * j] - a[3 * j + 1] - a[3 * j + 2] for j in range(m))
        if chg != 0:
            continue
        s, N = mixform(cps, list(a))
        v = u2(s, N)
        vals[v] += 1
        if v == F(1, 9) and len(hits19) < 6:
            hits19.append((a, N))
        if v == F(2, 9) and len(hits29) < 6:
            hits29.append((a, N))
    top = sorted(vals.items())
    SC[nm] = {"mixes_scanned_charge_0": sum(vals.values()), "distinct_speed_sq_values": len(vals),
              "min": fs(top[0][0]), "max": fs(top[-1][0]),
              "speed_sq_1/9_count": vals.get(F(1, 9), 0), "speed_sq_2/9_count": vals.get(F(2, 9), 0),
              "examples_1/9": [[list(a), N] for a, N in hits19], "examples_2/9": [[list(a), N] for a, N in hits29],
              "nearest_to_1/9": [fs(v) for v, _ in sorted(vals.items(), key=lambda kv: abs(kv[0] - F(1, 9)))[:4]],
              "nearest_to_2/9": [fs(v) for v, _ in sorted(vals.items(), key=lambda kv: abs(kv[0] - F(2, 9)))[:4]]}
LIM["scan_charge_nought_mixes_(a_U,a_D,a_E per copy, small counts)"] = SC
OUT["5_limit"] = LIM

# random draw convergence (equal weights over the unit set's roots) : mean root square
def mean_sq(copies):
    roots = []
    for k in copies:
        roots += [QR[(k, f, c)] for f in "ud" for c in range(3)] + [EL[k]]
    S = vec(roots)
    return sq_np(S), len(roots)
OUT["5b_mean_root_of_equal_draw"] = {nm: {"sum_square": mean_sq(c)[0], "roots": mean_sq(c)[1],
                                         "limit_speed_sq_(mean^2/2)": fs(F(mean_sq(c)[0], 2 * mean_sq(c)[1] ** 2))} for nm, c in sets.items()}
json.dump(OUT, open("<local-path>", "w"), indent=1, default=str)
print("done", time.time() - t0)

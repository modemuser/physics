"""run 1947: the W on the counted side; decay as a closed triple; own time against lifetime.
Exact (integers and Fractions). Machine side: E8, the tick W (standard order), tick's-frame labels. Writes out.txt, results.json here."""
import sys
sys.dont_write_bytecode = True
import os, json
from collections import Counter, defaultdict
from fractions import Fraction as Fr
from itertools import combinations
HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, os.path.dirname(os.path.dirname(HERE)))
import numpy as np
from physics import e8, tick, labels, frame

OUT = open(os.path.join(HERE, "out.txt"), "w")
RES = {}
def pr(*a):
    s = " ".join(str(x) for x in a)
    print(s); OUT.write(s + "\n")

ROOTS, INDEX = e8.ROOTS, e8.INDEX
W = tick.tick_matrix()
add = lambda a, b: tuple(x + y for x, y in zip(a, b))
sub = lambda a, b: tuple(x - y for x, y in zip(a, b))
neg = e8.neg
LAB = {r: labels.tick_frame_label(r) for r in ROOTS}
BITS = {r: tick.bits(r) for r in ROOTS}
CNT = {r: tick.counts(r) for r in ROOTS}
kind = lambda r: LAB[r].kind
def gen(r):
    g = LAB[r].generation
    return None if g is None else tuple(g)
def orbit(r):
    o, x = [r], e8.act(W, r)
    while x != r:
        o.append(x); x = e8.act(W, x)
    return o
ORB = {r: len(orbit(r)) for r in ROOTS}
def pairs_of(r):
    out = []
    for a in ROOTS:
        b = sub(r, a)
        if b in INDEX and a < b:
            out.append((a, b))
    return out
def parts(g):
    """steady part and the squared sizes (mean square over the day) of the ripples of period 2, 3, 5; exact."""
    n = len(g); mean = Fr(sum(g), n); res = {}
    for p in (2, 3, 5):
        dev = [Fr(sum(g[t] for t in range(n) if t % p == r), n // p) - mean for r in range(p)]
        res[p] = sum(d * d for d in dev) / p
    tot = Fr(sum(x * x for x in g), n)
    return mean, res, tot

# ------------------------------------------------------------------ 1. the W roots
pr("=== 1. the two W roots")
kinds = Counter(kind(r) for r in ROOTS); pr("kinds (tick's frame):", dict(kinds))
WR = [r for r in ROOTS if kind(r) == "W"]
u2 = (1, 2, 2, 3, 2, 2, 1, 1)
P15 = np.linalg.matrix_power(W, 15)
pr("W roots:", WR, "| equal to +-u2:", sorted(WR) == sorted([u2, neg(u2)]))
pr("W^15 == reflection in u2:", bool((P15 == e8.reflection(u2)).all()))
minus_one = [r for r in ROOTS if e8.act(W, r) == neg(r)]
pr("roots with W a = -a:", minus_one)
RES["W_roots"] = WR
for w in WR:
    g = BITS[w]; lev = [tick.level_after(w, t) for t in range(31)]; slev = [tick.stack_level_after(w, t) for t in range(31)]
    mean, rp, tot = parts(g)
    pr(" root", w, "label", LAB[w].kind, "T3", LAB[w].T3, "Y", LAB[w].Y, "charge", LAB[w].charge, "colour", LAB[w].colour, "place label", gen(w))
    pr("  bits:", "".join("+" if x == 1 else "-" if x == -1 else str(x) for x in g), "| counts (E,Q):", CNT[w], "| day sum:", tick.day_sum(w))
    pr("  level path (paper's):", sorted(set(lev)), "values; stack level:", sorted(set(slev)), "| ring length:", ORB[w])
    pr("  steady part", mean, "| mean square of ripple of 2, 3, 5:", rp[2], rp[3], rp[5], "| mean square of bits", tot)
    pr("  <w,theta> =", e8.inner(w, e8.THETA), "| <w,b> =", e8.inner(w, tick.day_vector()), "| p_k = <w,a_k>:", e8.labels_p(w))
    fr = frame.frame(w); C4 = tick.turn_of_four()
    pr("  turn of four fixes it:", e8.act(C4, w) == w, "| frame of four:", tuple(int(x) for x in fr), "| turn of three fixes it:", e8.act(tick.turn_of_three(), w) == w)
# light's properties: which roots have a dot on every tick; f = 0
pr("roots with a dot on every tick:", [r for r in ROOTS if CNT[r][0] == 0])
pr("roots with f = 0:", sum(1 for r in ROOTS if tick.day_sum(r) == 0), "by kind", dict(Counter(kind(r) for r in ROOTS if tick.day_sum(r) == 0)))
pr("pure tones (only one ripple, no steady part): by kind:",
   dict(Counter((kind(r), tuple(p for p in (2, 3, 5) if parts(BITS[r])[1][p] != 0)) for r in ROOTS if tick.day_sum(r) == 0)))

# ------------------------------------------------------------------ 2. decay channels
pr("\n=== 2. each W root as a sum of two roots")
def desc(r):
    L = LAB[r]
    return f"{L.kind}[T3 {L.T3}, Y {L.Y}, q {L.charge}, col {L.colour}, place {gen(r)}, (E,Q) {CNT[r]}, ring {ORB[r]}]"
chan_summary = {}
for w in WR:
    ps = pairs_of(w)
    pr(" W root", w, "charge", LAB[w].charge, ": unordered pairs:", len(ps))
    tally = Counter(tuple(sorted((kind(a), kind(b)))) for a, b in ps)
    pr("  by kinds:", dict(tally))
    ok = all(LAB[a].charge + LAB[b].charge == LAB[w].charge and LAB[a].Y + LAB[b].Y == 0 and LAB[a].T3 + LAB[b].T3 == LAB[w].T3 for a, b in ps)
    pr("  charge, hypercharge, T3 balance in every pair:", ok, "| <a,w> values:", dict(Counter((e8.inner(a, w), e8.inner(b, w)) for a, b in ps)))
    for a, b in sorted(ps, key=lambda p: tuple(sorted((kind(p[0]), kind(p[1]))))):
        pr("   ", desc(a), "+", desc(b))
    chan_summary[str(w)] = {str(k): v for k, v in tally.items()}
RES["channels"] = chan_summary
# places: restrict to k of the five places
w = [r for r in WR if LAB[r].charge == 1][0]
ps = pairs_of(w)
def places_of(r):
    g = gen(r)
    if g is None: return frozenset()
    if g[0] == "1": return frozenset([g[1]])
    if g[0] == "2": return frozenset(g[1])
    return frozenset([g[1], g[2]])
pr(" place labels of the products by kind:", dict(Counter((kind(a), gen(a)[0] if gen(a) else None) for a, b in ps for a in (a, b))))
pr(" same place label on both products (a and b carry opposite labels of one place or pair):",
   all(places_of(a) == places_of(b) for a, b in ps))
RES["restricted"] = {}
for k in (1, 2, 3, 4, 5):
    rows = set()
    for S in combinations(range(5), k):
        S = frozenset(S); c = Counter()
        for a, b in ps:
            kk = tuple(sorted((kind(a), kind(b))))
            if kk == ("X", "X"): c["X"] += 1
            elif places_of(a) <= S: c["lepton" if "L" in kk[0] else "quark"] += 1
        rows.add((c["lepton"], c["quark"], c["X"]))
    pr(f" on {k} of the five places: (lepton, quark, X) channels:", sorted(rows))
    RES["restricted"][k] = sorted(rows)
pr(" shares if all channels are alike (GUIDE against measured: each lepton 10.86(9) %, hadrons 67.41(27) %):")
for name, (nl, nq, nx) in [("five places, with X", (10, 15, 3)), ("five places, no X", (10, 15, 0)), ("four places, no X", (6, 12, 0)),
                           ("three places, no X", (3, 9, 0)), ("three places, one quark place closed (top), no X", (3, 6, 0))]:
    T = nl + nq + nx
    pr(f"   {name}: {nl} lepton + {nq} quark + {nx} X = {T}: each lepton {Fr(1, T)} = {100/T:.2f} %, leptons {100*nl/T:.1f} %, quarks {100*nq/T:.1f} %")

# ------------------------------------------------------------------ 3. timing
pr("\n=== 3. timing of a decay: who carries the W's dot")
def timing(a, b):
    ga, gb = BITS[a], BITS[b]
    c = Counter()
    for x, y in zip(ga, gb):
        c["a only" if x and not y else "b only" if y and not x else "both" if x and y else "neither"] += 1
    return (c["a only"], c["b only"], c["both"], c["neither"])
tt = defaultdict(Counter); vals = defaultdict(Counter)
for w_ in WR:
    for a, b in pairs_of(w_):
        kk = tuple(sorted((kind(a), kind(b))))
        tt[kk][timing(a, b)] += 1
        for x, y in zip(BITS[a], BITS[b]): vals[kk][(x, y)] += 1
for kk in tt:
    pr(" ", kk, "(a only, b only, both, neither):", dict(tt[kk]), "| (g_a, g_b) values over all ticks:", dict(vals[kk]))
RES["timing"] = {str(k): {str(t): n for t, n in v.items()} for k, v in tt.items()}
sym = lambda g: "".join("+" if x == 1 else "-" if x == -1 else "." if x == 0 else ("2" if x == 2 else "=") for x in g)
shown = set()
for a, b in ps:
    kk = tuple(sorted((kind(a), kind(b))))
    if kk in shown: continue
    shown.add(kk)
    pr("  example", kk); pr("    w:", sym(BITS[w])); pr("    a:", sym(BITS[a]), kind(a)); pr("    b:", sym(BITS[b]), kind(b))
    runs = []; cur = None; n = 0
    for x, y in zip(BITS[a], BITS[b]):
        who = "a" if x and not y else "b" if y and not x else "ab"
        if who == cur: n += 1
        else:
            if cur: runs.append((cur, n))
            cur, n = who, 1
    runs.append((cur, n)); pr("    runs of who carries the dot:", runs)
# hand-overs: number of ticks at which the carrier changes, per channel kind
ho = defaultdict(Counter)
for w_ in WR:
    for a, b in pairs_of(w_):
        kk = tuple(sorted((kind(a), kind(b))))
        car = ["a" if x and not y else "b" if y and not x else "ab" for x, y in zip(BITS[a], BITS[b])]
        ho[kk][sum(1 for t in range(30) if car[t] != car[(t + 1) % 30])] += 1
pr(" hand-overs of the dot per day (carrier changes, cyclic):", {k: dict(v) for k, v in ho.items()})
RES["handovers"] = {str(k): dict(v) for k, v in ho.items()}
# the same triple read as a doublet: a and a' = a - w
comp = Counter()
for a in ROOTS:
    if e8.inner(a, w) == 1:
        a2 = sub(a, w)
        comp[(kind(a), kind(a2), all((x != 0) != (y != 0) for x, y in zip(BITS[a], BITS[a2])))] += 1
pr(" doublet members a and a - w (56 pairs): (kind, kind, dots on complementary ticks):", dict(comp))

# ------------------------------------------------------------------ 4. other unstable and stable things
pr("\n=== 4. other vertices; stability; baryon and lepton number")
n28 = Counter(len(pairs_of(r)) for r in ROOTS); pr(" number of ways a root is a sum of two roots, over all 240:", dict(n28))
bykind = defaultdict(Counter)
for r in ROOTS:
    for a, b in pairs_of(r):
        bykind[kind(r)][tuple(sorted((kind(a), kind(b))))] += 1
nk = Counter(kind(r) for r in ROOTS)
for k in sorted(bykind):
    pr(f"  {k} ({nk[k]} roots): pairs per root by kinds:", {kk: Fr(v, nk[k]) for kk, v in sorted(bykind[k].items())})
RES["pairs_by_kind"] = {k: {str(kk): str(Fr(v, nk[k])) for kk, v in c.items()} for k, c in bykind.items()}
# three-body: a = b + c + d
def triples_of(r):
    out = Counter(); n = 0
    for i, b in enumerate(ROOTS):
        rb = sub(r, b)
        for c in ROOTS[i + 1:]:
            d = sub(rb, c)
            if d in INDEX and d > c:
                n += 1; out[tuple(sorted((kind(b), kind(c), kind(d))))] += 1
    return n, out
Lm = [r for r in ROOTS if kind(r) == "L" and LAB[r].T3 == Fr(-1, 2)]
mu = Lm[0]; n3, t3 = triples_of(mu)
pr(" charged lepton (L, T3 -1/2)", mu, "place", gen(mu), ": ways as a sum of three roots:", n3)
pr("   by kinds (top 12):", t3.most_common(12))
lll = [(b, c, d) for i, b in enumerate(ROOTS) for c in ROOTS[i + 1:] for d in [sub(sub(mu, b), c)] if d in INDEX and d > c
       and all(kind(x) in ("L", "Lbar") for x in (b, c, d))]
pr("   three leptons (the muon-decay shape: charged lepton = neutrino + lepton + antilepton):", len(lll))
shape = Counter()
for t in lll:
    same = [x for x in t if kind(x) == "L" and gen(x) == gen(mu)]
    shape[(tuple(sorted(str(LAB[x].charge) for x in t)), len(same))] += 1
pr("   (charges, number of products L on the parent's own place):", dict(shape))
nu = sub(mu, [r for r in WR if LAB[r].charge == -1][0])
pr("   mu = nu + W-: nu =", nu, desc(nu) if nu in INDEX else "NOT A ROOT")
dq = [r for r in ROOTS if kind(r) == "Q" and LAB[r].T3 == Fr(-1, 2)][0]
uq = sub(dq, [r for r in WR if LAB[r].charge == -1][0])
pr(" d (Q, T3 -1/2):", desc(dq), "= u + W-: u =", desc(uq) if uq in INDEX else "NOT A ROOT")
n3q, t3q = triples_of(dq)
pr("   d as a sum of three roots:", n3q, "| with (L, Lbar, Q) (u e nubar shape):", t3q[("L", "Lbar", "Q")])
n3s = Counter(triples_of(r)[0] for r in [WR[0], mu, dq, [r for r in ROOTS if kind(r) == "e^c"][0], [r for r in ROOTS if kind(r) == "gluon"][0]])
pr(" ways as a sum of three roots for a W, an L, a Q, an e^c, a gluon:", dict(n3s))

# baryon and lepton number as a fixed vector
C = e8.CARTAN
Bn = {"Q": Fr(1, 3), "u^c": Fr(-1, 3), "d^c": Fr(-1, 3), "L": 0, "e^c": 0, "Qbar": Fr(-1, 3), "ubar(u)": Fr(1, 3), "dbar": Fr(1, 3), "Lbar": 0, "ebar": 0}
Ln = {"Q": 0, "u^c": 0, "d^c": 0, "L": 1, "e^c": -1, "Qbar": 0, "ubar(u)": 0, "dbar": 0, "Lbar": -1, "ebar": 1}
def rank(rows):
    M = [list(map(Fr, r)) for r in rows]; rk = 0
    ncol = len(M[0]) if M else 0
    for c in range(ncol):
        p = next((i for i in range(rk, len(M)) if M[i][c] != 0), None)
        if p is None: continue
        M[rk], M[p] = M[p], M[rk]
        for i in range(len(M)):
            if i != rk and M[i][c] != 0:
                f = M[i][c] / M[rk][c]; M[i] = [x - f * y for x, y in zip(M[i], M[rk])]
        rk += 1
    return rk
def solvable(rs, target):
    G = [[int(x) for x in (np.array(r) @ C)] for r in rs]
    return rank(G), rank([g + [target(r)] for g, r in zip(G, rs)])
matter = [r for r in ROOTS if kind(r) in Bn]
pr(" matter roots (five kinds and conjugates):", len(matter), dict(Counter(kind(r) for r in matter)))
tests = {"B": lambda r: Bn[kind(r)], "L": lambda r: Ln[kind(r)], "B-L": lambda r: Bn[kind(r)] - Ln[kind(r)],
         "B+L": lambda r: Bn[kind(r)] + Ln[kind(r)], "Y (control)": lambda r: LAB[r].Y}
RES["numbers"] = {}
for k in (5, 4, 3, 2, 1):
    for name, tg in tests.items():
        verd = Counter()
        for S in combinations(range(5), k):
            S = frozenset(S); rs = [r for r in matter if places_of(r) <= S]
            r1, r2 = solvable(rs, tg); verd[(len(rs), r1, "a vector exists" if r1 == r2 else "no vector")] += 1
        pr(f"  {name} on {k} places (tens on the places, five-bars on pairs of them): (roots, rank, verdict) x subsets:", dict(verd))
        RES["numbers"][f"{name}|{k}"] = {str(a): b for a, b in verd.items()}
# other placement of the five-bars for three generations: any three of the ten pairs with any three places
best = Counter()
for S in combinations(range(5), 3):
    tens = [r for r in matter if kind(r) in ("Q", "u^c", "e^c", "Qbar", "ubar(u)", "ebar") and places_of(r) <= frozenset(S)]
    for PP in combinations(list(combinations(range(5), 2)), 3):
        fb = [r for r in matter if kind(r) in ("L", "d^c", "Lbar", "dbar") and tuple(sorted(places_of(r))) in PP]
        r1, r2 = solvable(tens + fb, tests["B-L"])
        best["a vector exists" if r1 == r2 else "no vector"] += 1
pr("  B-L with three tens on three places and three five-bars on ANY three pairs (1200 placements):", dict(best))
RES["B-L any placement"] = dict(best)
# invariance: vectors fixed by the tick
ev = np.linalg.matrix_rank(W - np.eye(8, dtype=np.int64))
pr("  vectors fixed by the tick: dimension", 8 - ev, "(the day vector: hypercharge)")
# which closed triples break B or L (X, W, gluons, singlets given 0)
tri = set()
for r in ROOTS:
    for a, b in pairs_of(r):
        tri.add(tuple(sorted((neg(r), a, b))))
pr("  closed triples (a + b + c = 0):", len(tri))
Bv = lambda r: Bn.get(kind(r), 0); Lv = lambda r: Ln.get(kind(r), 0)
viol = Counter()
for t in tri:
    ks = tuple(sorted(kind(x) for x in t))
    allm = all(kind(x) in Bn for x in t)
    b_, l_ = sum(Bv(x) for x in t), sum(Lv(x) for x in t)
    viol[("three matter" if allm else "with X" if "X" in ks else "with singlet" if "nu^c/singlet" in ks else "gauge + matter or gauge",
          "B kept" if b_ == 0 else "B broken", "L kept" if l_ == 0 else "L broken", "B-L kept" if b_ == l_ else "B-L broken")] += 1
for k_, v in sorted(viol.items()): pr("    ", k_, v)
RES["triples_BL"] = {str(k_): v for k_, v in viol.items()}
tm = Counter(tuple(sorted(kind(x) for x in t)) for t in tri if all(kind(x) in Bn for x in t))
pr("  three-matter triples by kinds:", dict(tm))

# ------------------------------------------------------------------ 5. candidates for a lifetime
pr("\n=== 5. candidates for a lifetime, per kind")
def release(r):
    """smallest t such that for some pair (a, b) with a + b = r both a and b have had an empty tick in ticks 0..t; and the mean over pairs."""
    ts = []
    for a, b in pairs_of(r):
        fa = next(t for t in range(30) if BITS[a][t] == 0) if 0 in BITS[a] else None
        fb = next(t for t in range(30) if BITS[b][t] == 0) if 0 in BITS[b] else None
        ts.append(None if fa is None or fb is None else max(fa, fb))
    good = [t for t in ts if t is not None]
    return min(good), Fr(sum(good), len(good)), len(ts) - len(good)
def ret_opp(r):
    x = r
    for t in range(1, 31):
        x = e8.act(W, x)
        if x == neg(r): return t
    return None
def apart(r):
    c = Counter()
    for a, b in pairs_of(r):
        ta = timing(a, b); c["apart"] += ta[0] + ta[1]; c["both"] += ta[2]; c["neither"] += ta[3]
    n = 28 * 30
    return Fr(c["apart"], n), Fr(c["both"], n), Fr(c["neither"], n)
rows = defaultdict(lambda: defaultdict(set))
for r in ROOTS:
    k = kind(r); rel = release(r)
    rows[k]["ring"].add(ORB[r]); rows[k]["empty"].add(CNT[r][0]); rows[k]["release_min"].add(rel[0]); rows[k]["release_mean"].add(rel[1])
    rows[k]["norelease"].add(rel[2]); rows[k]["ret"].add(ret_opp(r)); rows[k]["apart"].add(apart(r))
order = ["W", "gluon", "e^c", "ebar", "X", "L", "Lbar", "u^c", "ubar(u)", "d^c", "dbar", "Q", "Qbar", "nu^c/singlet"]
pr(" kind | (a) ring length | (b) empty ticks a day | (c) release tick: min over channels; mean over channels (range over roots of the kind) | (d) return to the opposite | shares over the 28 channels x 30 ticks (apart, both, neither)")
RES["lifetime_candidates"] = {}
for k in order:
    v = rows[k]
    rm = sorted(v["release_mean"])
    pr(f"  {k:13s} | {sorted(v['ring'])} | {sorted(v['empty'])} | min {sorted(v['release_min'])}; mean {float(rm[0]):.3f} to {float(rm[-1]):.3f}; channels with a product that never rests: {sorted(v['norelease'])} | {sorted(v['ret'], key=str)} | {sorted(set(tuple(str(x) for x in a) for a in v['apart']))}")
    RES["lifetime_candidates"][k] = dict(ring=sorted(v["ring"]), empty=sorted(v["empty"]), release_min=sorted(v["release_min"]),
                                         release_mean=[str(rm[0]), str(rm[-1])], ret=sorted(v["ret"], key=str),
                                         apart=sorted(set(tuple(str(x) for x in a) for a in v["apart"])))
# do places (generations) of one kind differ in any candidate?
for k in ("e^c", "L", "Q"):
    d = defaultdict(set)
    for r in ROOTS:
        if kind(r) == k:
            d[gen(r)].add((ORB[r], CNT[r], release(r)[0], str(release(r)[1]), ret_opp(r)))
    pr(f"  {k}: candidates by place label:", {str(g): sorted(v) for g, v in sorted(d.items(), key=str)})

# ------------------------------------------------------------------ 6. the W as a body and as a pair
pr("\n=== 6. the W as a body of four frames, and as a pair")
w = WR[0]; C4 = tick.turn_of_four(); x = w; dots = 0
for i in range(4):
    dots += sum(1 for g in BITS[x] if g); x = e8.act(C4, x)
pr(" four frames of a W root under the turn of four: dots in 120 ticks:", dots, "-> alpha =", Fr(120 - dots, 120), "| frame", tuple(int(v) for v in frame.frame(w)), frame.kind_of_frame(frame.frame(w)))
s = [a + b for a, b in zip(BITS[WR[0]], BITS[WR[1]])]
pr(" pair W+ W- (sum zero): summed bits:", set(s), "-> every tick empty: alpha = 1; as two records: dots on the same ticks, opposite signs")
# a W with ONE doublet member: w + a for <a,w> = -1 is the other member: counts
c = Counter()
for a in ROOTS:
    if e8.inner(a, w) == -1:
        c[(kind(a), CNT[a], kind(add(a, w)), CNT[add(a, w)])] += 1
pr(" W taken in by a doublet member (a -> a + w): (kind, counts) -> (kind, counts):", dict(c))
# pooled own time of the two products of a decay
pool = Counter()
for a, b in pairs_of(w):
    pool[(tuple(sorted((kind(a), kind(b)))), CNT[a][0] + CNT[b][0])] += 1
pr(" empty ticks of the two products together (of 60):", dict(pool))
# first tick with a product at rest: always tick 0 or 1?
first = Counter()
for w_ in WR:
    for a, b in pairs_of(w_):
        fa = next(t for t in range(30) if BITS[a][t] == 0); fb = next(t for t in range(30) if BITS[b][t] == 0)
        first[(tuple(sorted((kind(a), kind(b)))), min(fa, fb), max(fa, fb))] += 1
pr(" first empty tick of the earlier and the later product, per channel:", dict(first))
RES["W_release"] = {str(k): v for k, v in first.items()}
json.dump(RES, open(os.path.join(HERE, "results.json"), "w"), indent=1, default=str)
OUT.close()

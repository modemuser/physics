"""run 1366: a pointer walk (rotor) on the closed net of the four. Whole numbers only; fixed seeds for random orders.
Run from repo root: .venv/bin/python sims/run1366/run.py"""
import sys, json, itertools, random
from collections import Counter, deque
sys.path.insert(0, '.')
from tower import e8, stack
R = e8.ROOTS; IX = e8.INDEX; pair = e8.pair; add = e8.add; sub = e8.sub; neg = e8.neg
F1 = sorted(i for i, v in enumerate(R) if v[0] == 0 and all(v[j] == 0 for j in (5, 6, 7)))
assert len(F1) == 24
P = {h: k for k, h in enumerate(F1)}          # place number 0..23
V = [R[h] for h in F1]
def vid(v): return P[IX[v]]
def halve(v): return tuple(x // 2 for x in v)
def smir(a, v): c = pair(v, a); return tuple(x - c * y for x, y in zip(v, a))
out = {}
# ---- sets of four chi: components of 'orthogonal or opposite'
par = list(range(24))
def fd(x):
    while par[x] != x: par[x] = par[par[x]]; x = par[x]
    return x
for i in range(24):
    for j in range(24):
        if pair(V[i], V[j]) == 0 or V[j] == neg(V[i]): par[fd(i)] = fd(j)
roots_ = sorted({fd(i) for i in range(24)})
SET = [roots_.index(fd(i)) for i in range(24)]
out["sets: sizes"] = sorted(Counter(SET).values())
# ---- orthogonal triples (axes) at each place
def orth(h): return [j for j in range(24) if pair(V[h], V[j]) == 0]
def axes_of(h):
    o = orth(h); assert len(o) == 6
    I = o[0]; rest = [j for j in o if j != I and V[j] != neg(V[I])]
    J = rest[0]; rest = [j for j in rest if j != J and V[j] != neg(V[J])]
    K = rest[0]
    return (V[I], V[J], V[K])
SIGNS = list(itertools.product((1, -1), repeat=3))
def target(h, frame, s):
    """half of h: (h + s.r)/2 for the frame's three roots"""
    v = V[h]
    for si, r in zip(s, frame): v = add(v, tuple(si * x for x in r))
    return vid(halve(v))
nbrs = {h: sorted(j for j in range(24) if pair(V[h], V[j]) == 1) for h in range(24)}  # halves (pair +1)
ok = True
for h in range(24):
    fr = axes_of(h)
    if sorted(target(h, fr, s) for s in SIGNS) != nbrs[h]: ok = False
    if any(pair(fr[i], fr[j]) != 0 for i in range(3) for j in range(i)): ok = False
out["the 8 halves of h are (h +- rI +- rJ +- rK)/2 for the three orthogonal root pairs, all 24 h"] = ok
EDGE = {(h, t) for h in range(24) for t in nbrs[h]}
out["hops (directed)"] = len(EDGE)
out["in-degree = out-degree = 8"] = all(sum(1 for (a, b) in EDGE if b == t) == 8 for t in range(24))
# ---- gauges: a frame F[h] at every place (an ordered signed triple of roots orthogonal to h)
def gauge(kind):
    F = {}
    base = 0 if kind != 'tree_rev' else 17
    F[base] = axes_of(base)
    if kind == 'anti': F[vid(neg(V[base]))] = tuple(neg(r) for r in F[base])
    q = deque([base]); order = list(range(24)) if kind != 'tree_rev' else list(range(23, -1, -1))
    while q:
        h = q.popleft()
        for t in sorted(nbrs[h], key=lambda t: order.index(t)):
            if t in F: continue
            a = sub(V[t], V[h])      # root meeting h: h + a is t ... a pairs -1 with h
            F[t] = tuple(smir(a, r) for r in F[h])
            if kind == 'anti' and vid(neg(V[t])) not in F: F[vid(neg(V[t]))] = tuple(neg(r) for r in F[t])
            q.append(t)
    assert len(F) == 24
    for h in range(24): assert all(pair(r, V[h]) == 0 for r in F[h])
    return F
GAUGES = {k: gauge(k) for k in ('tree', 'tree_rev', 'anti')}
# ---- holonomy: transition of each hop in a gauge, as a signed permutation of axes
def transport(F, h, t):
    a = sub(V[t], V[h]); img = [smir(a, r) for r in F[h]]
    res = []
    for r in img:
        for j in range(3):
            for e in (1, -1):
                if r == tuple(e * x for x in F[t][j]): res.append((j, e))
    assert len(res) == 3
    return tuple(res)   # axis i goes to axis res[i][0] with sign res[i][1]
def compose(g1, g2):    # first g1 then g2
    return tuple((g2[j][0], e * g2[j][1]) for (j, e) in g1)
IDG = ((0, 1), (1, 1), (2, 1))
hol = {}
for gname, F in GAUGES.items():
    T = {(h, t): transport(F, h, t) for (h, t) in EDGE}
    nid = sum(1 for g in T.values() if g == IDG)
    # holonomy group at base place 0: closure of (place, element) orbit
    seen = {(0, IDG)}; q = deque(seen)
    while q:
        h, g = q.popleft()
        for t in nbrs[h]:
            s = (t, compose(g, T[(h, t)]))
            if s not in seen: seen.add(s); q.append(s)
    grp = {g for (h, g) in seen if h == 0}
    perm = {tuple(j for (j, e) in g) for g in grp}
    hol[gname] = {"hops with identity transport": nid, "of": len(EDGE), "holonomy group size at place 0": len(grp),
                  "permutation parts (axis perms) present": len(perm), "sign-only elements (perm = id)": sum(1 for g in grp if tuple(j for j, e in g) == (0, 1, 2)),
                  "holonomy group is all 48 signed permutations": len(grp) == 48}
    GAUGES[gname] = (F, T)
out["holonomy per gauge (frame carried by the mirror of the hop, loops from place 0)"] = hol
# ---- pointer orders: list of 8 sign vectors
def counter(axord):  # axord: digit significance, fastest first, e.g. (0,1,2): axis 0 fastest
    o = []
    for n in range(8):
        d = [(n >> k) & 1 for k in range(3)]
        s = [0, 0, 0]
        for k, ax in enumerate(axord): s[ax] = 1 if d[k] == 0 else -1
        o.append(tuple(s))
    return o
ORD = {}
reps = [(1, sJ, sK) for sJ in (1, -1) for sK in (1, -1)]
ORD['a splits, a split after the other'] = [x for s in reps for x in (s, tuple(-c for c in s))]
ORD['b split halves four apart'] = reps + [tuple(-c for c in s) for s in reps]
for ao in itertools.permutations(range(3)): ORD['c counter, fastest axis order %s' % (ao,)] = counter(ao)
gray = [(1,1,1),(1,1,-1),(1,-1,-1),(1,-1,1),(-1,-1,1),(-1,-1,-1),(-1,1,-1),(-1,1,1)]
ORD['c Gray code'] = gray
rng = random.Random(1366)
for k in range(5):
    o = SIGNS[:]; rng.shuffle(o); ORD['d random fixed order seed-step %d' % k] = o
# ---- one walker
def walk(F, ordr, start, carried=False, cap=400000, ptr0=0):
    """State (place, pointers [, frame]); returns lead-in, period, the limit cycle as list of (place, position, next, frame)"""
    p = [ptr0] * 24
    h = start; fr = F[h] if carried else None
    seen = {}; hist = []
    t = 0
    while True:
        key = (h, tuple(p), fr)
        if key in seen: break
        seen[key] = t
        frame = fr if carried else F[h]
        k = p[h]; s = ordr[k]
        nh = target(h, frame, s)
        hist.append((h, k, nh, frame if carried else None))
        p[h] = (k + 1) % 8
        if carried:
            a = sub(V[nh], V[h]); fr = tuple(smir(a, r) for r in fr)
        h = nh; t += 1
        if t > cap: return None
    lead = seen[key]; per = t - lead
    return lead, per, hist[lead:], hist
def percell_random_orders(seed):
    r = random.Random(seed); return {h: r.sample(SIGNS, 8) for h in range(24)}
def walk_pp(F, orders, start, cap=400000):
    p = [0] * 24; h = start; seen = {}; hist = []; t = 0
    while True:
        key = (h, tuple(p))
        if key in seen: break
        seen[key] = t
        k = p[h]; nh = target(h, F[h], orders[h][k]); hist.append((h, k, nh, None)); p[h] = (k + 1) % 8; h = nh; t += 1
        if t > cap: return None
    return seen[key], t - seen[key], hist[seen[key]:], hist
res1 = {}; cyc_store = {}
for gname in ('tree', 'tree_rev', 'anti'):
    F, T = GAUGES[gname]
    for oname, ordr in ORD.items():
        rows = []
        for st in range(24):
            w = walk(F, ordr, st)
            rows.append((w[0], w[1]) if w else None)
            if w and st in (0, 5): cyc_store[(gname, oname, st)] = w
        res1[(gname, oname)] = {"periods (set over 24 starts)": sorted({r[1] for r in rows if r}), "lead-in min/max": [min(r[0] for r in rows if r), max(r[0] for r in rows if r)], "capped": sum(1 for r in rows if not r)}
    for sd in range(4):
        orders = percell_random_orders(sd + 100)
        rows = [walk_pp(F, orders, st) for st in range(24)]
        res1[(gname, 'e per-place random orders seed %d' % sd)] = {"periods (set over 24 starts)": sorted({r[1] for r in rows if r}), "lead-in min/max": [min(r[0] for r in rows if r), max(r[0] for r in rows if r)], "capped": sum(1 for r in rows if not r)}
        cyc_store[(gname, 'e%d' % sd, 0)] = rows[0]
out["1 periods and lead-ins, frame fixed by a gauge at each place; all 24 starts, pointers all at 0"] = {"%s | %s" % k: v for k, v in res1.items()}
# frame-free orders (by root index): a', b'
fr_free = {}
for gname in ('tree',):
    for name in ("a' splits by root index, a split after the other", "b' splits by root index, halves four apart"):
        orders = {}
        for h in range(24):
            sp = sorted((a, b) for a in nbrs[h] for b in nbrs[h] if a < b and add(V[a], V[b]) == tuple(2 * x for x in V[h]) and False) # placeholder
            # halves of h (pair +1 with h): partners sum to h: a + b = h (as 8-vectors)
            sp = sorted((a, b) for a in nbrs[h] for b in nbrs[h] if a < b and add(V[a], V[b]) == V[h])
            assert len(sp) == 4
            if name[0] == 'a': lst = [x for s_ in sp for x in s_]
            else: lst = [s_[0] for s_ in sp] + [s_[1] for s_ in sp]
            orders[h] = lst
        rows = []
        for st in range(24):
            p = [0] * 24; h = st; seen = {}; t = 0; hist = []
            while True:
                key = (h, tuple(p))
                if key in seen: break
                seen[key] = t; k = p[h]; nh = orders[h][k]; hist.append((h, k, nh, None)); p[h] = (k + 1) % 8; h = nh; t += 1
            rows.append((seen[key], t - seen[key], hist[seen[key]:]))
            if st == 0: cyc_store[(gname, name, 0)] = (seen[key], t - seen[key], hist[seen[key]:], hist)
        fr_free[name] = {"periods": sorted({r[1] for r in rows}), "lead-in min/max": [min(r[0] for r in rows), max(r[0] for r in rows)]}
out["1 frame-free orders (by the roots' index in the tower's list; nothing carried)"] = fr_free
# carried frame
car = {}
for gname in ('tree', 'anti'):
    F, T = GAUGES[gname]
    for oname in ('a splits, a split after the other', 'b split halves four apart', 'c counter, fastest axis order (0, 1, 2)', 'c counter, fastest axis order (2, 1, 0)', 'c Gray code', 'd random fixed order seed-step 0', 'd random fixed order seed-step 1'):
        rows = []
        for st in (0, 5, 11):
            w = walk(F, ORD[oname], st, carried=True, cap=20000)
            rows.append((w[0], w[1]) if w else None)
            if w and st == 0: cyc_store[(gname + '+carried', oname, 0)] = w
        car[(gname, oname)] = {"periods": sorted({r[1] for r in rows if r}), "lead-in min/max": [min(r[0] for r in rows if r), max(r[0] for r in rows if r)] if any(rows) else None, "capped (> 20000 steps), starts 0,5,11 only": sum(1 for r in rows if not r)}
out["1c carried frame: the frame goes with the walker, pointer positions read in the frame it carries, start frame = the gauge's"] = {"%s | %s" % k: v for k, v in car.items()}
# ---- 2 visits, 3 sets, lifts over stored cycles
two = {}; three = {}; lift = {}
def dirs(cyc):
    sq = [SET[h] for (h, k, nh, f) in cyc]
    return [((SET[nh] - SET[h]) % 3) for (h, k, nh, f) in cyc]
for key, w in cyc_store.items():
    cyc = w[2]; L = len(cyc)
    vis = Counter(h for (h, k, nh, f) in cyc); hops = Counter((h, nh) for (h, k, nh, f) in cyc)
    hopk = Counter((h, k) for (h, k, nh, f) in cyc)
    two["%s | %s | start %d" % key] = {"period": L, "places visited": len(vis), "visit counts (set)": sorted(set(vis.values())),
          "distinct directed hops used": len(hops), "hop use counts (set)": sorted(set(hops.values())), "one circuit of all 192 hops": (L == 192 and len(hops) == 192 and set(hops.values()) == {1})}
    d = dirs(cyc); c = Counter(d)
    same_next = sum(1 for i in range(L) if d[i] == d[(i + 1) % L])
    set_seq = [SET[h] for (h, k, nh, f) in cyc]
    pure = all(d[i] == d[0] for i in range(L))
    three["%s | %s | start %d" % key] = {"hops that change set": sum(1 for x in d if x != 0), "of": L, "steps +1 / +2(=-1) mod 3": [c[1], c[2]],
          "direction repeats at next step": same_next, "all steps same way round": pure, "first 24 sets visited": set_seq[:24]}
    # lift
    if w[3] is not None or True:
        pass
out["2 visits over one limit cycle (starts 0 and 5 for the gauge walks; start 0 for others)"] = two
out["3 sets of four chi: set order along the limit cycle"] = three
# direction as function of sign pattern: which halves of h go to which set
tab = {}
for gname in ('tree', 'anti'):
    F, T = GAUGES[gname]
    rows = []
    for h in range(24):
        fr = F[h]; dd = {s: (SET[target(h, fr, s)] - SET[h]) % 3 for s in SIGNS}
        rows.append((sum(1 for x in dd.values() if x == 1), sum(1 for x in dd.values() if x == 2)))
    tab[gname] = {"per place (halves to set+1, halves to set+2) set": sorted(set(rows))}
out["3b halves of a place by set reached"] = tab
# ---- 4 two walkers
four = {}
def two_walkers(F, ordr, h0, cap=2000):
    hA = h0; hB = vid(neg(V[h0])); pa = [0] * 24; pb = [0] * 24; first = None; opp = True; seen = {}; t = 0
    while t < cap:
        if hB != vid(neg(V[hA])): opp = False
        if first is None and (hA == hB or pair(V[hA], V[hB]) == -1): first = t
        key = (hA, hB, tuple(pa), tuple(pb))
        if key in seen: return {"stay opposite all the way": opp, "first meeting (same place or sum a root)": first, "period of pair": t - seen[key], "lead": seen[key]}
        seen[key] = t
        ka = pa[hA]; hA2 = target(hA, F[hA], ordr[ka]); pa[hA] = (ka + 1) % 8
        kb = pb[hB]; hB2 = target(hB, F[hB], ordr[kb]); pb[hB] = (kb + 1) % 8
        hA, hB = hA2, hB2; t += 1
    return None
for gname in ('tree', 'anti'):
    F, T = GAUGES[gname]
    for oname, ordr in ORD.items():
        rr = [two_walkers(F, ordr, st) for st in range(24)]
        four["%s | %s" % (gname, oname)] = {"all 24 stay opposite": sum(1 for r in rr if r and r["stay opposite all the way"]),
           "first meeting times (set)": sorted({r["first meeting (same place or sum a root)"] for r in rr if r and r["first meeting (same place or sum a root)"] is not None}),
           "never meet": sum(1 for r in rr if r and r["first meeting (same place or sum a root)"] is None), "pair periods (set)": sorted({r["period of pair"] for r in rr if r})}
out["4 two walkers at h and -h, each with its own pointers, all at 0"] = four
# ---- 5 lift to the stack (verified by the 9-dimensional mirror)
C9 = stack.C9
def of_pair(a, n): return stack.of_pair(a, n)
def mir9(b, v):
    c = stack.form(C9, v, b); return tuple(x - c * y for x, y in zip(v, b))
lifts = {}
Fg = GAUGES['tree'][0]
def lift_cycle(cyc, h0):
    # compose mirrors on the 9 basis vectors
    basis = [tuple(1 if i == j else 0 for i in range(9)) for j in range(9)]
    v = of_pair(V[h0], 0); n = 0; ok = True
    mats = basis
    for (h, k, nh, f) in cyc:
        a = sub(V[nh], V[h]); b = of_pair(a, 1)
        v2 = mir9(b, v); n += 1
        if v2 != of_pair(V[nh], n): ok = False
        v = v2
        mats = [mir9(b, x) for x in mats]
    pureshift = all(tuple(m[i] - basis[j][i] for i in range(9)) == tuple(c * d for d in stack.DELTA) for j, m in enumerate(mats) for c in [ (mats[j][8] - basis[j][8]) ] for i in [0]) if False else None
    # translation test: M(e_j) - e_j proportional to delta for every j
    pt = True; phi = []
    for j, m in enumerate(mats):
        d = tuple(m[i] - basis[j][i] for i in range(9)); c = d[8]
        phi.append(c)
        if d != tuple(c * x for x in stack.DELTA): pt = False
    return v == of_pair(V[h0], len(cyc)), ok, pt, phi
for gname, oname in [('tree', 'c counter, fastest axis order (0, 1, 2)'), ('tree', 'a splits, a split after the other'), ('anti', 'b split halves four apart'), ('tree', 'c Gray code'), ('tree', 'd random fixed order seed-step 0')]:
    F, T = GAUGES[gname]
    rr = []
    for st in range(24):
        w = walk(F, ORD[oname], st)
        back, okh, pt, phi = lift_cycle(w[2], w[2][0][0])
        rr.append((len(w[2]), back, okh, pt, tuple(phi)))
    lifts["%s | %s" % (gname, oname)] = {"frames moved over one period (set)": sorted({r[0] for r in rr}), "back at its root, that many frames up, all 24": all(r[1] for r in rr),
      "each hop = the 9-dim mirror, checked": all(r[2] for r in rr), "composite of the mirrors is a pure translation (M v - v in span delta for every v)": sum(1 for r in rr if r[3]), "of": 24,
      "frame-count change phi on the nine basis vectors, start 0": list(rr[0][4])}
# carried walk lift
for gname, oname in [('tree', 'c counter, fastest axis order (0, 1, 2)')]:
    F, T = GAUGES[gname]; w = walk(F, ORD[oname], 0, carried=True)
    if w:
        back, okh, pt, phi = lift_cycle(w[2], w[2][0][0])
        lifts["carried %s | %s" % (gname, oname)] = {"period": len(w[2]), "back at root, period frames up": back, "pure translation": pt, "phi": phi}
out["5 lift to the stack: each hop a frame up"] = lifts
json.dump(out, open('sims/run1366/results.json', 'w'), indent=1, default=str)
print(json.dumps(out, indent=1, default=str)[:60000])

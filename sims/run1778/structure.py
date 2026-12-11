"""Run 1778, part A(ii): copies, carriers, members, frames a day; exact integers.

Tower conventions (tower/e8.py): node order of the tower, vectors = coefficients on simple roots.
Copies = coefficients on nodes 6, 7, 8 (indices 5, 6, 7).
f(alpha) = <alpha, b>, b = Tvec (run 1775), and all 256 orientations of the nine-turn via T9^30.
"""
import sys, json, itertools
sys.path.insert(0, '<local-path>')
from fractions import Fraction as Fr
from tower import e8, sixteen, charges

R = e8.ROOTS; RS = set(R)
pair = e8.pair; add = e8.add; sub = e8.sub
OUT = {}
def say(*a): print(*a); sys.stdout.flush()

COPYLAB = {1: (1, 0, 0), 2: (1, 1, 0), 3: (1, 1, 1), 4: (-3, -2, -1)}
def copy_of(v):
    t = (v[5], v[6], v[7])
    for k, lab in COPYLAB.items():
        if t == lab: return k
    return None
copies = {k: [v for v in R if copy_of(v) == k] for k in COPYLAB}
assert all(len(copies[k]) == 16 for k in copies)

# carriers: for each ordered pair (i, j) the roots c with c + copy_i == copy_j (as sets)
carrier = {}
for i in COPYLAB:
    for j in COPYLAB:
        if i == j: continue
        cand = [c for c in R if all(add(v, c) in set(copies[j]) for v in copies[i])]
        assert len(cand) == 1, (i, j, cand)
        carrier[(i, j)] = cand[0]
say("carriers (one root per ordered pair, same for all 16 members):")
for k, c in carrier.items(): say("  ", k, c, "hub level? v[3] =", c[3])
OUT['carriers'] = {f"{i}->{j}": c for (i, j), c in carrier.items()}

# names: copy 1 by sixteen.name_of; others by carrier
name = {}
for v in copies[1]:
    name[v] = (sixteen.name_of(sixteen.plus_set(v)), charges.colour(v))
for j in (2, 3, 4):
    for v in copies[1]:
        name[add(v, carrier[(1, j)])] = name[v]
# member families
def key(v): return name[v]

Tvec = (3, 6, 8, 15, 10, 6, 3, 1)
def f(v, b=Tvec): return pair(v, b)
assert pair(Tvec, Tvec) == 30

# f of each member in each copy
table = {}
for k in COPYLAB:
    for v in copies[k]:
        table.setdefault(key(v), {})[k] = f(v)
say("\nframes a day f per member and copy (b = Tvec):")
rows = []
for kname, d in sorted(table.items(), key=lambda x: (x[0][0], x[0][1])):
    diffs = (d[2] - d[1], d[3] - d[2], d[1] - d[3], d[4] - d[1])
    say(f"  {kname[0]:5s} colour {kname[1]}: f = {[d[k] for k in (1,2,3,4)]}  diffs (2-1, 3-2, 1-3, 4-1) = {diffs}")
    rows.append(dict(name=kname[0], colour=list(kname[1]), f=[d[k] for k in (1, 2, 3, 4)], diffs=list(diffs)))
OUT['f_table_Tvec'] = rows
alld = set(tuple(r['diffs']) for r in rows)
say("distinct difference tuples over all 16 members:", alld)
OUT['distinct_diffs_Tvec'] = [list(x) for x in alld]
say("carrier frames <c_ij, b>:", {k: f(c) for k, c in carrier.items()})

# mass meeting roots: left member X_L in copy i with partner massPair(X_L) moved to copy j
pairs_by_name = {}
for v in copies[1]:
    w = sixteen.mass_pair(v)
    assert w in set(copies[1])
    nm = name[v][0]
    if nm in ('u', 'd', 'e', 'nu'):
        pairs_by_name.setdefault(nm, []).append((v, w))
say("\nmass partners in copy 1:", {k: [(name[v][0], name[w][0]) for v, w in lst] for k, lst in pairs_by_name.items()})

def shift(v, i):  # member of copy 1 -> namesake in copy i
    return v if i == 1 else add(v, carrier[(1, i)])

meet = {}
for nm, lst in pairs_by_name.items():
    for (vL, vR) in lst:
        col = name[vL][1]
        Fm = {}
        for i in COPYLAB:
            for j in COPYLAB:
                s = add(shift(vL, i), shift(vR, j))
                Fm[(i, j)] = (f(s), s in RS, s)
        meet[(nm, col)] = Fm
say("\nmass-meeting sums: F(i,j) = f(X_L in i) + f(partner in j); is the sum a root?")
OUT['meet'] = {}
for (nm, col), Fm in meet.items():
    mat = [[Fm[(i, j)][0] for j in (1, 2, 3, 4)] for i in (1, 2, 3, 4)]
    isr = [[int(Fm[(i, j)][1]) for j in (1, 2, 3, 4)] for i in (1, 2, 3, 4)]
    say(f"  {nm:3s} colour {col}: F = {mat}  root? {isr}")
    OUT['meet'][f"{nm} {col}"] = dict(F=mat, is_root=isr)
# the joining weight in copy-1 terms: vL + vR (not a root)
for nm, lst in pairs_by_name.items():
    vL, vR = lst[0]
    say(f"  joining sum in copy 1 for {nm}: {add(vL, vR)}, f = {f(add(vL, vR))}")

# ---------- all 256 orientations of the nine-turn: b from T9^30
C9 = [[0]*9 for _ in range(9)]
for i in range(8):
    for j in range(8): C9[i][j] = e8.CARTAN[i][j]
C9[8][8] = 2; C9[8][7] = C9[7][8] = -1
EDGES9 = [(a-1, b-1) for a, b in e8.EDGES] + [(7, 8)]
def refl9(i, v):
    c = sum(C9[i][j]*v[j] for j in range(9))
    v = list(v); v[i] -= c; return tuple(v)
def order_from_orient(signs):
    # orientation: for edge (a,b) sign +1 means a before b; topological sort
    before = {k: set() for k in range(9)}
    for (a, b), s in zip(EDGES9, signs):
        if s > 0: before[b].add(a)
        else: before[a].add(b)
    order = []; left = set(range(9))
    while left:
        nxt = sorted(k for k in left if before[k] <= set(order))
        order.append(nxt[0]); left.remove(nxt[0])
    return order
def T9(order, v):
    for i in order: v = refl9(i, v)
    return v
DELTA9 = tuple(e8.THETA) + (1,)
results256 = []
for signs in itertools.product((1, -1), repeat=8):
    order = order_from_orient(signs)
    fr = {}
    for v in R:
        w = tuple(v) + (0,)
        for _ in range(30): w = T9(order, w)
        d = tuple(a - b for a, b in zip(w, tuple(v) + (0,)))
        k = d[8]; assert d == tuple(k * x for x in DELTA9), "T^30 not a shift by delta"
        fr[v] = k      # frames gained (multiples of delta = (theta, 1))
    # f linear? recover b by solving on simple roots
    gvals = {k: fr[c] for k, c in carrier.items()}
    mdiff = set()
    for kname in table:
        vs = {k: v for k in COPYLAB for v in copies[k] if name[v] == kname}
        mdiff.add(tuple(fr[vs[j]] - fr[vs[1]] for j in (2, 3, 4)))
    mt = {}
    for (nm, col), Fm in meet.items():
        mt.setdefault(nm, set()).add(tuple(tuple(fr_sum for fr_sum in [fr[shift(vL_, i)] + fr[shift(vR_, j)] for j in (1, 2, 3, 4)]) for i in (1, 2, 3, 4)) if False else None)
    results256.append(dict(signs=signs, carriers=gvals, member_diff_tuples=sorted(mdiff)))
nd = [len(r['member_diff_tuples']) for r in results256]
say("\n256 orientations: number of distinct (f_2-f_1, f_3-f_1, f_4-f_1) tuples over the 16 members:", sorted(set(nd)))
cset = sorted(set(tuple(r['member_diff_tuples'][0]) for r in results256))
say("the copy-difference tuples (g2-g1, g3-g1, g4-g1) that occur over 256 orientations:", cset)
OUT['orient256'] = dict(distinct_per_orientation=sorted(set(nd)), tuples=[list(t) for t in cset])

# K_X per orientation: F_X(1,1) = f(vL)+f(vR) in copy 1, per member type; K_u - K_d
Kd = {}
for signs in itertools.product((1, -1), repeat=8):
    order = order_from_orient(signs)
    def ff(v):
        w = tuple(v) + (0,)
        for _ in range(30): w = T9(order, w)
        return w[8]   # = multiples of delta, checked above
    Ks = {}
    for nm, lst in pairs_by_name.items():
        Ks[nm] = sorted(set(ff(vL) + ff(vR) for vL, vR in lst))
    g = tuple(ff(shift(lst[0][0], j)) - ff(lst[0][0]) for j in (2, 3, 4))
    Kd[signs] = (Ks, g)
ks = sorted(set((tuple(v[0]['u']), tuple(v[0]['d']), tuple(v[0]['e']), tuple(v[0]['nu'])) for v in Kd.values()))
say("K values (u, d, e, nu) over 256 orientations:", ks)
OUT['K256'] = [list(map(list, k)) for k in ks]
combos = sorted(set((tuple(v[0]['u']), tuple(v[0]['d']), v[1]) for v in Kd.values()))
say("(K_u, K_d, g) combos:", len(combos))
for c in combos[:40]: say("  ", c)
OUT['K_g_combos'] = [[list(c[0]), list(c[1]), list(c[2])] for c in combos]
json.dump(OUT, open('<local-path>', 'w'), indent=1, default=str)

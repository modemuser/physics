"""run 1929: the frame when the order of the renderings is not observable. E8 side exact integers/Fractions; links only through their Gram. Setup from run1918/run1921."""
import os, sys, itertools
sys.dont_write_bytecode = True
import numpy as np
from fractions import Fraction as Fr
from collections import Counter, defaultdict
HERE = os.path.dirname(os.path.abspath(__file__))
OUT = open(os.path.join(HERE, "out.txt"), "w")
def P(*a):
    s = " ".join(str(x) for x in a); print(s); OUT.write(s + "\n"); OUT.flush()
edges = [(1,3),(3,4),(4,5),(5,6),(6,7),(7,8),(2,4)]
C = 2*np.eye(8, dtype=np.int64)
for a,b in edges: C[a-1,b-1] = C[b-1,a-1] = -1
I8 = np.eye(8, dtype=np.int64)
def refl(r): r = np.asarray(r, dtype=np.int64); return I8 - np.outer(r, C@r)
ip = lambda u, v: int(np.asarray(u) @ C @ np.asarray(v))
S = [None] + [refl(I8[k]) for k in range(8)]
roots = {tuple(I8[k]) for k in range(8)}; fr = list(roots)
while fr:
    new = []
    for r in fr:
        for k in range(1, 9):
            q = tuple(S[k] @ np.array(r))
            if q not in roots: roots.add(q); new.append(q)
    fr = new
ROOTS = np.array(sorted(roots), dtype=np.int64); NR = 240
IDX = {tuple(int(x) for x in r): i for i, r in enumerate(ROOTS)}
THETA = np.array((2,3,4,6,5,4,3,2)); S_TH = refl(THETA)
SK = [S_TH] + S[1:]
def word(order):
    M = I8.copy()
    for k in order: M = SK[k] @ M
    return M
def bvec(W):
    Wp = [I8]
    for t in range(30): Wp.append(W @ Wp[-1])
    f = [sum(int(I8[k] @ Wp[t].T @ C @ THETA) for t in range(1, 31)) for k in range(8)]
    return np.rint(np.linalg.inv(C) @ np.array(f)).astype(np.int64)
STD = [4,2,3,5,1,6,7,8,0]
W = word(STD); b = bvec(W)
C4 = S_TH @ S[8] @ S[7]; assert (np.linalg.matrix_power(C4,4) == I8).all()
P("run 1929. b =", b.tolist(), "<b,b> =", ip(b,b))
P("convention: <n_i,n_j> = -1 (i!=j), <n_i,n_i> = 0; <v,v> = -2 e2 for v = sum f_i n_i; time-like <=> <v,v> < 0 <=> e2 > 0; space-like <=> e2 < 0")
sys.path[:0] = ["<local-path>", "<local-path>", "<local-path>"]
import lib_batch9 as L
labB = [None]*NR; labA = [None]*NR
for l in L.RB["labels"]: labB[IDX[tuple(int(x) for x in l["root"])]] = l
for l in L.RA["labels"]: labA[IDX[tuple(int(x) for x in l["root"])]] = l
def kB(i): return labB[i]["name"] if labB[i]["name"] is not None else labB[i]["cls"]
def cpy(i): return labB[i]["copy"]
def kA(i): return labA[i]["kind"]
matter = [i for i in range(NR) if labB[i]["name"] is not None]; assert len(matter) == 128
def e2_of(f): f = [int(x) for x in f]; T = sum(f); return (T*T - sum(x*x for x in f))//2
def fr4(r, g, bb): return [ip(np.linalg.matrix_power(g, i) @ r, bb) for i in range(4)]
Fm = [fr4(ROOTS[i], C4, b) for i in range(NR)]
def is_ladder(f): s = sorted(f); return s == list(range(s[0], s[0]+4))
lad = [i for i in range(NR) if is_ladder(Fm[i])]
P("ladder roots:", len(lad), "; equal to the matter set (old labels):", set(lad) == set(matter))
# sign of reading A's f against mine
P("reading A: f = <alpha,b> (mine) vs RA f: equal on", sum(1 for i in range(NR) if labA[i]["f"] == ip(ROOTS[i], b)), "of 240; Y = f/6 on", sum(1 for i in range(NR) if labA[i]["Y"] == Fr(labA[i]["f"], 6)), "of 240")


# ---------- run 1929 proper ----------
from fractions import Fraction as Fr
import itertools
cls_ = lambda f: "zero" if not any(f) else ("space-like" if e2_of(f) < 0 else "null" if e2_of(f) == 0 else "time-like")
def vv(f): return -2*e2_of(f)
SL = {1:0, 4:1, 3:2, 2:3}   # copy label -> slot, direction of C4
def Gof(i):
    g = [None]*4; s0 = SL[abs(cpy(i))]
    for k in range(4): g[(s0+k) % 4] = Fm[i][k]
    return g
G = {i: Gof(i) for i in matter}
neg = lambda i: IDX[tuple(-ROOTS[i])]
c4 = lambda i: IDX[tuple(int(x) for x in C4 @ ROOTS[i])]
P("\n== setup checks")
P(" G is constant on each C4-orbit of matter:", all(G[i] == G[c4(i)] for i in matter), "; G(-alpha) = -G(alpha):", all(G[neg(i)] == [-x for x in G[i]] for i in matter))
P(" colour (col_w) constant on each C4-orbit:", all(labB[i]["col_w"] == labB[c4(i)]["col_w"] for i in matter), "; kind constant:", all(kB(i) == kB(c4(i)) for i in matter))
# orbits
orbit_of = {}; orbits = []
for i in matter:
    if i in orbit_of: continue
    o = [i]; j = c4(i)
    while j != i: o.append(j); j = c4(j)
    for j in o: orbit_of[j] = len(orbits)
    orbits.append(sorted(o, key=lambda j: SL[abs(cpy(j))]))
P(" matter orbits:", len(orbits), "sizes", Counter(len(o) for o in orbits))
def O_(x): return orbits[x]
p0 = [Fr(-3,2), Fr(-1,2), Fr(1,2), Fr(3,2)]
Rk = lambda p, k: [p[(s-k) % 4] for s in range(4)]
orb = []   # info per orbit
for x, o in enumerate(orbits):
    i = o[0]; g = G[i]; T = sum(g); sp = [Fr(v) - Fr(T,4) for v in g]
    ek = [(e, k) for e in (1,-1) for k in range(4) if sp == [e*v for v in Rk(p0, k)]]
    assert len(ek) == 1
    orb.append(dict(x=x, name=kB(i), col=labB[i]["col_w"], g=g, T=T, F=min(g), e=ek[0][0], k=ek[0][1], neg=orbit_of[neg(i)], cpyset=sorted(abs(cpy(j)) for j in o)))
P(" every orbit's spread = eps * R^k p0 with p0 = (-3/2,-1/2,1/2,3/2) (asserted); orbits of opposite roots have eps -> -eps:", all(orb[o['neg']]['e'] == -o['e'] for o in orb), "; k same for an orbit and its opposite?", Counter(orb[o['neg']]['k'] == o['k'] for o in orb))
TRIP = {(1,0), (-1,1), (0,-1)}
def isq(name): return name in ("u","d","-u^c","-d^c")
def isqbar(name): return name in ("-u","-d","u^c","d^c")
P(" quark names (u, d, -u^c, -d^c) have triplet weights {(1,0),(-1,1),(0,-1)}:", all(tuple(o['col']) in TRIP for o in orb if isq(o['name'])), "; antiquark names have the negatives:", all(tuple(-c for c in o['col']) in TRIP for o in orb if isqbar(o['name'])), "; leptons colour 0:", all(tuple(o['col']) == (0,0) for o in orb if not (isq(o['name']) or isqbar(o['name']))))

P("\n== A1. the 32 space-like roots and the colour frames")
sp32 = [i for i in matter if e2_of(Fm[i]) < 0]
P(" space-like matter roots:", len(sp32))
P(" list (kind, copy, colour col_w, T, e2):")
for i in sorted(sp32, key=lambda i: (kB(i), abs(cpy(i)))): P("   ", f"{kB(i):6s} copy {cpy(i):2d} col {tuple(labB[i]['col_w'])} T {sum(Fm[i]):3d} e2 {e2_of(Fm[i])}")
P(" for each quark kind (copy-free, G is an orbit function): the three colours (col, T, F, phase k, eps, G in slots 1,4,3,2):")
byk = defaultdict(list)
for o in orb:
    if isq(o['name']) or isqbar(o['name']): byk[o['name']].append(o)
for nm in sorted(byk):
    P("   ", nm)
    for o in sorted(byk[nm], key=lambda o: o['T']): P("       col", tuple(o['col']), "T", o['T'], "F", o['F'], "eps", o['e'], "k", o['k'], "G", o['g'], "e2", e2_of(o['g']), cls_(o['g']))
P(" per kind: the three T are T0, T0+8, T0+16:", all(sorted(o['T'] for o in byk[nm])[1] - sorted(o['T'] for o in byk[nm])[0] == 8 and sorted(o['T'] for o in byk[nm])[2] - sorted(o['T'] for o in byk[nm])[1] == 8 for nm in byk))
P(" one space-like orbit per kind:", all(sum(1 for o in byk[nm] if e2_of(o['g']) < 0) == 1 for nm in byk))
P(" phases k and eps of the three colours of each kind:", {nm: sorted((tuple(o['col']), o['e'], o['k']) for o in byk[nm]) for nm in sorted(byk)})
P(" lepton orbits (kind, T, eps, k):", [(o['name'], o['T'], o['e'], o['k']) for o in orb if not (isq(o['name']) or isqbar(o['name']))])

def comb(orbs, shifts=None):
    g = [0]*4
    for j, x in enumerate(orbs):
        sh = 0 if shifts is None else shifts[j]
        for s in range(4): g[(s+sh) % 4] += orb[x]['g'][s]
    return g
def avg_over_shifts(orbs):
    vals = []
    for sh in itertools.product(range(4), repeat=len(orbs)-1):
        vals.append(vv(comb(orbs, (0,)+sh)))
    return Fr(sum(vals), len(vals)), Counter(vals)
def rep(label, orbs, show=True):
    g = comb(orbs); T = sum(g); av, dist = avg_over_shifts(orbs)
    col = tuple(sum(orb[x]['col'][a] for x in orbs) for a in range(2))
    ties = len(set(g)) == 1
    s = f"   {label:34s} colour sum {col} T {T:4d} e2 {e2_of(g):5d} <v,v> {vv(g):5d} {cls_(g):10s} equal-four:{ties!s:5s} avg<v,v> {str(av):>7s} (T-only part {-Fr(3*T*T,4)}) alignments time/null/space: {sum(c for v,c in dist.items() if v<0)}/{sum(c for v,c in dist.items() if v==0)}/{sum(c for v,c in dist.items() if v>0)} of {sum(dist.values())}"
    if show: P(s)
    return g, av

P("\n== A2a. three colours of one kind and copy (slot-aligned = same copy)")
rows_a = []
for nm in sorted(byk):
    for c in (1,2,3,4):
        rts = [i for i in matter if kB(i) == nm and abs(cpy(i)) == c]
        assert len(rts) == 3
        cs = [tuple(labB[i]['col_w']) for i in rts]
        ssum = sum(ROOTS[i] for i in rts)
        gram = sorted(ip(ROOTS[i], ROOTS[j]) for i, j in itertools.combinations(rts, 2))
        sumfr = [sum(Fm[i][k] for i in rts) for k in range(4)]
        rows_a.append((nm, c, sum(c_[0] for c_ in cs), sum(c_[1] for c_ in cs), gram, ip(ssum, ssum), tuple(int(x) for x in ssum) in IDX, sumfr, len(set(cs))))
P(" all 32 kind-copy triples: distinct colours:", all(r[8] == 3 for r in rows_a), "; colour sum zero:", all(r[2] == 0 and r[3] == 0 for r in rows_a), "; pairwise <alpha_i,alpha_j> multiset:", Counter(tuple(r[4]) for r in rows_a), "; norm of the sum:", Counter(r[5] for r in rows_a), "; sum is a root:", Counter(r[6] for r in rows_a))
P(" the sum's frame (start = copy-aligned) equals Phi of the E8 vector sum (linearity): by construction; class of the combined frame per kind:")
for nm in sorted(byk):
    xs = [o['x'] for o in byk[nm]]
    rep(f"{nm} colour singlet", xs)
P(" (slot alignment is the 'same copy'; 'avg<v,v>' the average over the 16 relative cyclic shifts of the three frames; last column counts of the 16 shifts)")
rows_a2 = [rep(f"{nm}", [o['x'] for o in byk[nm]], show=False) for nm in sorted(byk)]
P(" all 8 singlets aligned: time-like", sum(1 for g, a in rows_a2 if vv(g) < 0), "space-like", sum(1 for g, a in rows_a2 if vv(g) > 0), "null", sum(1 for g, a in rows_a2 if vv(g) == 0), "; shift-averaged: all time-like?", all(a < 0 for g, a in rows_a2))

P("\n== A2b. proton-like and neutron-like: three quarks of three different colours, one copy")
def quark_orbits(flav, hand, colour):
    nm = {("u","L"):"u", ("d","L"):"d", ("u","R"):"-u^c", ("d","R"):"-d^c"}[(flav, hand)]
    return [o['x'] for o in orb if o['name'] == nm and tuple(o['col']) == colour][0]
cols = sorted(TRIP)
res_b = []
for kinds_, bname in ((("u","u","d"),"proton uud"), (("u","d","d"),"neutron udd")):
    for hands in itertools.product("LR", repeat=3):
        for perm in set(itertools.permutations(cols)):
            xs = [quark_orbits(kinds_[a], hands[a], perm[a]) for a in range(3)]
            res_b.append((bname, hands, perm, xs))
# distinct sets (order within the same flavour and hand is a relabelling)
seen = {}
for bname, hands, perm, xs in res_b:
    key = (bname, tuple(sorted(xs)))
    seen[key] = (bname, hands, perm, xs)
P(" distinct three-quark sets (flavour content, handedness, colour assignment):", len(seen))
tab = defaultdict(list)
for key, (bname, hands, perm, xs) in seen.items():
    g = comb(xs); av, dist = avg_over_shifts(xs)
    hd = "".join(sorted(hands[a] + ("u" if (bname.startswith("proton") and a < 2) or (bname.startswith("neutron") and a == 0) else "d") for a in range(3)))
    tab[(bname, "".join(sorted(h for h in hands)))].append((sum(g), vv(g), len(set(g)) == 1, av, [(orb[x]['name'], tuple(orb[x]['col'])) for x in xs]))
P(" by (baryon, handedness multiset): T, <v,v> aligned (all colour assignments), at-rest flag, avg over alignments")
for k in sorted(tab):
    rows = tab[k]
    P("   ", k, "n =", len(rows), "T values", sorted(Counter(r[0] for r in rows).items()), "<v,v>", sorted(Counter(r[1] for r in rows).items()), "equal-four:", Counter(r[2] for r in rows), "avg<v,v>", sorted(Counter(str(r[3]) for r in rows).items()))
all_b = [r for k in tab for r in tab[k]]
P(" all", len(all_b), "baryon-like sets: time-like aligned:", sum(1 for r in all_b if r[1] < 0), "; null:", sum(1 for r in all_b if r[1] == 0), "; space-like:", sum(1 for r in all_b if r[1] > 0), "; shift-averaged time-like:", sum(1 for r in all_b if r[3] < 0))
P(" left-handed members only (u, d): by which colour the odd quark takes:")
for bname, kinds_ in (("proton uud", ("u","u","d")), ("neutron udd", ("u","d","d"))):
    for perm in sorted(set(itertools.permutations(cols))):
        xs = [quark_orbits(kinds_[a], "L", perm[a]) for a in range(3)]
        if bname == "proton uud" and perm[0] > perm[1]: continue
        if bname == "neutron udd" and perm[1] > perm[2]: continue
        rep(f"{bname} LLL cols {perm}", xs)
P(" function of the kinds only? (T of each baryon set vs colour assignment: T values of LLL sets above differ by colour assignment) ->", {b: sorted({sum(comb([quark_orbits(k_[a], 'L', p_[a]) for a in range(3)])) for p_ in set(itertools.permutations(cols))}) for b, k_ in (("uud",("u","u","d")),("udd",("u","d","d")))})

P("\n== A2c. quark with the opposite of a quark of the same colour (meson-like), slot-aligned")
qnames = ["u","d","-u^c","-d^c"]
rows_c = []
for c in cols:
    for a in qnames:
        for bn in qnames:
            xa = [o['x'] for o in orb if o['name'] == a and tuple(o['col']) == c][0]
            xb = [o['x'] for o in orb if o['name'] == bn and tuple(o['col']) == c][0]
            xbar = orb[xb]['neg']
            g, av = rep(f"{a}(col {c}) + anti-{bn}(col {c})", [xa, xbar], show=False)
            rows_c.append((c, a, bn, g, av, [xa, xbar]))
P(" count:", len(rows_c), "; same orbit (zero vector):", sum(1 for r in rows_c if not any(r[3])))
nz = [r for r in rows_c if any(r[3])]
P(" non-zero:", len(nz), "aligned classes:", Counter(cls_(r[3]) for r in nz), "; T values:", sorted(Counter(sum(r[3]) for r in nz).items()), "; equal-four:", Counter(len(set(r[3])) == 1 for r in nz), "; shift-averaged: <0:", sum(1 for r in nz if r[4] < 0), " =0:", sum(1 for r in nz if r[4] == 0), " >0:", sum(1 for r in nz if r[4] > 0))
P(" by kinds (a, anti-b) for each colour: T, <v,v>, class:")
for r in nz:
    P("   ", f"{r[1]:5s} + anti-{r[2]:5s} col {r[0]}: G {r[3]} T {sum(r[3])} <v,v> {vv(r[3])} {cls_(r[3])}; avg {r[4]}")
P(" same-flavour different-hand (u with anti(-u^c), d with anti(-d^c)) and flavour pairs: classes by (a,b) over colours:")
for a in qnames:
    for bn in qnames:
        rr = [r for r in rows_c if r[1] == a and r[2] == bn]
        P("   ", a, bn, [(sum(r[3]), vv(r[3]), cls_(r[3])) for r in rr])

P("\n== A2d. leptons")
lept = [o for o in orb if not (isq(o['name']) or isqbar(o['name']))]
byname = {o['name']: o['x'] for o in lept}
P(" lepton kinds:", sorted(byname))
for a, bn in [("e","-e"), ("nu","-nu"), ("e","nu"), ("e","-nu"), ("-e","nu"), ("e","e"), ("nu","nu"), ("e^c","-e^c"), ("e","e^c"), ("e","-e^c"), ("nu","nu^c"), ("nu","-nu^c"), ("e","nu^c"), ("nu^c","-nu^c")]:
    rep(f"{a} + {bn}", [byname[a], byname[bn]])
rows_d = [(a, bn) for a, bn in itertools.combinations_with_replacement(sorted(byname), 2)]
P(" all", len(rows_d), "lepton pairs (incl. same kind twice): classes aligned:", Counter(cls_(comb([byname[a], byname[b]])) for a, b in rows_d), "; shift-averaged <0 for", sum(1 for a, b in rows_d if avg_over_shifts([byname[a], byname[b]])[0] < 0))

P("\n== A3. the rule")
a_c = [5, -1, -3, -1]
def formula(xs):
    T = sum(orb[x]['T'] for x in xs)
    return -Fr(3*T*T, 4) + sum(orb[x]['e']*orb[y]['e']*a_c[(orb[x]['k'] - orb[y]['k']) % 4] for x in xs for y in xs)
okf = 0; tot = 0
for m in (1,2,3,4):
    for xs in itertools.combinations_with_replacement(range(len(orb)), m):
        tot += 1; okf += (formula(xs) == vv(comb(xs)))
P(" <v,v> = -(3/4)T^2 + sum_jl eps_j eps_l a(k_j - k_l), a = (5,-1,-3,-1), on all multisets of 1..4 orbits:", okf, "of", tot)
okavg = 0; tot2 = 0
for m in (2,3):
    for xs in itertools.combinations_with_replacement(range(len(orb)), m):
        tot2 += 1; av, _ = avg_over_shifts(list(xs)); T = sum(orb[x]['T'] for x in xs); okavg += (av == -Fr(3*T*T, 4) + 5*m)
P(" average over relative alignments = -(3/4)T^2 + 5 m on all multisets of 2 and 3 orbits:", okavg, "of", tot2)
P(" aligned same phase and sign: 5 m^2; check: orbits of one (eps,k) class combined:", all(vv(comb(list(xs))) == -2*0 + (-Fr(3*sum(orb[x]['T'] for x in xs)**2, 4) + 5*len(xs)**2) for m in (2,3) for xs in itertools.combinations_with_replacement([o['x'] for o in orb if (o['e'], o['k']) == (1,0)], m)))
P(" number of orbits per (eps,k):", dict(sorted(Counter((o['e'], o['k']) for o in orb).items())))
P(" is (eps,k) a function of T? of F mod 4? : (T -> (eps,k) sets)", {t: sorted({(o['e'], o['k']) for o in orb if o['T'] == t}) for t in sorted({o['T'] for o in orb})})
# colour neutral vs charged: all multisets 1..3 of orbits
def colsum(xs): return tuple(sum(orb[x]['col'][a] for x in xs) for a in range(2))
table = defaultdict(Counter)
ex = defaultdict(list)
for m in (1,2,3):
    for xs in itertools.combinations_with_replacement(range(len(orb)), m):
        g = comb(xs); T = sum(g); neu = colsum(xs) == (0,0)
        table[(m, "neutral" if neu else "charged")][(cls_(g))] += 1
        if neu and cls_(g) != "time-like" and any(g) and len(ex[m]) < 6: ex[m].append(([orb[x]['name'] for x in xs], T, vv(g)))
for k in sorted(table): P("  ", k, dict(table[k]))
P(" colour-neutral non-time-like (nonzero) examples:", dict(ex))
# split by |T|
bt = defaultdict(Counter)
for m in (1,2,3):
    for xs in itertools.combinations_with_replacement(range(len(orb)), m):
        g = comb(xs); bt[(m, abs(sum(g)))][(colsum(xs) == (0,0), cls_(g))] += 1
for k in sorted(bt):
    if k[1] <= 10: P("   m,|T| =", k, dict(bt[k]))
# neutral and distinct-from-zero: any lone-colour conclusion
ns = [(m, xs) for m in (2,3) for xs in itertools.combinations_with_replacement(range(len(orb)), m) if colsum(xs) == (0,0) and any(comb(xs))]
P(" colour-neutral, non-zero, m = 2,3:", len(ns), "; space-like or null:", sum(1 for m, xs in ns if vv(comb(xs)) >= 0), "; those all have |T| =", sorted({abs(sum(comb(xs))) for m, xs in ns if vv(comb(xs)) >= 0}), "; smallest |T| among the time-like:", min(abs(sum(comb(xs))) for m, xs in ns if vv(comb(xs)) < 0 and sum(comb(xs)) != 0))
chg = [(m, xs) for m in (1,2,3) for xs in itertools.combinations_with_replacement(range(len(orb)), m) if colsum(xs) != (0,0)]
P(" colour-charged, m = 1,2,3:", len(chg), "; space-like:", sum(1 for m, xs in chg if vv(comb(xs)) > 0), "; of them |T| =", sorted(Counter(abs(sum(comb(xs))) for m, xs in chg if vv(comb(xs)) > 0).items()), "; charged with |T| <= 2:", sum(1 for m, xs in chg if abs(sum(comb(xs))) <= 2), ", of which space-like", sum(1 for m, xs in chg if abs(sum(comb(xs))) <= 2 and vv(comb(xs)) > 0))
# threshold: space-like iff  sum eps eps a < 3T^2/4
P(" for each multiset space-like iff (3/4)T^2 < Q, Q = sum eps eps a; the exact criterion, no colour in it: checked above (formula).")

P("\n== A4. reading A")
RAk = lambda i: labA[i]["kind"]
RAw = lambda i: tuple(labA[i]["w"])
P(" reading A kinds (col) of all 240:", dict(sorted(Counter((labA[i]['kind'], labA[i]['col']) for i in range(NR)).items())))
trip = [i for i in range(NR) if labA[i]["col"] == "3"]
P(" roots with colour '3' (triplet) in reading A:", len(trip), "; frames: class", Counter(cls_(Fm[i]) for i in trip), "; by kind and class:", dict(sorted(Counter((RAk(i), cls_(Fm[i])) for i in trip).items())))
trb = [i for i in range(NR) if labA[i]["col"] == "3b"]
P(" roots with colour '3b':", len(trb), Counter(cls_(Fm[i]) for i in trb))
sing = [i for i in range(NR) if labA[i]["col"] == "1"]
P(" colour singlets (col '1'):", len(sing), Counter((RAk(i), cls_(Fm[i])) for i in sing))
wset = sorted({RAw(i) for i in trip}); P(" triplet weights:", wset)
def avg_start(rs):
    vals = []
    for sh in itertools.product(range(4), repeat=len(rs)-1):
        g = [sum(Fm[r][(s+(0 if j == 0 else sh[j-1])) % 4] for j, r in enumerate(rs)) for s in range(4)]
        vals.append(vv(g))
    return Fr(sum(vals), len(vals))
tri_res = Counter(); tri_ex = []
bykind = defaultdict(lambda: defaultdict(list))
for i in trip: bykind[RAk(i)][RAw(i)].append(i)
for kd in bykind:
    ws = sorted(bykind[kd])
    if len(ws) == 3:
        for rs in itertools.product(*[bykind[kd][w_] for w_ in ws]):
            g = [sum(Fm[r][s] for r in rs) for s in range(4)]
            av = avg_start(list(rs))
            tri_res[(kd, cls_(g), "avg<0" if av < 0 else "avg>=0")] += 1
P(" colour-singlet triples of one reading-A kind (one root per colour weight, start-aligned frames): by (kind, aligned class, shift-average sign):", dict(sorted(tri_res.items())))
P(" reading A: the 32 quarks of old labels, by reading-A kind and colour:", dict(Counter((RAk(i), labA[i]['col']) for i in sp32)))
P(" T of triplet roots in reading A: (kind -> T sorted):", {kd: sorted(Counter(sum(Fm[i]) for i in trip if RAk(i) == kd).items()) for kd in sorted({RAk(i) for i in trip})})
P(" reading A: f mod 3 = colour triality (CRY-1051): for triplet roots f mod 3 values:", Counter((labA[i]['f']) % 3 for i in trip), "; for 3b:", Counter((labA[i]['f']) % 3 for i in trb), "; singlets:", Counter((labA[i]['f']) % 3 for i in sing))

P("\n== A2b'. is a baryon set a function of the kinds and hands only (not of the colour assignment)?")
byfh = defaultdict(set)
for key, (bname, hands, perm, xs) in seen.items():
    fh = tuple(sorted((orb[x]['name']) for x in xs))   # kind names carry flavour and hand
    g = comb(xs); byfh[fh].add((sum(g), vv(g)))
P(" distinct (kind-name multisets):", len(byfh), "; of them with one (T,<v,v>) for all colour assignments:", sum(1 for v in byfh.values() if len(v) == 1), "; those with several:", {k: sorted(v) for k, v in byfh.items() if len(v) > 1})
P(" same, tests of each kind multiset: colour-neutral baryon-like sets by kind multiset -> (T,<v,v>):")
for k in sorted(byfh): P("   ", k, sorted(byfh[k]))
cn = Counter()
for m in (2,3):
    for xs in itertools.combinations_with_replacement(range(len(orb)), m):
        if colsum(xs) == (0,0) and any(comb(xs)):
            av = -Fr(3*sum(comb(xs))**2, 4) + 5*m
            cn[(m, "avg time-like" if av < 0 else "avg space-like" if av > 0 else "avg null")] += 1
P(" colour-neutral non-zero, shift-averaged class (-(3/4)T^2+5m):", dict(sorted(cn.items())))
ncn = Counter()
for m in (2,3):
    for xs in itertools.combinations_with_replacement(range(len(orb)), m):
        if colsum(xs) == (0,0) and any(comb(xs)):
            ncn[(m, abs(sum(comb(xs))) <= 4, cls_(comb(xs)))] += 1
P(" colour-neutral aligned: (m, |T|<=4, class):", dict(sorted(ncn.items())))
P(" aligned null ever (3T^2 = 20 s^2 with s = n+ - n-): solutions with |T|<=400, s<=40:", [(T, s_) for T in range(0, 401) for s_ in range(0, 41) if 3*T*T == 20*s_*s_ and (T, s_) != (0, 0)])
sgn = lambda nm: 1 if not nm.startswith("-") else -1
P(" eps = +1 exactly for names without a minus sign (u, d, u^c, d^c, e, nu, e^c, nu^c):", all(o['e'] == sgn(o['name']) for o in orb), "; eps = sign(G_slot(copy 1) - T/4):", all(o['e'] == (1 if Fr(o['g'][0]) - Fr(o['T'],4) > 0 else -1) for o in orb))
P(" quark L (u,d) have eps +1, R quark (-u^c,-d^c) eps -1, antiquarks (-u,-d) eps -1, (u^c,d^c) eps +1")

# ================= PART B =================
P("\n\n######## PART B: light on one link")
Wp = [I8]
for t in range(30): Wp.append(W @ Wp[-1])
Cth = C @ THETA
bits = np.array([[int(ROOTS[i] @ Wp[t].T @ Cth) for t in range(1, 31)] for i in range(NR)])   # bits[i][t-1] = <W^t alpha, theta>
fday = bits.sum(1)
P(" bits g_t = <W^t alpha, theta>, t = 1..30: sum over the day = <alpha,b> for all 240:", all(fday[i] == ip(ROOTS[i], b) for i in range(NR)), "; values of g:", dict(sorted(Counter(bits.flatten().tolist()).items())))
def bits_r(i, k): return np.array([int(np.linalg.matrix_power(C4, k) @ ROOTS[i] @ Wp[t].T @ Cth) for t in range(1, 31)])
Q_ = lambda g: int((g != 0).sum())
P("\n== B5(i). one rendering on one link: f = <alpha,b>, v = f n_i, <v,v> = 0")
P(" trivial: <f n_i, f n_i> = f^2 <n_i,n_i> = 0 for every f; zero vector iff f = 0.")
ftab = defaultdict(list)
for i in range(NR): ftab[int(fday[i])].append(i)
P(" f -> number of roots:", {f: len(v) for f, v in sorted(ftab.items())})
P(" f -> classes (E,Q) with E = ticks without a bit, Q = ticks with a bit:", {f: sorted(Counter((30-Q_(bits[i]), Q_(bits[i])) for i in v).items()) for f, v in sorted(ftab.items())})
P(" |f| -> (E,Q) classes:", {a: sorted(Counter((30-Q_(bits[i]), Q_(bits[i])) for f in (a, -a) for i in ftab.get(f, [])).items()) for a in range(0, 7)})
P(" |f| -> Q (ticks with a bit) and sum|g|:", {a: sorted(Counter((Q_(bits[i]), int(abs(bits[i]).sum())) for f in (a, -a) for i in ftab.get(f, [])).items()) for a in range(0, 7)})
z = ftab[0]
P(" the f = 0 roots:", len(z), "; old-label kinds:", dict(sorted(Counter(kB(i) for i in z).items())), "; reading A kinds:", dict(sorted(Counter(kA(i) for i in z).items())))
P("   (E,Q) of f = 0 roots by reading A kind:", dict(sorted(Counter((kA(i), 30-Q_(bits[i]), Q_(bits[i])) for i in z).items())))
P("   rank of the span of the f = 0 roots, and Cartan type by simple counts: pairs with <,> = 1 / -1 / 0:", Counter(ip(ROOTS[i], ROOTS[j]) for i, j in itertools.combinations(z, 2)))
P(" by old-label class over all 240 (kind -> f values):", {k: sorted(Counter(int(fday[i]) for i in range(NR) if kB(i) == k).items()) for k in sorted({kB(i) for i in range(NR)}) if not k.startswith("-") or True} if False else "")
P(" old-label classes of the roots at each |f| (name or cls):")
for a in range(0, 7):
    P("   |f| =", a, dict(sorted(Counter(kB(i) for f in (a, -a) for i in ftab.get(f, []) if True).items())) if a == 0 else dict(sorted(Counter(("matter" if labB[i]['name'] else labB[i]['cls']) for f in {a, -a} for i in ftab.get(f, [])).items())))
P(" reading A kinds at each |f|:")
for a in range(0, 7):
    P("   |f| =", a, dict(sorted(Counter(kA(i) for f in {a, -a} for i in ftab.get(f, [])).items())))
P(" single-link null frames of the machine: roots with f != 0:", int((fday != 0).sum()), " -> the 212 roots give a null vector f n_1 (any link); the 28 give 0")
P(" one rendering per root vs the four: the four renderings of a root lay f_0, f_1, f_2, f_3 on four links; light = only one of the four nonzero; how many roots have exactly one of the four f_i non-zero?", sum(1 for i in range(NR) if sum(1 for x in Fm[i] if x) == 1), "; roots with f_i = 0 for some i:", sum(1 for i in range(NR) if 0 in Fm[i]), "; with at least two non-zero:", sum(1 for i in range(NR) if sum(1 for x in Fm[i] if x) >= 2), "; all four zero:", sum(1 for i in range(NR) if not any(Fm[i])))

P("\n== B5(ii). differences within a frame")
dres = Counter(); dpat = Counter()
for i in range(NR):
    for k in (1,2,3):
        d = [Fm[i][s] - Fm[i][(s+k) % 4] for s in range(4)]
        dres[(k, cls_(d))] += 1; dpat[tuple(sorted(d))] += 1
P(" v(alpha) - v(C4^k alpha) (frames from their own start, f_s - f_{s+k}): T = 0 always:", all(sum(Fm[i][s] - Fm[i][(s+k) % 4] for s in range(4)) == 0 for i in range(NR) for k in (1,2,3)), "; classes by k:", dict(sorted(dres.items())))
P(" most common multisets of differences:", dpat.most_common(8))
P(" for T = 0: e2 = -(1/2) sum f^2 <= 0 exactly: so null only for the zero vector.")
# differences between two roots of the whole set (any alpha, beta, same alignment): null?
nulld = 0; zer = 0; tt = 0
for i in range(NR):
    for j in range(i+1, NR):
        d = Fa = [Fm[i][s] - Fm[j][s] for s in range(4)]
        if sum(d) == 0:
            tt += 1
            if any(d) and e2_of(d) == 0: nulld += 1
P(" pairs (alpha,beta) with equal T (T of the difference 0): ", tt, "; null among them:", nulld)

P("\n== B5(iii). carriers under C4")
c12 = I8[6].copy(); c23 = I8[7].copy(); c34 = -THETA.copy()
carr = []
base = [c12, c23, c34]
for lo in range(3):
    for hi in range(lo, 3):
        v_ = sum(base[lo:hi+1]); carr.append(v_); carr.append(-v_)
P(" 12 carriers: roots?", all(tuple(int(x) for x in c) in IDX for c in carr), "; <c12,c23>, <c12,c34>, <c23,c34> =", ip(c12, c23), ip(c12, c34), ip(c23, c34))
for c in carr:
    f = [ip(np.linalg.matrix_power(C4, k) @ c, b) for k in range(4)]
    i = IDX[tuple(int(x) for x in c)]
    P("   carrier", tuple(int(x) for x in c), "old", kB(i), "| A", kA(i), "| f_i =", f, "T", sum(f), "e2", e2_of(f), cls_(f))
fixedc = Counter(cls_([ip(np.linalg.matrix_power(C4, k) @ c, b) for k in range(4)]) for c in carr)
P(" carriers by class:", dict(fixedc), "; one-link frames among them:", sum(1 for c in carr if sum(1 for k in range(4) if ip(np.linalg.matrix_power(C4, k) @ c, b)) == 1))

P("\n== B5(iv). the 608 null pairs and the single-link ones")
Fa = np.array(Fm, dtype=np.int64)
nulls = []
for i in range(NR):
    for j in range(i+1, NR):
        if tuple(-ROOTS[i]) == tuple(ROOTS[j]): continue
        f = Fa[i] + Fa[j]
        if f.any() and e2_of(f) == 0: nulls.append((i, j))
single = [(i, j) for i, j in nulls if int((Fa[i]+Fa[j] != 0).sum()) == 1]
three = [(i, j) for i, j in nulls if int((Fa[i]+Fa[j] != 0).sum()) == 4]
P(" null pairs:", len(nulls), "; single-link (one non-zero entry):", len(single), "; (a,a,a,-a) type:", len(three), "; patterns of single-link:", dict(Counter(tuple(Fa[i]+Fa[j]) for i, j in single)))
def kind_pair(i): return (kB(i) if labB[i]['name'] else labB[i]['cls'])
def d_class(v_):
    t = tuple(int(x) for x in v_)
    if t not in IDX: return "not a root, norm %d" % ip(v_, v_)
    k = IDX[t]; return "root: old %s, A %s" % (kB(k), kA(k))
sip = Counter(ip(ROOTS[i], ROOTS[j]) for i, j in single)
P(" <alpha,beta> over single-link pairs:", dict(sip), "; over (a,a,a,-a) pairs:", dict(Counter(ip(ROOTS[i], ROOTS[j]) for i, j in three)))
P(" single-link: both matter / one matter / none:", dict(Counter((labB[i]['name'] is not None) + (labB[j]['name'] is not None) for i, j in single)))
P(" single-link: old-label kinds (unordered):", dict(Counter(tuple(sorted((kind_pair(i), kind_pair(j)))) for i, j in single).most_common(40)))
P(" single-link: reading A kinds (unordered):", dict(Counter(tuple(sorted((kA(i), kA(j)))) for i, j in single).most_common(40)))
P(" single-link, ip = 1: the root alpha - beta (old label | reading A):", dict(Counter(d_class(ROOTS[i] - ROOTS[j]) for i, j in single if ip(ROOTS[i], ROOTS[j]) == 1).most_common(30)))
P(" single-link, ip = 0: alpha + beta and alpha - beta norms:", Counter((ip(ROOTS[i]+ROOTS[j], ROOTS[i]+ROOTS[j]), ip(ROOTS[i]-ROOTS[j], ROOTS[i]-ROOTS[j])) for i, j in single if ip(ROOTS[i], ROOTS[j]) == 0))
P(" single-link: the E8 vector alpha + beta: frame (read as start-aligned linear) = pair sum; is alpha+beta a lattice vector in the span of carriers (A3)?")
cA3 = [sorted(int(x) for x in c) for c in carr]
A3set = {tuple(int(x) for x in c) for c in carr}
P("    pairs with alpha - beta a carrier:", sum(1 for i, j in single if tuple(int(x) for x in ROOTS[i]-ROOTS[j]) in A3set or tuple(int(x) for x in ROOTS[j]-ROOTS[i]) in A3set), " alpha+beta a carrier:", sum(1 for i, j in single if tuple(int(x) for x in ROOTS[i]+ROOTS[j]) in A3set))
# same orbit / slot relations
def relk(i, j):
    for k in range(4):
        if c4k(i, k) == j: return "same orbit, shift %d" % k
        if c4k(neg(i), k) == j: return "opposite's orbit, shift %d" % k
    return "other orbits"
def c4k(i, k):
    for _ in range(k): i = c4(i) if i in matter or True else i
    return i
def c4r(i): return IDX[tuple(int(x) for x in C4 @ ROOTS[i])]
def c4k(i, k):
    for _ in range(k): i = c4r(i)
    return i
P(" single-link: orbit relation of beta to alpha:", dict(Counter(relk(i, j) for i, j in single)))
P(" single-link: the other pairs ((a,a,a,-a)): orbit relation:", dict(Counter(relk(i, j) for i, j in three)))
P(" single-link: orbit structure: both in matter, same copy:", Counter((abs(cpy(i)) == abs(cpy(j))) for i, j in single if labB[i]['name'] and labB[j]['name']))
P(" single-link: how many distinct roots, partners per root:", len({x for p in single for x in p}), dict(sorted(Counter(Counter(x for p in single for x in p).values()).items())))
P(" single-link: sum frame sign and link:", dict(Counter((int(np.nonzero(Fa[i]+Fa[j])[0][0]), int((Fa[i]+Fa[j])[np.nonzero(Fa[i]+Fa[j])[0][0]])) for i, j in single)))
# is each single-link pair of the form alpha, beta with Phi(alpha+beta) = 4 n_i: what about pairs with f(alpha) = (a, ...) themselves one-link?
P(" single-link pairs where alpha or beta alone has a one-link frame:", sum(1 for i, j in single if int((Fa[i] != 0).sum()) == 1 or int((Fa[j] != 0).sum()) == 1))
P(" single-link pair frame summands (sorted pairs of f-multisets) top:", Counter((tuple(sorted(Fm[i])), tuple(sorted(Fm[j]))) for i, j in single).most_common(12))
# gluon / W test: old-label cls of non-matter in single pairs
P(" single-link pairs containing a gluon / W / other non-matter (old labels):", Counter((labB[i]['cls'] if not labB[i]['name'] else 'matter', labB[j]['cls'] if not labB[j]['name'] else 'matter') for i, j in single).most_common(15))

P("\n== B6. what moves along delta")
P(" the level moves by -g_t at tick t (g_t = <W^t alpha, theta>): net per day -f, unsigned sum |g|, ticks with a bit Q.")
cls_tab = defaultdict(list)
for i in range(NR):
    g = bits[i]; cls_tab[(30-Q_(g), Q_(g), abs(int(fday[i])))].append(i)
P(" class (E,Q,|f|): roots, signed per day (-f), unsigned sum|g|, Q, share omega = Q/30, net slope f/30, max |g|, level range over the day (max - min of partial sums):")
for k in sorted(cls_tab, key=lambda k: (-k[1], k[2])):
    v = cls_tab[k]
    ex = v[0]; lev = np.cumsum(-bits[ex]); lev = np.concatenate([[0], lev])
    P(f"   (E,Q)=({k[0]},{k[1]}) |f|={k[2]}: roots {len(v):3d}; signed -f in {sorted({-int(fday[i]) for i in v})}; sum|g| in {sorted({int(abs(bits[i]).sum()) for i in v})}; Q {k[1]}; omega {Fr(k[1],30)}; net {Fr(abs(k[2]),30)}; g values {sorted({int(x) for i in v for x in bits[i]})}; level range of one {int(lev.max()-lev.min())}; kinds A: {dict(Counter(kA(i) for i in v))}")
P(" per rendering (C4^k alpha), k = 0..3: (f_k, Q_k, sum|g|_k) for the W-like roots and a sample of the others:")
wl = [i for i in range(NR) if Q_(bits[i]) == 30]
for i in wl: P("   W-like", tuple(int(x) for x in ROOTS[i]), "old", kB(i), "A", kA(i), [(int(bits_r(i, k).sum()), Q_(bits_r(i, k)), int(abs(bits_r(i, k)).sum())) for k in range(4)])
# distribution over all roots: do the four renderings of a root have equal Q?
Qk = [[Q_(bits_r(i, k)) for k in range(4)] for i in range(NR)]
Sk = [[int(abs(bits_r(i, k)).sum()) for k in range(4)] for i in range(NR)]
P(" four renderings with equal Q:", sum(1 for q in Qk if len(set(q)) == 1), "of 240; equal sum|g|:", sum(1 for q in Sk if len(set(q)) == 1), "; for matter: Q_k tuples (sorted multiset) count:", dict(Counter(tuple(sorted(Qk[i])) for i in matter).most_common(8)))
P(" matter: sum over the four renderings of Q and of f (T) by kind (old label):", {k: sorted({(sum(Qk[i]), sum(Fm[i])) for i in matter if kB(i) == k}) for k in sorted({kB(i) for i in matter})})
P(" matter: total Q over four renderings vs T: ", sorted(Counter((sum(Qk[i]), sum(Fm[i])) for i in matter).items()))
P(" Q over a root's four renderings, matter: Q/30 per rendering (omega_i) multiset sample:", [(kB(i), Qk[i], Fm[i]) for i in matter[:6]])
P(" signed vs unsigned: roots where g_t has one sign only (monotone level):", sum(1 for i in range(NR) if (bits[i] >= 0).all() or (bits[i] <= 0).all()), "; with f = Q (all bits +1):", sum(1 for i in range(NR) if abs(int(fday[i])) == int(abs(bits[i]).sum()) and (bits[i] >= 0).all() or (bits[i] <= 0).all() and False))

P("\n== B5(iv'). the null pairs are misaligned in copies")
mm = [(i, j) for i, j in nulls if labB[i]['name'] and labB[j]['name']]
def slotshift(i, j): return (SL[abs(cpy(j))] - SL[abs(cpy(i))]) % 4
eps_of = lambda i: orb[orbit_of[i]]['e']
P(" matter-matter null pairs:", len(mm), "; by (relative copy shift delta, eps_i eps_j, T of the pair sum slot-aligned-free):", dict(sorted(Counter((slotshift(i, j), eps_of(i)*eps_of(j), abs(sum(Fm[i]) + sum(Fm[j]))) for i, j in mm).items())))
P(" single-link matter pairs by (delta, eps_i eps_j, |T|):", dict(sorted(Counter((slotshift(i, j), eps_of(i)*eps_of(j), abs(sum(Fm[i]) + sum(Fm[j]))) for i, j in mm if (i, j) in set(single)).items())))
P(" (a,a,a,-a) matter pairs by (delta, eps_i eps_j, |T|):", dict(sorted(Counter((slotshift(i, j), eps_of(i)*eps_of(j), abs(sum(Fm[i]) + sum(Fm[j]))) for i, j in mm if (i, j) in set(three)).items())))
P(" expected: spread^2 of the pair = 10 + 2 eta a(delta), a = (5,-1,-3,-1); null iff 3T^2/4 = that: only eta = -1, delta = +-1 (12, T = +-4):", [(eta, d, 10 + 2*eta*a_c[d], (Fr(4, 3)*(10 + 2*eta*a_c[d]))) for eta in (1, -1) for d in range(4)])
P(" null pairs of matter in slot alignment (delta = 0): ", sum(1 for i, j in mm if slotshift(i, j) == 0))
# the orbit-level: pairs of matter roots in the SAME copy: any null?
same = [(i, j) for i in matter for j in matter if i < j and abs(cpy(i)) == abs(cpy(j)) and tuple(-ROOTS[i]) != tuple(ROOTS[j])]
P(" pairs of matter roots in the same copy (beta != -alpha):", len(same), "; null:", sum(1 for i, j in same if e2_of(Fa[i]+Fa[j]) == 0 and (Fa[i]+Fa[j]).any()))
# ip=0 single-link: kinds
P(" single-link, ip = 0, old-label kinds:", dict(Counter(tuple(sorted((kind_pair(i), kind_pair(j)))) for i, j in single if ip(ROOTS[i], ROOTS[j]) == 0).most_common(20)))
P(" single-link, ip = 1, old-label kinds:", dict(Counter(tuple(sorted((kind_pair(i), kind_pair(j)))) for i, j in single if ip(ROOTS[i], ROOTS[j]) == 1).most_common(20)))
P(" single-link, ip = 1, reading A kinds:", dict(Counter(tuple(sorted((kA(i), kA(j)))) for i, j in single if ip(ROOTS[i], ROOTS[j]) == 1).most_common(20)))
P(" single-link, ip = 1: the difference alpha - beta, reading A kind alone:", dict(Counter(kA(IDX[tuple(int(x) for x in ROOTS[i]-ROOTS[j])]) for i, j in single if ip(ROOTS[i], ROOTS[j]) == 1)), "; old-label class:", dict(Counter(kB(IDX[tuple(int(x) for x in ROOTS[i]-ROOTS[j])]) for i, j in single if ip(ROOTS[i], ROOTS[j]) == 1)))
P(" the difference root's own frame class (start): ", dict(Counter(cls_(Fm[IDX[tuple(int(x) for x in ROOTS[i]-ROOTS[j])]]) for i, j in single if ip(ROOTS[i], ROOTS[j]) == 1)), "; its f = <.,b>:", dict(Counter(int(fday[IDX[tuple(int(x) for x in ROOTS[i]-ROOTS[j])]]) for i, j in single if ip(ROOTS[i], ROOTS[j]) == 1)))

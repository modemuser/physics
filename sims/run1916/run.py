"""run 1916: the ring of nine (E9 diagram without node 2) against old labels, tick, flip, Koide offsets. Machine side. Header copied from run 1912."""
import os, sys, json, re, itertools
sys.dont_write_bytecode = True
import numpy as np
from collections import Counter
HERE = os.path.dirname(os.path.abspath(__file__))
OUT = open(os.path.join(HERE, "out.txt"), "w")
def P(*a):
    s = " ".join(str(x) for x in a); print(s); OUT.write(s + "\n"); OUT.flush()
R = {}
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
ROOTS = np.array(sorted(roots), dtype=np.int64); NR = 240; assert len(ROOTS) == 240
IDX = {tuple(r): i for i, r in enumerate(ROOTS)}
THETA = np.array((2,3,4,6,5,4,3,2)); S_TH = refl(THETA)
def word(order):
    M = I8.copy()
    for k in order: M = (S_TH if k == 0 else S[k]) @ M
    return M
def mord(M, cap=200):
    X = M.copy()
    for n in range(1, cap+1):
        if (X == I8).all(): return n
        X = M @ X
STD = [4,2,3,5,1,6,7,8,0]
def bvec(W):
    """b = sum_{t=1..30} (W^-t)^* theta : f(alpha) = sum_t <W^t alpha, theta> = <alpha, b>; solved from the 8 simple roots."""
    Wp = [I8]
    for t in range(30): Wp.append(W @ Wp[-1])
    f = [sum(int(I8[k] @ Wp[t].T @ C @ THETA) for t in range(1, 31)) for k in range(8)]
    return np.rint(np.linalg.inv(C) @ np.array(f)).astype(np.int64)
W = word(STD); b = bvec(W)
P("run 1912. W order", mord(W), "; b =", b.tolist(), "<b,b> =", ip(b, b), "; W b = b:", bool((W @ b == b).all()))

import fractions
Fr = fractions.Fraction
def rat(x, d=720): return Fr(float(x)).limit_denominator(d)
FF = np.array([ip(r, b) for r in ROOTS]); PM = ROOTS @ C       # PM[:,k-1] = p_k
c = [ip(I8[k], b) for k in range(8)]
P("c_1..c_8 =", c)
Cinv = np.linalg.inv(C.astype(float))

import fractions, sympy
sys.path[:0] = ["<local-path>", "<local-path>", "<local-path>"]
import lib_batch9 as L
LR = [tuple(int(x) for x in r) for r in L.ROOTS]; assert set(LR) == set(IDX)
perm = [IDX[r] for r in LR]            # lib index j -> my index
LB = L.RB["labels"]
P("lib W equals mine:", bool((np.array(L.RB["W"]) == W).all()), "; lib b = mine:", [int(v) for v in L.RB["b"]] == b.tolist())
lab = [None]*NR
for j in range(NR): lab[perm[j]] = LB[j]
p1, p2, p3 = PM[:, 0], PM[:, 1], PM[:, 2]
Pn = lambda i: (int(PM[i,0]), int(PM[i,1]), int(PM[i,2]))
# check colour pair and T3 are p's
P("B colour pair = (p_1,p_3):", all(lab[i]["col_w"] == (int(PM[i,0]), int(PM[i,2])) for i in range(NR)), "; B T3 = p_2/2:", all(lab[i]["T3"] == fractions.Fraction(int(PM[i,1]), 2) for i in range(NR)), "; B Q = -(p1/3+2p3/3+p4):", all(lab[i]["Q"] == -(fractions.Fraction(int(PM[i,0]),3)+fractions.Fraction(2*int(PM[i,2]),3)+int(PM[i,3])) for i in range(NR)))


# ======================= run 1916 body =======================
from fractions import Fraction as Fr
import sympy as sp, math
def kindof(i): return lab[i]["name"] if lab[i]["name"] is not None else str(lab[i]["cls"])
def Mpow(M, n):
    X = I8.copy()
    for _ in range(n): X = M @ X
    return X
def cp(M): return sp.factor(sp.Matrix(M.tolist()).charpoly().as_expr())
def orbit_rings(M):
    seen = set(); rings = []
    for i in range(NR):
        if i in seen: continue
        o = []; x = i
        while x not in seen:
            seen.add(x); o.append(x); x = IDX[tuple(M @ ROOTS[x])]
        rings.append(o)
    return rings
aff_edges = [(0,8),(8,7),(7,6),(6,5),(5,4),(4,3),(4,2),(3,1)]
def topo(orient):
    succ = {n: [] for n in range(9)}; indeg = {n: 0 for n in range(9)}
    for (u,v), s in zip(aff_edges, orient):
        a, b2 = (u, v) if s == 0 else (v, u)
        succ[a].append(b2); indeg[b2] += 1
    out = []; ready = sorted(n for n in indeg if indeg[n] == 0)
    while ready:
        n = ready.pop(0); out.append(n)
        for m in succ[n]:
            indeg[m] -= 1
            if indeg[m] == 0: ready.append(m)
        ready.sort()
    return out

chain = [1,3,4,5,6,7,8,0]        # path 1-3-4-5-6-7-8-0, applied first to last (run 1912 convention word())
R9 = word(chain)
P("\n=== 1. the tick against R9 s_2, all 256 orders ===")
P("R9 order", mord(R9), "; R9 s_2 (s_2 applied first) order", mord(word([2]+chain)), "; (s_2 applied last)", mord(word(chain+[2])))
P("W_STD order", mord(W), "; char poly W_STD == char poly R9 s2:", cp(W) == cp(word(chain+[2])), "; char poly:", cp(W))
orients = list(itertools.product((0,1), repeat=8))
cnt9 = 0; cntlit = 0; cntfirst = 0; cntlast = 0; cntboth = 0; cconj = 0; Wo = {}
for o in orients:
    od = topo(o); Wm = word(od); Wo[o] = Wm
    rest = [n for n in od if n != 2]
    Rr = word(rest)
    ok9 = (mord(Rr) == 9); cnt9 += ok9
    first = bool((word([2]+rest) == Wm).all()); last = bool((word(rest+[2]) == Wm).all())
    cntfirst += first; cntlast += last; cntlit += (first or last); cntboth += (first and last)
    cconj += (cp(Wm) == cp(W)) if False else 0
P("orders (orientations) where the sub-word without s_2 has order 9:", cnt9, "of 256")
P("W = (sub-word)(s_2 applied last):", cntlast, "; W = s_2 first then sub-word:", cntfirst, "; either (literal):", cntlit, "; both:", cntboth)
# which orientation of edge (4,2): 2 before 4 or after
c24 = Counter(); 
for o in orients:
    od = topo(o); c24[od.index(2) < od.index(4)] += 1
P("s_2 applied before node 4 in the order:", c24[True], "; after:", c24[False])
# distinct W over 256 orders, and all have same charpoly / orbit signature
P("distinct W matrices over the 256 orders:", len({Wm.tobytes() for Wm in Wo.values()}))
cps = {str(cp(Wm)) for Wm in Wo.values()}; P("distinct char polys over 256:", len(cps))
# explicit conjugator from W_STD to R9 s2 (s_2 applied last): source flips
def orient_of(od):
    pos = {n: i for i, n in enumerate(od)}
    return tuple(0 if pos[u] < pos[v] else 1 for (u, v) in aff_edges)
oS = orient_of(STD); oT = orient_of(chain+[2]) if False else None
# the target word: nodes chain then 2 applied last -> a topo-compatible list
tgt_list = chain + [2]
# 0-8 edge etc. : orientation read from the list positions (all affine edges are among nodes 0..8)
oT = orient_of(tgt_list)
from collections import deque
start = oS; g0 = (I8.copy(), W.copy())
seenO = {start: I8.copy()}; dq = deque([start])
while dq:
    o = dq.popleft(); g = seenO[o]
    od = topo(o); first_node = od[0]
    # sources: nodes with no incoming edge
    srcs = [n for n in range(9) if all(not ((v == n and s == 0) or (u == n and s == 1)) for (u, v), s in zip(aff_edges, o))]
    for n in srcs:
        o2 = tuple((1 - s) if n in (u, v) else s for (u, v), s in zip(aff_edges, o))
        g2 = (S_TH if n == 0 else S[n]) @ g
        if o2 not in seenO: seenO[o2] = g2; dq.append(o2)
g = seenO[oT]
Wt = word(tgt_list)
P("explicit conjugator g (product of source-flip reflections) with g W_STD g^-1 = R9 s_2 (s_2 last):", bool((g @ W @ np.linalg.inv(g).round().astype(np.int64) == Wt).all()))
gi = np.rint(np.linalg.inv(g)).astype(np.int64)
P("  g W_STD g^-1 == Wt:", bool((g @ W @ gi == Wt).all()), "; b' = g b =", (g @ b).tolist(), "; W_t b' = b':", bool((Wt @ (g@b) == (g@b)).all()), "(b' is the day vector in the chain-first order)")
# fixed vectors in this convention
P("fixed vector of R9 s_2 in this convention: kernel of (Wt - 1):", [list(v) for v in sp.Matrix((Wt - I8).tolist()).nullspace()])

P("\n=== 2. the 26 rings of nine in the old labels ===")
rings = orbit_rings(R9)
P("R9 rings on 240 roots, lengths:", dict(Counter(len(r) for r in rings)), "; R9 char poly:", cp(R9), "; fixed dim:", int(8 - np.linalg.matrix_rank(R9 - I8)))
def feel(i): return int(PM[i, 1]) != 0       # <alpha, a_2> != 0: the flip s_2 moves the root
def share(r): return Fr(sum(feel(i) for i in r), len(r))
f = open(os.path.join(HERE, "rings.txt"), "w")
for ri, r in enumerate(sorted(rings, key=lambda r: (len(r), -float(share(r)), kindof(r[0])))):
    f.write(f"ring {ri}: length {len(r)}, feel the flip {sum(feel(i) for i in r)}/{len(r)}, sum p2 {sum(int(PM[i,1]) for i in r)}, sum p2^2 {sum(int(PM[i,1])**2 for i in r)}\n")
    for i in r:
        l = lab[i]
        f.write(f"   {tuple(int(x) for x in ROOTS[i])} kind={kindof(i)} copy={l['copy']} col=({int(PM[i,0])},{int(PM[i,2])}) T3={l['T3']} Y={l['Y']} Q={l['Q']} p2={int(PM[i,1])}\n")
f.close()
rows9 = [r for r in rings if len(r) == 9]
byshare = {}
for r in rings:
    byshare.setdefault((len(r), share(r)), []).append(r)
P("ring classes (length, share that feel the flip) -> count:", {f"{k[0]}:{k[1]}": len(v) for k, v in sorted(byshare.items())})
matter = [i for i in range(NR) if lab[i]['name'] is not None]; matter_set = set(matter)
P("\nkinds on each ring class (counts of roots; matter kinds by name, others by class):")
for k, v in sorted(byshare.items()):
    c = Counter(kindof(i) for r in v for i in r)
    P(f"   length {k[0]} share {k[1]} ({len(v)} rings): ", dict(sorted(c.items())))
P("\nper kind: which ring shares its roots sit on (share: roots):")
bykind = {}
for r in rings:
    sh = share(r)
    for i in r: bykind.setdefault(kindof(i), Counter())[(len(r), str(sh))] += 1
for k in sorted(bykind): P(f"   {k:14s}", dict(sorted(bykind[k].items())))
P("\nIs any ring kind-pure / copy-pure? kinds per ring (matter roots only): distribution of number of distinct kinds in a ring:", dict(Counter(len({kindof(i) for i in r}) for r in rings)))
P("  distinct (kind) over rings containing e (copy 1..4):")
for nm in ("e", "e^c", "nu", "L", "Q", "u^c", "d^c"):
    rs = sorted({ri for ri, r in enumerate(rings) for i in r if lab[i]["name"] == nm}) 
    P(f"    kind {nm}: rings {rs}, shares {sorted({str(share(rings[ri])) + ('/' + str(len(rings[ri]))) for ri in rs})}")
P("  names in use:", sorted({l['name'] for l in lab if l['name'] is not None}), "; classes of non-matter:", sorted({str(l['cls']) for l in lab if l['name'] is None}))
P("  charged leptons e, -e (antiparticle names) share per copy:", {(kindof(i), lab[i]['copy']): (len(next(r for r in rings if i in r)), str(share(next(r for r in rings if i in r)))) for i in matter if kindof(i) in ("e", "-e", "e^c", "-e^c") })

# action of R9 and R9^3 on (kind, copy)
def action(M, label):
    tr = Counter(); stay = 0; kk = 0; cc = 0
    for i in matter:
        j = IDX[tuple(M @ ROOTS[i])]
        if lab[j]["name"] is not None:
            stay += 1; kk += (kindof(i) == kindof(j)); cc += (lab[i]["copy"] == lab[j]["copy"]); tr[(lab[i]["copy"], lab[j]["copy"])] += 1
    P(f"   {label}: matter roots staying matter {stay}/128; same kind {kk}; same copy {cc}; copy->copy:", dict(sorted(tr.items())))
R93 = Mpow(R9, 3)
Pf = word([8, 7]) if False else S[7] @ S[8]   # P = s_7 s_8 as in run 1912
C4m = M34 @ M23 @ M12 if False else None
P("\naction on the 128 matter roots:")
for n in (1, 2, 3, 4): action(Mpow(R9, n), f"R9^{n}")
action(Pf, "P = s7 s8")
P("R9^3 order", mord(R93), "; trace", int(np.trace(R93)), "; char poly", cp(R93), "; fixed dim", int(8 - np.linalg.matrix_rank(R93 - I8)))
P("P order", mord(Pf), "; trace", int(np.trace(Pf)), "; char poly", cp(Pf), "; fixed dim", int(8 - np.linalg.matrix_rank(Pf - I8)))
P("R9^3 == P or P^-1:", bool((R93 == Pf).all()), bool((R93 == Pf @ Pf).all()), "; same char poly:", cp(R93) == cp(Pf), " -> not conjugate in O(8) even")
P("R9^3 commutes with P:", bool((R93 @ Pf == Pf @ R93).all()))
# R9^3 orbits on the roots: fixed roots and rings of three
r3 = orbit_rings(R93); P("R9^3 orbits on roots:", dict(Counter(len(r) for r in r3)))
fixr = [r[0] for r in r3 if len(r) == 1]
P("  roots fixed by R9^3:", len(fixr), "; kinds:", dict(Counter(kindof(i) for i in fixr)))
# R9^3 vs the family cycle on carriers: which roots does the plane fixed by R9^3 contain
Fx = sp.Matrix((R93 - I8).tolist()).nullspace()
P("  fixed space of R9^3 (basis, simple-root coordinates):", [list(v) for v in Fx])

P("\n=== 2b. group generated by R9 and s_2 on the roots (the ring of 9 and the ring of 2) ===")
par = list(range(NR))
def find(x):
    while par[x] != x: par[x] = par[par[x]]; x = par[x]
    return x
for M in (R9, S[2]):
    for i in range(NR): par[find(i)] = find(IDX[tuple(M @ ROOTS[i])])
P("orbits of <R9, s_2> on the 240 roots:", dict(Counter(Counter(find(i) for i in range(NR)).values())))
P("s_2 fixes", sum(1 for i in range(NR) if not feel(i)), "roots, moves", sum(feel(i) for i in range(NR)), "(p_2 != 0); s_2 turns", sum(1 for i in range(NR) if int(PM[i,1]) == 2 or int(PM[i,1]) == -2), "roots to minus themselves")

P("\n=== 3. shares along a ring as (alpha, omega): places that do not feel the flip, places that do ===")
tab = {}
for k, v in sorted(byshare.items()):
    n = k[0]; om = k[1]; al = 1 - om
    tab[f"{n}:{om}"] = (str(al), str(om), str(al * om))
    P(f"   length {n}: omega {om}, alpha {al}, alpha*omega {al*om} = {float(al*om):.6f}; rings {len(v)}; roots {len(v)*n}")
for nm, val in (("2/9 share", Fr(2, 9) * Fr(7, 9)), ("4/9", Fr(4, 9) * Fr(5, 9)), ("6/9", Fr(6, 9) * Fr(3, 9)), ("7/9 (two odd rings)", Fr(7, 9) * Fr(2, 9))):
    P(f"   {nm}: alpha*omega = {val} ; equals 2/9? {val == Fr(2, 9)}")
P("   share 2/9 itself appears as omega on: ", len(byshare.get((9, Fr(2, 9)), [])), "rings; as alpha (7/9 feel the flip) on", len(byshare.get((9, Fr(7, 9)), [])), "rings; product 2/9 exactly on", len(byshare.get((9, Fr(2, 3)), [])), "rings (omega 2/3) and none else (omega 1/3 would not occur: 3/9 rings = ", len(byshare.get((9, Fr(1, 3)), [])), ")")

P("\n=== 4. signed counts along a ring ===")
sm = Counter(); sq = Counter(); sumall = 0
for r in rings:
    s1 = sum(int(PM[i,1]) for r_ in [r] for i in r_); s2_ = sum(int(PM[i,1])**2 for i in r)
    sm[(len(r), str(share(r)), s1)] += 1; sq[(len(r), str(share(r)), s2_)] += 1
P("signed sum of p_2 along a ring (length, share, sum) -> rings:", dict(sorted(sm.items())))
P("sum of p_2^2 along a ring (length, share, sum) -> rings:", dict(sorted(sq.items())))
tot = sum(int(PM[i,1])**2 for i in range(NR)); P("sum over all 240 roots of p_2^2:", tot, "; mean square:", Fr(tot, 240), "; over 9-rings only:", Fr(sum(int(PM[i,1])**2 for r in rings if len(r) == 9 for i in r), 234), "; mean square of the ring sums of squares / 9:", {str(k): str(Fr(v, 9)) for k, v in {kk: kk[2] for kk in sq}.items()} if False else "")
P("per ring: mean of p_2^2 (sum of squares/9) by class:", {f"{k[1]}": str(Fr(k[2], k[0])) for k in sorted(sq)})
# kinds on each ring class with signed content: group T3 sum of the matter in the ring
P("sum over a ring of T3 = (sum p2)/2: all zero:", all(sum(int(PM[i,1]) for i in r) == 0 for r in rings))

P("\n=== 5. single-node deletions of E9's diagram ===")
ext_edges = [(0,8),(8,7),(7,6),(6,5),(5,4),(4,3),(4,2),(3,1)]
marks = {0:1,1:2,2:3,3:4,4:6,5:5,6:4,7:3,8:2}
def comps(nodes):
    nodes = set(nodes); out = []
    while nodes:
        s_ = nodes.pop(); comp = {s_}; fr = [s_]
        while fr:
            x = fr.pop()
            for (u, v) in ext_edges:
                for a_, b_ in ((u, v), (v, u)):
                    if a_ == x and b_ in nodes: nodes.discard(b_); comp.add(b_); fr.append(b_)
        out.append(sorted(comp))
    return out
def ctype(comp):
    n = len(comp); deg = {x: sum(1 for (u, v) in ext_edges if (u == x and v in comp) or (v == x and u in comp)) for x in comp}
    if max(deg.values()) <= 2: return f"A{n}", n + 1
    br = [x for x in comp if deg[x] == 3][0]
    legs = []
    for (u, v) in ext_edges:
        pass
    # leg lengths by walking from the branch node
    lens = []
    for nb in [y for (u, v) in ext_edges for x_, y in ((u, v), (v, u)) if x_ == br and y in comp]:
        prev, cur, L = br, nb, 1
        while True:
            nxt = [y for (u, v) in ext_edges for x_, y in ((u, v), (v, u)) if x_ == cur and y in comp and y != prev]
            if not nxt: break
            prev, cur = cur, nxt[0]; L += 1
        lens.append(L)
    lens.sort()
    if lens[0] == 1 and lens[1] == 1: return f"D{n}", 2 * n - 2
    return f"E{n}", {6: 12, 7: 18, 8: 30}[n]
delrows = []
for k in range(9):
    rest = [x for x in range(9) if x != k]; cs = comps(rest)
    types = [ctype(c) for c in cs]
    Rk = word(rest); sk = S_TH if k == 0 else S[k]
    # product restricted per component
    corders = [mord(word(c)) for c in cs]
    Wk = sk @ Rk      # s_k applied last
    rk_orbits = Counter(len(r) for r in orbit_rings(Rk))
    P(f"   delete node {k} (mark {marks[k]}): rest = {' x '.join(t for t, h in types)}; Coxeter numbers {[h for t, h in types]}; order of each component's turn {corders}; order of the rest's turn {mord(Rk)} (lcm {math.lcm(*[h for t,h in types])}); order of (rest)(s_{k}) {mord(Wk)}; order of the 9-product in the other order (s_k first) {mord(Rk @ sk)}; fixed dim of turn {int(8 - np.linalg.matrix_rank(Rk - I8))}; root orbits {dict(sorted(rk_orbits.items()))}")
    delrows.append((k, marks[k], [t for t, h in types], [h for t, h in types], mord(Rk), mord(Wk)))
P("   the pairs (rest's order, s_k's order 2): 9 and 2 for node 2; the hub: (2,3,6) with the three clocks of the tick 2,3,5 from W^15, W^10, W^6 (W of order 30)")
P("   products of marks and Coxeter data: for node k, mark m_k and h of the rest:", [(r[0], r[1], r[3]) for r in delrows])

P("\n=== 6. the tick's three clocks against the ring of nine ===")
for k_ in (6, 10, 15): P(f"   W^{k_} order", mord(Mpow(W, k_)), "; trace", int(np.trace(Mpow(W, k_))), "; fixed dim", int(8 - np.linalg.matrix_rank(Mpow(W, k_) - I8)))
P("   W^15 == -1:", bool((Mpow(W, 15) == -I8).all()))
cc = []
for o, Wm in Wo.items():
    com = bool((Wm @ R9 == R9 @ Wm).all())
    # powers equal
    eq = []
    Rp = [Mpow(R9, j) for j in range(1, 9)]
    Wp_ = I8.copy()
    for t_ in range(1, 30):
        Wp_ = Wm @ Wp_
        for j, Rj in enumerate(Rp, 1):
            if (Wp_ == Rj).all(): eq.append((t_, j))
    cc.append((com, eq))
P("   over the 256 W_o: W_o commutes with R9:", sum(c[0] for c in cc), "; some power of W_o equals a power of R9 (nonzero):", sum(1 for c in cc if c[1]), "; list:", [c[1] for c in cc if c[1]][:5])
# the one with literal W = R9 s2: relation W R9 W^-1
Wlit = word(chain + [2]); Wlit_i = np.rint(np.linalg.inv(Wlit)).astype(np.int64)
conj = Wlit @ R9 @ Wlit_i
P("   for W = R9 s_2 itself: W R9 W^-1 = R9^j for some j?", [j for j in range(9) if (conj == Mpow(R9, j) if j else conj == I8).all()] , "; W R9 W^-1 = s_2 R9 s_2:", bool((conj == S[2] @ R9 @ S[2]).all()))
P("   R9^3 vs W^10: same char poly", cp(R93) == cp(Mpow(W, 10)), "; R9^3 commute with W^10:", bool((R93 @ Mpow(W, 10) == Mpow(W, 10) @ R93).all()), "; with W_lit^10:", bool((R93 @ Mpow(Wlit, 10) == Mpow(Wlit, 10) @ R93).all()))
P("   exponents: W has char poly in 30th roots with exponents 1,7,11,13,17,19,23,29; R9 has 1/9..4/9: eigenvalues of W^k and R9^j can coincide only on shared roots of unity: orders divide gcd(30,9)=3 -> only the order-3 parts:")
ev = lambda M: sorted(round(float(a), 4) for a in np.angle(np.linalg.eigvals(M.astype(float))) / (2 * np.pi))
P("   eigen-angles (turns) of R9^3:", ev(R93)); P("   of W^10:", ev(Mpow(W, 10)))


P("\n=== 6b. which powers of the tick commute with R9 or R9^3, over the 256 orders ===")
cR = Counter(); cR3 = Counter(); eqP = Counter()
for o, Wm in Wo.items():
    X = I8.copy()
    for k_ in range(1, 30):
        X = Wm @ X
        if (X @ R9 == R9 @ X).all(): cR[k_] += 1
        if (X @ R93 == R93 @ X).all(): cR3[k_] += 1
P("   powers k (1..29) of W_o commuting with R9, count over 256 orders:", dict(cR), "; commuting with R9^3:", dict(sorted(cR3.items())))
Wl = word(chain + [2]); Wl10 = Mpow(Wl, 10)
P("   W_lit^10 (W_lit = R9 s_2, s_2 last): trace", int(np.trace(Wl10)), "; char poly == P's:", cp(Wl10) == cp(Pf), "; equals P or P^-1:", bool((Wl10 == Pf).all()), bool((Wl10 == Pf @ Pf).all()), "; equals R9^3 or R9^-3:", bool((Wl10 == R93).all()), bool((Wl10 == Mpow(R93, 2)).all()))
P("   W_lit^10 fixes the six roots fixed by R9^3?", all(tuple(Wl10 @ ROOTS[i]) == tuple(ROOTS[i]) for i in fixr), "; W_lit^10 maps them to:", [int(IDX[tuple(Wl10 @ ROOTS[i])] in fixr) for i in fixr])
P("   W_lit^10 acts on the 6 fixed roots of R9^3 as a permutation; kinds before/after:", [(kindof(i), kindof(IDX[tuple(Wl10 @ ROOTS[i])])) for i in fixr])
P("   s_2 against the plane fixed by R9^3: s_2 fixes it?", bool((S[2] @ np.array(Fx[0].T.tolist()[0], dtype=np.int64) == np.array(Fx[0].T.tolist()[0], dtype=np.int64)).all()))

P("\n=== 7. Koide's form on the ring's own angles ===")
def koide_masses(delta):
    s = np.array([1 + math.sqrt(2) * math.cos(delta + 2 * math.pi * k / 3) for k in range(3)])
    return np.sort(s ** 2), s
def ratios(delta):
    m, s = koide_masses(delta)
    return (m[1] / m[0], m[2] / m[1], float(m.sum() / (s.sum() ** 2)))
GUIDE = (206.768, 16.8177)   # guide only: m_mu/m_e, m_tau/m_mu
P("   guide only (not a result): m_mu/m_e = 206.768, m_tau/m_mu = 16.8177")
for lab_, d in [("2/9 rad", 2 / 9)] + [(f"2 pi j/9, j={j} ({40*j} deg)", 2 * math.pi * j / 9) for j in range(3)] + [(f"pi j/9, j={j} ({20*j} deg)", math.pi * j / 9) for j in range(1, 6, 2)]:
    r1, r2, Q = ratios(d)
    P(f"   delta = {lab_} = {d:.6f} rad: sorted-mass ratios mid/low {r1:.4f}, high/mid {r2:.4f}; Q = sum m/(sum sqrt m)^2 = {Q:.6f}")
P("   all nine places of the ring (delta = 40 deg x p, p=0..8): sqrt m = 1+sqrt2 cos, then the three triples {p,p+3,p+6}:")
for p0 in range(3):
    ang = [math.radians(40 * (p0 + 3 * q)) for q in range(3)]
    s = [1 + math.sqrt(2) * math.cos(a) for a in ang]; m = sorted(x * x for x in s)
    P(f"      triple places {p0},{p0+3},{p0+6}: sqrt m = {[round(x,4) for x in s]}; masses {[round(x,5) for x in m]}; ratios {m[1]/m[0] if m[0]>1e-12 else float('inf'):.4f}, {m[2]/m[1]:.4f}")
d_t = None
# delta that gives the guide ratios: scan
best = min(((abs(math.log(ratios(d)[0] / GUIDE[0])) + abs(math.log(ratios(d)[1] / GUIDE[1])), d) for d in np.linspace(0.0001, 2 * math.pi / 3, 200000)))
P("   (guide) the delta on [0, 2pi/3] closest to both measured ratios:", round(best[1], 6), "rad =", round(best[1] / (2 * math.pi / 9), 4), "ninths of a turn (one ring step = 2 pi/9 = 0.698132 rad = 40 deg)")
P("   2/9 rad in places of the ring (one place = 2pi/9 rad):", 2 / 9 / (2 * math.pi / 9), "= 1/pi; irrational; in degrees", math.degrees(2 / 9))
P("   the three equal steps: R9^3 turns by a third of a turn (3 places) - consistent with Koide's 2 pi k/3; the ring gives the step, the offset delta is a position and lives in ninths of a turn.")
json.dump(dict(deletions=delrows, shares={k: list(v) for k, v in tab.items()}), open(os.path.join(HERE, "results.json"), "w"), default=str)

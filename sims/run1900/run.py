"""Run 1900: who hops, who stays (machine side, whole counts). The tick's bit g, the 23 rings, closed combinations, the second-order term."""
import sys, os, json, re, collections, itertools
sys.dont_write_bytecode = True
HERE = os.path.dirname(os.path.abspath(__file__))
sys.path[:0] = ["<local-path>", "<local-path>", "<local-path>"]
from fractions import Fraction as F
import numpy as np
import lib_batch9 as L
OUT = []
def say(*a):
    s = " ".join(str(x) for x in a); print(s); OUT.append(s)
RES = {}
R = [tuple(r) for r in L.ROOTS]; IDX = {r: i for i, r in enumerate(R)}
C8 = L.C8; W = L.W_MAT.astype(np.int64); H = L.H0_MAT.astype(np.int64); th = L.THETA8
RA, RB = L.RA, L.RB; g8 = RB["g8"]; ip = L.ip8
thB = g8 @ th
Rv = [np.array(r, dtype=np.int64) for r in R]
def mp(M, k):
    X = np.eye(8, dtype=np.int64)
    for _ in range(k): X = M @ X
    return X
def inv(M): return np.rint(np.linalg.inv(M.astype(float))).astype(np.int64)

def ring(M, a):
    out = [a]; x = M @ a
    while not (x == a).all(): out.append(x); x = M @ x
    return out
def seq30(M, thv, a):
    s = []; x = a
    for _ in range(30):
        y = M @ x; s.append(int(ip(y, thv))); x = y
    return s
# reading A: W, theta, labels RA ; reading B: H, thB, labels RB (same index = same root coordinates in B's frame)
seqA = [seq30(W, th, Rv[i]) for i in range(240)]
seqB = [seq30(H, thB, Rv[i]) for i in range(240)]
def counts(s):
    c = collections.Counter(s); return {k: c.get(k, 0) for k in (2, 1, 0, -1, -2)}
RES["pred"] = "see lab_notes"

say("== 1. bit sequences through a day (30 ticks): g_t = <M x_t, theta>, x_{t+1} = M x_t")
def kindA(i): return RA["labels"][i]["kind"]
def QA(i): return RA["labels"][i]["Q"]
def kindB(i):
    c = RB["labels"][i]["cls"]; return re.sub(r"\[[-0-9]+\]", "", c)
def QB(i): return RB["labels"][i]["Q"]
for name, M, seqs, kind, Q in (("A", W, seqA, kindA, QA), ("B", H, seqB, kindB, QB)):
    say(f"\n-- reading {name}: rings of the tick")
    seen = set(); rings = []
    for i in range(240):
        if i in seen: continue
        rg = [IDX[tuple(int(x) for x in a)] for a in ring(M, Rv[i])]
        seen.update(rg); rings.append(rg)
    say("rings:", len(rings), "lengths", sorted(collections.Counter(len(r) for r in rings).items()))
    # every root in a ring has the same cyclic sequence; ring day-net is same for all members
    for rg in rings:
        nets = {sum(seqs[i]) for i in rg}; assert len(nets) == 1
    tab = []
    for rg in rings:
        i = rg[0]; c = counts(seqs[i]); net = sum(seqs[i])
        ks = collections.Counter(kind(j) for j in rg); qs = sorted({str(Q(j)) for j in rg})
        tab.append(dict(len=len(rg), kinds=dict(ks), Q=qs, counts=c, net=net, nbits=sum(1 for x in seqs[i] if x != 0)))
    tab.sort(key=lambda d: (d["len"], d["net"]))
    for k, d in enumerate(tab):
        say("  ring %2d  L=%2d  bits +2/+1/0/-1/-2 = %s  net=%+d  Q=%s  kinds=%s" % (k, d["len"], [d["counts"][x] for x in (2,1,0,-1,-2)], d["net"], d["Q"], d["kinds"]))
    RES["rings_" + name] = tab
    # roots with no bit on any tick
    nobit = [i for i in range(240) if all(x == 0 for x in seqs[i])]
    zeronet = [i for i in range(240) if any(x != 0 for x in seqs[i]) and sum(seqs[i]) == 0]
    nonzero = [i for i in range(240) if sum(seqs[i]) != 0]
    say(f"{name}: roots with no bit on any tick: {len(nobit)} ({dict(collections.Counter(kind(i) for i in nobit))}); bits but day-net 0 (wander and return): {len(zeronet)}; day-net non-zero (drift): {len(nonzero)}; total {len(nobit)+len(zeronet)+len(nonzero)}")
    RES["split_" + name] = dict(nobit=len(nobit), wander=len(zeronet), drift=len(nonzero))
    # per-day totals
    totp = sum(1 for i in range(240) for x in seqs[i] if x > 0); totm = sum(1 for i in range(240) for x in seqs[i] if x < 0)
    say(f"{name}: over the 240 roots, forward hops {totp}, back hops {totm} per day (tick-roots), sum of |g|: {sum(abs(x) for i in range(240) for x in seqs[i])}, sum g^2: {sum(x*x for i in range(240) for x in seqs[i])}")
    # 2. neutral kinds
    say(f"\n-- {name} 2. neutral by electric charge Q=0: by kind: (n roots, no-bit, wander, drift)")
    byk = collections.defaultdict(lambda: [0, 0, 0, 0])
    for i in range(240):
        if Q(i) != 0: continue
        b = byk[kind(i)]; b[0] += 1
        if all(x == 0 for x in seqs[i]): b[1] += 1
        elif sum(seqs[i]) == 0: b[2] += 1
        else: b[3] += 1
    for k in sorted(byk): say("   %-22s n=%2d  nobit=%2d  wander&return=%2d  drift=%2d" % (k, *byk[k]))
    RES["neutral_" + name] = {k: v for k, v in byk.items()}
    ch = collections.defaultdict(lambda: [0, 0, 0, 0])
    for i in range(240):
        if Q(i) == 0: continue
        b = ch[kind(i)]; b[0] += 1
        if all(x == 0 for x in seqs[i]): b[1] += 1
        elif sum(seqs[i]) == 0: b[2] += 1
        else: b[3] += 1
    say(f"-- {name} charged kinds (Q != 0): nobit/wander/drift totals:", [sum(v[k] for v in ch.values()) for k in (0,1,2,3)])
    allQ0 = sum(v[0] for v in byk.values())
    say(f"{name}: Q=0 roots {allQ0}; Q!=0 roots with no bit on any tick: {sum(v[1] for v in ch.values())} (bit-free charged); Q=0 roots with a bit: {sum(v[2]+v[3] for v in byk.values())}")
    # g vs Q at tick 1 (first tick)
    say(f"{name}: of Q=0 roots, ticks with a bit (out of 30): histogram", dict(sorted(collections.Counter(sum(1 for x in seqs[i] if x) for i in range(240) if Q(i)==0).items())))

say("\n== 3. composite things: closed combinations (sum in E8 = 0) and their bits")
# (a) root and opposite
negi = [IDX[tuple((-Rv[i]).tolist())] for i in range(240)]
okA = all(all(seqA[i][t] + seqA[negi[i]][t] == 0 for t in range(30)) for i in range(240))
okB = all(all(seqB[i][t] + seqB[negi[i]][t] == 0 for t in range(30)) for i in range(240))
say("(a) root + opposite: bits cancel on every tick, all 240 roots, A:", okA, " B:", okB)
# (b) triples
trip = set()
for i in range(240):
    for j in range(240):
        s = Rv[i] + Rv[j]
        if tuple((-s).tolist()) in IDX:
            trip.add(frozenset((i, j, IDX[tuple((-s).tolist())])))
say("(b) unordered triples alpha+beta+gamma=0:", len(trip), "(expect 13440/6 = 2240)")
bad = 0
for t_ in trip:
    a, b, c = sorted(t_)
    for t in range(30):
        bad += seqA[a][t] + seqA[b][t] + seqA[c][t] != 0
        bad += seqB[a][t] + seqB[b][t] + seqB[c][t] != 0
say("    ticks (of 30, both readings) with non-zero sum of bits over all triples:", bad, "of", len(trip)*60)
# (c) pairs: all pairs a,b: zero bit-sum on all ticks iff a+b=0 ; day-net zero but not closed
npair = 0; closed = 0; dayzero_open = 0; tickzero_open = 0; dayzero_open_Q0colourless = 0
for i in range(240):
    for j in range(i, 240):
        npair += 1
        zeroall = all(seqA[i][t] + seqA[j][t] == 0 for t in range(30))
        isclosed = negi[i] == j
        closed += isclosed
        assert zeroall == isclosed
        if not isclosed and sum(seqA[i]) + sum(seqA[j]) == 0: dayzero_open += 1
        if not isclosed and sum(1 for t in range(30) if seqA[i][t]+seqA[j][t]==0) >= 1 and False: pass
say("(c) pairs (i<=j) checked:", npair, "; bit-sum zero on all 30 ticks exactly for the", closed, "pairs {a,-a} (i.e. sum 0 in E8):", True, "; open pairs with day-net zero but not closed:", dayzero_open)
# per-tick centre: for sum s in E8, bit-sum_t = <M^(t+1) s, theta>; zero for all t iff s=0 (orbit of theta spans)
orb = np.array([mp(W, t) .T @ C8 @ th if False else (mp(W, t+1).T @ C8 @ th) for t in range(30)])
say("    rank of the 30 functionals s -> <W^(t+1) s, theta> on the E8 lattice:", np.linalg.matrix_rank(orb.astype(float)), "(8 = only s=0 has zero sum bits on every tick)")
# colourless Q=0 pairs
# (d) non-linear candidates per day
say("\n(d) non-linear candidates per root per day (A): g^2 sum, |g| sum, 'ticks with a bit'")
g2 = [sum(x*x for x in seqA[i]) for i in range(240)]; ab = [sum(abs(x) for x in seqA[i]) for i in range(240)]; nb = [sum(1 for x in seqA[i] if x) for i in range(240)]
say("   sum g^2 per day: distinct values over 240 roots:", dict(sorted(collections.Counter(g2).items())), "; mean per tick", F(sum(g2), 240*30))
say("   sum |g| per day:", dict(sorted(collections.Counter(ab).items())), "; mean per tick", F(sum(ab), 240*30))
say("   ticks with a bit per day:", dict(sorted(collections.Counter(nb).items())))
say("   (f) f^2:", "day-net f=-sum g;", dict(sorted(collections.Counter(sum(seqA[i]) for i in range(240)).items())))
gB2 = [sum(x*x for x in seqB[i]) for i in range(240)]
say("   B: sum g^2 per day (distinct):", dict(sorted(collections.Counter(gB2).items())), "(the same function on relabelled roots)")
RES["nonlin"] = dict(g2=dict(collections.Counter(g2)), abs=dict(collections.Counter(ab)), nbits=dict(collections.Counter(nb)))
# g^2 is always forward: it is >= 0 by definition. By ring: depends on ring?
byring = collections.defaultdict(set)
seen=set()
for i in range(240):
    byring[len(ring(W,Rv[i]))].add(g2[i])
say("   g^2 per day by ring length:", {k: sorted(v) for k, v in sorted(byring.items())})

say("\n== 4. the second-order term at E12 (exact 12x12 integer matrices, rebuilt as in run1872)")
B12 = L.BASIS_MAT12; Bt = B12.T.astype(float); Bti = np.linalg.inv(Bt)
def split(M): return np.rint(Bti @ M @ Bt).astype(np.int64)
G = np.array(L.G_SPLIT12, dtype=np.int64)
th12 = np.zeros(12, dtype=np.int64); th12[:8] = th
C8o = L.word12(L.OUT_ORDER_8)
Ts = [split(L.refl12_root(-L.LINKS_INT[j] - th12) @ C8o) for j in range(4)]
W12 = np.zeros((12, 12), dtype=np.int64); W12[:8, :8] = W; W12[8:, 8:] = np.eye(4, dtype=np.int64)
say("Gram of the four links in the split basis (links 8..11):", G[8:, 8:].tolist(), "; E8 against links (all zero?):", bool((G[:8, 8:] == 0).all()))
Etick = [Ts[j] @ inv(W12) for j in range(4)]   # T = Etick W12
I12 = np.eye(12, dtype=np.int64)
Nn = [Etick[j] - I12 for j in range(4)]
assert all((Nn[j] @ Nn[j] @ Nn[j] == 0).all() for j in range(4))
Xt = [(2*Nn[j] - Nn[j] @ Nn[j]) // 2 for j in range(4)]
assert all(((2*Nn[j] - Nn[j] @ Nn[j]) % 2 == 0).all() for j in range(4))
for j in range(4):
    assert (Xt[j] @ Xt[j] @ Xt[j] == 0).all()
    assert (2 * Etick[j] == 2 * I12 + 2 * Xt[j] + Xt[j] @ Xt[j]).all()
X2 = [Xt[j] @ Xt[j] for j in range(4)]
say("X_tick^3 = 0 and E = 1 + X + X^2/2 hold for all four links (exact).")
# X^2 as a form: -2 <x, n_j> n_j ?
rng = np.random.default_rng(1900)
okform = True
for j in range(4):
    nj = np.zeros(12, dtype=np.int64); nj[8+j] = 1
    for _ in range(50):
        x = rng.integers(-5, 6, 12)
        pred = -2 * int(x @ G @ nj) * nj
        okform &= (X2[j] @ x == pred).all()
say("X_tick^2 x = -2 <x, n_j> n_j on random 12-vectors, all four links:", bool(okform))
# on E8 roots with zero levels
z = all((X2[j] @ np.concatenate([Rv[i], np.zeros(4, dtype=np.int64)]) == 0).all() for j in range(4) for i in range(240))
say("X_tick^2 on the 240 roots with zero levels is zero on all four links:", z, "  (so on a root alone the second-order term does nothing: it acts on the link-part of a state)")
# what T_j does to a level vector
for j in range(4):
    lv = []
    for k in range(4):
        e = np.zeros(12, dtype=np.int64); e[8+k] = 1
        lv.append((Ts[j] @ e)[8:].tolist())
    say(f"T_{j} on a unit level of link k (link parts of the image), k=0..3:", lv)
# dynamics of a thing with its level vector u: iterate T_j
def levels_after(order, a, nt):
    x = np.concatenate([a, np.zeros(4, dtype=np.int64)]); traj = [x[8:].copy()]
    for t in range(nt):
        for j in order: x = Ts[j] @ x
        traj.append(x[8:].copy())
    return x, traj
# (i) each link its own stack: T_j alone, 30 ticks from every root
ok = True; nets = collections.Counter()
for j in range(4):
    for i in range(240):
        x, traj = levels_after([j], Rv[i], 30)
        exp = np.zeros(4, dtype=np.int64); exp[j] = sum(seqA[i])
        ok &= (x[8:] == exp).all() and (x[:8] == Rv[i]).all()
say("T_j alone for 30 ticks from every root: levels = (0,..,net f_j,..0) on link j only and the root back; all j, all 240:", ok)
# per-tick level on link j: cumulative sum of bits -> a thing hops on link j by g each tick
# (ii) all four ticks in one round (T_3 T_2 T_1 T_0 per tick): what happens to the levels
for name_, order in (("T0 T1 T2 T3", [0,1,2,3]),):
    summ = collections.Counter(); sums = collections.Counter(); dirs = collections.Counter()
    for i in range(240):
        x, traj = levels_after(order, Rv[i], 30)
        lv = tuple(int(v) for v in x[8:]); summ[lv[0]+lv[1]+lv[2]+lv[3]] += 1; dirs[lv] += 1
    say("SLIP (kept): composing T_0 T_1 T_2 T_3 on one state for 30 rounds grows without bound (largest |sum of levels| %.2e): the link blocks do not commute and that composition is not the machine (each link has its own stack); not used." % max(abs(k) for k in summ))
    
# (iii) universal term: link content only. take u = levels (1,1,1,1) etc.
say("X_tick^2/2 on a pure level vector u (link j component): (1/2)(-2 <u, n_j>) n_j = sum_{k != j} u_k  n_j  (since <n_j,n_k> = -1 for k != j, 0 for k = j)")
for u in ([1,0,0,0],[0,1,0,0],[1,1,0,0],[1,1,1,1]):
    uu = np.concatenate([np.zeros(8, dtype=np.int64), np.array(u)])
    r = [(X2[j] @ uu)[8:].tolist() for j in range(4)]
    say("   u =", u, ": X_j^2 u for j=0..3 =", r, " (half of each is the second-order step)")
# (iv) the universal step per day: X_day^2 = 15 X_tick^2 ; echo as counts
Td = [mp(Ts[j], 30) for j in range(4)] if False else None
Tj30 = []
for j in range(4):
    M = np.eye(12, dtype=np.int64)
    for _ in range(30): M = Ts[j] @ M
    Tj30.append(M)
Nd = [Tj30[j] - I12 for j in range(4)]
Xd = [(2*Nd[j] - Nd[j] @ Nd[j]) // 2 for j in range(4)]
ok15 = all((Xd[j] @ Xd[j] == 15 * X2[j]).all() for j in range(4))
say("X_day^2 = 15 X_tick^2 (exact, all links):", bool(ok15), "; X_day on E8 roots: first-order only; X_day x = <x,-b> n_j on a root.")
# is the first-order ('own bit') directions: n_j each; the sum of four links
nsum = np.zeros(12, dtype=np.int64); nsum[8:] = 1
say("<sum n, sum n> in the links' form:", int(nsum @ G @ nsum), "(= 4*0 + 12*(-1) = -12: time-like); <n_j, sum n> =", int(np.eye(12,dtype=np.int64)[8]@G@nsum))
say("The second-order step on a state with link content u: link j gets sum_{k!=j} u_k per tick (counts); the same for every root label; for u = (m,m,m,m) it is 3m on each link, i.e. along the sum of the four links; for u on one link only it goes to the OTHER three links.")
RES["X2_form"] = "X_tick^2 x = -2<x,n_j>n_j ; zero on roots with zero levels"
# second-order: effect of the full T_j on a state a + u: levels evolve u' = T_j-block u + g(a) e_j
Blk = [Ts[j][8:, 8:] for j in range(4)]
say("link block of T_j (acts on levels):", [b.tolist() for b in Blk])
with open(os.path.join(HERE, "results.json"), "w") as f: json.dump(RES, f, indent=1, default=str)
with open(os.path.join(HERE, "out.txt"), "w") as f: f.write("\n".join(OUT) + "\n")

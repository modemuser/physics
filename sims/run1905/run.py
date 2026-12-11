"""run 1905: a chi and its opposite; the quaternion four. E8 only (machine); e2 reading is the observer side."""
import os, sys, json, itertools, random
sys.dont_write_bytecode = True
import numpy as np
from collections import Counter
HERE = os.path.dirname(os.path.abspath(__file__))
OUT = open(os.path.join(HERE, "out.txt"), "w")
def P(*a):
    s = " ".join(str(x) for x in a); print(s); OUT.write(s + "\n"); OUT.flush()
R = {}
# ---- E8, Bourbaki, simple-root coordinates
edges = [(1,3),(3,4),(4,5),(5,6),(6,7),(7,8),(2,4)]
C = 2*np.eye(8, dtype=np.int64)
for a,b in edges: C[a-1,b-1] = C[b-1,a-1] = -1
Cinv = np.rint(np.linalg.inv(C)).astype(np.int64); assert (C@Cinv == np.eye(8)).all()
I8 = np.eye(8, dtype=np.int64)
def refl(r): r = np.asarray(r, dtype=np.int64); return I8 - np.outer(r, C@r)
def ip(u, v): return np.asarray(u) @ C @ np.asarray(v)
S = [None] + [refl(I8[k]) for k in range(8)]
roots = {tuple(I8[k]) for k in range(8)}
frontier = list(roots)
while frontier:
    new = []
    for r in frontier:
        for k in range(1, 9):
            q = tuple(S[k] @ np.array(r))
            if q not in roots: roots.add(q); new.append(q)
    frontier = new
ROOTS = np.array(sorted(roots), dtype=np.int64); NR = len(ROOTS); assert NR == 240
IDX = {tuple(r): i for i, r in enumerate(ROOTS)}
NEG = np.array([IDX[tuple(-r)] for r in ROOTS])
GR = ROOTS @ C @ ROOTS.T          # Gram of all roots
THETA = np.array((2,3,4,6,5,4,3,2)); assert tuple(THETA) in IDX and (ROOTS @ C @ THETA).max() == 2
S_TH = refl(THETA)
def word(order):  # applied first to last, left-acting
    M = I8.copy()
    for k in order: M = (S_TH if k == 0 else S[k]) @ M
    return M
STD = [4,2,3,5,1,6,7,8,0]
def mpow_order(M, cap=400):
    X = M.copy()
    for n in range(1, cap+1):
        if (X == I8).all(): return n
        X = M @ X
    return None
def day(order_nodes, chi, alphas=ROOTS, nticks=30):
    """Run nticks ticks of the nine reflections (node 0 = reflection in THETA, as put in the tower).
    bit = <state after the s0 step, chi>. Returns bits [n_roots, nticks] and final state."""
    X = alphas.copy(); bits = np.zeros((len(alphas), nticks), dtype=np.int64)
    Cc = C @ chi
    for t in range(nticks):
        for k in order_nodes:
            if k == 0:
                # reading root chi replaces theta in the s0 step
                X = X @ refl(chi).T if False else X @ refl(chi).T
                bits[:, t] = X @ Cc
            else:
                X = X @ S[k].T
    return bits, X
P("run 1905: a chi with its opposite, and the quaternion four chi, I chi, J chi, K chi. E8 only.")
W = word(STD); Winv = np.rint(np.linalg.inv(W)).astype(np.int64)
C8 = word(STD[:-1])
# ---- F[chi][alpha]: day's net (30 ticks) of root alpha read with chi
Fchi = np.zeros((NR, NR), dtype=np.int64); orders = []
for ci in range(NR):
    chi = ROOTS[ci]; orders.append(mpow_order(refl(chi) @ C8))
    Fchi[ci] = day(STD, chi)[0].sum(1)
orders = np.array(orders); O30 = [i for i in range(NR) if orders[i] == 30]
P("reproduced: chi with order-30 turn:", len(O30), "(run 1903: 30)")
# ---- 1. chi and its opposite
P("\n1. chi and -chi")
same_turn = all((refl(ROOTS[i]) == refl(ROOTS[NEG[i]])).all() for i in range(NR))
P("s_(-chi) == s_chi as matrices, all 240:", same_turn, "; so W_(-chi) = W_chi, same turn, same state trajectory")
P("F[-chi] == -F[chi] for all 240:", all((Fchi[NEG[i]] == -Fchi[i]).all() for i in range(NR)))
bits_p, X_p = day(STD, ROOTS[0]); bits_m, X_m = day(STD, ROOTS[NEG[0]])
P("same final state for chi, -chi:", (X_p == X_m).all(), "; bits of -chi = - bits of chi tick by tick:", (bits_m == -bits_p).all())
# (a) starting root -alpha
ba, Xa = day(STD, THETA, alphas=ROOTS); bm, Xm = day(STD, THETA, alphas=-ROOTS)
P("(a) bit sequence of -alpha = minus that of alpha, tick by tick (all 240):", (bm == -ba).all(), "; state of -alpha = - state of alpha:", (Xm == -Xa).all())
# ---- reading of four numbers (observer's side)
def classify(Fm):  # Fm [4, n]; returns counts zero/rest/light/time/space
    f = Fm.astype(np.int64); e2 = sum(f[i]*f[j] for i in range(4) for j in range(i+1, 4))
    zero = (f == 0).all(0); rest = (f == f[0]).all(0) & ~zero
    light = (e2 == 0) & ~zero & ~rest
    time = (e2 > 0) & ~rest; space = e2 < 0
    return dict(zero=int(zero.sum()), rest=int(rest.sum()), light=int(light.sum()), time=int(time.sum()), space=int(space.sum())), e2
def tally(rows, label):
    tot = Counter(); tn = 0; ranks = Counter(); lo = {k: 10**9 for k in ("zero","rest","light","time","space")}; hi = dict.fromkeys(lo, 0)
    for Fm, rk in rows:
        c, _ = classify(Fm); tot.update(c); tn += 1; ranks[rk] += 1
        for k in c: lo[k] = min(lo[k], c[k]); hi[k] = max(hi[k], c[k])
    P(f"  {label}: n={tn}; ranks {dict(ranks)}; mean per choice of 240 roots:", {k: round(tot[k]/tn, 2) for k in lo}, "min", lo, "max", hi)
    return {"n": tn, "ranks": dict(ranks), "mean": {k: tot[k]/tn for k in lo}, "min": lo, "max": hi}
def rank_of(chis): return int(np.linalg.matrix_rank(Fchi[list(chis)]))
# ---- 2. Our frame
P("\n2. Our frame (chi1, -chi1, chi2, -chi2) and (chi1, chi1, chi2, chi2)")
pairs30 = [(a, b) for a in O30 for b in O30]; pairs240 = [(a, b) for a in range(NR) for b in range(NR)]
R["owner"] = {}
for nm, pl in (("class of 30, all ordered pairs", pairs30), ("all 240, all ordered pairs", pairs240)):
    P(" ", nm, len(pl))
    r1 = tally(((np.array([Fchi[a], -Fchi[a], Fchi[b], -Fchi[b]]), rank_of((a, b))) for a, b in pl), "opposite as minus: (a,-a,b,-b)")
    r2 = tally(((np.array([Fchi[a], Fchi[a], Fchi[b], Fchi[b]]), rank_of((a, b))) for a, b in pl), "opposite read round: (a,a,b,b)")
    R["owner"][nm] = {"(a,-a,b,-b)": r1, "(a,a,b,b)": r2}
# T and e2 identities, numerically
chk = True
for a, b in pairs240[::37]:
    f = np.array([Fchi[a], -Fchi[a], Fchi[b], -Fchi[b]]); T = f.sum(0)
    _, e2 = classify(f); chk &= bool((T == 0).all() and (e2 == -(Fchi[a]**2 + Fchi[b]**2)).all())
    g = np.array([Fchi[a], Fchi[a], Fchi[b], Fchi[b]]); _, e2g = classify(g)
    chk &= bool((g.sum(0) == 2*(Fchi[a]+Fchi[b])).all() and (e2g == Fchi[a]**2 + 4*Fchi[a]*Fchi[b] + Fchi[b]**2).all())
P("by-hand formulas T=0, e2=-(a^2+b^2); T=2(a+b), e2=a^2+4ab+b^2 hold on every 37th pair:", chk)
R["owner_formulas_ok"] = chk
# ---- 3. quaternion structure
P("\n3. quaternion triple I, J, K on E8")
# orthonormal coordinates of Bourbaki simple roots
A = np.zeros((8, 8))
A[0] = [.5,-.5,-.5,-.5,-.5,-.5,-.5,.5]; A[1] = [1,1,0,0,0,0,0,0]
for k in range(2, 8):
    A[k, k-1] = 1; A[k, k-2] = -1
assert np.allclose(A @ A.T, C)
E = ROOTS @ A    # roots in orthonormal coordinates
def left(u):  # left multiplication by unit u on pairs of quaternions (rows = coords)
    def qm(p, q):
        a1,b1,c1,d1 = p; a2,b2,c2,d2 = q
        return np.array([a1*a2-b1*b2-c1*c2-d1*d2, a1*b2+b1*a2+c1*d2-d1*c2, a1*c2-b1*d2+c1*a2+d1*b2, a1*d2+b1*c2-c1*b2+d1*a2])
    M = np.zeros((8, 8))
    for j in range(8):
        e = np.zeros(8); e[j] = 1
        M[:4, j] = qm(u, e[:4]); M[4:, j] = qm(u, e[4:])
    return M
def to_simple(M):  # matrix acting on column coords -> integer matrix acting on simple-root coordinate columns
    # root r (coords c in simple basis) has orthonormal row vector c @ A; image row = (c@A) @ M.T ; new c = that @ A^-1
    T = A @ M.T @ np.linalg.inv(A)
    Ti = np.rint(T).astype(np.int64); assert np.allclose(T, Ti), "not integral"
    return Ti.T      # column action: c -> Ti.T c
Iq = to_simple(left([0,1,0,0])); Jq = to_simple(left([0,0,1,0])); Kq = to_simple(left([0,0,0,1]))
def preserves(M): return all(tuple(M @ r) in IDX for r in ROOTS)
P("I, J, K integral on the root lattice, map roots to roots:", preserves(Iq), preserves(Jq), preserves(Kq))
P("I^2=J^2=K^2=-1:", (Iq@Iq == -I8).all(), (Jq@Jq == -I8).all(), (Kq@Kq == -I8).all(), "; IJ=K:", (Iq@Jq == Kq).all(), "; JK=I:", (Jq@Kq == Iq).all(), "; isometries:", all((M.T@C@M == C).all() for M in (Iq, Jq, Kq)))
# commutation / normalising with the tick W
Q8 = [s*M for s in (1, -1) for M in (I8, Iq, Jq, Kq)]
def inQ8(M): return any((M == q).all() for q in Q8)
P("W commutes with I, J, K:", [(W@M == M@W).all() for M in (Iq, Jq, Kq)], "; W Q8 W^-1 = Q8:", all(inQ8(W@M@Winv) for M in (Iq, Jq, Kq)))
# centraliser of the triple in W(E8): maps g with gI=Ig, gJ=Jg determined by images of two module generators
def span_basis(r):
    return [ROOTS[IDX[tuple(r)]], Iq@r, Jq@r, Kq@r]
found = None
for i in range(NR):
    for j in range(NR):
        B = np.array(span_basis(ROOTS[i]) + span_basis(ROOTS[j]))   # rows
        if abs(np.linalg.det(B.astype(float))) > 0.5: found = (i, j, B); break
    if found: break
ig, jg, B = found; detB = int(round(np.linalg.det(B.astype(float))))
P("module generators: roots", ig, jg, "; their Q8-orbits span a sublattice of index |det| =", abs(detB), "in E8 (a basis of the module if 1)")
Binv = np.linalg.inv(B.astype(float))
# g (column action) with g B_row^T... find g with g @ B.T = Y.T  where Y rows = images
Cent = 0; Cent_list = []
Bt = B.T.astype(float); Bti = np.linalg.inv(Bt)
imgs1 = np.array([ [Iq**0 @ ROOTS[ig] if False else ROOTS[ig]] ])  # placeholder
for a in range(NR):
    ia = [ROOTS[a], Iq@ROOTS[a], Jq@ROOTS[a], Kq@ROOTS[a]]
    for b in range(NR):
        if GR[a, b] != GR[ig, jg]: continue
        ib = [ROOTS[b], Iq@ROOTS[b], Jq@ROOTS[b], Kq@ROOTS[b]]
        Y = np.array(ia + ib).T.astype(float)
        g = Y @ Bti
        gi = np.rint(g).astype(np.int64)
        if not np.allclose(g, gi): continue
        if not (gi.T @ C @ gi == C).all(): continue
        if all(tuple(gi @ r) in IDX for r in ROOTS) and (gi@Iq == Iq@gi).all() and (gi@Jq == Jq@gi).all():
            Cent += 1
WORD = 696729600
P("centraliser of (I,J,K) in W(E8) (isometries commuting with I and J; includes -1):", Cent, "-> conjugates of this triple under W(E8):", WORD // Cent if Cent and WORD % Cent == 0 else ("%d/%d" % (WORD, Cent)))
R["q"] = {"centraliser": Cent, "index": WORD / Cent if Cent else None}
# (ii) the four
orb = lambda i: [i, IDX[tuple(Iq@ROOTS[i])], IDX[tuple(Jq@ROOTS[i])], IDX[tuple(Kq@ROOTS[i])]]
P("chi, I chi, J chi, K chi mutually perpendicular (all 240 chi):", all(GR[o[a], o[b]] == 0 for i in range(NR) for o in [orb(i)] for a in range(4) for b in range(a+1, 4)))
fours = {}
for i in range(NR):
    o = orb(i); key = frozenset(o + [int(NEG[x]) for x in o]); fours.setdefault(key, o)
P("distinct fours with opposites (Q8-orbits of roots):", len(fours), "; each of size", set(len(k) for k in fours))
fl = list(fours.values()); R["q"]["n_fours"] = len(fl)
n30 = [sum(orders[x] == 30 for x in o) for o in fl]
P("fours by number of members (of the 4) with day = 30 ticks:", dict(Counter(n30)), "; chi in class of 30 pairwise perpendicular: pairs of O30 with ip 0:", sum(1 for a in O30 for b in O30 if GR[a, b] == 0))
P("orders of the four turns, by four (order tuple sorted: count):", dict(Counter(tuple(sorted(int(orders[x]) for x in o)) for o in fl)))
# (iii) bit sequences as starting roots: the four bit sequences of one alpha: day read with theta... starting root chi_i
P("(iii)(a) starting roots: for the four chi_i fed as alpha, bits (THETA reading) net:")
fnet = day(STD, THETA)[0].sum(1)
P("   nets over the 30 fours (sorted tuples count, top 8):", Counter(tuple(sorted(int(fnet[x]) for x in o)) for o in fl).most_common(8))
P("   distinct bit sequences among the 240 roots:", len({tuple(r) for r in ba}), "; of the 8 roots of a four, bits of -x = -bits of x: holds (shown above)")
# (iv) the four numbers per root: reading roots chi,Ichi,Jchi,Kchi
P("\n(iv) the four numbers per alpha from the reading roots (chi, I chi, J chi, K chi): E8 only, one day each")
rows = []; allrank = Counter()
for o in fl:
    Fm = Fchi[o]; rk = int(np.linalg.matrix_rank(Fm)); rows.append((Fm, rk))
R["q"]["all"] = tally(rows, "30 quaternion fours, all 240 alpha")
Tcount = Counter(); 
for Fm, _ in rows: Tcount.update((Fm.sum(0)).tolist())
P("  own time T = f1+f2+f3+f4 over (four, alpha): zero for", Tcount[0], "of", 30*NR, "; range", min(Tcount), max(Tcount))
P("  all four equal (at rest) or zero counted above; the distinct quadruples per four (mean):", np.mean([len({tuple(c) for c in Fm.T}) for Fm, _ in rows]))
# sign patterns: opposites used for backward links: flip subsets (mod global sign)
P("  flipping signs (backward links), 8 classes mod global sign, mean counts per four:")
R["q"]["flips"] = {}
for s in itertools.product((1, -1), repeat=4):
    if s[0] != 1: continue
    sg = np.array(s)[:, None]
    tot = Counter()
    for Fm, _ in rows: tot.update(classify(sg*Fm)[0])
    P("   signs", s, {k: round(tot[k]/30, 1) for k in ("zero","rest","light","time","space")})
    R["q"]["flips"][str(s)] = {k: tot[k]/30 for k in tot}
# order-30-only variant: the other fours in this orbit under the tick? conjugate Q8 by random Weyl elements
rng = random.Random(5); gens = [S[k] for k in range(1, 9)]
best = {"n30max": 0}
cnt_all30 = 0; ntry = 0; maxn30 = Counter(); lightfrac = []
for t in range(60):
    g = I8.copy()
    for _ in range(40): g = rng.choice(gens) @ g
    gi = np.rint(np.linalg.inv(g)).astype(np.int64)
    I2, J2 = g@Iq@gi, g@Jq@gi
    orb2 = lambda i: [i, IDX[tuple(I2@ROOTS[i])], IDX[tuple(J2@ROOTS[i])], IDX[tuple((I2@J2)@ROOTS[i])]]
    seen_k = set(); mx = 0; all30 = 0
    for i in range(NR):
        o = orb2(i); k = frozenset(o + [int(NEG[x]) for x in o])
        if k in seen_k: continue
        seen_k.add(k); n = sum(orders[x] == 30 for x in o); mx = max(mx, n); all30 += (n == 4)
    maxn30[mx] += 1; cnt_all30 += all30; ntry += 1
P("\nrandom Weyl conjugates of the triple (60 draws, 30 fours each): max number of order-30 members in any four:", dict(maxn30), "; fours with all four of order 30:", cnt_all30)
R["q"]["conj_max_n30"] = dict(maxn30); R["q"]["conj_all30"] = cnt_all30
# (4) relation to owner: chi, I chi, -chi, -I chi
P("\n4. Our (chi1,-chi1,chi2,-chi2) with chi2 = I chi1 (two lines, one plane) vs adding J:")
rows2 = []
for o in fl:
    for a, b in ((o[0], o[1]), (o[0], o[2])):
        rows2.append((np.array([Fchi[a], -Fchi[a], Fchi[b], -Fchi[b]]), rank_of((a, b))))
R["q"]["owner_with_I"] = tally(rows2, "(a,-a,b,-b) with b from I chi or J chi")
P("  rank of the four b-vectors of (chi, I chi, J chi, K chi): 4 for", sum(1 for _, r in rows if r == 4), "of 30; rank of (chi, I chi) pairs:", Counter(rank_of((o[0], o[1])) for o in fl))
def san(o):
    if isinstance(o, dict): return {str(k): san(v) for k, v in o.items()}
    if isinstance(o, (list, tuple)): return [san(v) for v in o]
    if hasattr(o, "tolist"): return o.tolist()
    return o
json.dump(san(R), open(os.path.join(HERE, "results.json"), "w"), indent=1)

"""run 1903: four chi (chi) fed to the E8 tick; machine side only. Self-contained."""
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
P("run 1903: four chi fed to the E8 tick. machine side only (no E12, no position).")
# sanity: standard theta tick equals W = s_theta c8
W = word(STD); R["order_W_theta"] = mpow_order(W)
bits, X = day(STD, THETA)
P("standard tick: order of W =", R["order_W_theta"], "; bits range", bits.min(), bits.max(), "; final state == W^30 alpha:", (X == ROOTS @ np.linalg.matrix_power(W, 30).T).all())
f_std = bits.sum(1)
c = np.array([f_std[IDX[tuple(I8[k])]] for k in range(8)]); b = Cinv @ c
P("day's shift f linear? f = <alpha,b>:", (ROOTS @ C @ b == f_std).all(), "b =", tuple(b), "<b,b> =", int(b@C@b), " (file: B_A=(-3,-6,-8,-15,-10,-6,-3,-1), <b,b>=30)")
R["theta_day"] = {"b": b.tolist(), "bb": int(b@C@b)}
# (a) starting root
P("\n(a) feed a root alpha, 30 ticks: bit sequence, net, ring")
Wm = [np.linalg.matrix_power(W, k) for k in range(31)]
ring_sizes = Counter(); 
seen = set(); rings = []
for i in range(NR):
    if i in seen: continue
    cyc = [i]; j = IDX[tuple(W @ ROOTS[i])]
    while j != i: cyc.append(j); j = IDX[tuple(W @ ROOTS[j])]
    seen.update(cyc); rings.append(len(cyc))
P("rings of W on the 240 roots (length: count):", dict(Counter(rings)))
P("example: alpha_1 bits", bits[IDX[tuple(I8[0])]].tolist(), "net", int(f_std[IDX[tuple(I8[0])]]))
P("distribution of net f over 240 roots:", dict(sorted(Counter(f_std.tolist()).items())))
R["a_net_hist"] = {str(k): v for k, v in sorted(Counter(f_std.tolist()).items())}
P("bits take values", sorted(set(bits.ravel().tolist())), "; roots with a bit sequence different from every other:", len({tuple(r) for r in bits}))
# (b) reading root chi
P("\n(b) reading root chi replaces theta: W_chi = s_chi c8")
C8 = word(STD[:-1])
Fchi = np.zeros((NR, NR), dtype=np.int64)  # Fchi[chi_index, alpha_index] day net over 30 ticks
orders = []; bnorm = []; lin_ok = 0
for ci in range(NR):
    chi = ROOTS[ci]
    Wc = refl(chi) @ C8
    o = mpow_order(Wc); orders.append(o)
    bits_c, Xc = day([4,2,3,5,1,6,7,8,0], chi)
    f = bits_c.sum(1); Fchi[ci] = f
    cc = np.array([f[IDX[tuple(I8[k])]] for k in range(8)]); bc = Cinv @ cc
    if (ROOTS @ C @ bc == f).all(): lin_ok += 1
    bnorm.append(int(bc @ C @ bc))
P("order of W_chi over the 240 chi (order: count):", dict(sorted(Counter(orders).items())))
P("f_chi linear in alpha for", lin_ok, "of 240; <b_chi,b_chi> (value: count):", dict(sorted(Counter(bnorm).items())))
R["b_orders"] = {str(k): v for k, v in sorted(Counter(orders).items())}
R["b_norms"] = {str(k): v for k, v in sorted(Counter(bnorm).items())}
ci_theta = IDX[tuple(THETA)]
P("chi = theta reproduces the standard day:", (Fchi[ci_theta] == f_std).all())
# which chi have order 30: relation to theta by ip
o30 = [i for i in range(NR) if orders[i] == 30]
P("chi of order 30:", len(o30), "; their <chi,theta> values:", dict(sorted(Counter(GR[o30, ci_theta].tolist()).items())))
P("distinct rows F_chi:", len({tuple(r) for r in Fchi}), "of 240; rank of F (240x240) =", np.linalg.matrix_rank(Fchi))
R["distinct_rows_F"] = len({tuple(r) for r in Fchi}); R["rank_F"] = int(np.linalg.matrix_rank(Fchi))
for v in sorted(set(GR[:, ci_theta].tolist())):
    sel = [i for i in range(NR) if GR[i, ci_theta] == v]
    P(f"  <chi,theta>={v}: n={len(sel)} orders", dict(sorted(Counter(orders[i] for i in sel).items())), "bnorms", dict(sorted(Counter(bnorm[i] for i in sel).items())))
# (c) 256 orientations
P("\n(c) the 256 orientations of the nine reflections (theta reading)")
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
Bor = []; ordw = []; Wo_set = set()
for orient in itertools.product((0,1), repeat=8):
    od = topo(orient)
    Wo = word(od); ordw.append(mpow_order(Wo))
    bt, _ = day(od, THETA); f = bt.sum(1)
    cc = np.array([f[IDX[tuple(I8[k])]] for k in range(8)]); bo = Cinv @ cc
    assert (ROOTS @ C @ bo == f).all()
    Bor.append((bo, f))
P("order of the Coxeter product over 256 orientations:", dict(Counter(ordw)), "; <b,b> over 256:", dict(Counter(int(b_@C@b_) for b_, _ in Bor)))
Fo = np.array([f for _, f in Bor]); Bo = np.array([b_ for b_, _ in Bor])
P("distinct b over 256:", len({tuple(x) for x in Bo}), "; distinct f-rows:", len({tuple(x) for x in Fo}))
R["orient"] = {"orders": dict(Counter(ordw)), "distinct_b": len({tuple(x) for x in Bo})}
Gb = Bo @ C @ Bo.T
P("mutual products <b_i,b_j> over 256 (value:count):", dict(sorted(Counter(Gb[np.triu_indices(256,1)].tolist()).items())))
# ---- fours
def e2(Q):  # Q [4, n]
    s = Q.sum(0); return (s*s - (Q*Q).sum(0))//2
def stats(Q):
    d = {}
    d["distinct"] = len({tuple(c) for c in Q.T}); d["rank"] = int(np.linalg.matrix_rank(Q.astype(float)))
    E = e2(Q); d["e2>0"] = int((E>0).sum()); d["e2=0"] = int((E==0).sum()); d["e2<0"] = int((E<0).sum())
    d["rest(all equal)"] = int((Q == Q[0]).all(0).sum()); d["zero(all 0)"] = int((Q==0).all(0).sum())
    d["spanZ_index"] = None
    return d
def lattice_index(Q):
    # index of Z-span of the 240 quadruples in Z^4 (via Smith-like gcd of 4x4 minors; cheap: use hermite via sympy-free gcd of dets)
    import math
    cols = Q.T; g = 0
    for sel in itertools.combinations(range(0, len(cols)), 4):
        pass
    return None
# ---- (2i) fours of roots by mutual product
P("\n(2i) fours of chi with equal mutual product <chi_i,chi_j> = p, i != j")
res_fours = {}
adj = {p: (GR == p) for p in (-1, 0, 1)}
def cliques4(A, lines_only=False):
    n = len(A); out = []
    nb = [np.nonzero(A[i])[0] for i in range(n)]
    for i in range(n):
        for j in nb[i]:
            if j <= i: continue
            cj = nb[i][np.isin(nb[i], nb[j])]; cj = cj[cj > j]
            for k in cj:
                ck = cj[np.isin(cj, nb[k])]; ck = ck[ck > k]
                for l in ck: out.append((i, j, k, l))
    return out
for p in (-1, 1, 0):
    cl = cliques4(adj[p]); res_fours[p] = cl
    P(f"  p={p}: unordered fours of roots: {len(cl)}")
    R[f"fours_p{p}"] = len(cl)
# p=0 inside frames: lines
P("  p=0 line-quadruples (signs aside):", len(res_fours[0]) // 16, "(x16 sign choices)")
# 2025 frames: 8-cliques among 120 lines
pos = [i for i in range(NR) if tuple(ROOTS[i]) < tuple(-ROOTS[i])]
orth = (GR[np.ix_(pos, pos)] == 0)
cnt8 = 0; frames = []
def ext(cl, cand):
    global cnt8
    if len(cl) == 8: frames.append(tuple(cl)); return
    for t, v in enumerate(cand):
        ext(cl + [v], [w for w in cand[t+1:] if orth[v, w]])
ext([], list(range(len(pos))))
P("  orthogonal frames of 8 (line sets):", len(frames), "(file: 2025)"); R["frames"] = len(frames)
fr_q = set()
for fr in frames:
    for q in itertools.combinations(fr, 4): fr_q.add(q)
P("  line-quadruples lying inside some frame:", len(fr_q), "of", len(res_fours[0])//16)
R["frame_fours"] = len(fr_q)
# classify orthogonal fours by number of roots in their span
def span_roots(q):
    M = ROOTS[list(q)].astype(float)
    Pj = M.T @ np.linalg.pinv(M.T)
    d = ROOTS.astype(float) @ Pj.T - ROOTS
    return int((np.abs(d).sum(1) < 1e-6).sum())
lineq = [tuple(sorted(set(pos.index(i) if i in pos else pos.index(NEG[i]) for i in q))) for q in res_fours[0] if all(i in pos for i in q)]
cls = Counter(span_roots([pos[x] for x in q]) for q in lineq)
P("  orthogonal line-fours by roots in their span (count of roots: fours):", dict(cls), "; frame-fours:", Counter(span_roots([pos[x] for x in q]) for q in fr_q))
R["ortho_span_classes"] = {str(k): v for k, v in cls.items()}
# ---- (3) for each four: Q = F rows
def evalfour(rows, F=Fchi): return F[list(rows)]
random.seed(1903)
def summarize(name, quads, F, sample=None):
    qs = quads if sample is None or len(quads) <= sample else random.sample(quads, sample)
    agg = Counter(); best = []
    for q in qs:
        Q = F[list(q)]; s = stats(Q)
        key = (s["distinct"], s["rank"], s["e2=0"] > 0, s["e2>0"] > 0 and s["e2<0"] > 0)
        agg[(s["distinct"], s["rank"])] += 1
        best.append((s["distinct"], s["rank"], -s["rest(all equal)"], q, s))
    best.sort(key=lambda t: (-t[0], -t[1], t[2]))
    P(f"  {name}: {len(qs)} fours (sample)" if sample and len(quads) > sample else f"  {name}: {len(qs)} fours", "(distinct quadruples, rank) -> count:", dict(sorted(agg.items())))
    return best
P("\n(3) the four days of each natural four; f_j(alpha) = day net with chi chi_j; quadruple per root")
b1 = summarize("p=1", res_fours[1], Fchi, 4000)
b0 = summarize("p=0 (all orthogonal fours of roots)", res_fours[0], Fchi, 4000)
bf = summarize("p=0 inside frames (root fours, signs of the first line only: + )", [tuple(pos[x] for x in q) for q in sorted(fr_q)], Fchi, 4000)
P("  p=-1: none (Gram 3I-J has eigenvalue -1: not positive); computed count above:", len(res_fours[-1]))
# (2ii) tick-related and C4 fours
P("\n(2ii) fours related by the tick: 30 is not divisible by 4, so no closed orbit of 4 under W (order 30).")
Wsteps = {}
for a in (1,2,3,5,6,7,8):
    qs = []
    for ci in range(NR):
        idxs = [ci]
        for m in range(1, 4): idxs.append(IDX[tuple(np.linalg.matrix_power(W, a*m) @ ROOTS[ci])])
        if len(set(idxs)) == 4: qs.append(tuple(idxs))
    S_ = Counter()
    for q in qs:
        s = stats(Fchi[list(q)]); S_[(s["distinct"], s["rank"])] += 1
    gram = Counter(tuple(sorted(GR[q[i], q[j]] for i in range(4) for j in range(i+1, 4))) for q in qs)
    P(f"  chi, W^{a}chi, W^{2*a}chi, W^{3*a}chi: {len(qs)} fours; (distinct,rank):", dict(S_), "; mutual products:", len(gram), "patterns, e.g.", list(gram.items())[:2])
# C4: Coxeter element of A3 on nodes 1,3,4 (order 4)
A3 = S[4] @ S[3] @ S[1]; P("  order-4 Weyl element (Coxeter of A3 on nodes 1,3,4): order", mpow_order(A3))
qs = []
for ci in range(NR):
    idxs = [ci]; v = ROOTS[ci]
    for m in range(3): v = A3 @ v; idxs.append(IDX[tuple(v)])
    if len(set(idxs)) == 4: qs.append(tuple(idxs))
S_ = Counter(); 
for q in qs: s = stats(Fchi[list(q)]); S_[(s["distinct"], s["rank"])] += 1
pat = Counter(tuple(sorted(GR[q[i], q[j]] for i in range(4) for j in range(i+1,4))) for q in qs)
P(f"  4-orbits of that C4 acting on chi: {len(qs)} fours; (distinct,rank):", dict(S_), "; mutual-product patterns:", dict(pat))
# (2iii) four orientations
P("\n(2iii) four orientations (chi fixed = theta): four days b_j")
for p_ in sorted(set(Gb[np.triu_indices(256,1)].tolist())):
    pass
vals = sorted(set(Gb[np.triu_indices(256,1)].tolist()))
for p_ in vals:
    A = (Gb == p_); np.fill_diagonal(A, False)
    cl = cliques4(A); R[f"orient_fours_p{p_}"] = len(cl)
    if cl:
        samp = cl if len(cl) <= 3000 else random.sample(cl, 3000)
        agg = Counter(); 
        for q in samp:
            s = stats(Fo[list(q)]); agg[(s["distinct"], s["rank"])] += 1
        P(f"  mutual <b_i,b_j>={p_}: {len(cl)} fours of orientations; (distinct,rank) of 240 quadruples:", dict(agg))
    else: P(f"  mutual <b_i,b_j>={p_}: 0 fours")
# ---- all four equal
Q = np.tile(Fchi[ci_theta], (4, 1)); s = stats(Q)
P("\nall four chi = theta (same four times):", s, "-> every root: four equal numbers; sum_{i<j}f_if_j = 6 f^2 >= 0 for all; no spread")
# ---- best fours: detail
def detail(name, row):
    d, r, nr, q, s = row; Q = Fchi[list(q)]
    P(f"  best of {name}: chi", [tuple(ROOTS[i]) for i in q], "mutual", sorted(set(GR[q[i], q[j]] for i in range(4) for j in range(i+1,4))), s)
    return Q
P("\nbest fours (by distinct quadruples, then rank):")
bestlist = []
for nm, bl in (("p=1", b1), ("p=0", b0), ("p=0 in frames", bf)):
    Q = detail(nm, bl[0]); bestlist.append((nm, bl[0][3], Q))
# best by classes: how many of the sampled fours give 240 distinct
for nm, bl in (("p=1", b1), ("p=0", b0), ("p=0 in frames", bf)):
    P(f"  {nm}: fours with 240 distinct quadruples:", sum(1 for t in bl if t[0] == 240), "of", len(bl), "; with rank 4:", sum(1 for t in bl if t[1] == 4))
    R[f"best_{nm}"] = {"n240": sum(1 for t in bl if t[0] == 240), "n": len(bl), "rank4": sum(1 for t in bl if t[1] == 4)}
# ---- (3b) the 240 quadruples as a lattice: is the image of the roots a 4-dim root-like set?
P("\n(3b) for the best four of each kind: lattice, sum, differences, forms")
for nm, q, Q in bestlist:
    cols = {tuple(c) for c in Q.T}
    A = np.array(sorted(cols))
    # Z-span index in Z^4 via gcd of 4x4 minors of a few random 4-subsets
    from math import gcd
    g = 0
    rr = random.Random(5)
    for _ in range(2000):
        sub = A[rr.sample(range(len(A)), 4)]
        g = gcd(g, int(round(np.linalg.det(sub.astype(float)))))
    Sm = Q.sum(0); D = Q[0] - Q[1:]
    E = e2(Q); P2 = (Q*Q).sum(0)
    P(f"  {nm}: distinct {len(cols)}; span rank {np.linalg.matrix_rank(A.astype(float))}; gcd of sampled 4x4 minors (lattice index) {g}")
    P("    sum T=f1+..+f4 hist:", dict(sorted(Counter(Sm.tolist()).items())))
    P("    e2=sum_{i<j} f_i f_j hist:", dict(sorted(Counter(E.tolist()).items())))
    P("    p2=sum f_i^2 hist:", dict(sorted(Counter(P2.tolist()).items())))
    P("    spatial spread max|f_i - mean| hist (f_i*4 - T abs max):", dict(sorted(Counter(np.abs(4*Q - Sm).max(0).tolist()).items())))
    # item 5 reading: Gram 0 diag, -1 off: v^2 = -2 e2
    at_rest = int((D == 0).all(0).sum()); light = int((E == 0).sum()); tl = int((E > 0).sum()); sl = int((E < 0).sum())
    P(f"    reading (observer side, labelled): at rest (all equal): {at_rest}; light-like (e2=0): {light} (of which all zero: {int((Q==0).all(0).sum())}); time-like (e2>0): {tl}; space-like (e2<0): {sl}")
    R["reading_"+nm] = {"rest": at_rest, "light": light, "time": tl, "space": sl, "distinct": len(cols)}
    # the best four in E8 itself: does the map alpha -> (f) match the root's own 4 coords? compare Q Gram against a rank-4 projection
    # linear map L: Z^8 -> Z^4; the quadratic e2 pulled back to E8
    L = np.array([Cinv @ np.array([Fchi[i][IDX[tuple(I8[k])]] for k in range(8)]) for i in q])  # b_j rows
    P("    b_j Gram (the four fixed vectors):", (L @ C @ L.T).tolist())
json.dump(R, open(os.path.join(HERE, "results.json"), "w"), indent=1, default=int)
P("done")

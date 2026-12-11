"""run 1908: the latch (E2) turns the chi four times. E8 only; (T, e2) = observer's reading (labelled)."""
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
P("run 1908. W order", mord(W), "; b =", b.tolist(), "<b,b> =", ip(b, b), "; W b = b:", bool((W @ b == b).all()))
# ---------------- 1. E1, E2, E3, E4
P("\n1. the storeys from the diagram (nodes 1..n of Bourbaki E8; edges", edges, ")")
def group(gens, cap=200000):
    G = {I8.tobytes(): I8}; fr = [I8]
    while fr:
        new = []
        for g in fr:
            for s in gens:
                h = s @ g; k = h.tobytes()
                if k not in G: G[k] = h; new.append(h)
        fr = new
        if len(G) > cap: break
    return list(G.values())
for n in range(1, 5):
    sub = {tuple(r) for r in ROOTS if all(r[k] == 0 for k in range(n, 8))}
    joined = [(a,c) for a,c in edges if a <= n and c <= n]
    G = group([S[k] for k in range(1, n+1)])
    P(f"  E{n}: nodes 1..{n}, joined pairs {joined}, roots {len(sub)}, |W| = {len(G)}")
    R[f"E{n}"] = {"joined": joined, "roots": len(sub), "weyl_order": len(G)}
P("  E1 = A1 (2 roots, W of 2); E2 = nodes 1,2 not joined: A1 x A1 (4 roots, |W| = 4); E3 = A2 (nodes 1-3) x A1 (node 2): 8 roots, |W| = 6*2 = 12; E4 = chain 1-3-4-2 = A4: 20 roots, |W| = 120 = 5!")
# ---------------- 2. by hand statements
P("\n2. the latch: a1 = root 1, a2 = root 2")
a1, a2 = I8[0], I8[1]; S1, S2 = S[1], S[2]
P("  <a1,a2> =", ip(a1, a2), "; s1 s2 = s2 s1:", bool((S1@S2 == S2@S1).all()))
H = [I8, S1, S1@S2, S2]
P("  four elements 1, s1, s1s2, s2 distinct:", len({h.tobytes() for h in H}) == 4, "; group generated has", len(group([S1, S2])), "elements; s1 a1 = -a1:", bool((S1@a1 == -a1).all()), "; s1 a2 = a2:", bool((S1@a2 == a2).all()), "; s2 a2 = -a2:", bool((S2@a2 == -a2).all()))
c1, c2 = ip(a1, b), ip(a2, b)
P("  c1 = f(a1) =", c1, ", c2 = f(a2) =", c2)
Wc = [np.rint(np.linalg.inv(h) @ W @ h).astype(np.int64) for h in H]   # tower g^-1 W g (conjugate)
P("  conjugated towers g^-1 W g, orders:", [mord(w) for w in Wc])
# f(g alpha) = <g alpha, b> = <alpha, g^-1 b>; g is an involution so g^-1 b = g b
bs = [h @ b for h in H]
P("  fixed vectors g b (g^-1 = g), squared lengths:", [ip(v, v) for v in bs], " sum =", sum(ip(v, v) for v in bs))
G4 = np.array([[ip(u, v) for v in bs] for u in bs]); P("  Gram <b_g, b_h> (order 1, s1, s1s2, s2):\n", G4)
P("  by hand: <b,s1b> = 30 - c1^2 =", 30 - c1**2, "; <b,s2b> = 30 - c2^2 =", 30 - c2**2, "; <b,s1s2b> = 30 - c1^2 - c2^2 =", 30 - c1**2 - c2**2, "; <s1b,s2b> = same =", ip(bs[1], bs[3]))
Ftow = []
# direct check of the conjugated tower: read vector g^-1 theta, day sum = f(g alpha)
fdir = lambda a, h: sum(int(a @ np.linalg.matrix_power(np.rint(np.linalg.inv(h) @ W @ h).astype(np.int64), t).T @ C @ (np.rint(np.linalg.inv(h)).astype(np.int64) @ THETA)) for t in range(1, 31))
f0 = lambda a: ip(a, b)
F4 = np.array([[f0(h @ a) for h in H] for a in ROOTS])     # the frame: f(alpha), f(s1 alpha), f(s1 s2 alpha), f(s2 alpha)
okdir = all(fdir(ROOTS[i], H[j]) == F4[i, j] for i in range(0, 240, 7) for j in range(4))
P("  frame = four day sums of the conjugated towers (checked on a sample of roots):", okdir)
p = ROOTS @ C @ a1; q = ROOTS @ C @ a2
F = F4[:, 0]
twoA = 2*F - (p*c1 + q*c2); X2 = p*c1 + q*c2; Y2 = q*c2 - p*c1      # 2A, 2x, 2y
A = twoA/2; x = X2/2; y = Y2/2
form = np.stack([A+x, A+y, A-x, A-y], 1)
P("  four day sums = (A+x, A+y, A-x, A-y), A = F-(p c1+q c2)/2, x = (p c1+q c2)/2, y = (q c2-p c1)/2, all 240:", bool((form == F4).all()))
P("  A whole:", int((twoA % 2 == 0).sum()), "half-whole:", int((twoA % 2 != 0).sum()), "; x,y whole:", int((X2 % 2 == 0).sum()), "half:", int((X2 % 2 != 0).sum()), "  (half exactly when q odd, since c1 = -2 even, c2 = -3 odd:", bool(((twoA % 2 != 0) == (q % 2 != 0)).all()), ")")
R["by_hand"] = {"c1": c1, "c2": c2, "gram": G4.tolist(), "formula_ok": bool((form == F4).all())}
# ---------------- 3. frames of the 240
P("\n3. frames of all 240 roots")
trip = {(2*A[i], 2*x[i], 2*y[i]) for i in range(NR)}
M3 = np.stack([A, x, y], 1)
P("  distinct (A,x,y):", len(trip), "; rank of (A,x,y) over roots:", np.linalg.matrix_rank(M3), "; rank of the four numbers:", np.linalg.matrix_rank(F4), "; distinct four-tuples:", len({tuple(r) for r in F4}))
perp = (p == 0) & (q == 0)
xy0 = (x == 0) & (y == 0); onlyx = (y == 0) & (x != 0); onlyy = (x == 0) & (y != 0)
P("  roots perpendicular to a1 and a2 (p=q=0):", int(perp.sum()), "; x=y=0:", int(xy0.sum()), "; x=y=0 iff perpendicular:", bool((xy0 == perp).all()))
P("  only x nonzero (y=0):", int(onlyx.sum()), "; only y nonzero (x=0):", int(onlyy.sum()), "; x=y!=0:", int(((x == y) & (x != 0)).sum()), "; x=-y!=0:", int(((x == -y) & (x != 0)).sum()))
P("  p,q joint counts:", dict(Counter(zip(p.tolist(), q.tolist()))))
perp_equal = bool((F4[perp].max(1) == F4[perp].min(1)).all()); P("  for perpendicular roots the four renderings are equal:", perp_equal, "; values (A) distinct:", sorted(set(A[perp].tolist())))
R["frames"] = {"distinct": len(trip), "rank_Axy": int(np.linalg.matrix_rank(M3)), "perp": int(perp.sum()), "onlyx": int(onlyx.sum()), "onlyy": int(onlyy.sum())}
# ---------------- 4. reading
sys.path[:0] = ["<local-path>", "<local-path>", "<local-path>"]
import lib_batch9 as L
LR = [tuple(int(v) for v in r) for r in L.ROOTS]; assert set(LR) == set(IDX)
KA = [None]*NR; KB = [None]*NR
for j, r in enumerate(LR):
    i = IDX[r]; a = L.RA["labels"][j]; bb = L.RB["labels"][j]
    KA[i] = a["kind"] + (" (Q=0)" if a["Q"] == 0 else "")
    KB[i] = re.sub(r"\[[-0-9]+\]", "", bb["cls"]) + (" (Q=0)" if bb["Q"] == 0 else "")
def kind_of(f4):
    T = int(f4.sum()); e2 = int((T*T - (f4*f4).sum())//2)
    if (f4 == 0).all(): return "zero"
    if (f4 == f4[0]).all(): return "rest"
    return "time" if e2 > 0 else ("light" if e2 == 0 else "space")
def read(Fm):
    return [kind_of(np.rint(r).astype(np.int64)) for r in Fm]
kinds = read(F4)
P("\n4. THE OBSERVER'S READING of the four numbers (T = sum, e2 = sum_{i<j}; run 1903's convention: all equal = rest, e2>0 time, =0 light, <0 space; all zero = nothing)")
Tt = F4.sum(1); e2 = (Tt**2 - (F4**2).sum(1))//2
P("  T = 4A:", bool((Tt == 4*A).all()), "; e2 = 6A^2 - x^2 - y^2:", bool(np.allclose(e2, 6*A*A - x*x - y*y)))
P("  counts over 240:", dict(Counter(kinds)))
P("  rest (all four equal) iff x=y=0:", all((k == "rest" or k == "zero") == bool(z) for k, z in zip(kinds, xy0)), "; perpendicular roots: rest/zero:", dict(Counter(k for k, z in zip(kinds, perp) if z)))
for nm, K in (("A", KA), ("B", KB)):
    for kd in ("rest", "light", "zero"):
        c = Counter(K[i] for i in range(NR) if kinds[i] == kd)
        P(f"  labels {nm}, {kd}: {dict(c)}")
    # which of the labels are the perpendicular ones
P("  label A of the 60 perpendicular roots:", dict(Counter(KA[i] for i in range(NR) if perp[i])))
P("  label B of the 60 perpendicular roots:", dict(Counter(KB[i] for i in range(NR) if perp[i])))
R["reading"] = dict(Counter(kinds))
# ---------------- 5a. orientation dependence
P("\n5a. dependence on the order of the nine reflections (all 256 orientations of the affine E8 tree)")
aff = [(0,8),(1,3),(3,4),(4,5),(5,6),(6,7),(7,8),(2,4)]
res = Counter(); summ = []
for mask in range(256):
    before = {k: [] for k in range(9)}   # nodes that must come earlier
    for bit, (u, v) in enumerate(aff):
        if (mask >> bit) & 1: before[v].append(u)   # u first
        else: before[u].append(v)
    order = []; left = set(range(9))
    while left:
        for k in sorted(left):
            if all(w not in left for w in before[k]): order.append(k); left.remove(k); break
    Wm = word(order); o = mord(Wm)
    bm = bvec(Wm); d1, d2 = ip(a1, bm), ip(a2, bm)
    Fm = np.array([[ip(h @ a, bm) for h in H] for a in ROOTS])
    pm = (Fm.max(1) == Fm.min(1))
    Tm = Fm.sum(1); em = (Tm**2 - (Fm**2).sum(1))//2
    kd = Counter(read(Fm))
    ok_form = True
    twoAm = 2*Fm[:, 0] - (p*d1 + q*d2)
    key = (o, ip(bm, bm), tuple(sorted((abs(d1), abs(d2)))), int(pm.sum()), np.linalg.matrix_rank(Fm), tuple(sorted(kd.items())))
    res[key] += 1
P("  orientations:", sum(res.values()), "; distinct (order, <b,b>, sorted |c1|,|c2|, #equal-four roots, rank, reading counts):", len(res))
for k, v in sorted(res.items(), key=lambda t: -t[1]): P("   ", v, "x", k)
R["orientations"] = len(res)
# ---------------- 5b. what the latch does to roots
P("\n5b. the same latch for every chi: s1 a1 = -a1 (own opposite), s2 a1 = a1; s1 a2 = a2, s2 a2 = -a2.")
P("  frame of a1:", F4[IDX[tuple(I8[0])]].tolist(), " (A,x,y) =", (A[IDX[tuple(I8[0])]], x[IDX[tuple(I8[0])]], y[IDX[tuple(I8[0])]]))
P("  frame of a2:", F4[IDX[tuple(I8[1])]].tolist(), " (A,x,y) =", (A[IDX[tuple(I8[1])]], x[IDX[tuple(I8[1])]], y[IDX[tuple(I8[1])]]))
P("  a1: (f, -f, -f, f)-type: frame = (F, F-p c1, F-pc1-qc2, F-qc2) with p=2,q=0 -> (F, -F, -F... ) :", F4[IDX[tuple(I8[0])]].tolist())
# ---------------- 6. E3
P("\n6. E3 = A2 x A1 (nodes 1,3 joined; node 2): twelve elements, three frames of four")
G3 = group([S[1], S[2], S[3]]); P("  |W(E3)| =", len(G3))
Hk = {h.tobytes() for h in H}
# right cosets H g
cos = []; used = set()
for g in G3:
    if g.tobytes() in used: continue
    cs = [h @ g for h in H]; cos.append(cs); used |= {c.tobytes() for c in cs}
P("  right cosets H g:", len(cos), "of sizes", [len(c) for c in cos])
Fc = [np.array([[f0(c @ a) for c in cs] for a in ROOTS]) for cs in cos]
F12 = np.concatenate(Fc, 1)
P("  rank of each frame:", [int(np.linalg.matrix_rank(m)) for m in Fc], "; rank of all twelve:", int(np.linalg.matrix_rank(F12)), "; distinct 12-tuples:", len({tuple(r) for r in F12}))
orbit = np.array([g @ b for g in G3]); P("  orbit of b under W(E3): size", len({tuple(v) for v in orbit}), "rank", np.linalg.matrix_rank(orbit))
for j, m in enumerate(Fc):
    P(f"  frame {j}: reading over 240:", dict(Counter(read(m))))
T12 = F12.sum(1); P("  sum of the twelve (T over the E3 group) distinct:", len(set(T12.tolist())), "; = 12 x (average over group of f) =", "constant" if len(set(T12.tolist())) == 1 else "varies; values %s" % sorted(set(T12.tolist())))
# kinds triple
trk = Counter(tuple(read(m)[i] for m in Fc) for i in range(NR)); P("  (kind of frame0, frame1, frame2) over roots:", dict(trk))
Pe3 = np.array([all(r[k] == 0 for k in range(0, 3)) or False for r in ROOTS])
P("  roots perpendicular to E3's nodes 1,2,3 (<alpha,a_k>=0, k=1..3):", int(((ROOTS @ C[:, :3] == 0).all(1)).sum()))
# rank of orbit of b under W(E_n)
for n in range(1, 7):
    seen = {tuple(b)}; fr = [b]
    while fr:
        new = []
        for v in fr:
            for k in range(1, n+1):
                w = S[k] @ v; t = tuple(w)
                if t not in seen: seen.add(t); new.append(w)
        fr = new
    P(f"  orbit of b under W(E{n}): size {len(seen)}, rank {np.linalg.matrix_rank(np.array(list(seen)))}")
R["E3"] = {"cosets": len(cos), "rank12": int(np.linalg.matrix_rank(F12)), "ranks_frames": [int(np.linalg.matrix_rank(m)) for m in Fc]}
json.dump(R, open(os.path.join(HERE, "results.json"), "w"), default=lambda o: o.item() if hasattr(o, "item") else str(o), indent=1)

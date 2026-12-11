"""run 1909: the latch frame in plain form: (p,q) and the rest; three alike or two and a remainder; own time as a count. Copied from run 1908."""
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
P("run 1909. W order", mord(W), "; b =", b.tolist(), "<b,b> =", ip(b, b), "; W b = b:", bool((W @ b == b).all()))

a1, a2 = I8[0], I8[1]; S1, S2 = S[1], S[2]
H = [I8, S1, S1@S2, S2]
c1, c2 = ip(a1, b), ip(a2, b)
p = ROOTS @ C @ a1; q = ROOTS @ C @ a2
f0 = lambda v: ip(v, b)
F = np.array([f0(r) for r in ROOTS])
F4 = np.array([[f0(h @ a) for h in H] for a in ROOTS])
A = F - (p*c1 + q*c2)/2; x = (p*c1+q*c2)/2; y = (q*c2-p*c1)/2
P("c1, c2 =", c1, c2)
# ---------- 1
P("\n1. plain form")
# alpha_perp = alpha - (p/2) a1 - (q/2) a2 ; A = <alpha_perp, b>
Aperp = np.array([float((ROOTS[i] - 0.5*p[i]*a1 - 0.5*q[i]*a2) @ C @ b) for i in range(NR)])
P("  A = <alpha_perp,b>, alpha_perp = alpha - (p/2)a1 - (q/2)a2:", bool(np.allclose(Aperp, A)))
perpok = all(abs(float((ROOTS[i] - 0.5*p[i]*a1 - 0.5*q[i]*a2) @ C @ a1)) < 1e-9 and abs(float((ROOTS[i] - 0.5*p[i]*a1 - 0.5*q[i]*a2) @ C @ a2)) < 1e-9 for i in range(NR))
P("  alpha_perp is perpendicular to a1 and a2 (does not feel the latch):", perpok)
form = np.stack([A+x, A+y, A-x, A-y], 1); P("  frame = (A+x,A+y,A-x,A-y):", bool(np.allclose(form, F4)))
P("  x+y = q c2:", bool(np.allclose(x+y, q*c2)), "; x-y = p c1:", bool(np.allclose(x-y, p*c1)), "; (x,y) = ((p c1+q c2)/2, (q c2-p c1)/2)")
cells = {}
for i in range(NR): cells.setdefault((int(p[i]), int(q[i])), []).append(float(A[i]))
P("  p,q values:", sorted(set(p.tolist())), sorted(set(q.tolist())), "; cells occurring:", len(cells), "of 25")
P("  cell (p,q): count, set of A")
for k in sorted(cells): P("   ", k, len(cells[k]), sorted(set(cells[k])))
R["cells"] = {str(k): [len(v), sorted(set(v))] for k, v in cells.items()}
P("  empty cells:", [(i,j) for i in range(-2,3) for j in range(-2,3) if (i,j) not in cells])
# ---------- 2
P("\n2. three alike?")
for nm, v in (("A", A), ("x", x), ("y", y), ("p", p), ("q", q), ("F", F), ("pc1", p*c1), ("qc2", q*c2)):
    P(f"  {nm}: range {v.min()} .. {v.max()}, mean {v.mean():.4f}, var {v.var():.4f}, distinct {len(set(v.tolist()))}, distribution {dict(sorted(Counter(v.tolist()).items()))}")
ss = (F4**2).sum(1)
P("  sum of squares of the four renderings = 4A^2+2x^2+2y^2:", bool(np.allclose(ss, 4*A*A+2*x*x+2*y*y)), "= 4A^2 + 4p^2 + 9q^2:", bool(np.allclose(ss, 4*A*A+4*p*p+9*q*q)))
bs = [h @ b for h in H]; G4 = np.array([[ip(u, v) for v in bs] for u in bs], dtype=float)
P("  Gram of the four fixed vectors, rank:", np.linalg.matrix_rank(G4), "eigenvalues", np.round(np.linalg.eigvalsh(G4), 6).tolist())
# squared length of the projection of alpha onto span(b_g): f^T G^+ f
Gp = np.linalg.pinv(G4); Qd = np.einsum("ij,jk,ik->i", F4, Gp, F4)
M = np.stack([A*A, x*x, y*y, A*x, A*y, x*y], 1); co = np.linalg.lstsq(M, Qd, rcond=None)[0]
P("  |proj of alpha on span of the four fixed vectors|^2 = f^T G^+ f, fitted in (A,x,y):", np.round(co, 6).tolist(), "resid", float(np.abs(M@co-Qd).max()), " [A^2,x^2,y^2,Ax,Ay,xy]")
Mp = np.stack([A*A, p*p, q*q, A*p, A*q, p*q], 1); cp = np.linalg.lstsq(Mp, Qd, rcond=None)[0]
P("  same in (A,p,q):", np.round(cp, 6).tolist(), "resid", float(np.abs(Mp@cp-Qd).max()), " [A^2,p^2,q^2,Ap,Aq,pq]")
P("  weights: x+y = q c2 = -3q, x-y = p c1 = -2p: c1 != c2 (-2 vs -3): x and y are not alike; the latch's two roots are alike only up to these two numbers (|a1|^2=|a2|^2=2, <a1,a2>=0, so the roots themselves are alike; the tower's weights c1, c2 differ).")
Ap = 2*A
P("  is there a relabelling making (A,x,y) alike? ranges: A in half-integers up to", A.max(), "; x,y up to", x.max(), y.max(), "; p,q up to 2 (|p|,|q| <=2, 25 cells); rescaled (p c1, q c2) ranges", (p*c1).min(), (p*c1).max(), (q*c2).min(), (q*c2).max())
P("  corr(A,p), corr(A,q), corr(p,q) over roots:", np.round([np.corrcoef(A,p)[0,1], np.corrcoef(A,q)[0,1], np.corrcoef(p,q)[0,1]], 4).tolist())
# alternatives for a third: which triples (p,q,A),(pc1,qc2,A),(p,q,F) are most compact / independent
for nm, trip in (("(p,q,A)", (p,q,A)), ("(pc1,qc2,A)", (p*c1,q*c2,A)), ("(p,q,F)", (p,q,F)), ("(x,y,A)", (x,y,A))):
    T = np.stack(trip, 1); P(f"  {nm}: distinct {len({tuple(r) for r in T.tolist()})}, rank {np.linalg.matrix_rank(T)}, whole-number for roots:", int(np.all(np.abs(T-np.rint(T))<1e-9, 1).sum()), "of 240")
# ---------- 3
P("\n3. time as the chi's own: counts, in the four settings (same tower W)")
Wp = [I8]
for t in range(30): Wp.append(W @ Wp[-1])
def bits(v): return np.array([ip(Wp[t] @ v, THETA) for t in range(1, 31)])
def ringlen(v):
    X = v.copy()
    for n in range(1, 31):
        X = W @ X
        if (X == v).all(): return n
def feats(v):
    g = bits(v); return dict(ticks=30, frame=120, nb=int((g != 0).sum()), g2=int((g*g).sum()), ring=ringlen(v), f=int(g.sum()))
TF = [[feats(h @ ROOTS[i]) for h in H] for i in range(NR)]
for key in ("nb", "g2", "ring", "f"):
    same = sum(1 for i in range(NR) if len({TF[i][j][key] for j in range(4)}) == 1)
    P(f"  {key}: same in all four settings for {same} of 240 roots; value set over roots", sorted({TF[i][0][key] for i in range(NR)}))
P("  ticks 30 a day, 120 a frame: the same for every root and every setting (constant).")
P("  f (day sum) equals the first rendering, check:", all(TF[i][0]["f"] == F[i] for i in range(NR)))
trip_ = [(float(A[i]), float(x[i]), float(y[i])) for i in range(NR)]
for key in ("nb", "g2", "ring"):
    by = {}
    for i in range(NR): by.setdefault(trip_[i], set()).add(TF[i][0][key])
    mx = max(len(v) for v in by.values()); n_multi = sum(1 for v in by.values() if len(v) > 1)
    by2 = {}
    for i in range(NR): by2.setdefault((trip_[i], tuple(TF[i][j][key] for j in range(4))), set())
    P(f"  {key} of the chi (setting 1): values per (A,x,y) triple: max {mx}; triples (of {len(by)}) with more than one value: {n_multi}")
    # also whether a function of the four-tuple (frame)
    byf = {}
    for i in range(NR): byf.setdefault(tuple(F4[i].tolist()), set()).add(TF[i][0][key])
    P(f"     per distinct four-tuple (same as triple): max {max(len(v) for v in byf.values())}")
    perset = {}
    for i in range(NR): perset.setdefault(TF[i][0][key], 0); perset[TF[i][0][key]] += 1
    P("     distribution over roots:", dict(sorted(perset.items())))
# table by setting for perpendicular roots and a few
P("  table: (p,q) of a root; ring/nb in the four settings, one example for each (ring,nb) pattern")
pat = {}
for i in range(NR):
    k = tuple((TF[i][j]["ring"], TF[i][j]["nb"]) for j in range(4)); pat.setdefault(k, []).append(i)
for k, v in sorted(pat.items()): P("   ", k, len(v), "roots; e.g. (p,q) =", (int(p[v[0]]), int(q[v[0]])))
R["time_patterns"] = {str(k): len(v) for k, v in pat.items()}
perp = (p == 0) & (q == 0)
P("  60 roots with p=q=0: settings equal for ring,nb:", all(len({(TF[i][j]['ring'], TF[i][j]['nb']) for j in range(4)}) == 1 for i in np.where(perp)[0]))
# does the latch change the ring? are p,q-nonzero roots moved to other rings
chg = sum(1 for i in range(NR) if len({TF[i][j]["ring"] for j in range(4)}) > 1)
P("  roots whose ring length differs between settings:", chg, "of 240")
# ---------- 4
P("\n4. the reading (OBSERVER'S side, labelled): chi as a point (A,x,y) in three dimensions, time = tick count")
pts = Counter(trip_); P("  distinct points:", len(pts), "; ranges A", A.min(), A.max(), "x", x.min(), x.max(), "y", y.min(), y.max())
P("  the 60 with p=q=0 sit on the A axis (x=y=0); their A values:", dict(sorted(Counter(A[perp].tolist()).items())))
P("  layers in A (roots per A):", dict(sorted(Counter(A.tolist()).items())))
P("  points with multiplicity (point: roots) distribution:", dict(sorted(Counter(pts.values()).items())))
opp = all(tuple(-v for v in trip_[i]) == trip_[IDX[tuple(-ROOTS[i])]] for i in range(NR)) if False else all(np.allclose([-A[i], -x[i], -y[i]], [A[IDX[tuple(-ROOTS[i])]], x[IDX[tuple(-ROOTS[i])]], y[IDX[tuple(-ROOTS[i])]]]) for i in range(NR))
P("  root and opposite: (A,x,y) -> (-A,-x,-y):", opp)
rs = set(map(tuple, ROOTS.tolist())); tri = set()
for i in range(NR):
    for j in range(i+1, NR):
        s = -(ROOTS[i]+ROOTS[j])
        k = IDX.get(tuple(s.tolist()))
        if k is not None and k > j: tri.add((i, j, k))
P("  closed triples a+b+c=0:", len(tri), "; their three points add to zero:", all(abs(A[i]+A[j]+A[k]) + abs(x[i]+x[j]+x[k]) + abs(y[i]+y[j]+y[k]) < 1e-9 for i, j, k in tri))
sp2 = 4*A*A + 4*p*p + 9*q*q  # sum of squares of renderings (observer's size)
r2 = x*x + y*y
P("  observer's |space|^2 candidates: x^2+y^2 (= 2p^2+... ):", dict(sorted(Counter((x*x+y*y).tolist()).items())))
nb = np.array([TF[i][0]["nb"] for i in range(NR)])
P("  time = ticks carrying a bit (nb, setting 1) against |space|^2 = x^2+y^2:")
tab = {}
for i in range(NR): tab.setdefault(float(r2[i]), Counter())[int(nb[i])] += 1
for k in sorted(tab): P("   ", k, dict(sorted(tab[k].items())))
P("  corr(nb, x^2+y^2) =", round(float(np.corrcoef(nb, r2)[0,1]), 4), "; corr(nb, A^2) =", round(float(np.corrcoef(nb, A*A)[0,1]), 4), "; corr(nb, sum of squares) =", round(float(np.corrcoef(nb, ss)[0,1]), 4))
ring = np.array([TF[i][0]["ring"] for i in range(NR)])
P("  corr(ring, x^2+y^2) =", round(float(np.corrcoef(ring, r2)[0,1]), 4), "; corr(ring, A^2) =", round(float(np.corrcoef(ring, A*A)[0,1]), 4))
# ---------- 5
P("\n5. the same one storey up: frame at storey n = first n products and the day sum of the rest")
for n in (1, 2, 3, 4, 5, 6):
    gens = [S[k] for k in range(1, n+1)]
    seen = {tuple(b)}; fr = [b]
    while fr:
        new = []
        for v in fr:
            for s in gens:
                w = s @ v; t = tuple(w)
                if t not in seen: seen.add(t); new.append(w)
        fr = new
    Ob = np.array(list(seen)); D = Ob - b
    ok = bool((D[:, n:] == 0).all())
    # functional f(g alpha) = <alpha, g b> = F + sum_k coeff_k p_k : check exact on all roots
    Pk = np.stack([ROOTS @ C @ I8[k] for k in range(n)], 1)   # products p_1..p_n
    Fg = ROOTS @ C @ Ob.T   # all renderings
    X_ = np.concatenate([F[:, None], Pk], 1)
    co_, res_, rk, _ = np.linalg.lstsq(X_.astype(float), Fg.astype(float), rcond=None)
    exact = bool(np.allclose(X_ @ co_, Fg))
    P(f"  E{n}: orbit of b size {len(seen)}; g b - b has no component beyond node {n}: {ok}; every rendering is F + integer-combination of p_1..p_{n}: {exact} (rank of [F,p_1..p_{n}] = {np.linalg.matrix_rank(X_.astype(float))})")
c3 = ip(I8[2], b); p3 = ROOTS @ C @ I8[2]
f3 = np.array([f0(S[3] @ r) for r in ROOTS])
P("  c3 = <a3,b> =", c3, "; f(s3 alpha) = F - p3 c3 for all roots:", bool((f3 == F - p3*c3).all()), "; (note a3 is joined to a1: <a1,a3> = -1, so the third product is not independent in the reading of a latch frame but is independent of p,q,F as a number:", np.linalg.matrix_rank(np.stack([F, p, q, p3], 1).astype(float)), "= rank of [F,p,q,p3])")
P("  general: f(s_k alpha) = F - c_k p_k, c_k = <a_k, b> =", [ip(I8[k], b) for k in range(8)])
json.dump(R, open(os.path.join(HERE, "results.json"), "w"), default=lambda o: o.item() if hasattr(o, "item") else str(o), indent=1)

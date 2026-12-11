"""run 1910: n products and one remainder at each storey; four subframes at E3; the three products; E4..E8 and the labels. Copied from runs 1908/1909 (machine side: E8 only)."""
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
P("run 1910. W order", mord(W), "; b =", b.tolist(), "<b,b> =", ip(b, b), "; W b = b:", bool((W @ b == b).all()))

import fractions
Fr = fractions.Fraction
def rat(x, d=720): return Fr(float(x)).limit_denominator(d)
FF = np.array([ip(r, b) for r in ROOTS]); PM = ROOTS @ C       # PM[:,k-1] = p_k
c = [ip(I8[k], b) for k in range(8)]
P("c_1..c_8 =", c)
Cinv = np.linalg.inv(C.astype(float))
# ---------- 1. n products + one remainder
P("\n1. n products and one remainder, storey n = nodes 1..n")
T1 = []
for n in range(1, 9):
    Cn = C[:n, :n].astype(float); det = round(np.linalg.det(Cn)); Ci = np.linalg.inv(Cn)
    coef = PM[:, :n] @ Ci            # alpha_par in simple-root coords (first n)
    par_b = coef @ np.array(c[:n], dtype=float)
    Rn = FF - par_b                  # remainder <alpha_perp, b>
    perp_ok = True
    # alpha_perp perpendicular to a_1..a_n
    ap = ROOTS.astype(float).copy(); ap[:, :n] -= coef
    perp_ok = bool(np.allclose(ap @ C @ np.eye(8)[:, :n], 0, atol=1e-9))
    tup = {tuple(r) for r in PM[:, :n].tolist()}
    Rv = {round(float(x), 6) for x in Rn}
    comb = {tuple(PM[i, :n].tolist()) + (round(float(Rn[i]), 6),) for i in range(NR)}
    # the day sum determined by (p_1..p_n, R_n): F = par + R
    P(f"  E{n}: rank {n}, det Gram {det}; distinct (p_1..p_{n}) {len(tup)}; distinct R_{n} {len(Rv)}; distinct (p,R) {len(comb)}; alpha_perp perpendicular to a_1..a_{n}: {perp_ok}; R range {Rn.min():.3f}..{Rn.max():.3f}; R=0 for {int((np.abs(Rn)<1e-9).sum())} roots")
    T1.append(dict(n=n, tuples=len(tup), Rvalues=len(Rv), both=len(comb), zeroR=int((np.abs(Rn) < 1e-9).sum())))
R["part1"] = T1
P("  remainder R_n = day sum of alpha_perp_n, the part of the root not seen by the first n nodes (observer's labels none).")
P("  E8: all eight products fix the root; R_8 = 0 for every root:", T1[-1]["zeroR"] == 240, "; distinct tuples", T1[-1]["tuples"])
# ---------- 2. four subframes at E3
P("\n2. four subframes at E3: plain tower and three single flips")
Wk = [None] + [S[k] @ W @ S[k] for k in (1, 2, 3)]
Ws = [W] + Wk[1:]
P("  orders of W, s1 W s1, s2 W s2, s3 W s3:", [mord(w) for w in Ws])
bs = [b] + [S[k] @ b for k in (1, 2, 3)]
P("  fixed vectors fixed by their towers:", [bool((Ws[i] @ bs[i] == bs[i]).all()) for i in range(4)], "; squared lengths:", [ip(v, v) for v in bs], "sum", sum(ip(v, v) for v in bs))
G4 = np.array([[ip(u, v) for v in bs] for u in bs]); P("  Gram of the four fixed vectors:\n", G4, "\n  rank", np.linalg.matrix_rank(G4), "eigenvalues", np.round(np.linalg.eigvalsh(G4.astype(float)), 5).tolist())
F4 = np.stack([FF] + [FF - c[k-1]*PM[:, k-1] for k in (1, 2, 3)], 1)
P("  four numbers = (F, F-c_1 p_1, F-c_2 p_2, F-c_3 p_3): matches <alpha, s_k b>:", bool((F4 == ROOTS @ C @ np.array(bs).T).all()), "; rank over the roots:", np.linalg.matrix_rank(F4.astype(float)))
P("  c_1, c_2, c_3 =", c[:3], "; joined nodes of E3: (1,3) only: node 2 stands apart (E3 = A2 on nodes 1,3 x A1 on node 2); the node apart is the one with the different c:", c[1] != c[0] and c[0] == c[2])
Hg = [[I8, S[1], S[2], S[3]]]
def grp(gens):
    G = {I8.tobytes(): I8}; fr = [I8]
    while fr:
        new = []
        for g in fr:
            for s in gens:
                h = s @ g; k = h.tobytes()
                if k not in G: G[k] = h; new.append(h)
        fr = new
    return list(G.values())
G12 = grp([S[1], S[2], S[3]]); P("  Weyl group of E3:", len(G12), "elements")
vs = {}
for g in G12: vs[tuple((g @ b).tolist())] = g
V12 = np.array(list(vs)); P("  distinct images g b:", len(V12), "; rank of all of them:", np.linalg.matrix_rank(V12.astype(float)))
# rank of 4-subsets of E3's twelve
V = [g @ b for g in G12]; nrank = Counter(); inc = Counter()
idmask = [i for i, g in enumerate(G12) if (g == I8).all()][0]
for sub in itertools.combinations(range(12), 4):
    rk = int(np.linalg.matrix_rank(np.array([V[i] for i in sub], dtype=float))); nrank[rk] += 1
    if idmask in sub: inc[rk] += 1
P("  all C(12,4) = 495 four-subsets of E3's twelve images of b, by rank:", dict(nrank), "; those containing the plain tower:", dict(inc))
sub = [idmask] + [i for i, g in enumerate(G12) if any((g == S[k]).all() for k in (1, 2, 3))]
P("  the plain tower and three single flips: rank", int(np.linalg.matrix_rank(np.array([V[i] for i in sub], dtype=float))))
# rank 4 possible in fewer than four? rank is at most the number, so four is the smallest number of renderings with rank 4: yes.
P("  with fewer than four renderings the rank is below four: yes (rank <= number of vectors); so four is the smallest number for rank 4; the plain+three flips is one of", nrank[4], "rank-4 fours (", inc[4], "contain the plain tower).")
latch = np.array([I8@b, S[1]@b, S[1]@S[2]@b, S[2]@b], dtype=float); P("  the latch's four (1, s1, s1s2, s2): rank", np.linalg.matrix_rank(latch))
R["part2"] = dict(orders=[mord(w) for w in Ws], lens=[ip(v, v) for v in bs], gram=G4.tolist(), rank4=int(nrank[4]), inc4=int(inc[4]), c=c[:3])
# 256 orderings of the nine reflections (tree: 2^8 acyclic orientations)
aff = [(1,3),(3,4),(4,5),(5,6),(6,7),(7,8),(2,4),(0,8)]
cs3 = Counter(); ords = Counter(); lens = Counter(); allc = Counter()
for mask in range(256):
    dg = {k: [] for k in range(9)}; indeg = {k: 0 for k in range(9)}
    for e, (u, v) in enumerate(aff):
        if (mask >> e) & 1: u, v = v, u
        dg[u].append(v); indeg[v] += 1
    order = []; ready = sorted(k for k in indeg if indeg[k] == 0)
    while ready:
        u = ready.pop(0); order.append(u)
        for v in dg[u]:
            indeg[v] -= 1
            if indeg[v] == 0: ready.append(v)
    Wm = word(order); bm = bvec(Wm)
    ords[mord(Wm)] += 1; allc[tuple(ip(I8[k], bm) for k in range(8))] += 1
    cs3[tuple(ip(I8[k], bm) for k in range(3))] += 1; lens[ip(bm, bm)] += 1
P("\n  all 256 orderings (acyclic orientations of affine E8): order of the tower", dict(ords), "; <b,b>", dict(lens), "; (c_1,c_2,c_3):", dict(cs3))
P("  (c_1..c_8) over the 256:", dict(allc))
R["part2"]["c_over_256"] = {str(k): v for k, v in cs3.items()}
# ---------- 3. the three products
P("\n3. p_1, p_2, p_3 over the roots")
p1, p2, p3 = PM[:, 0], PM[:, 1], PM[:, 2]
joint = Counter(zip(p1.tolist(), p2.tolist(), p3.tolist()))
P("  values:", sorted(set(p1.tolist())), sorted(set(p2.tolist())), sorted(set(p3.tolist())), "; cells occurring:", len(joint), "of 125")
P("  cells: (p1,p2,p3): roots")
for k in sorted(joint): P("   ", k, joint[k])
R["part3_cells"] = {str(k): v for k, v in joint.items()}
for nm, v in (("p1", p1), ("p2", p2), ("p3", p3)):
    P(f"  {nm}: distribution {dict(sorted(Counter(v.tolist()).items()))}, var {v.var():.4f}")
P("  p1 and p3 same distribution:", Counter(p1.tolist()) == Counter(p3.tolist()), "; p1 and p2 same:", Counter(p1.tolist()) == Counter(p2.tolist()))
P("  swap symmetry (p1<->p3):", all(joint[(a, bb, cc)] == joint[(cc, bb, a)] for (a, bb, cc) in joint))
C3 = C[:3, :3]; P("  Gram of a_1,a_2,a_3:\n", C3, "; inverse x6:\n", np.rint(6*np.linalg.inv(C3.astype(float))).astype(int))
Q3 = p1*p1*2/3 + p3*p3*2/3 + p1*p3*2/3 + p2*p2/2
Apar = np.array([ (PM[i, :3] @ np.linalg.inv(C3.astype(float)) ) for i in range(NR)])
sq = np.array([float(Apar[i] @ C3 @ Apar[i]) for i in range(NR)])
P("  |alpha_par|^2 = p^T C3^-1 p = (2/3)(p1^2 + p3^2 + p1 p3) + p2^2/2: ", bool(np.allclose(sq, Q3)), "; |alpha|^2 = 2 so |alpha_perp|^2 = 2 - that; values of |alpha_par|^2:", dict(sorted(Counter(np.round(sq, 4).tolist()).items())))
P("  cross term p1 p3 present (nodes 1,3 joined); p2 apart: no cross term. In the natural measure (the root's own length) the three are two joined and one apart, not three perpendicular directions.")
P("  correlation of p1,p3:", round(float(np.corrcoef(p1, p3)[0,1]), 4), "; p1,p2:", round(float(np.corrcoef(p1, p2)[0,1]), 4), "; p2,p3:", round(float(np.corrcoef(p2, p3)[0,1]), 4))
pz = (p1 == 0) & (p2 == 0) & (p3 == 0)
P("  roots with p1=p2=p3=0 (perpendicular to all of E3):", int(pz.sum()), "; for them the four subframes (F, F-c_k p_k) are equal:", bool((np.ptp(F4[pz], 1) == 0).all()), "; number of roots with the four equal in all:", int((np.ptp(F4, 1) == 0).sum()))
Rz = ROOTS[pz]; P("  rank of those roots:", np.linalg.matrix_rank(Rz.astype(float)))
# connected components of the perpendicular system (nonzero inner product graph, mod opposites)
comp = list(range(len(Rz)))
def fnd(i):
    while comp[i] != i: comp[i] = comp[comp[i]]; i = comp[i]
    return i
for i in range(len(Rz)):
    for j in range(i+1, len(Rz)):
        if ip(Rz[i], Rz[j]) != 0: comp[fnd(i)] = fnd(j)
cc_ = Counter(fnd(i) for i in range(len(Rz)))
P("  components of the perpendicular root system (sizes):", sorted(cc_.values()), "; so type A5 (30 roots, rank 5) if [30] and rank 5")
R["part3"] = dict(perp_roots=int(pz.sum()), comps=sorted(cc_.values()), rank=int(np.linalg.matrix_rank(Rz.astype(float))))
# ---------- 4
P("\n4. E4 to E8: the labels")
sys.path[:0] = ["<local-path>", "<local-path>", "<local-path>"]
import lib_batch9 as L
LR = [tuple(int(x) for x in r) for r in L.ROOTS]; assert set(LR) == set(IDX)
perm = [IDX[r] for r in LR]       # lib index j -> my index
P("  lib's b equals mine (A):", [int(v) for v in L.RA["b"]] == b.tolist(), "; (B) B_1815:", [int(v) for v in L.RB["b"]] == b.tolist(), "; B's b negative of mine:", [int(v) for v in L.RB["b"]] == (-b).tolist())
def fit(vals, name):
    y = np.zeros(NR, dtype=float)
    for j in range(NR): y[perm[j]] = float(vals[j])
    co, *_ = np.linalg.lstsq(PM.astype(float), y, rcond=None)
    ok = bool(np.allclose(PM @ co, y, atol=1e-9))
    return [rat(x) for x in co], ok, y
def show(name, vals):
    co, ok, y = fit(vals, name)
    nz = {k+1: str(v) for k, v in enumerate(co) if v != 0}
    first3 = [k for k in (1, 2, 3) if k in nz]
    P(f"  {name} = sum_k lambda_k p_k (exact: {ok}); nonzero lambda_k: {nz}; involves p_1..p_3: {first3 != []}; involves p_4..p_8: {any(k > 3 for k in nz)}")
    return {k: v for k, v in nz.items()}
RES = {}
LA = L.RA["labels"]; LB = L.RB["labels"]
P("  Reading A (labels in the tick's frame):")
for nm in ("Y", "T3", "Q", "f"): RES["A_" + nm] = show("A " + nm, [l[nm] for l in LA])
for nm, vec in (("colour 1", L.RA["col_wires"][0]), ("colour 2", L.RA["col_wires"][1])):
    RES["A_" + nm] = show("A " + nm, [sum(float(vec[i]) * float(ip8x) for i, ip8x in enumerate(np.array(C) @ np.array(r))) for r in LR])
P("  Reading B (old labels):")
for nm in ("Y", "T3", "Q", "BL", "f", "h"): RES["B_" + nm] = show("B " + nm, [l[nm] for l in LB])
RES["B_col"] = {"col_w": "(p_1, p_3) exactly (col_w = (<r,a_1>,<r,a_3>))"}
P("  B colour pair is (p_1, p_3) by construction: ", all(LB[j]['col_w'] == (int(PM[perm[j], 0]), int(PM[perm[j], 2])) for j in range(NR)))
R["part4_fits"] = {k: {str(a): b_ for a, b_ in v.items()} if isinstance(v, dict) else v for k, v in RES.items()}
# classes: determined by which products
def determined(keyfun, classes, cols):
    d = {}
    for j in range(NR):
        k = tuple(int(PM[perm[j], c_]) for c_ in cols); d.setdefault(k, set()).add(classes[j])
    return max(len(v) for v in d.values()), len(d)
ka = [l["kind"] + ("0" if l["Q"] == 0 else "") for l in LA]; kb = [re.sub(r"\[[-0-9]+\]", "", l["cls"]) for l in LB]
P("  class labels: A kinds", dict(Counter(ka)), "\n  B classes", dict(Counter(kb)))
for nm, cl in (("A kind", ka), ("B class", kb)):
    for cols, tag in (((0, 1, 2), "p_1..p_3"), ((3, 4, 5, 6, 7), "p_4..p_8"), ((3,), "p_4"), ((0, 1, 2, 3), "p_1..p_4")):
        mx, nk = determined(None, cl, cols)
        P(f"  {nm} given {tag}: {nk} tuples, at most {mx} classes in one tuple ({'determined' if mx == 1 else 'not determined'})")
        R.setdefault("part4_determined", {})[f"{nm}|{tag}"] = [nk, mx]
P("  B generation (copy) of the named roots, as a function of p's:")
cp_ = [(j, LB[j]["copy"]) for j in range(NR) if LB[j]["copy"] is not None]
P("   named roots with a copy:", len(cp_), "; copies:", dict(Counter(c_ for _, c_ in cp_)))
for cols, tag in (((0, 1, 2), "p_1..p_3"), ((3, 4, 5, 6, 7), "p_4..p_8"), ((0,2), "p_1,p_3 (colour)"), ((1,), "p_2")):
    d = {}
    for j, cpy in cp_: d.setdefault(tuple(int(PM[perm[j], c_]) for c_ in cols), set()).add(cpy)
    P(f"   copy given {tag}: {len(d)} tuples, at most {max(len(v) for v in d.values())} copies in one")
# (c) the remaining five nodes as a diagram and the perpendicular system
P("\n  nodes 4..8: chain 4-5-6-7-8 (edges (4,5),(5,6),(6,7),(7,8)); roots with zero coordinate on nodes 1..3:", int(((ROOTS[:, :3] == 0).all(1)).sum()), "(A5 has 30)")
cnt = Counter()
for i in np.where(pz)[0]:
    cnt[(int(PM[i, 3]), int(ROOTS[i, :3].any()))] += 1
P("  roots perpendicular to E3 (p1=p2=p3=0): by (p_4, has a component on nodes 1..3):", dict(sorted(cnt.items())))
# kinds of the perpendicular roots in both readings
perpidx = [j for j in range(NR) if pz[perm[j]]]
P("  kinds of the", len(perpidx), "perpendicular roots: A", dict(Counter(ka[j] for j in perpidx)), "; B", dict(Counter(kb[j] for j in perpidx)))
for nm, v in (("A Q", [LA[j]["Q"] for j in perpidx]), ("B Q", [LB[j]["Q"] for j in perpidx]), ("B BL", [LB[j]["BL"] for j in perpidx]), ("A Y", [LA[j]["Y"] for j in perpidx]), ("B T3", [LB[j]["T3"] for j in perpidx])):
    P("   ", nm, "values over them:", dict(Counter(str(x) for x in v)))
json.dump(R, open(os.path.join(HERE, "results.json"), "w"), default=lambda o: o.item() if hasattr(o, "item") else str(o), indent=1)
P("done")

"""run 1911: the three products p_1,p_2,p_3 as the observer's reading of position (labelled); table of kinds in reading B. Copied from run 1910 (machine side: E8 only)."""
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
P("run 1911. W order", mord(W), "; b =", b.tolist(), "<b,b> =", ip(b, b), "; W b = b:", bool((W @ b == b).all()))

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
def kind(l):
    m = re.match(r"matter\((-?)(.+?)\[(-?\d+)\]\)", l["cls"])
    if m: return ("matter " + m.group(2) + (" (anti)" if m.group(1) else ""), )
    return (l["cls"], "Q=" + str(l["Q"]), "T3=" + str(l["T3"]))
K = {}
for i in range(NR): K.setdefault(kind(lab[i]), []).append(i)
q2 = lambda a, c_: fractions.Fraction(2, 3) * (a*a + c_*c_ + a*c_) + 0
def dist2(i): a, bb, c_ = Pn(i); return q2(a, c_) + fractions.Fraction(bb*bb, 2)
# ---------- 2
P("\n2. table of kinds, reading B (old labels): the set of (p_1,p_2,p_3) over each kind's roots; |.|^2 = (2/3)(p1^2+p3^2+p1p3)+p2^2/2 (the length of the part of the root inside E3)")
TAB = {}
for k in sorted(K, key=lambda k: (not k[0].startswith("matter"), k)):
    idx = K[k]; pts = sorted(set(Pn(i) for i in idx)); d2 = sorted(set(str(dist2(i)) for i in idx))
    Rr = sorted(set(str(rat(0)) for i in idx))
    gens = Counter(re.search(r"\[(-?\d+)\]", lab[i]["cls"]).group(1) for i in idx if k[0].startswith("matter"))
    P(f"  {' | '.join(k)}: {len(idx)} roots, {len(pts)} points {pts if len(pts) <= 8 else str(pts[:8]) + ' ...'}; |.|^2 {d2}" + (f"; generations {dict(gens)}" if gens else ""))
    TAB["|".join(k)] = dict(n=len(idx), points=[list(x) for x in pts], dist2=d2)
zero3 = [i for i in range(NR) if Pn(i) == (0, 0, 0)]
P("  roots with (p1,p2,p3) = (0,0,0):", len(zero3), "kinds:", dict(Counter(" | ".join(kind(lab[i])) for i in zero3)))
P("  of these, matter roots by name (any generation):", dict(Counter(kind(lab[i])[0] for i in zero3 if kind(lab[i])[0].startswith("matter"))))
colourless_pw = [i for i in range(NR) if Pn(i)[0] == 0 and Pn(i)[2] == 0]
P("  colourless (p1=p3=0):", len(colourless_pw), "; of them T3 = 0:", sum(1 for i in colourless_pw if Pn(i)[1] == 0), "; T3 = +-1/2 (p2=+-1):", sum(1 for i in colourless_pw if abs(Pn(i)[1]) == 1), "; |p2| = 2:", sum(1 for i in colourless_pw if abs(Pn(i)[1]) == 2))
P("  colourless and T3 != 0 by kind:", dict(Counter(" | ".join(kind(lab[i])) for i in colourless_pw if Pn(i)[1] != 0)))
P("  coloured with p2 = 0 (colour but T3 = 0):", sum(1 for i in range(NR) if (Pn(i)[0], Pn(i)[2]) != (0, 0) and Pn(i)[1] == 0), "; coloured with p2 != 0:", sum(1 for i in range(NR) if (Pn(i)[0], Pn(i)[2]) != (0, 0) and Pn(i)[1] != 0))
R["kinds"] = TAB
# ---------- 3 geometry
P("\n3. the picture: (p_1,p_3) plane with measure (2/3)(p1^2+p3^2+p1 p3); form B(u,v) = (2/3)(u1 v1 + u3 v3) + (1/3)(u1 v3 + u3 v1)")
Fq = fractions.Fraction
Bf = lambda u, v: Fq(2, 3)*(u[0]*v[0] + u[1]*v[1]) + Fq(1, 3)*(u[0]*v[1] + u[1]*v[0])
cp = lambda i: (int(PM[i, 0]), int(PM[i, 2]))
GEO = {}
quark_names = ["u", "d", "u^c", "d^c"]
tri_ok = True
for g in ("1", "2", "3", "4"):
    for nm in quark_names:
        for anti in (False, True):
            idx = [i for i in range(NR) if lab[i]["cls"] == f"matter({'-' if anti else ''}{nm}[{('-' if anti else '') + g}])"]
            if len(idx) != 3: continue
            pts = sorted(cp(i) for i in idx)
            n2 = {str(Bf(x, x)) for x in pts}; ij = {str(Bf(pts[a], pts[c_])) for a in range(3) for c_ in range(a+1, 3)}
            s = (sum(x[0] for x in pts), sum(x[1] for x in pts))
            eq = len(n2) == 1 and len(ij) == 1 and ij == {str(-Bf(pts[0], pts[0])/2)}
            GEO[f"{'-' if anti else ''}{nm}[{('-' if anti else '') + g}]"] = dict(points=pts, norm2=sorted(n2), pair=sorted(ij), sum=s, equilateral=eq)
            tri_ok = tri_ok and eq and s == (0, 0)
P("  all quark triplets (every name, generation, antiparticle): equilateral triangle about the origin (equal |.|^2, pairwise B = -|.|^2/2, sum 0):", tri_ok, "; number of triplets checked:", len(GEO))
ex = GEO["u[1]"]; P("  example u[1]: points", ex["points"], "norm^2", ex["norm2"], "pairwise B", ex["pair"])
exa = GEO["-u[-1]"]; P("  example anti -u[-1]: points", exa["points"], "= negatives of u[1]'s:", sorted((-a, -bb) for a, bb in ex["points"]) == exa["points"])
sets_tri = Counter(tuple(v["points"]) for k, v in GEO.items() if not k.startswith("-")); P("  distinct triangles among the particle (non-anti) quark triplets:", {str(k): v for k, v in sets_tri.items()})
sets_anti = Counter(tuple(v["points"]) for k, v in GEO.items() if k.startswith("-")); P("  distinct triangles among the antiparticle triplets:", {str(k): v for k, v in sets_anti.items()})
gl = sorted(cp(i) for i in range(NR) if lab[i]["cls"] == "gluon"); gn = {str(Bf(x, x)) for x in gl}
ang = sorted(Bf(gl[0], x)/Bf(gl[0], gl[0]) for x in gl)
P("  gluons: points", gl, "|.|^2", gn, "; B(g0, g)/|g0|^2 over the six (cosines):", [str(x) for x in ang], "-> regular hexagon (cosines 1, 1/2, 1/2, -1/2, -1/2, -1):", [str(x) for x in ang] == ["-1", "-1/2", "-1/2", "1/2", "1/2", "1"], "; roots of colour weight (0,0) among gluon class:", sum(1 for i in range(NR) if lab[i]["cls"] == "gluon" and cp(i) == (0, 0)))
P("  gluons' p_2:", Counter(Pn(i)[1] for i in range(NR) if lab[i]["cls"] == "gluon"))
# triplet radius vs hexagon radius
P("  triangle vertex |.|^2 = ", ex["norm2"], "; hexagon vertex |.|^2 =", sorted(gn), "; ratio hexagon/triangle:", [str(Fq(x)/Fq(ex['norm2'][0])) for x in gn])
W_ = [i for i in range(NR) if lab[i]["cls"] == "W_boson"]; P("  W bosons: (p1,p2,p3) =", [Pn(i) for i in W_], "|.|^2 =", [str(dist2(i)) for i in W_])
lep = {}
for i in range(NR):
    m = re.match(r"matter\((-?)(e|nu|e\^c|nu\^c)\[(-?\d+)\]\)", lab[i]["cls"])
    if m: lep.setdefault(m.group(1) + m.group(2), set()).add(Pn(i))
P("  leptons (any generation): points", {k: sorted(v) for k, v in lep.items()})
for nm in quark_names:
    s_ = set(); 
    for i in range(NR):
        m = re.match(r"matter\((-?)(" + re.escape(nm) + r")\[(-?\d+)\]\)", lab[i]["cls"])
        if m and not m.group(1): s_.add(Pn(i)[1])
    P(f"  quark {nm}: p_2 values {sorted(s_)}")
P("  distinct (p1,p2,p3) cells occupied by each broad group (p_2 line for colourless; plane for coloured): total cells", len(set(Pn(i) for i in range(NR))))
# ---------- 4 colour-neutral combinations
P("\n4. colour-neutral combinations sit at the origin of the (p_1,p_3) plane")
cpts = Counter(cp(i) for i in range(NR)); P("  roots per colour point (p_1,p_3):", dict(sorted(cpts.items())))
ordered_pairs = sum(cpts[k]*cpts.get((-k[0], -k[1]), 0) for k in cpts)
unp = (ordered_pairs - cpts[(0, 0)]) // 2 + cpts[(0, 0)]*(cpts[(0, 0)]-1)//2 if False else None
# unordered pairs {r,s}, r != s, with colour sum zero
npair = 0; npair_nz = 0; trip = 0; trip_nz = 0
cl = [cp(i) for i in range(NR)]
for i in range(NR):
    for j in range(i+1, NR):
        if cl[i][0] + cl[j][0] == 0 and cl[i][1] + cl[j][1] == 0:
            npair += 1
            if cl[i] != (0, 0): npair_nz += 1
P("  unordered pairs of distinct roots with colour sum zero:", npair, "; of which both members coloured:", npair_nz, "; opposite pairs (r,-r):", NR//2, "; coloured pairs that are not opposites:", npair_nz - sum(1 for i in range(NR) if cl[i] != (0, 0) and True)//2)
cA = np.array(cl)
# triples: count via dictionary of pair sums
from itertools import combinations
cnt3 = 0; cnt3_nz = 0; cnt3_E8closed = 0
pairsum = {}
for i in range(NR):
    for j in range(i+1, NR):
        pairsum.setdefault((cl[i][0]+cl[j][0], cl[i][1]+cl[j][1]), []).append((i, j))
for i in range(NR):
    need = (-cl[i][0], -cl[i][1])
    for (a_, bb_) in pairsum.get(need, []):
        if a_ > i and bb_ > i:
            cnt3 += 1
            if cl[i] != (0, 0) and cl[a_] != (0, 0) and cl[bb_] != (0, 0): cnt3_nz += 1
P("  unordered triples of distinct roots with colour sum zero:", cnt3, "; of which all three coloured:", cnt3_nz)
# the three colours of one quark
ok3 = True; nq = 0
for g in ("1", "2", "3", "4"):
    for nm in quark_names:
        for anti in (False, True):
            idx = [i for i in range(NR) if lab[i]["cls"] == f"matter({'-' if anti else ''}{nm}[{('-' if anti else '') + g}])"]
            if len(idx) == 3:
                nq += 1
                ok3 = ok3 and (sum(cl[i][0] for i in idx), sum(cl[i][1] for i in idx)) == (0, 0)
P("  three colours of one quark (same name and generation): colour sum zero for all", nq, "triplets:", ok3, "; but their (p_2) and p_4.. differ? p-vectors sum over the three colours: p_4 sum =", Counter(sum(int(PM[i,3]) for i in [i for i in range(NR) if lab[i]['cls'] == f'matter(u[1])']) for _ in [0]))
q_aq = 0; q_aq_ok = 0
for i in range(NR):
    for j in range(NR):
        if lab[i]["cls"].startswith("matter") and lab[j]["cls"].startswith("matter") and cl[i] != (0, 0) and cl[j] == (-cl[i][0], -cl[i][1]): q_aq += 1
P("  ordered (matter coloured, matter with opposite colour) pairs:", q_aq)
# E8-closed triples (r+s+t=0): all products vanish
triE = 0
for i in range(NR):
    for j in range(i+1, NR):
        s = tuple(np.array(ROOTS[i]) + np.array(ROOTS[j]))
        k = IDX.get(tuple(-np.array(s)))
        if k is not None and k > j: triE += 1
P("  triples of roots summing to zero in E8 (closed):", triE, "; all eight products vanish for them (linear): true by construction")
P("  a single coloured root has (p_1,p_3) != (0,0) in B by the definition colour = (p_1,p_3); the origin of the plane holds only", cpts[(0, 0)], "roots, all colourless:", all(cl[i] != (0, 0) or lab[i]["col_w"] == (0, 0) for i in range(NR)))
R["part4"] = dict(pairs_colour_zero=npair, triples_colour_zero=cnt3, triples_all_coloured=cnt3_nz, closed_triples=triE, origin_roots=cpts[(0, 0)])
# ---------- 5 remainder
P("\n5. the remainder R_3 = <alpha_perp, b> against all products")
Cs = sympy.Matrix(C.tolist()); cs = sympy.Matrix(c)
lam = Cs.inv()*cs; mu = Cs[:3, :3].inv()*cs[:3, :]
coef = [lam[k] - (mu[k] if k < 3 else 0) for k in range(8)]
P("  F = <alpha,b> = sum_k lam_k p_k with lam = C^-1 c =", [str(x) for x in lam], "; first-three part uses mu = C3^-1 c3 =", [str(x) for x in mu])
P("  R_3 = sum_k rho_k p_k, rho =", [str(x) for x in coef])
R3 = np.array([sum(float(coef[k])*int(PM[i, k]) for k in range(8)) for i in range(NR)])
# numeric check against run1910's definition
coef3 = PM[:, :3] @ np.linalg.inv(C[:3, :3].astype(float)); R3chk = FF - coef3 @ np.array(c[:3], float)
P("  matches run 1910's R_3 = F - (alpha_par, b):", bool(np.allclose(R3, R3chk)), "; values of R_3:", sorted(set(round(float(x), 6) for x in R3)))
nz = [k+1 for k in range(8) if coef[k] != 0]; P("  p_k with non-zero rho_k:", nz, "; involves p_1..p_3:", any(coef[k] != 0 for k in range(3)))
# p_4..p_8 alone
def determined_by(cols, f):
    d = {}
    for i in range(NR): d.setdefault(tuple(int(PM[i, k]) for k in cols), set()).add(round(float(f[i]), 6))
    return max(len(v) for v in d.values()), len(d)
P("  R_3 given p_4..p_8:", determined_by((3,4,5,6,7), R3), "(max values per tuple, tuples); given p_4:", determined_by((3,), R3), "; given p_1..p_3:", determined_by((0,1,2), R3))
# R_3 as combination of readings' own labels
Qv_ = np.array([float(lab[i]["Q"]) for i in range(NR)]); Tv = np.array([float(lab[i]["T3"]) for i in range(NR)]); Yv_ = np.array([float(lab[i]["Y"]) for i in range(NR)]); BLv_ = np.array([float(lab[i]["BL"]) for i in range(NR)])
X = np.stack([PM[:, 0], PM[:, 1], PM[:, 2], Qv_, BLv_], 1).astype(float)
co, *_ = np.linalg.lstsq(X, R3, rcond=None); P("  R_3 in (colour p_1,p_3, T3-line p_2, Q, B-L) alone: fits:", bool(np.allclose(X @ co, R3)), "(residual max", float(np.abs(X @ co - R3).max()), ")")
for nm, ks in (("p_1..p_3, Q, B-L, p_6", (0,1,2,5)), ("p_1..p_3, p_4, p_5, p_6", (0,1,2,5))):
    pass
X2 = np.concatenate([X, PM[:, 5:6].astype(float)], 1); co2, *_ = np.linalg.lstsq(X2, R3, rcond=None); P("  plus p_6:", bool(np.allclose(X2 @ co2, R3)))
X3 = PM[:, 3:8].astype(float); co3, *_ = np.linalg.lstsq(np.concatenate([X3, PM[:, :3].astype(float)], 1), R3, rcond=None)
P("  per kind: R_3 values and p_4 values:")
for k in sorted(K, key=lambda k: (not k[0].startswith("matter"), k)):
    idx = K[k]; P(f"    {' | '.join(k)}: R_3 {sorted(set(round(float(R3[i]),4) for i in idx))}; p_4 {sorted(set(int(PM[i,3]) for i in idx))}; Q {sorted(set(str(lab[i]['Q']) for i in idx))}")
R["part5"] = dict(rho=[str(x) for x in coef], lam=[str(x) for x in lam], mu=[str(x) for x in mu])
# ---------- 6 along the ring
P("\n6. products along a ring of thirty (the tick W; and the hub-less turn H0)")
H0 = np.array(L.RB["H0"], dtype=np.int64)
def pvec(r): return tuple(int(x) for x in (np.array(r) @ C))
def orbit(M, i):
    r = ROOTS[i].copy(); out = []
    for t in range(60):
        out.append(r.copy()); r = M @ r
        if (r == ROOTS[i]).all(): break
    return out
labfit = {}
for nm, vals in (("Q", Qv_), ("T3", Tv), ("Y", Yv_), ("BL", BLv_)):
    co_, *_ = np.linalg.lstsq(PM.astype(float), vals, rcond=None); assert np.allclose(PM @ co_, vals); labfit[nm] = co_
def labs_of(r):
    pv = np.array(pvec(r), float); return {nm: float(pv @ co_) for nm, co_ in labfit.items()}
S6 = {}
for nm, M in (("W (the tick)", W), ("H0 (hub-less turn)", H0)):
    const13 = const2 = constall = constQ = constT = constcol = 0; rl = Counter(); ncell = Counter()
    for i in range(NR):
        o = orbit(M, i); rl[len(o)] += 1
        cells = [pvec(r)[:3] for r in o]; ncell[len(set(cells))] += 1
        const13 += len({(a, c_) for a, _, c_ in cells}) == 1; const2 += len({bb for _, bb, _ in cells}) == 1; constall += len(set(cells)) == 1
        ls = [labs_of(r) for r in o]; constQ += len({round(l["Q"], 6) for l in ls}) == 1; constT += len({round(l["T3"], 6) for l in ls}) == 1
    P(f"  {nm}: ring lengths {dict(sorted(rl.items()))}; roots whose colour (p_1,p_3) is constant on the ring: {const13}; p_2 constant: {const2}; all three constant: {constall}; Q constant: {constQ}; T3 constant: {constT}; distinct cells met per ring: {dict(sorted(ncell.items()))}")
    S6[nm] = dict(ringlen=dict(rl), colour_const=const13, p2_const=const2, all_const=constall, Q_const=constQ, T3_const=constT, cells_per_ring=dict(ncell))
R["part6"] = S6
def show_ring(i, M, nm):
    o = orbit(M, i); P(f"  ring of {nm} through root {i} (B class {lab[i]['cls']}), length {len(o)}: t: (p1,p2,p3) Q class")
    cells = []
    for t, r in enumerate(o):
        pv3 = pvec(r)[:3]; l = labs_of(r); k = IDX[tuple(r)]; cells.append(pv3)
        P(f"    t={t:2d} {pv3} Q={l['Q']:+.3f} T3={l['T3']:+.1f} {lab[k]['cls']}")
    steps = Counter(tuple(np.sign(np.array(cells[(t+1) % len(cells)]) - np.array(cells[t])).tolist()) for t in range(len(cells)))
    P("    closed loop: last returns to first:", True, "; cells visited:", len(set(cells)), "; moves per tick (change in p1,p2,p3) max abs step:", int(max(abs(np.array(cells[(t+1) % len(cells)]) - np.array(cells[t])).max() for t in range(len(cells)))))
i_u = [i for i in range(NR) if lab[i]["cls"] == "matter(u[1])"][0]
show_ring(i_u, W, "W")
i_e = [i for i in range(NR) if lab[i]["cls"] == "matter(e[1])"][0]
show_ring(i_e, W, "W")
show_ring(i_u, H0, "H0")
# which kinds on a W ring: do rings keep kind classes?
mix = Counter()
for i in range(NR):
    o = orbit(W, i); mix[len({re.sub(r"\[-?\d+\]", "", lab[IDX[tuple(r)]]["cls"]) for r in o})] += 1
P("  number of distinct B kinds (generation dropped) met on a W ring, over the roots:", dict(sorted(mix.items())))
steps_all = Counter()
for i in range(NR):
    o = orbit(W, i)
    for t in range(len(o)):
        d_ = np.array(pvec(o[(t+1) % len(o)])[:3]) - np.array(pvec(o[t])[:3]); steps_all[int(abs(d_).max())] += 1
P("  tick step in the cells: max |change| of (p_1,p_2,p_3) per tick, counted over all roots and ticks:", dict(sorted(steps_all.items())))

# extra: is R_3 a function of (kind, generation) / (kind, colour)?  (matter roots)
dd = {}; de = {}; df = {}
for i in range(NR):
    m = re.match(r"matter\((-?)(.+?)\[(-?\d+)\]\)", lab[i]["cls"])
    if not m: continue
    dd.setdefault((m.group(1), m.group(2), m.group(3)), set()).add(round(float(R3[i]), 6))
    de.setdefault((m.group(1), m.group(2), cp(i)), set()).add(round(float(R3[i]), 6))
    df.setdefault((m.group(1), m.group(2), m.group(3), cp(i)), set()).add(round(float(R3[i]), 6))
P("\n5b. matter roots: R_3 given (kind, generation): max values per class", max(len(v) for v in dd.values()), "over", len(dd), "classes; given (kind, colour point):", max(len(v) for v in de.values()), "over", len(de), "; given (kind, generation, colour):", max(len(v) for v in df.values()), "over", len(df))
ex_ = {k: sorted(v) for k, v in dd.items() if k[1] == "u" and k[0] == ""}; P("   R_3 of u by generation:", ex_)
ex_ = {k: sorted(v) for k, v in dd.items() if k[1] == "e" and k[0] == ""}; P("   R_3 of e by generation:", ex_)
json.dump(R, open(os.path.join(HERE, "results.json"), "w"), default=lambda o: o.item() if hasattr(o, "item") else str(o), indent=1)
P("done")

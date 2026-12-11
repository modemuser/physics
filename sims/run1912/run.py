"""run 1912: the generation ladder R_3 / F over the four copies of each kind: exactness, orientations, storeys, family cycle, reading A. Machine side: E8 only. Header copied from run 1912."""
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

# ======================= run 1912 body =======================
import itertools
def r6(x): return round(float(x), 6)
Cf = C.astype(float)
def Rn_all(bv, n):
    """R_n(root) = <alpha_perp_n, b> for all 240 roots; n=0 gives F."""
    c_ = C @ bv
    F_ = ROOTS @ c_
    if n == 0: return F_.astype(float)
    Cn = Cf[:n, :n]; pn = PM[:, :n].astype(float)
    return F_ - pn @ np.linalg.inv(Cn) @ c_[:n].astype(float)
trip = lambda i: tuple(int(x) for x in ROOTS[i][5:8])
COPYLAB = {1: (1,0,0), 2: (1,1,0), 3: (1,1,1), 4: (-3,-2,-1)}
def copy_trip(i):
    t = trip(i)
    for k, l in COPYLAB.items():
        if t == l: return k
        if t == tuple(-x for x in l): return -k
    return None
matter = [i for i in range(NR) if lab[i]["name"] is not None]
assert len(matter) == 128 and all(copy_trip(i) == lab[i]["copy"] for i in matter)
P("\n0. what 'generation' is in the label code (sims/batch7/lib_hinge.py copy_of, COPYLAB): the copy is read from the node counts (n_6,n_7,n_8) of the root in simple-root coordinates: copy 1 = (1,0,0), 2 = (1,1,0), 3 = (1,1,1), 4 = (-3,-2,-1), antiparticle copies -k = the negatives. All 128 matter roots checked: copy = copy_trip:", True)
P("   roots whose (n_6,n_7,n_8) is one of the 8 triples:", sum(1 for i in range(NR) if copy_trip(i) is not None))
d_ = {}
for i in matter: d_.setdefault((int(PM[i,5]), int(PM[i,6]), int(PM[i,7])), set()).add(lab[i]["copy"])
P("   copy as a function of (p_6,p_7,p_8) on matter roots: max copies per tuple", max(len(v) for v in d_.values()), "over", len(d_), "tuples")
d_ = {}
for i in matter: d_.setdefault(tuple(int(x) for x in PM[i, 3:8]), set()).add(lab[i]["copy"])
P("   copy as a function of (p_4..p_8) on matter roots: max copies per tuple", max(len(v) for v in d_.values()), "over", len(d_), "tuples")
def kname(i): return lab[i]["name"]
kinds = sorted({kname(i) for i in matter}, key=lambda s: (s.startswith("-"), s.lstrip("-")))
cop = {k: [i for i in matter if lab[i]["copy"] == k] for k in (1,2,3,4)}
CAR = {}
for a in (1,2,3,4):
    for b_ in (1,2,3,4):
        if a == b_: continue
        cand = [c_i for c_i in range(NR) if all(tuple(ROOTS[v] + ROOTS[c_i]) in IDX and lab[IDX[tuple(ROOTS[v] + ROOTS[c_i])]]["copy"] == b_ for v in cop[a])]
        assert len(cand) == 1; CAR[(a, b_)] = cand[0]
P("   carriers c_ij: 12, unique; (p_1,p_2,p_3) of all 12:", sorted({Pn(c_) for c_ in CAR.values()}), "; p_4 (hub level) of c_1j:", [int(PM[CAR[(1,j)],3]) for j in (2,3,4)], " c_12 =", ROOTS[CAR[(1,2)]].tolist(), "c_23 =", ROOTS[CAR[(2,3)]].tolist(), "c_34 =", ROOTS[CAR[(3,4)]].tolist())
shift_ok = all(kname(IDX[tuple(ROOTS[v] + ROOTS[CAR[(1, j)]])]) == kname(v) for j in (2,3,4) for v in cop[1])
P("   adding c_1j to a copy-1 member gives the same kind in copy j (all kinds):", shift_ok)

R3 = Rn_all(b, 3); Ff = Rn_all(b, 0)
P("\n1. R_3 and F of every kind over its copies (standard order); b =", b.tolist())
steps = {j: r6(R3[CAR[(1, j)]]) for j in (2,3,4)}
P("   Delta_j = R_3(c_1j) =", steps, "; F(c_1j) =", {j: r6(Ff[CAR[(1, j)]]) for j in (2,3,4)}, "; R_3 = F on carriers (p_1..p_3 = 0):", all(abs(R3[c_] - Ff[c_]) < 1e-9 for c_ in CAR.values()))
TAB1 = {}; allfit = True; orders = {}
for k in kinds:
    cols = {}
    for i in matter:
        if kname(i) == k: cols.setdefault(abs(lab[i]["copy"]), []).append(i)
    vals = {c_: sorted({r6(R3[i]) for i in idx}) for c_, idx in cols.items()}
    assert all(len(v) == 1 for v in vals.values())
    v1 = {c_: vals[c_][0] for c_ in vals}
    Fv = {c_: sorted({r6(Ff[i]) for i in idx}) for c_, idx in cols.items()}
    anti = k.startswith("-")
    base = v1[1]; dl = {j: r6(v1[j] - v1[1]) for j in (2,3,4)}
    order = sorted(v1, key=lambda c_: v1[c_]); orders[k] = order
    TAB1[k] = dict(R3=v1, F=Fv, base=base, steps=dl, order=order)
    sgn = -1 if anti else 1
    allfit &= all(abs(dl[j] - sgn * steps[j]) < 1e-9 for j in (2,3,4))
    P(f"   {k:7s} R_3 by copy 1..4: {[v1[c_] for c_ in (1,2,3,4)]}  = {base} + {[0]+[dl[j] for j in (2,3,4)]}; F by copy: {[Fv[c_] for c_ in (1,2,3,4)]}; order by R_3 (low to high): {order}; position of copy 4: {order.index(4)+1} of 4")
P("   R_3(kind, copy j) = R_3(kind, 1) + sign * Delta_j, sign +1 particles, -1 antiparticles:", allfit)
P("   orders of copies by R_3:", {tuple(v) for k, v in orders.items() if not k.startswith('-')}, "particles;", {tuple(v) for k, v in orders.items() if k.startswith('-')}, "antiparticles")
P("   base by kind (copy 1):", {k: TAB1[k]['base'] for k in kinds})
R["part1"] = dict(Delta=steps, tab={k: dict(R3=v["R3"], base=v["base"], steps=v["steps"], order=v["order"]) for k, v in TAB1.items()}, allfit=bool(allfit))

Pfam = S[7] @ S[8]
P("\n4. the family cycle. P = s_7 s_8 (matrix S[7]@S[8], order", mord(Pfam), ")")
cyc = Counter(); keep = True; dR = {}
for i in matter:
    j = IDX[tuple(Pfam @ ROOTS[i])]
    keep &= (kname(j) == kname(i)) and Pn(i)[:3] == Pn(j)[:3] and lab[i]["Q"] == lab[j]["Q"]
    cyc[(lab[i]["copy"], lab[j]["copy"])] += 1
    dR.setdefault((lab[i]["copy"]), set()).add((r6(R3[j] - R3[i]), r6(Ff[j] - Ff[i])))
P("   P maps (copy -> copy):", dict(sorted(cyc.items())), "; keeps kind, (p_1,p_2,p_3), Q:", keep)
P("   shift of (R_3, F) under P by starting copy:", {k: sorted(v) for k, v in sorted(dR.items())})
sw = {}
for (a, b_), ci in CAR.items():
    if a < b_:
        M = refl(ROOTS[ci]); perm_ = {}; ok = True
        for i in matter:
            j = IDX[tuple(M @ ROOTS[i])]; ok &= Pn(i)[:3] == Pn(j)[:3]
            perm_[lab[i]["copy"]] = lab[j]["copy"] if lab[j]["name"] is not None else None
        sw[(a, b_)] = (M, perm_, ok)
        P(f"   reflection in carrier c_{a}{b_}: copy map {dict(sorted(perm_.items()))}; keeps (p_1,p_2,p_3) on matter: {ok}")
M12, M23, M34 = sw[(1,2)][0], sw[(2,3)][0], sw[(3,4)][0]
C4 = M34 @ M23 @ M12
P("   C4 = s(c_34) s(c_23) s(c_12): order", mord(C4))
cyc4 = Counter(); keep4 = True; dR4 = {}
for i in matter:
    j = IDX[tuple(C4 @ ROOTS[i])]
    keep4 &= lab[j]["name"] is not None and Pn(i)[:3] == Pn(j)[:3] and lab[i]["Q"] == lab[j]["Q"] and lab[i]["T3"] == lab[j]["T3"] and lab[i]["Y"] == lab[j]["Y"]
    cyc4[(lab[i]["copy"], lab[j]["copy"])] += 1
    dR4.setdefault(lab[i]["copy"], set()).add((r6(R3[j] - R3[i]), r6(Ff[j] - Ff[i])))
P("   C4 maps (copy -> copy):", dict(sorted(cyc4.items())), "; keeps colour, T3, Y, Q:", keep4)
P("   shifts of (R_3, F) under C4 by starting copy:", {k: sorted(v) for k, v in sorted(dR4.items())})
P("   kind kept (name) under C4:", all(kname(IDX[tuple(C4 @ ROOTS[i])]) == kname(i) for i in matter))
Winv = np.rint(np.linalg.inv(W)).astype(np.int64)
P("   W P = P W:", bool((W @ Pfam == Pfam @ W).all()), "; W C4 = C4 W:", bool((W @ C4 == C4 @ W).all()), "; W P W^-1 = P^k for some k:", any(((W @ Pfam @ Winv) == np.linalg.matrix_power(Pfam, k_)).all() for k_ in range(3)))
trans = Counter(); nm = 0; ntot = 0; kindchange = Counter()
for i in matter:
    r = ROOTS[i].copy()
    for t in range(30):
        r2 = W @ r; ntot += 1
        j = IDX[tuple(r2)]
        if lab[j]["name"] is not None and lab[IDX[tuple(r)]]["name"] is not None:
            nm += 1; trans[(lab[IDX[tuple(r)]]["copy"], lab[j]["copy"])] += 1
            kindchange[kname(IDX[tuple(r)]) == kname(j)] += 1
        r = r2
P("   W along rings of the 128 matter roots: steps", ntot, ", matter -> matter:", nm, "; copy (signed) k -> k' counts:", dict(sorted(trans.items())), "; same kind after the step:", dict(kindchange))
R["part4"] = dict(P_cycle={str(k): v for k, v in cyc.items()}, C4_cycle={str(k): v for k, v in cyc4.items()}, C4_shifts={str(k): sorted(v) for k, v in dR4.items()}, P_shifts={str(k): sorted(v) for k, v in dR.items()})

P("\n2. the 256 orientations of the nine reflections (run 1903's construction): is the ladder forced by E8 with any order?")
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
def day_b(order_nodes):
    X = ROOTS.copy(); bits = np.zeros((NR, 30), dtype=np.int64); Cc = C @ THETA
    for t in range(30):
        for k in order_nodes:
            if k == 0:
                X = X @ S_TH.T; bits[:, t] = X @ Cc
            else: X = X @ S[k].T
    f = bits.sum(1); cc = np.array([f[IDX[tuple(I8[k])]] for k in range(8)])
    bo = np.rint(np.linalg.inv(C) @ cc).astype(np.int64); assert (ROOTS @ C @ bo == f).all(); return bo
stepct = Counter(); matchstd = []; fullok = 0; rows = []
for oi, orient in enumerate(itertools.product((0,1), repeat=8)):
    od = topo(orient); bo = day_b(od)
    if (bo == b).all(): matchstd.append((oi, od))
    R3o = Rn_all(bo, 3); F0 = Rn_all(bo, 0)
    Dl = [R3o[CAR[(1, j)]] for j in (2,3,4)]; assert np.allclose(Dl, [F0[CAR[(1, j)]] for j in (2,3,4)])
    dd = tuple(int(round(x)) for x in Dl)
    st = (dd[0], dd[1]-dd[0], dd[2]-dd[1]); stepct[st] += 1
    good = True
    for k in kinds:
        vs = []
        for cpy in (1,2,3,4):
            idx = [i for i in matter if kname(i) == k and abs(lab[i]["copy"]) == cpy]
            s_ = {r6(R3o[i]) for i in idx}; assert len(s_) == 1; vs.append(s_.pop())
        sv = sorted(vs); good &= all(abs((sv[t+1] - sv[t]) - 1) < 1e-9 for t in range(3))
    fullok += good
    rows.append((oi, od, bo.tolist(), st, good))
P("   orientations whose b equals the standard b:", matchstd, "(STD order", STD, ")")
P("   orientations for which each kind's four R_3 values are spaced by exactly one (distinct, consecutive) for all 32 kinds:", fullok, "of 256")
P("   consecutive steps (copy1->2, 2->3, 3->4) of Delta over the 256 (steps: count):", dict(sorted(stepct.items(), key=lambda kv: -kv[1])))
same1 = sum(v for st, v in stepct.items() if abs(st[0]) == abs(st[1]) == abs(st[2]) == 1)
P("   orientations with all three steps of size 1:", same1, "; of them equal sign (monotone in copy order):", sum(v for st, v in stepct.items() if st in ((1,1,1), (-1,-1,-1))))
sizes = Counter(tuple(sorted(abs(x) for x in st)) for st in [r[3] for r in rows]); P("   multisets of |steps| over the 256 (top 12):", dict(sorted(sizes.items(), key=lambda kv: -kv[1])[:12]))
ordc = Counter()
for oi, od, bo, st, good in rows:
    dd = [0, st[0], st[0]+st[1], st[0]+st[1]+st[2]]
    ordc[tuple(int(c_+1) for c_ in sorted(range(4), key=lambda c_: dd[c_]))] += 1
P("   order of the copies by R_3 (low to high, particles), over the 256 (top 10):", dict(sorted(ordc.items(), key=lambda kv: -kv[1])[:10]))
pos4 = Counter()
for oi, od, bo, st, good in rows:
    if good:
        dd = [0, st[0], st[0]+st[1], st[0]+st[1]+st[2]]; o = sorted(range(4), key=lambda c_: dd[c_]); pos4[o.index(3)+1] += 1
P("   among the ladder orientations, position of copy 4 in the order low->high:", dict(pos4))
P("   standard order: <c_12,b>, <c_23,b>, <c_34,b> =", [int(ip(ROOTS[CAR[p_]], b)) for p_ in ((1,2),(2,3),(3,4))])
R["part2"] = dict(n_ladder=int(fullok), steps={str(k): v for k, v in stepct.items()}, order={str(k): v for k, v in ordc.items()}, std_match=[oi for oi, _ in matchstd])

P("\n3. R_n over the four copies, n = 0 (the day sum F) to 8: step Delta^(n)_j = R_n(c_1j); (distinct values over copies, pairwise gaps) over (kind, colour point)")
S3 = {}
for n in range(0, 9):
    Rn = Rn_all(b, n)
    dl = [r6(Rn[CAR[(1, j)]]) for j in (2,3,4)]
    sets = Counter()
    for k in kinds:
        for cpt in {Pn(i) for i in matter if kname(i) == k}:
            vs = []
            for cpy in (1,2,3,4):
                idx = [i for i in matter if kname(i) == k and abs(lab[i]["copy"]) == cpy and Pn(i)[:3] == cpt]
                s_ = {r6(Rn[i]) for i in idx}; assert len(s_) == 1; vs.append(s_.pop())
            sets[(len(set(vs)), tuple(sorted(set(round(abs(x - y), 4) for x, y in itertools.combinations(vs, 2)))))] += 1
    P(f"   n={n}: Delta_2,3,4 = {dl}  (steps 1->2,2->3,3->4: {[r6(dl[0]), r6(dl[1]-dl[0]), r6(dl[2]-dl[1])]}); {dict(sets)}")
    S3[n] = dict(Delta=dl, sets={str(k): v for k, v in sets.items()})
R["part3"] = S3
chk = all(abs((R3[i] - Ff[i]) - (R3[j] - Ff[j])) < 1e-9 for i in matter for j in matter if kname(i) == kname(j) and Pn(i)[:3] == Pn(j)[:3])
P("   R_3 - F is the same for all copies of (kind, colour point):", chk)
fv = {f"{a}{b_}": int(ip(ROOTS[CAR[(a,b_)]], b)) for a in (1,2,3,4) for b_ in (1,2,3,4) if a < b_}
P("   <c_ij, b> (day sum f of the six carriers up the copies) and ring lengths 30/gcd(30,|f|) (CRY-835):", {k: (v, 30 // int(np.gcd(30, abs(v)))) for k, v in fv.items()})

P("\n5. reading A (labels in the tick's own frame): generations are places of the ring of five")
BA = np.array([int(x) for x in L.RA["b"]], dtype=np.int64)
P("   b_A = -b:", bool((BA == -b).all()), "; f = <alpha,b_A> = 6 Y for all 240:", all(fractions.Fraction(int(ip(ROOTS[IDX[tuple(l['root'])]], BA)), 6) == l["Y"] for l in L.RA["labels"]))
R3A = Rn_all(BA, 3); FA = Rn_all(BA, 0)
grp = {}
for l in L.RA["labels"]:
    i = IDX[tuple(l["root"])]; tl = l["tl"]
    if tl is None: continue
    if tl[0] == "1": place = tl[1]; sub = ("ten", l["kind"], str(l["Q"]), l["col"], l["wk"], tl[2])
    elif tl[0] == "2": place = tl[1]; sub = ("five", l["kind"], str(l["Q"]), l["col"], l["wk"], tl[2])
    else: place = (tl[1], tl[2]); sub = ("single", l["kind"], str(l["Q"]), l["col"], l["wk"], 0)
    grp.setdefault(sub, {}).setdefault(place, []).append(i)
Fconst = Fvary = Rconst = Rvary = 0; lines = []
for sub, pl in sorted(grp.items(), key=lambda kv: str(kv[0])):
    if sub[0] != "ten": continue
    Fv_ = {p_: sorted({r6(FA[i]) for i in idx}) for p_, idx in pl.items()}; Rv_ = {p_: sorted({r6(R3A[i]) for i in idx}) for p_, idx in pl.items()}
    Fs = {tuple(v) for v in Fv_.values()}; Rs_ = {tuple(v) for v in Rv_.values()}
    Fconst += len(Fs) == 1; Fvary += len(Fs) > 1; Rconst += len(Rs_) == 1; Rvary += len(Rs_) > 1
    lines.append((sub, len(pl), Fs, Rv_))
P("   ten-type groups (kind,Q,col,wk,sign) over the five places j:", len(lines), "; F_A same at all places:", Fconst, "; varies:", Fvary, "; R_3 (b_A) same at all places:", Rconst, "; varies:", Rvary)
for sub, npl, Fs, Rv_ in lines[:6]:
    P("    ", sub, "places", npl, "F_A:", sorted(Fs), "R_3 by place:", dict(sorted(Rv_.items())))
spreadR = Counter()
for sub, npl, Fs, Rv_ in lines:
    spreadR[tuple(sorted({x for v in Rv_.values() for x in v}))] += 1
P("   sets of R_3 values over places (value set: count, top 8):", dict(sorted(spreadR.items(), key=lambda kv: -kv[1])[:8]))
for typ in ("five", "single"):
    g_ = [(s_, pl) for s_, pl in grp.items() if s_[0] == typ]
    nF = sum(1 for s_, pl in g_ if len({tuple(sorted({r6(FA[i]) for i in idx})) for idx in pl.values()}) > 1)
    nR = sum(1 for s_, pl in g_ if len({tuple(sorted({r6(R3A[i]) for i in idx})) for idx in pl.values()}) > 1)
    P(f"   {typ}-type groups: {len(g_)}; F_A varying over places: {nF}; R_3 varying: {nR}")
R["part5"] = dict(F_const=int(Fconst), F_vary=int(Fvary), R_const=int(Rconst), R_vary=int(Rvary))
json.dump(R, open(os.path.join(HERE, "results.json"), "w"), default=lambda o: o.item() if hasattr(o, "item") else str(o), indent=1)
P("done")

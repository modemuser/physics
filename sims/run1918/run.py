"""run 1918: who sits in the classes (E,Q) of the E9 counts. Machine side, E8 only, exact integers. Setup copied from run1912."""
import os, sys, json, itertools, fractions
sys.dont_write_bytecode = True
import numpy as np
from collections import Counter, defaultdict
HERE = os.path.dirname(os.path.abspath(__file__))
OUT = open(os.path.join(HERE, "out.txt"), "w")
def P(*a):
    s = " ".join(str(x) for x in a); print(s); OUT.write(s + "\n"); OUT.flush()
Fr = fractions.Fraction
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
ROOTS = np.array(sorted(roots), dtype=np.int64); NR = 240; assert NR == len(ROOTS)
IDX = {tuple(int(x) for x in r): i for i, r in enumerate(ROOTS)}
THETA = np.array((2,3,4,6,5,4,3,2)); S_TH = refl(THETA)
SK = [S_TH] + S[1:]          # SK[0] = s_theta, SK[k] = s_k
def word(order):
    M = I8.copy()
    for k in order: M = SK[k] @ M
    return M
def mord(M, cap=400):
    X = M.copy()
    for n in range(1, cap+1):
        if (X == I8).all(): return n
        X = M @ X
STD = [4,2,3,5,1,6,7,8,0]
W = word(STD)
Wp = [I8]
for t in range(31): Wp.append(W @ Wp[-1])
f_basis = [sum(int(I8[k] @ Wp[t].T @ C @ THETA) for t in range(1, 31)) for k in range(8)]
b = np.rint(np.linalg.inv(C) @ np.array(f_basis)).astype(np.int64)
P("run 1918. W order", mord(W), "; b =", b.tolist(), "<b,b> =", ip(b, b), "; W b = b:", bool((W @ b == b).all()))
def act(M, i): return IDX[tuple(int(x) for x in M @ ROOTS[i])]
def neg(i): return IDX[tuple(-int(x) for x in ROOTS[i])]
# ---- counts
G = np.zeros((NR, 30), dtype=np.int64)
X = ROOTS.T.copy()
for t in range(30):
    X = W @ X
    G[:, t] = THETA @ C @ X     # <W^(t+1) a, theta>
E_ = (G == 0).sum(1); Q_ = 30 - E_; F_ = G.sum(1); SQ = (G*G).sum(1)
FF = np.array([ip(r, b) for r in ROOTS])
P("signed sum of bits = <alpha,b> for all 240:", bool((F_ == FF).all()))
js = json.load(open(os.path.join(HERE, "..", "run1917", "e9_counts.json")))
mism = 0
for i in range(NR):
    d = js[str(tuple(int(x) for x in ROOTS[i]))]
    if (d["E"], d["Q"], d["sq"]) != (int(E_[i]), int(Q_[i]), int(SQ[i])): mism += 1
P("reproduced run 1917 (E,Q,sq) for all 240 (mismatches):", mism)
fsign = Counter((js[str(tuple(int(x) for x in ROOTS[i]))]["f"] == F_[i], js[str(tuple(int(x) for x in ROOTS[i]))]["f"] == -F_[i]) for i in range(NR))
P("run1917's f equals mine / equals minus mine:", dict(fsign))
CLS = [(int(E_[i]), int(Q_[i])) for i in range(NR)]
classes = sorted(set(CLS))
members = {c: [i for i in range(NR) if CLS[i] == c] for c in classes}
P("classes (E,Q): count", {c: len(v) for c, v in members.items()})
# ---- labels
sys.path[:0] = ["<local-path>", "<local-path>", "<local-path>"]
import lib_batch9 as L
labB = [None]*NR; labA = [None]*NR
for l in L.RB["labels"]: labB[IDX[tuple(int(x) for x in l["root"])]] = l
for l in L.RA["labels"]: labA[IDX[tuple(int(x) for x in l["root"])]] = l
assert all(x is not None for x in labB) and all(x is not None for x in labA)
def kindB(i): return labB[i]["name"] if labB[i]["name"] is not None else labB[i]["cls"]
def kindA(i): return labA[i]["kind"]
def fq(x): return str(Fr(x))
P("\n== 1. who sits in each class, old labels (reading B): kind counts (kind: gauge-type = cls, matter = name)")
for c in classes:
    cn = Counter(kindB(i) for i in members[c])
    P(f"  {c}: {len(members[c])}  ", dict(sorted(cn.items())))
P("\n  by copy (matter only) and electric charge Q, per class:")
for c in classes:
    cc = Counter((labB[i]["copy"]) for i in members[c] if labB[i]["name"] is not None)
    qq = Counter(fq(labB[i]["Q"]) for i in members[c])
    P(f"  {c}: copies {dict(sorted(cc.items()))}; Q {dict(sorted(qq.items()))}")
P("\n  the 52 at (15,15), each root: kind, copy, col_w, T3, Y, Q, f, sq, ring")
orbit_of = {}; orbs = []
for i in range(NR):
    if i in orbit_of: continue
    o = []; j = i
    while True:
        o.append(j); orbit_of[j] = len(orbs); j = act(W, j)
        if j == i: break
    orbs.append(o)
P("  W-rings: lengths", dict(sorted(Counter(len(o) for o in orbs).items())), "; (E,Q) constant on each ring:", all(len({CLS[j] for j in o}) == 1 for o in orbs))
def row(i):
    l = labB[i]
    return f"    idx{i:3d} {tuple(int(x) for x in ROOTS[i])} kind={kindB(i)} copy={l['copy']} col={l['col_w']} T3={fq(l['T3'])} Y={fq(l['Y'])} Q={fq(l['Q'])} f={F_[i]} sq={SQ[i]} ring={len(orbs[orbit_of[i]])} E,Q={CLS[i]}"
for c in [(0,30),(10,20),(24,6)]:
    P(" class", c)
    for i in members[c]: P(row(i))
P(" class (15,15) summary by (kind,copy): ", dict(sorted(Counter((kindB(i), labB[i]["copy"]) for i in members[(15,15)]).items(), key=str)))
P("\n  matter kinds by copy: (E,Q), f, N=E/Q, alpha*omega (reading B)")
tab = defaultdict(set)
for i in range(NR):
    if labB[i]["name"] is not None:
        tab[(labB[i]["name"], labB[i]["copy"])].add((CLS[i], int(F_[i])))
for k in sorted(tab, key=lambda z: (z[0].startswith('-'), z[0].lstrip('-'), z[1])):
    P("   ", k, sorted(tab[k]))
P("\n  charged leptons and neutrinos in reading B (names e,e^c,nu,nu^c and antis): per copy")
for nm in ["e","e^c","nu","nu^c","-e","-e^c","-nu","-nu^c"]:
    for i in range(NR):
        if labB[i]["name"] == nm:
            P(f"   {nm:6s} copy {labB[i]['copy']}  (E,Q)={CLS[i]} f={F_[i]} N={Fr(CLS[i][0],CLS[i][1])} alpha*omega={Fr(CLS[i][0]*CLS[i][1],900)} ring={len(orbs[orbit_of[i]])}")
P("\n== 1A. reading A (tick's frame): kinds per class")
for c in classes:
    cn = Counter(kindA(i) + (":Q=" + fq(labA[i]["Q"]) if kindA(i) in ("L", "Lbar") else "") for i in members[c])
    P(f"  {c}: {len(members[c])}  ", dict(sorted(cn.items())))
P("  reading A, leptons: (kind, Q, place) -> (E,Q)")
tabA = defaultdict(set)
for i in range(NR):
    if kindA(i) in ("L", "Lbar", "e^c", "ebar", "nu^c/singlet"):
        tabA[(kindA(i), fq(labA[i]["Q"]), str(labA[i]["tl"]))].add((CLS[i], int(F_[i])))
for k in sorted(tabA): P("   ", k, sorted(tabA[k]))
P("  reading A for the classes (10,20), (0,30), (24,6):")
for c in [(0,30),(10,20),(24,6)]:
    for i in members[c]: P(f"    {c} idx{i} kind={kindA(i)} col={labA[i]['col']} wk={labA[i]['wk']} Y={fq(labA[i]['Y'])} T3={fq(labA[i]['T3'])} Q={fq(labA[i]['Q'])} tl={labA[i]['tl']}")

# ---- 2. structure
P("\n== 2. structure of each class as a set of roots")
def vecs(idx): return [ROOTS[i] for i in idx]
def closure(idx):
    S_ = set(tuple(int(x) for x in ROOTS[i]) for i in idx)
    ch = True
    while ch:
        ch = False
        L_ = [np.array(v) for v in S_]
        for r in L_:
            for a in L_:
                q = tuple(int(x) for x in a - ip(a, r)*r)
                if q not in S_: S_.add(q); ch = True
    return sorted(IDX[v] for v in S_)
def comps(idx):
    idx = list(idx); seen = set(); out = []
    for i in idx:
        if i in seen: continue
        st = [i]; comp = []; seen.add(i)
        while st:
            u = st.pop(); comp.append(u)
            for v in idx:
                if v not in seen and ip(ROOTS[u], ROOTS[v]) != 0: seen.add(v); st.append(v)
        out.append(comp)
    return out
def rtype(comp):
    n = len(comp); rk = np.linalg.matrix_rank(ROOTS[comp].astype(float))
    if n == 2*rk*(rk+1)//2 and n == rk*(rk+1): return f"A{rk}"
    if rk >= 4 and n == 2*rk*(rk-1): return f"D{rk}"
    if (rk, n) == (6, 72): return "E6"
    if (rk, n) == (7, 126): return "E7"
    if (rk, n) == (8, 240): return "E8"
    return f"rank{rk}/{n}roots"
def typestr(idx):
    cs = comps(idx); return " + ".join(sorted(rtype(c) for c in cs))
def stats(idx):
    s = set(idx)
    gram = Counter(ip(ROOTS[i], ROOTS[j]) for i in idx for j in idx if i < j)
    return dict(n=len(idx), neg_closed=all(neg(i) in s for i in idx), rank=int(np.linalg.matrix_rank(ROOTS[list(idx)].astype(float))), gram=dict(sorted(gram.items())))
def ringrel(idx):
    r = {}
    for k in (15, 10, 6):
        Wk = Wp[k]
        r[k] = dict(fixed=sum(1 for i in idx if act(Wk, i) == i), negated=sum(1 for i in idx if act(Wk, i) == neg(i)))
    return r
SUB = {}
for c in classes:
    idx = members[c]; st = stats(idx); cl = closure(idx)
    SUB[c] = cl
    P(f" class {c}: {st}")
    P(f"    types of the set itself (components by non-orthogonality): {typestr(idx)}; generated reflection subsystem: {len(cl)} roots, {typestr(cl)}")
    P(f"    ring lengths {dict(sorted(Counter(len(orbs[orbit_of[i]]) for i in idx).items()))}; f values {dict(sorted(Counter(int(F_[i]) for i in idx).items()))}; sq values {dict(sorted(Counter(int(SQ[i]) for i in idx).items()))}")
    P(f"    W^15, W^10, W^6 fix / negate: {ringrel(idx)}")
    P(f"    <alpha,theta> values {dict(sorted(Counter(ip(ROOTS[i], THETA) for i in idx).items()))}; height sums {dict(sorted(Counter(int(ROOTS[i].sum()) for i in idx).items()))}")
f0 = [i for i in range(NR) if F_[i] == 0]
P(" roots with f=0 (orthogonal to b):", len(f0), "by class:", dict(sorted(Counter(CLS[i] for i in f0).items())))
for combo in [[(15,15),(0,30)], [(15,15),(10,20)], [(15,15),(10,20),(0,30)], [(15,15),(0,30),(10,20),(24,6)], [(10,20),(0,30)], [(10,20),(24,6)]]:
    idx = sum((members[c] for c in combo), []); cl = closure(idx)
    P(f"  union {combo}: {len(idx)} roots; generated: {len(cl)} roots, {typestr(cl)}")
# union of all classes with alpha=omega-symmetric pairs
P("  alpha*omega by class:", {c: str(Fr(c[0]*c[1], 900)) for c in classes})

# ---- 3. the six
P("\n== 3. the six")
six = members[(10,20)]
def simple_of(idx):
    pos = [i for i in idx if ROOTS[i].sum() > 0]
    out = []
    for i in pos:
        dec = any(j != i and tuple(ROOTS[i] - ROOTS[j]) in IDX and IDX[tuple(int(x) for x in ROOTS[i] - ROOTS[j])] in pos for j in pos)
        if not dec: out.append(i)
    return out
ss = simple_of(six)
P(" six: positive-height simple roots in the simple-root basis:", [ROOTS[i].tolist() for i in ss], "heights", [int(ROOTS[i].sum()) for i in ss], "; all six:", [ROOTS[i].tolist() for i in six])
def setof(idx): return frozenset(int(i) for i in idx)
Aroots = lambda ks: setof(closure([IDX[tuple(I8[k-1])] for k in ks]))   # nodes 1..8
IDth = IDX[tuple(int(x) for x in THETA)]
def with_theta(ks): return setof(closure([IDth if k == 0 else IDX[tuple(I8[k-1])] for k in ks]))
known = {"A2(node7,node8)": Aroots([7,8]), "A2 colour (nodes 1,3)": Aroots([1,3]), "A3 joint (0,8,7)": with_theta([0,8,7]), "A2 (0,8)": with_theta([0,8]), "A2(node2,4)": Aroots([2,4]), "A4 hub (1,3,4,2)": Aroots([1,2,3,4])}
for nm, s in known.items():
    P(f"  {nm}: {len(s)} roots; equals the six: {s == setof(six)}; six subset: {setof(six) <= s}; common with the six: {len(s & setof(six))}")
cl_six = closure(six)
P(" generated by the six:", len(cl_six), typestr(cl_six))
orth = [i for i in range(NR) if all(ip(ROOTS[i], ROOTS[j]) == 0 for j in six)]
P(" roots orthogonal to the six:", len(orth), typestr(orth))
bsix = [ip(ROOTS[i], b) for i in six]; P(" <alpha,b> on the six:", bsix, "; <alpha,theta>:", [ip(ROOTS[i], THETA) for i in six])
# positive/negative orientation relative to the two members: which simple roots of nodes?
P(" nodes' inner products of six roots with simple roots p_k = <alpha,alpha_k> (rows = roots):")
for i in six: P("    ", ROOTS[i].tolist(), "p =", (ROOTS[i] @ C).tolist())
# elements
Pfam = S[7] @ S[8]
M_th = S_TH
carr = None
# carrier-built C4 as in run1912
COPYLAB = {1: (1,0,0), 2: (1,1,0), 3: (1,1,1), 4: (-3,-2,-1)}
def copy_trip(i):
    t = tuple(int(x) for x in ROOTS[i][5:8])
    for k, l in COPYLAB.items():
        if t == l: return k
        if t == tuple(-x for x in l): return -k
    return None
matter = [i for i in range(NR) if labB[i]["name"] is not None]
cop = {k: [i for i in matter if labB[i]["copy"] == k] for k in (1,2,3,4)}
CAR = {}
for a in (1,2,3,4):
    for b_ in (1,2,3,4):
        if a == b_: continue
        cand = [ci for ci in range(NR) if all(tuple(int(x) for x in ROOTS[v] + ROOTS[ci]) in IDX and labB[IDX[tuple(int(x) for x in ROOTS[v] + ROOTS[ci])]]["copy"] == b_ for v in cop[a])]
        assert len(cand) == 1; CAR[(a, b_)] = cand[0]
M12, M23, M34 = refl(ROOTS[CAR[(1,2)]]), refl(ROOTS[CAR[(2,3)]]), refl(ROOTS[CAR[(3,4)]])
C4 = M34 @ M23 @ M12
P(" C4 (carriers) order", mord(C4), "; P = s7 s8 order", mord(Pfam))
sq3 = {}
for perm in itertools.permutations([0,8,7]):
    M = I8.copy()
    for k in perm: M = SK[k] @ M
    if (M == C4).all(): sq3[perm] = True
P(" C4 equals the product of s_theta, s_8, s_7 in the orders (first applied first):", list(sq3))
ELEMS = {"W": W, "P=s7s8": Pfam, "C4": C4, "W^15": Wp[15], "W^10": Wp[10], "W^6": Wp[6], "W^3": Wp[3], "s_theta": S_TH}
for k in range(1, 9): ELEMS[f"s_{k}"] = S[k]
P(" which elements map the set of six onto itself (and onto its class-mates):")
for nm, M in ELEMS.items():
    img = setof(act(M, i) for i in six)
    P(f"   {nm}: six -> six: {img == setof(six)}; image classes: {dict(Counter(CLS[act(M,i)] for i in six))}")
P(" for the ten and the two and the 52, is the set mapped onto itself by each reflection s_0..s_8, P, C4?")
for c in [(0,30),(10,20),(24,6),(15,15),(14,16),(16,14),(18,12)]:
    s = setof(members[c]); ok = [nm for nm, M in ELEMS.items() if setof(act(M, i) for i in s) == s]
    P(f"   {c}: stable under {ok}")
# ---- 6. signed bits and the beat
P("\n== 6. signed bits")
for c in classes:
    cnt = Counter(int(x) for i in members[c] for x in G[i])
    tot = 30*len(members[c])
    P(f"  {c}: shares of bits " + ", ".join(f"{v:+d}: {Fr(cnt[v], tot)}" for v in sorted(cnt)) + f"; roots with bits of size 2: {sum(1 for i in members[c] if (abs(G[i])==2).any())}")
def beat(i):
    g = G[i]
    for t in range(30):
        if g[t] != g[(t+3) % 30]: return None
    seq = tuple(int(x) for x in g[:3])
    pats = {(1,0,-1): ('+',0), (0,-1,1): ('+',1), (-1,1,0): ('+',2), (-1,0,1): ('-',0), (0,1,-1): ('-',1), (1,-1,0): ('-',2)}
    return pats.get(seq)
P(" the six: bit sequence over one day, beat (orientation, shift s with g[t]=pat[(t+s)%3], pat=(1,0,-1) for + and (-1,0,1) for -):")
for i in six:
    P("   ", ROOTS[i].tolist(), "g =", G[i][:9].tolist(), "...", "beat", beat(i), "ring", len(orbs[orbit_of[i]]), "ring index of members:", [six.index(j) if j in six else None for j in orbs[orbit_of[i]]][:6])
P(" action of elements on the six: root -> image (beat of image) :")
for nm in ["W", "W^3", "P=s7s8", "C4", "s_theta", "s_7", "s_8", "s_1", "s_3"]:
    M = ELEMS[nm]
    res = []
    for i in six:
        j = act(M, i)
        res.append((beat(i), (CLS[j], beat(j)) if j in six else (CLS[j], None)))
    P(f"   {nm}: {res}")
P(" negation: beat of -alpha vs alpha:", [(beat(i), beat(neg(i))) for i in six])
# the 10 and 2 sequences
P(" the two (0,30): g =", [G[i].tolist() for i in members[(0,30)]])
P(" the ten (24,6): bit patterns (distinct sequences up to the ring):", len({tuple(G[i]) for i in members[(24,6)]}), "; example", G[members[(24,6)][0]].tolist())
P(" 10: period 5?", all(all(G[i][t] == G[i][(t+5)%30] for t in range(30)) for i in members[(24,6)]), "; pattern nonzero bits positions per root:", [(np.nonzero(G[i])[0]).tolist()[:3] + [int(G[i][np.nonzero(G[i])[0][0]])] for i in members[(24,6)]])

# ---- 4. the 52
P("\n== 4. the 52 at alpha = omega")
m52 = members[(15,15)]
P(" f values:", dict(sorted(Counter(int(F_[i]) for i in m52).items())), "; sq values:", dict(sorted(Counter(int(SQ[i]) for i in m52).items())), "; (f,sq):", dict(sorted(Counter((int(F_[i]), int(SQ[i])) for i in m52).items())))
P(" f=0 among the 52:", sum(1 for i in m52 if F_[i] == 0), "; all f=0 roots by class:", dict(sorted(Counter(CLS[i] for i in f0).items())))
P(" all roots by (f) -> classes (f: {class:count}):")
byf = defaultdict(Counter)
for i in range(NR): byf[int(F_[i])][CLS[i]] += 1
for fv in sorted(byf): P("    f =", fv, dict(sorted(byf[fv].items())))
P(" all roots by (f, sq) -> class count dictionary; does (f, sq) determine the class? ", all(len({CLS[i] for i in range(NR) if (F_[i], SQ[i]) == k}) == 1 for k in {(F_[i], SQ[i]) for i in range(NR)}))
feats = {"f": lambda i: int(F_[i]), "<a,theta>": lambda i: ip(ROOTS[i], THETA), "height": lambda i: int(ROOTS[i].sum()), "|f|": lambda i: abs(int(F_[i])), "f mod 2": lambda i: int(F_[i]) % 2, "f mod 3": lambda i: int(F_[i]) % 3, "f mod 5": lambda i: int(F_[i]) % 5, "f mod 6": lambda i: int(F_[i]) % 6, "ring": lambda i: len(orbs[orbit_of[i]]), "sq": lambda i: int(SQ[i]), "f,ring": lambda i: (int(F_[i]), len(orbs[orbit_of[i]]))}
for k in range(8): feats[f"p_{k+1}"] = (lambda kk: (lambda i: int((ROOTS[i] @ C)[kk])))(k)
feats["g_t over t mod 2"] = lambda i: (int(G[i][0::2].sum()), int(G[i][1::2].sum()))
feats["number of zero bits in odd/even ticks"] = lambda i: (int((G[i][0::2] == 0).sum()), int((G[i][1::2] == 0).sum()))
P(" single-feature separation of the 52 (feature: does a set of values give exactly the 52?)")
for nm, fn in feats.items():
    vals = defaultdict(Counter)
    for i in range(NR): vals[fn(i)][CLS[i] == (15,15)] += 1
    pure_in = [v for v, c in vals.items() if c[False] == 0]
    cover = sum(vals[v][True] for v in pure_in)
    exact = all((c[True] == 0 or c[False] == 0) for c in vals.values()) 
    P(f"   {nm}: exact separator: {exact}; values pure-52 cover {cover} of 52")
# the 52 structure: split by f class
P(" the 52 by kind (old labels) and reading A kinds:", dict(sorted(Counter(kindB(i) for i in m52).items())), "|", dict(sorted(Counter(kindA(i) for i in m52).items())))
# gauge in old labels
gcls = Counter(labB[i]["cls"] for i in range(NR)); P(" old-label cls totals over all 240:", dict(gcls))
for cl in gcls:
    P(f"   cls {cl}: by (E,Q) {dict(sorted(Counter(CLS[i] for i in range(NR) if labB[i]['cls']==cl).items()))}")

# ---- 5. hinge numbers by group
P("\n== 5. is N = E/Q or alpha*omega constant on a group? (old labels)")
def const_report(name, keyfn, idxs):
    gr = defaultdict(list)
    for i in idxs:
        k = keyfn(i)
        if k is not None: gr[k].append(i)
    nN = sum(1 for v in gr.values() if len({CLS[i] for i in v}) == 1)
    nA = sum(1 for v in gr.values() if len({Fr(CLS[i][0]*CLS[i][1], 900) for i in v}) == 1)
    sizes = dict(Counter(len(v) for v in gr.values()))
    P(f"   {name}: groups {len(gr)} (sizes {sizes}); (E,Q) [hence N] constant on {nN}; alpha*omega constant on {nA}")
allidx = list(range(NR))
const_report("kind (name or gauge cls)", kindB, allidx)
const_report("matter: kind", lambda i: kindB(i), matter)
const_report("matter: copy", lambda i: labB[i]["copy"], matter)
const_report("matter: (kind, copy)", lambda i: (kindB(i), labB[i]["copy"]), matter)
const_report("colour multiplet (kind,copy,T3,Y)", lambda i: (kindB(i), labB[i]["copy"], fq(labB[i]["T3"]), fq(labB[i]["Y"])), matter)
const_report("weak doublet (copy, colour wire, Y, BL)", lambda i: (labB[i]["copy"], labB[i]["col_w"], fq(labB[i]["Y"]), fq(labB[i]["BL"])), matter)
const_report("W-ring", lambda i: orbit_of[i], allidx)
const_report("electric charge Q", lambda i: fq(labB[i]["Q"]), allidx)
const_report("(Q, copy) matter", lambda i: (fq(labB[i]["Q"]), labB[i]["copy"]), matter)
const_report("gauge: cls", lambda i: labB[i]["cls"] if labB[i]["name"] is None else None, allidx)
const_report("reading A: kind", kindA, allidx)
const_report("reading A: (kind,Q)", lambda i: (kindA(i), fq(labA[i]["Q"])), allidx)
const_report("reading A: (kind, colour, wk)", lambda i: (kindA(i), labA[i]["col"], labA[i]["wk"]), allidx)
const_report("reading A: (kind, Q, place)", lambda i: (kindA(i), fq(labA[i]["Q"]), str(labA[i]["tl"])), allidx)
# list: which gauge/ kinds have alpha*omega = 2/9 etc
P(" (E,Q) per old-label gauge root (kinds with spread):")
for cl in gcls:
    P(f"   {cl}: ", dict(sorted(Counter((CLS[i], int(F_[i])) for i in range(NR) if labB[i]['cls'] == cl and labB[i]['name'] is None).items())))

# ---- 7. nine reflections
P("\n== 7. the nine reflections")
storey = {1:"E1",2:"E2",3:"E3",4:"E4",5:"E5",6:"E6",7:"E7",8:"E8",0:"E9"}
mark = {k: int(THETA[k-1]) for k in range(1, 9)}; mark[0] = 1
P(" marks (Kac labels):", mark, "; sum of squares:", sum(v*v for v in mark.values()))
for k in range(9):
    r = THETA if k == 0 else I8[k-1]
    i = IDX[tuple(int(x) for x in r)]
    tr = defaultdict(Counter)
    for j in range(NR): tr[CLS[j]][CLS[act(SK[k], j)]] += 1
    pres = [c for c in classes if set(tr[c]) == {c}]
    P(f" s_{k}: root {'theta' if k==0 else 'alpha_%d'%k}: class {CLS[i]}, bits {G[i].tolist()}, c_k=<alpha,b>={F_[i]}, storey {storey[k]}, mark {mark[k]}, kind(old) {kindB(i)}, ring {len(orbs[orbit_of[i]])}")
    P(f"     class->class counts: " + "; ".join(f"{c}->{dict(sorted(tr[c].items()))}" for c in classes))
    P(f"     classes preserved set-wise: {pres}; roots fixed by s_k: {sum(1 for j in range(NR) if act(SK[k], j) == j)}; E-count preserved root by root: {sum(1 for j in range(NR) if CLS[act(SK[k], j)] == CLS[j])}/240")
P(" check mark*...: <alpha_k, b> list c_1..c_8:", [ip(I8[k], b) for k in range(8)], "; <theta,b> =", ip(THETA, b), "; sum_k mark_k c_k over 0..8 with c_0 = <theta,b>(minus?):", sum(mark[k]*(ip(THETA,b) if k==0 else ip(I8[k-1], b)) for k in range(9)))
P("done")

"""run 1904: patterns of the four chi (how many differ) fed to the E8 tick. E8 only; the reading e2 is the observer side."""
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
# ---- the day of every chi: F[chi, alpha] = day net over 30 ticks (copied from run 1903)
STDORD = [4,2,3,5,1,6,7,8,0]
C8 = word(STD[:-1])
F = np.zeros((NR, NR), dtype=np.int64); ORD = []
for ci in range(NR):
    chi = ROOTS[ci]; ORD.append(mpow_order(refl(chi) @ C8))
    bits_c, _ = day(STDORD, chi); F[ci] = bits_c.sum(1)
ORD = np.array(ORD); CLASS30 = [i for i in range(NR) if ORD[i] == 30]
B = np.array([Cinv @ np.array([F[i][IDX[tuple(I8[k])]] for k in range(8)]) for i in range(NR)])
assert (B @ C @ ROOTS.T == F).all()
P("run 1904: E8 only. order-30 chi:", len(CLASS30), "; f_chi = <alpha,b_chi> linear for all 240:", True)
ci_th = IDX[tuple(THETA)]; P("theta in the class of 30:", ci_th in CLASS30)
neg_in = all(NEG[i] in CLASS30 for i in CLASS30); P("class closed under chi -> -chi (f -> -f):", neg_in, "; F[-chi] == -F[chi]:", all((F[NEG[i]] == -F[i]).all() for i in range(NR)))

# ---- labels (read only, from run 1900's source of labels)
sys.path[:0] = ["<local-path>", "<local-path>", "<local-path>"]
import re
import lib_batch9 as L
LR = [tuple(int(x) for x in r) for r in L.ROOTS]
assert set(LR) == set(IDX)
KA = [None]*NR; KB = [None]*NR
for j, r in enumerate(LR):
    i = IDX[r]; a = L.RA["labels"][j]; bb = L.RB["labels"][j]
    KA[i] = a["kind"] + (" (Q=0)" if a["Q"] == 0 else "")
    KB[i] = re.sub(r"\[[-0-9]+\]", "", bb["cls"]) + (" (Q=0)" if bb["Q"] == 0 else "")
NUA = np.array([("(Q=0)" in KA[i]) and KA[i].split()[0] in ("L","Lbar","nu^c/singlet") for i in range(NR)])
NUB = np.array([KB[i].startswith(("matter(nu","matter(-nu")) for i in range(NR)])
P("label kinds A:", dict(Counter(KA)), "\nlabel kinds B:", dict(Counter(KB)))
P("neutrino-like roots: A (Q=0 in L, Lbar, nu^c/singlet):", int(NUA.sum()), "; B (matter(+-nu), matter(+-nu^c)):", int(NUB.sum()))

# ---- the observer's reading of four numbers (run 1903's convention): e2 = sum_{i<j} f_i f_j
# e2>0 time-like, e2=0 light-like (not all zero), e2<0 space-like; all four equal = at rest
def run_choices(idx, keep_roots=True):
    """idx [n,4] chi indices. returns per-choice counts and per-root aggregates."""
    cnt = {k: [] for k in ("rest", "zero", "light", "time", "space")}
    agg = {k: np.zeros(NR, dtype=np.int64) for k in ("rest", "zero", "light", "time", "space")}
    abs_e2 = np.zeros(NR, dtype=np.int64); n = 0; ranks = Counter()
    for s in range(0, len(idx), 2000):
        ib = idx[s:s+2000]; Q = F[ib]                      # [m,4,240]
        T = Q.sum(1); E = (T*T - (Q*Q).sum(1)) // 2
        allz = (Q == 0).all(1); rest = (Q == Q[:, :1]).all(1) & ~allz
        light = (E == 0) & ~allz; space = E < 0; time = (E > 0) & ~rest
        for k, m in (("rest", rest), ("zero", allz), ("light", light), ("time", time), ("space", space)):
            cnt[k].append(m.sum(1)); agg[k] += m.sum(0)
        abs_e2 += np.abs(E).sum(0); n += len(ib)
    for k in cnt: cnt[k] = np.concatenate(cnt[k])
    for q in idx:
        ranks[int(np.linalg.matrix_rank(B[list(set(q))].astype(float)))] += 1
    return cnt, agg, abs_e2, n, ranks
def rng(a): a = np.asarray(a); return f"{a.min()}..{a.max()} (mean {a.mean():.2f})"
def kindtab(agg_k, n, K, base_only_nonzero=True, top=12):
    cn = Counter(K); tot = Counter(); 
    for i in range(NR): tot[K[i]] += agg_k[i]
    rows = [(tot[k] / (n * cn[k]), k, cn[k]) for k in cn if tot[k] > 0]
    rows.sort(reverse=True)
    return ", ".join(f"{k}[{c}]:{p:.2f}" for p, k, c in rows[:top])
R = {}
def report(name, idx, cls, kinds=True):
    cnt, agg, ab, n, ranks = run_choices(idx)
    P(f"\n== {name} ({cls}): {n} choices; rank of the four b vectors: {dict(sorted(ranks.items()))}")
    for k in ("rest", "zero", "light", "time", "space"): P(f"   {k:5s} roots per choice: {rng(cnt[k])}")
    allt = int(((cnt['light'] == 0) & (cnt['space'] == 0)).sum())
    P(f"   choices with NO light-like and NO space-like root: {allt}; max light-like {cnt['light'].max()}; max space-like {cnt['space'].max()}; min time-like {cnt['time'].min()}")
    R[f"{cls}|{name}"] = {"n": n, "ranks": dict(ranks), **{k: [int(cnt[k].min()), int(cnt[k].max()), float(cnt[k].mean())] for k in cnt}, "no_light_no_space": allt}
    if kinds:
        for k in ("rest", "light", "space"):
            if agg[k].sum():
                P(f"   P(root of kind is {k}) A: {kindtab(agg[k], n, KA)}")
                P(f"                           B: {kindtab(agg[k], n, KB)}")
        # neutrinos: mean |e2|
        m = ab / n; 
        P(f"   mean |e2| per root: all {m.mean():.2f}; neutrino-like A {m[NUA].mean():.2f}, B {m[NUB].mean():.2f}; P(light-like): all {agg['light'].sum()/(n*NR):.3f}, nu A {agg['light'][NUA].sum()/(n*NUA.sum()):.3f}, nu B {agg['light'][NUB].sum()/(n*NUB.sum()):.3f}")
        R[f"{cls}|{name}"]["nu_light"] = [float(agg['light'][NUA].sum()/(n*NUA.sum())), float(agg['light'][NUB].sum()/(n*NUB.sum())), float(agg['light'].sum()/(n*NR))]
    return cnt, agg
def patterns(cl, full, rs):
    P_ = {}
    P_["4 same (a,a,a,a)"] = [(i,i,i,i) for i in cl]
    P_["3+1 (a,a,a,b)"] = [(i,i,i,j) for i in cl for j in cl if j != i]
    P_["2+2 (a,a,b,b)"] = [(i,i,j,j) for i,j in itertools.combinations(cl, 2)]
    if full:
        P_["2+1+1 (a,a,b,c)"] = [(i,i,j,k) for i in cl for j,k in itertools.combinations([x for x in cl if x != i], 2)]
        P_["4 different"] = list(itertools.combinations(cl, 4))
    else:
        P_["2+1+1 (a,a,b,c)"] = []
        while len(P_["2+1+1 (a,a,b,c)"]) < 5000:
            i, j, k = rs.sample(cl, 3); P_["2+1+1 (a,a,b,c)"].append((i,i,j,k))
        P_["4 different"] = [tuple(rs.sample(cl, 4)) for _ in range(5000)]
    return {k: np.array(v, dtype=np.int64) for k, v in P_.items()}
rs = random.Random(1904)
# ---- by hand conditions are in lab_notes; here the whole-number solutions of e2 = 0 inside the actual f values
P("\nwhole-number light-like (e2=0, not all zero) four-tuples inside |f|<=6, by pattern (count of ordered tuples up to sorting):")
vals = range(-6, 7); sols = Counter()
for t in itertools.combinations_with_replacement(vals, 4):
    s = sum(t); e = (s*s - sum(x*x for x in t))//2
    if e == 0 and any(t):
        pat = tuple(sorted(Counter(t).values(), reverse=True)); sols[pat] += 1
P("   pattern (multiplicities) -> number of light-like value-tuples:", dict(sols), "; e.g. (1,1,-3,-5) e2 =", (lambda t: (sum(t)**2 - sum(x*x for x in t))//2)((1,1,-3,-5)))
# ---- (1) class of 30 (all choices), then all 240
for cls, cl, full in (("class of 30", CLASS30, True), ("all 240", list(range(NR)), False)):
    pats = patterns(cl, full, rs)
    for nm, idx in pats.items():
        if cls == "all 240" and nm in ("2+1+1 (a,a,b,c)", "4 different"): nm2 = nm + " [sample 5000]"
        else: nm2 = nm
        report(nm2, idx, cls, kinds=(cls == "class of 30"))
        if nm.startswith("4 different"):
            gram = Counter(); 
            for q in idx[:5000 if len(idx) > 5000 else len(idx)]:
                g = tuple(sorted(int(GR[q[a], q[b]]) for a in range(4) for b in range(a+1, 4))); gram[g] += 1
            P(f"   Gram classes of the four chi (sorted pair products, first {min(5000, len(idx))}):", dict(gram.most_common(8)))
            R[f"{cls}|gram"] = {str(k): v for k, v in gram.most_common(8)}
# ---- 4 different, split by Gram: perpendicular and mutual +1, greedy random draws, also full in class of 30
def draw(cl, p, m, rs, tries=400000):
    out = []; t = 0
    while len(out) < m and t < tries:
        t += 1; q = [rs.choice(cl)]
        for _ in range(3):
            c = [x for x in cl if all(GR[x, y] == p for y in q) and x not in q]
            if not c: break
            q.append(rs.choice(c))
        if len(q) == 4: out.append(tuple(sorted(q)))
    return sorted(set(out))
P("\n== four DIFFERENT chi, by mutual product p (all chi_i.chi_j = p)")
for cls, cl in (("class of 30", CLASS30), ("all 240", list(range(NR)))):
    for p in (0, 1):
        if cls == "class of 30":
            sets = [q for q in itertools.combinations(cl, 4) if all(GR[q[a], q[b]] == p for a in range(4) for b in range(a+1, 4))]
        else:
            sets = draw(cl, p, 3000, rs)
        P(f"\n -- {cls}, mutual product {p}: {len(sets)} fours" + (" (random draws)" if cls == "all 240" else " (all)"))
        if sets: report(f"4 different, mutual {p}", np.array(sets, dtype=np.int64), cls, kinds=True)
# ---- pattern with opposites: (a,a,a,-a) etc in the class of 30
P("\n== opposite chi (chi and -chi give f and -f): 3+1 with the single being the opposite of the triple (class of 30)")
idx = np.array([(i,i,i,NEG[i]) for i in CLASS30], dtype=np.int64); report("3+1 single = opposite", idx, "class of 30")
idx = np.array([(i,i,NEG[i],NEG[i]) for i in CLASS30], dtype=np.int64); report("2+2 pairs opposite", idx, "class of 30")
json.dump(R, open(os.path.join(HERE, "results.json"), "w"), indent=1, default=int)
P("done")

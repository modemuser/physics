"""run 1923: who sits in the classes (E,Q) of the E9 counts. Machine side, E8 only, exact integers. Setup copied from run1912."""
import os, sys, json, itertools, fractions
sys.dont_write_bytecode = True
import numpy as np
from collections import Counter, defaultdict
HERE = os.path.dirname(os.path.abspath(__file__))
OUT = open(os.path.join(HERE, "out2.txt"), "w")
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
P("run 1923 (extra). W order", mord(W), "; b =", b.tolist(), "<b,b> =", ip(b, b), "; W b = b:", bool((W @ b == b).all()))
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
import math
labB = [None]*NR; labA = [None]*NR
for l in L.RB["labels"]: labB[IDX[tuple(int(x) for x in l["root"])]] = l
for l in L.RA["labels"]: labA[IDX[tuple(int(x) for x in l["root"])]] = l
TAU = 2*math.pi/3
TWO9 = Fr(2,9)

def basics(c):
    E, Q = c; a = Fr(E,30); w = Fr(Q,30); u = w - a
    d = {"aw": a*w, "2aw": 2*a*w, "4aw": 4*a*w, "u": u, "|u|": abs(u), "alpha": a, "omega": w}
    d["N"] = a/w if w else None; d["1/N"] = w/a if a else None
    return d
def floats(c):
    E, Q = c; a = E/30; w = Q/30; u = w - a
    d = {}
    if abs(u) < 1: d["theta"] = math.asin(u); d["phi"] = math.atanh(u); d["lambda=lnN"] = -2*math.atanh(u); d["theta/2pi"] = math.asin(u)/(2*math.pi)
    return d
SHIFT = {"1": Fr(1), "1/3": Fr(1,3), "-1/3": Fr(-1,3), "-1": Fr(-1)}
TIME = {"1": Fr(1), "1/30": Fr(1,30), "4": Fr(4), "4/30": Fr(4,30), "30": Fr(30), "120": Fr(120), "1/4": Fr(1,4), "1/120": Fr(1,120)}
def modt(x):  # x mod 2pi/3 in [0, 2pi/3)
    return x % TAU
def is29(x):
    m = modt(x); return abs(m - 2/9) < 1e-12 or abs(m - (TAU - 2/9)) < 1e-12
def koide(delta):
    s = sorted((1 + math.sqrt(2)*math.cos(delta + TAU*n))**2 for n in range(3))
    if s[0] <= 0: return None
    return s[1]/s[0], s[2]/s[1]
TG = (206.768, 16.8177)


CLS_ok = True
import math
labB = [None]*NR
sys.path[:0] = ["<local-path>", "<local-path>", "<local-path>"]
import lib_batch9 as L
for l in L.RB["labels"]: labB[IDX[tuple(int(x) for x in l["root"])]] = l

P("== base rate: pooled (E_i+E_j, Q_i+Q_j) = (40,20) over all unordered pairs of the 240 roots")
cnt = Counter(); tot = 0
for i in range(NR):
    for j in range(i+1, NR):
        tot += 1; cnt[(CLS[i][0]+CLS[j][0])] += 1
P(" pairs", tot, "pooled E=40:", cnt[40], "fraction", cnt[40]/tot)
P("\n== Dirac partners in reading B: (kind, copy j) with (kind^c, copy j): pooled E,Q over 60 ticks and alpha*omega; kind pairs e/e^c, u/u^c, d/d^c, nu/nu^c")
pairs = {"e":"e^c","u":"u^c","d":"d^c","nu":"nu^c"}
byk = defaultdict(list)
for i in range(NR):
    nm = labB[i]["name"]
    if nm in pairs or nm in pairs.values(): byk[(nm, labB[i]["copy"])].append(i)
for k, c in pairs.items():
    for j in (1,2,3,4):
        for ii in byk[(k, j)]:
            for jj in byk[(c, j)]:
                E = CLS[ii][0]+CLS[jj][0]; Qq = CLS[ii][1]+CLS[jj][1]
                P(f"  {k} copy {j} (col/wk {labB[ii]['col_w']}) {CLS[ii]} + {c} {labB[jj]['col_w']} {CLS[jj]}: pooled {E},{Qq} alpha*omega {Fr(E*Qq,3600)} {'<== 2/9' if Fr(E*Qq,3600)==Fr(2,9) else ''}")

ie = [i for i in range(NR) if labB[i]["name"]=="e" and labB[i]["copy"]==1][0]
ic = [i for i in range(NR) if labB[i]["name"]=="e^c" and labB[i]["copy"]==1][0]
s = ROOTS[ie]+ROOTS[ic]
P("e1", ROOTS[ie].tolist(), "e^c1", ROOTS[ic].tolist(), "ip", ip(ROOTS[ie], ROOTS[ic]), "norm of sum", ip(s, s), "sum is a root:", tuple(int(x) for x in s) in IDX)
P("sum of the two G-sequences: G_e + G_ec over a day, first 30 bits (e): ", G[ie].tolist(), "(ec):", G[ic].tolist())
P("ticks where both are empty:", int(((G[ie]==0)&(G[ic]==0)).sum()), " e only carries:", int(((G[ie]!=0)&(G[ic]==0)).sum()), " ec only:", int(((G[ie]==0)&(G[ic]!=0)).sum()), " both:", int(((G[ie]!=0)&(G[ic]!=0)).sum()))

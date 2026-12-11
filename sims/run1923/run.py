"""run 1923: who sits in the classes (E,Q) of the E9 counts. Machine side, E8 only, exact integers. Setup copied from run1912."""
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
P("run 1923. W order", mord(W), "; b =", b.tolist(), "<b,b> =", ip(b, b), "; W b = b:", bool((W @ b == b).all()))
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

CLASSES_ALL = [(15,15),(24,6),(18,12),(16,14),(14,16),(10,20),(0,30)]
P("\n== (b) per class: exact basics")
trials = 0; hits = []
for c in CLASSES_ALL:
    bs = basics(c); fl = floats(c)
    P(" class", c, {k: str(v) for k, v in bs.items()}, {k: round(v, 6) for k, v in fl.items()})
    for sk, sv in SHIFT.items():
        for tk, tv in TIME.items():
            for k, v in bs.items():
                if v is None: continue
                trials += 1
                if sv*tv*v == TWO9 or abs(sv*tv*v) == TWO9: hits.append((c, "exact", sk, tk, k))
                if is29(float(sv*tv*v)) : hits.append((c, "mod", sk, tk, k))
            for k, v in fl.items():
                trials += 1
                if is29(float(sv*tv)*v): hits.append((c, "float-mod", sk, tk, k))
            # angle accumulated: 30*aw = E*Q/30 per day, as radians
            trials += 1
            if is29(float(sv*tv)*c[0]*c[1]/30): hits.append((c, "day-angle mod", sk, tk, "E*Q/30"))
P("trials", trials, "hits (exact or mod 2pi/3, +-2/9):")
for h in hits: P("  ", h)
exact_hit_classes = Counter(h[0] for h in hits if h[1] == "exact")
P("exact hits by class:", dict(exact_hit_classes))
P("exact hits at lepton classes (15,15),(24,6),(18,12),(16,14):", [h for h in hits if h[1] == "exact" and h[0] in [(15,15),(24,6),(18,12),(16,14)]])

P("\n== (b) day-angle E*Q/30 and frame angle 4*E*Q/30 mod 2pi/3 (BOT-126 accumulated)")
for c in CLASSES_ALL:
    x = c[0]*c[1]/30
    P("  ", c, "day", x, "mod 2pi/3 =", round(modt(x), 6), "frame", 4*x, "mod =", round(modt(4*x), 6))

P("\n== reading B: e and e^c per copy: class, f, basics")
leptB = {}
for nm in ["e", "e^c"]:
    for i in range(NR):
        if labB[i]["name"] == nm:
            leptB[(nm, labB[i]["copy"])] = i
for k in sorted(leptB):
    i = leptB[k]; c = CLS[i]
    P("  ", k, tuple(int(x) for x in ROOTS[i]), c, "f", int(F_[i]), {a: str(v) for a, v in basics(c).items() if a in ("aw", "u", "N")}, {a: round(v, 6) for a, v in floats(c).items() if a in ("theta", "phi")})

P("\n== (b/e) per-copy shifts: successive differences and sums of theta, phi, aw along copies 1->2->3 (->4), e and e^c")
for nm in ["e", "e^c"]:
    cs = [CLS[leptB[(nm, j)]] for j in (1, 2, 3, 4)]
    th = [floats(c)["theta"] for c in cs]; ph = [floats(c)["phi"] for c in cs]; aw = [basics(c)["aw"] for c in cs]
    P("  ", nm, "classes", cs)
    P("     theta", [round(x, 6) for x in th], "diffs", [round(th[j+1]-th[j], 6) for j in range(3)], "sum 1-3", round(sum(th[:3]), 6), "sum 1-4", round(sum(th), 6))
    P("     phi  ", [round(x, 6) for x in ph], "diffs", [round(ph[j+1]-ph[j], 6) for j in range(3)], "sum 1-3", round(sum(ph[:3]), 6), "sum 1-4", round(sum(ph), 6))
    P("     aw   ", [str(x) for x in aw], "diffs", [str(aw[j+1]-aw[j]) for j in range(3)], "sum 1-3", str(sum(aw[:3])), "sum 1-4", str(sum(aw)))
    P("     closing diff aw(1)-aw(3) =", str(aw[0]-aw[2]), " theta(1)-theta(3) =", round(th[0]-th[2], 6))

# ---- (c) pairs
P("\n== (c) pairs of classes: all combinations of basic quantities")
PAIRS = {"A: L(15,15) with e^c(24,6)": ((15,15),(24,6))}
for j in (1,2,3,4):
    PAIRS[f"B copy {j}: e{CLS[leptB[('e',j)]]} with e^c{CLS[leptB[('e^c',j)]]}"] = (CLS[leptB[("e", j)]], CLS[leptB[("e^c", j)]])
TARGETS = {"2/9": 2/9, "2/3": 2/3, "1/3": 1/3, "sqrt2": math.sqrt(2), "ln2/3?": None}
def allq(c):
    d = {k: float(v) for k, v in basics(c).items() if v is not None}
    d.update(floats(c)); return d
pair_hits = []; ptrials = 0
for name, (c1, c2) in PAIRS.items():
    q1, q2 = allq(c1), allq(c2)
    P(" pair", name)
    for k1, v1 in q1.items():
        for k2, v2 in q2.items():
            ops = {"+": v1+v2, "-": v1-v2, "*": v1*v2}
            if v2: ops["/"] = v1/v2
            for o, v in ops.items():
                for tn, tv in (("2/9", 2/9), ("2/3", 2/3), ("1/3", 1/3), ("sqrt2", math.sqrt(2))):
                    for sc, sn in ((1, "1"), (1/3, "1/3"), (3, "3")):
                        ptrials += 1
                        if abs(abs(v)*sc - tv) < 1e-12: pair_hits.append((name, f"{k1} {o} {k2}", sn, tn))
P("pair trials", ptrials, "hits:")
for h in pair_hits: P("  ", h)
c1, c2 = (15,15), (24,6)
P("  explicit A pair: phi_L - phi_R =", floats(c1)["phi"] - floats(c2)["phi"], "(ln2 =", math.log(2), ") theta_L - theta_R =", floats(c1)["theta"] - floats(c2)["theta"], " N_R/N_L =", basics(c2)["N"]/basics(c1)["N"])
P("  alpha_L omega_R =", basics(c1)["alpha"]*basics(c2)["omega"], " alpha_R omega_L =", basics(c2)["alpha"]*basics(c1)["omega"], " aw_L*aw_R =", basics(c1)["aw"]*basics(c2)["aw"], " aw_R-aw_L =", basics(c2)["aw"]-basics(c1)["aw"])

# ---- (d), (e)
P("\n== (d,e) shares over rings of renderings: sums of E and Q for e and e^c over copies")
def tot(nm, cps):
    E = sum(CLS[leptB[(nm, j)]][0] for j in cps); Qq = sum(CLS[leptB[(nm, j)]][1] for j in cps)
    return E, Qq
for nm in ["e", "e^c"]:
    for cps in [(1,2,3,4), (1,2,3), (1,2), (2,3), (1,3)]:
        E, Qq = tot(nm, cps); n = E+Qq
        P(f"  B {nm} copies {cps}: E={E} Q={Qq} of {n}: alpha={Fr(E,n)} omega={Fr(Qq,n)} alpha*omega={Fr(E*Qq, n*n)}")
for nm, c in (("L(15,15)", (15,15)), ("e^c(24,6)", (24,6))):
    P(f"  A {nm}: all five places equal; over 120 ticks E={4*c[0]} Q={4*c[1]}; alpha*omega={Fr(c[0]*c[1],900)}")
P("  A: L + e^c together over a day (a Dirac pair read as one 60-tick count): E=%d Q=%d alpha*omega=%s" % (39, 21, Fr(39*21, 3600)))
P("  B pairs summed per copy (e + e^c in the same copy):")
for j in (1,2,3,4):
    E = CLS[leptB[('e', j)]][0] + CLS[leptB[('e^c', j)]][0]; Qq = CLS[leptB[('e', j)]][1] + CLS[leptB[('e^c', j)]][1]
    P(f"    copy {j}: E={E} Q={Qq} of 60: alpha*omega={Fr(E*Qq,3600)}")
# any share of 1/3 or 2/3 among all the sums just computed
P("\n== carriers between copies")
for nm, v in (("c_12 = alpha_7", I8[6]), ("c_23 = alpha_8", I8[7]), ("c_34 = -theta", -THETA)):
    i = IDX[tuple(int(x) for x in v)]; P("  ", nm, CLS[i], "f", int(F_[i]), "aw", Fr(CLS[i][0]*CLS[i][1], 900))
ci = [IDX[tuple(int(x) for x in v)] for v in (I8[6], I8[7], -THETA)]
E = sum(CLS[i][0] for i in ci); Qq = sum(CLS[i][1] for i in ci)
P("   three carriers together: E=%d Q=%d of 90: alpha=%s omega=%s" % (E, Qq, Fr(E, 90), Fr(Qq, 90)))
P("   f of the carriers:", [int(F_[i]) for i in ci], "sum", sum(int(F_[i]) for i in ci), " (copies differ by f: 1 each)")

P("\n== the six roots of (10,20): inner products with lepton roots, both readings")
six = members[(10,20)]
def ipr(i, j): return ip(ROOTS[i], ROOTS[j])
def lept_idx_A():
    out = {"L-1": [], "L0": [], "e^c": []}
    for i in range(NR):
        l = labA[i]
        if l["kind"] == "L" and str(l["Q"]) == "-1": out["L-1"].append(i)
        if l["kind"] == "L" and str(l["Q"]) == "0": out["L0"].append(i)
        if l["kind"] == "e^c": out["e^c"].append(i)
    return out
LA = lept_idx_A()
LB = {"e": [leptB[("e", j)] for j in (1,2,3,4)], "e^c": [leptB[("e^c", j)] for j in (1,2,3,4)]}
for name, grp in list(LA.items()) + list(LB.items()):
    cnt = Counter(ipr(s, i) for s in six for i in grp)
    P(f"  {name} ({len(grp)} roots) x six: inner product histogram {dict(sorted(cnt.items()))}")
for j in (1,2,3,4):
    P("   B e copy", j, "vs the six:", sorted(ipr(s, leptB[('e', j)]) for s in six), " e^c:", sorted(ipr(s, leptB[('e^c', j)]) for s in six))
# a six-root and a lepton root joined by a root: sum is a root iff ip = -1
P("  A, e^c, per root: ip with six", [sorted(ipr(s, i) for s in six) for i in LA["e^c"]])
P("  the six against the carriers c_12, c_23, c_34:", [sorted(ipr(s, c) for s in six) for c in ci])

# ---- Koide
P("\n== Koide ratios (guide only; targets 206.768, 16.8177)")
def kp(label, d):
    r = koide(d)
    if r is None: P(f"  {label}: delta={d:.6f} -> a mass <= 0"); return
    P(f"  {label}: delta={d:.6f} -> mu/e={r[0]:.4f} (rel {(r[0]-TG[0])/TG[0]:+.2e}) tau/mu={r[1]:.4f} (rel {(r[1]-TG[1])/TG[1]:+.2e})")
kp("2/9 (the guide)", 2/9)
kp("ln2/3 (phi_L - phi_R)/3", math.log(2)/3)
kp("asin(3/5)/3", math.asin(0.6)/3)
kp("ln2/3 of phi per 3 -> ln2/9?", math.log(2)/9)
for c in [(24,6),(18,12),(16,14),(14,16)]:
    fl = floats(c)
    for k in ("theta","phi"):
        for sk, sv in (("1",1),("1/3",1/3),("1/30",1/30),("4/30",4/30)):
            kp(f"{k}{c} x{sk}", abs(fl[k])*sv)
for c in [(15,15),(24,6),(18,12),(16,14)]:
    b = basics(c)
    for k in ("aw","2aw","4aw"):
        kp(f"{k}{c}", float(b[k]))
# candidates that landed near the guide delta within 0.01 of 2/9 over every combination tried in (b)
P("\n== all (b) candidates within 2% of 2/9 (mod 2pi/3, +-) and their Koide ratios")
near = []
for c in CLASSES_ALL[:5]:
    bs = {k: float(v) for k, v in basics(c).items() if v is not None}; bs.update(floats(c))
    for sk, sv in SHIFT.items():
        for tk, tv in TIME.items():
            for k, v in bs.items():
                x = float(sv*tv)*v
                for sgn in (1, -1):
                    m = modt(sgn*x)
                    for tgt in (2/9, TAU-2/9):
                        if abs(m - tgt)/tgt < 0.02: near.append((c, sk, tk, k, round(sgn*x, 6), round(m, 6)))
seen = set()
for n in near:
    if n in seen: continue
    seen.add(n); P("  ", n)
P("count near:", len(seen))

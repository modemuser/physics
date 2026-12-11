"""Run 1938: a dot is a meeting of two chi.  M_t(a, b) = <W^t a, b> for all pairs of roots; exact (integers, Fractions)."""
import sys, os, json, math
sys.dont_write_bytecode = True
HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, os.path.dirname(os.path.dirname(HERE)))
from fractions import Fraction as Fr
from collections import Counter, defaultdict
import numpy as np
from physics import e8, tick, labels

OUT = open(os.path.join(HERE, "out.txt"), "w")
RES = {}


def P(*a):
    s = " ".join(str(x) for x in a)
    print(s); OUT.write(s + "\n")


R = np.array(e8.ROOTS, dtype=np.int64)               # 240 x 8
C = e8.CARTAN
N = len(R)
Wm = tick.tick_matrix()
Pw = [e8.I8]
for _ in range(29):
    Pw.append(Wm @ Pw[-1])
assert (Wm @ Pw[-1] == e8.I8).all()
# M[t, i, j] = <W^t r_i, r_j>
M = np.stack([(R @ Pw[t].T) @ C @ R.T for t in range(30)])
f = np.array([tick.day_sum(r) for r in e8.ROOTS])
b = np.array(tick.day_vector())
tf = [labels.tick_frame_label(r) for r in e8.ROOTS]
ol = [labels.old_label(r) for r in e8.ROOTS]
kind = [l.kind for l in tf]
cls = [tick.counts(r) for r in e8.ROOTS]
KINDS = sorted(set(kind), key=lambda k: (-kind.count(k), k))
CLASSES = sorted(set(cls))
theta = e8.ROOTS.index(e8.THETA)

# ---------------- 0. dot = meeting: the values of a dot of two roots
vals = Counter(M.flatten().tolist())
P("0. values of <W^t a, b> over all", 30 * N * N, "(t, a, b):", dict(sorted(vals.items())))
P("   bits g_t(a) = M_t(a, theta):", "equal" if all(tuple(M[:, i, theta]) == tick.bits(e8.ROOTS[i]) for i in range(N)) else "DIFFER")
RES["values"] = {str(k): v for k, v in vals.items()}

# ---------------- 1. signed sum
F = M.sum(0)
ok = (F == np.outer(f, f)).all()
P("1. signed day sum F(a,b) = sum_t M_t == f(a) f(b) on all", N * N, "pairs:", ok)
okY = all(F[i, j] == 36 * tf[i].Y * tf[j].Y for i in range(N) for j in range(N))
P("   and F = 36 Y Y' with Y the tick's-frame hypercharge (f = -6Y):", okY)
P("   day mean of M = f f'/30; f(theta) =", f[theta])
P("   like and unlike by kind: f (=-6Y) per tick's-frame kind:", {k: sorted(set(int(f[i]) for i in range(N) if kind[i] == k)) for k in KINDS})
RES["signed_ok"] = bool(ok)

# ---------------- 2. unsigned share
NZ = (M != 0).sum(0)                       # ticks with a meeting, per pair
share = np.vectorize(lambda x: Fr(int(x), 30))(NZ)
P("2. unsigned share omega(a,b) = (ticks with M != 0)/30")
P("   mean over all pairs:", sum(share.flatten()) / (N * N))
means_beta = {sum(share[:, j]) / N for j in range(N)}
means_alpha = {sum(share[i, :]) / N for i in range(N)}
P("   mean over a, for each beta: set of values:", means_beta, "; mean over b, for each alpha:", means_alpha)
P("   (114 of 240 roots have non-zero dot with any root: 2*56 + 2 = 114; 114/240 = 19/40)")
P("   beta = theta, mean over alpha by class of counts of alpha (E,Q): share = Q/30 for a=theta-dots (bit-ticks):",
  {c: sum(share[i, theta] for i in range(N) if cls[i] == c) / sum(1 for i in range(N) if cls[i] == c) for c in CLASSES})
# kind x kind table
tab = {}
P("   table: kind(alpha) x kind(beta): mean share [min,max] over ordered pairs  (tick's-frame kinds)")
for ka in KINDS:
    ia = [i for i in range(N) if kind[i] == ka]
    row = []
    for kb in KINDS:
        ib = [j for j in range(N) if kind[j] == kb]
        vs = [share[i, j] for i in ia for j in ib]
        m = sum(vs) / len(vs)
        tab[(ka, kb)] = (m, min(vs), max(vs))
        row.append(f"{str(m):>7}")
    P(f"   {ka:>13} ({len(ia):3d}) " + " ".join(row))
P("   columns:", KINDS)
P("   is the mean over each ROW (alpha kind, all beta) 19/40?", {ka: sum(tab[(ka, kb)][0] * kind.count(kb) for kb in KINDS) / N for ka in KINDS})
P("   pairs whose share is constant (min = max):", sum(1 for v in tab.values() if v[1] == v[2]), "of", len(tab))
RES["kind_table"] = {f"{a}|{b_}": [str(x) for x in v] for (a, b_), v in tab.items()}
# class x class table with value histogram
P("   class(E,Q) x class(E,Q): mean share of ticks with M = 0 / +-1 / +-2")
for ca in CLASSES:
    ia = [i for i in range(N) if cls[i] == ca]
    row = []
    for cb in CLASSES:
        ib = [j for j in range(N) if cls[j] == cb]
        sub = M[:, ia][:, :, ib]
        n = 30 * len(ia) * len(ib)
        row.append(f"[{Fr(int((sub==0).sum()), n)};{Fr(int((abs(sub)==1).sum()), n)};{Fr(int((abs(sub)==2).sum()), n)}]")
    P(f"   {str(ca):>9} ({len(ia):3d}) " + " ".join(row))

# ---------------- 2b. Parseval by period
def ram(d, n):
    return {1: 1, 2: (-1) ** n, 3: 2 if n % 3 == 0 else -1, 5: 4 if n % 5 == 0 else -1}[d]


def period_parts(s):
    """s: array (30, ...) integers. returns {d: 30 * pure-period-d part} (integers), d in 1,2,3,5."""
    out = {}
    for d in (1, 2, 3, 5):
        circ = np.array([[ram(d, t - u) for u in range(30)] for t in range(30)], dtype=np.int64)
        out[d] = np.tensordot(circ, s, axes=(1, 0))
    return out


pp = period_parts(M)
assert (sum(pp.values()) == 30 * M).all()
P("2b. every M_t(a,b) is a steady part plus ripples of period 2, 3, 5 only (sum of the four parts == 30 M exactly): True")
E = {d: (pp[d].astype(object) ** 2).sum(0) / 900 if False else (pp[d] ** 2).sum(0) for d in pp}   # 900 * E_d
tot = (M ** 2).sum(0)
assert (sum(E.values()) == 900 * tot).all()
P("   Parseval sum_t M^2 = E1 + E2 + E3 + E5 exactly on all pairs: True")
# n_d(a) = <a,a>_d = <P_d a, a> = (1/30) pp_d(t=0)[a,a]/30...
nd = {d: np.array([Fr(int(pp[d][0, i, i]), 30) for i in range(N)], dtype=object) for d in pp}
P("   amplitude weights n_d(a) = |P_d a|^2 (sum_d n_d = 2); distinct (n1,n2,n3,n5) by class:")
for c in CLASSES:
    s = {tuple(str(nd[d][i]) for d in (1, 2, 3, 5)) for i in range(N) if cls[i] == c}
    P("    ", c, sorted(s))
P("   n1 = f^2/30:", all(nd[1][i] == Fr(int(f[i]) ** 2, 30) for i in range(N)))
ok1 = all(Fr(int(E[1][i, j]), 900) == 30 * nd[1][i] * nd[1][j] for i in range(N) for j in range(N))
ok2 = all(Fr(int(E[2][i, j]), 900) == 30 * nd[2][i] * nd[2][j] for i in range(N) for j in range(N))
ok3 = all(Fr(int(E[3][i, j]), 900) == 15 * nd[3][i] * nd[3][j] for i in range(N) for j in range(N))
P("   E1 = 30 n1 n1', E2 = 30 n2 n2', E3 = 15 n3 n3' exactly on all pairs:", ok1, ok2, ok3)
# period 5: two planes (zeta, zeta^2), numerics
z = [np.exp(2j * np.pi * k / 5) for k in (1, 2)]
tt = np.arange(30)
h = [np.tensordot(np.exp(-2j * np.pi * k * tt / 5), M, axes=(0, 0)) / 30 for k in (1, 2)]     # DFT coefficient at frequency k/5
err = max(np.abs(60 * (abs(h[0]) ** 2 + abs(h[1]) ** 2) * 30 / 30 - np.vectorize(lambda x: float(Fr(int(x), 900)))(E[5])).max(), 0)
ha = [np.real(np.diag(hh)) for hh in h]
err2 = max(np.abs(abs(h[k]) ** 2 - np.outer(ha[k], ha[k])).max() for k in (0, 1))
P("   period 5 (two planes): E5 = 60 (|h1|^2 + |h2|^2); max abs error:", f"{err:.1e}", "; |h_k(a,b)|^2 = h_k(a,a) h_k(b,b) (one complex line each):", f"{err2:.1e}")
P("   so: sum_t M^2 = (f f')^2/30 + 30 n2 n2' + 15 n3 n3' + 15 (m1 m1' + m2 m2'), m_k = the two planes' weights of period 5; phases (arg h_k = phase difference of the two chi) fix WHEN they meet, not how often.")
# phase-dependence: shares at fixed amplitudes
RES["parseval"] = True
# relation of E5 to counts of beta = theta
# ---------------- 3. labels' day means
Cinv = np.linalg.inv(C.astype(float))
def fr_vec(x):
    return [Fr(int(round(v * 120)), 120) for v in x]
om = {k: fr_vec(Cinv[:, k - 1]) for k in range(1, 9)}          # fundamental weights in simple-root coordinates
for k in om:
    assert all(abs(float(a) - Cinv[i, k - 1]) < 1e-12 for i, a in enumerate(om[k]))
def vec(*pairs):
    v = [Fr(0)] * 8
    for c, w in pairs:
        v = [x + Fr(c) * y for x, y in zip(v, w)]
    return v
def ip(u, v):
    return sum(Fr(u[i]) * C[i, j] * Fr(v[j]) for i in range(8) for j in range(8) if C[i, j])
c5 = [vec((Fr(1, 5), [Fr(int(x)) for x in c])) [:] for c in labels.CS5]
bV = [Fr(int(x)) for x in b]
cp = [vec((Fr(1, 5), [Fr(int(x)) for x in c])) for c in labels.CSB5]
L = {}
L["tick: Y = -b/6"] = [-x / 6 for x in bV]
L["tick: T3 = (c3-c4)/2"] = [(x - y) / 2 for x, y in zip(c5[3], c5[4])]
L["tick: Q = T3 + Y"] = [x + y for x, y in zip(L["tick: T3 = (c3-c4)/2"], L["tick: Y = -b/6"])]
for i in range(3):
    mean = [sum(c5[k][j] for k in range(3)) / 3 for j in range(8)]
    L[f"tick: colour w_{i} = c_{i} - mean"] = [x - y for x, y in zip(c5[i], mean)]
a2 = [Fr(int(x)) for x in np.eye(8, dtype=np.int64)[1]]
a1 = [Fr(int(x)) for x in np.eye(8, dtype=np.int64)[0]]
a3 = [Fr(int(x)) for x in np.eye(8, dtype=np.int64)[2]]
L["old: T3 = p_2/2 (a_2/2)"] = [x / 2 for x in a2]
L["old: Y = c5 - 5/6 c4"] = vec((1, om[5]), (Fr(-5, 6), om[4]))
L["old: Q = T3 + Y"] = [x + y for x, y in zip(L["old: T3 = p_2/2 (a_2/2)"], L["old: Y = c5 - 5/6 c4"])]
L["old: colour p_1 (a_1)"] = a1
L["old: colour p_3 (a_3)"] = a3
for a_ in range(5):
    L[f"turning five c'_{a_}"] = cp[a_]
# check label vectors against core labels
def lab_val(l, i):
    return ip(e8.ROOTS[i], l)
chk = {
    "tick: Y = -b/6": lambda i: tf[i].Y, "tick: T3 = (c3-c4)/2": lambda i: tf[i].T3, "tick: Q = T3 + Y": lambda i: tf[i].charge,
    "old: T3 = p_2/2 (a_2/2)": lambda i: ol[i].T3, "old: Y = c5 - 5/6 c4": lambda i: ol[i].Y, "old: Q = T3 + Y": lambda i: ol[i].charge}
P("3. label vectors l (simple-root coordinates): label(a) = <a, l>; checked against src/python/physics/labels on all 240 roots:")
for k, fn in chk.items():
    P("   ", k, all(lab_val(L[k], i) == fn(i) for i in range(N)))
P("   steady part of a label over a day: mean_t <W^t a, l> = f(a) <b,l>/30.  <b,l> and which labels are steady:")
steady = {}
for k, l in L.items():
    s = ip(bV, l)
    steady[k] = s
    P(f"    {k:32s} <b,l> = {str(s):>8}   steady part = f(a) x {s/30}")
P("   check mean of series == f(a)<b,l>/30 for every label, all roots:",
  all(sum(ip([Fr(int(x)) for x in (Pw[t] @ np.array(e8.ROOTS[i]))], l) for t in range(30)) / 30 == f[i] * steady[k] / 30
      for k in ("tick: Q = T3 + Y", "old: Q = T3 + Y", "old: Y = c5 - 5/6 c4", "tick: T3 = (c3-c4)/2") for l in [L[k]] for i in range(0, N, 7)))
# ripple of labels by kind and period
def series_int(i, l):
    den = 1
    for x in l:
        den = den * x.denominator // math.gcd(den, x.denominator)
    li = np.array([int(x * den) for x in l], dtype=np.int64)
    return np.array([int((R[i] @ Pw[t].T) @ C @ li) for t in range(30)], dtype=np.int64), den
def ripple_report(name):
    l = L[name]
    rep = defaultdict(lambda: Counter())
    for i in range(N):
        s, den = series_int(i, l)
        pr = period_parts(s)
        key = tuple(d for d in (2, 3, 5) if (pr[d] != 0).any())
        rep[kind[i]][(key, bool((pr[1] != 0).any()))] += 1
    return rep
for name in ("tick: Q = T3 + Y", "tick: T3 = (c3-c4)/2", "old: Q = T3 + Y"):
    rep = ripple_report(name)
    P(f"   ripple periods of the label '{name}' per tick's-frame kind: {{(periods with ripple), steady nonzero: count}}")
    for k in KINDS:
        P(f"      {k:>13}:", dict(rep[k]))
RES["steady"] = {k: str(v) for k, v in steady.items()}

# ---------------- 4. carriers
carrier = {"gluon (6)": [i for i in range(N) if kind[i] == "gluon"], "W (2)": [i for i in range(N) if kind[i] == "W"],
           "X (12)": [i for i in range(N) if kind[i] == "X"], "all roots": list(range(N))}
P("4. meeting share of each matter kind (rows, tick's frame) with the carrier roots (columns): mean over members and carriers [min,max]")
matter = ["Q", "u^c", "d^c", "L", "e^c", "nu^c/singlet", "Qbar", "ubar(u)", "dbar", "Lbar", "ebar"]
t4 = {}
found = defaultdict(list)
cand = {Fr(1, 30): "1/30", Fr(1, 15): "1/15", Fr(2, 9): "2/9", Fr(3, 8): "3/8", Fr(19, 40): "19/40", Fr(1, 3): "1/3", Fr(1, 5): "1/5", Fr(1, 10): "1/10", Fr(2, 3): "2/3", Fr(1, 2): "1/2"}
for km in matter + ["gluon", "W", "X"]:
    ia = [i for i in range(N) if kind[i] == km]
    row = []
    for cn, ib in carrier.items():
        vs = [share[i, j] for i in ia for j in ib if i != j]
        m = sum(vs) / len(vs)
        t4[(km, cn)] = (m, min(vs), max(vs))
        row.append(f"{cn}: {m} [{min(vs)},{max(vs)}]")
        if m in cand:
            found[cand[m]].append((km, cn))
    P(f"   {km:>13} ({len(ia):3d}) | " + " | ".join(row))
P("   candidate numbers appearing as a mean share:", {k: v for k, v in found.items()})
P("   strong : weak for a quark = share(gluon roots) : share(W roots):")
for km in ("Q", "u^c", "d^c"):
    g, w = t4[(km, "gluon (6)")][0], t4[(km, "W (2)")][0]
    P(f"      {km}: {g} : {w}  = {g / w if w else 'inf'}; leptons for comparison:",
      {k2: (str(t4[(k2, 'gluon (6)')][0]), str(t4[(k2, 'W (2)')][0])) for k2 in ("L", "e^c", "nu^c/singlet")})
# photon direction q and hypercharge direction b: share of ticks with nonzero value, mean square, mean
P("   non-root directions: q (tick's frame), b (day vector), q_old: share of ticks where <W^t a, v> != 0, mean over the kind; mean square (Fractions)")
for nm in ("tick: Q = T3 + Y", "tick: Y = -b/6", "old: Q = T3 + Y"):
    l = L[nm]
    for km in matter + ["gluon", "W", "X"]:
        ia = [i for i in range(N) if kind[i] == km]
        nzs, sq, mn = [], [], []
        for i in ia:
            s, den = series_int(i, l)
            nzs.append(Fr(int((s != 0).sum()), 30))
            sq.append(Fr(int((s ** 2).sum()), 30 * den * den))
            mn.append(Fr(int(s.sum()), 30 * den))
        P(f"   {nm:18s} {km:>13}: share nonzero {sum(nzs)/len(nzs)} [{min(nzs)},{max(nzs)}]  mean square {sum(sq)/len(sq)}  day mean {sorted(set(mn))}")
RES["t4"] = {f"{a}|{b_}": [str(x) for x in v] for (a, b_), v in t4.items()}

# ---------------- 5. self-meeting
P("5. self-meeting M_t(a,a) = <W^t a, a>: per tick's-frame kind: return time (smallest t>0 with W^t a = a), time of the opposite self (W^t a = -a), values over the day, sum (= f^2)")
Rset = {tuple(r): i for i, r in enumerate(e8.ROOTS)}
def first(i, sign):
    for t in range(1, 31):
        if tuple((Pw[t % 30] @ R[i]) * sign) == tuple(R[i]):
            return t
    return None
t5 = {}
for k in KINDS:
    ia = [i for i in range(N) if kind[i] == k]
    d = Counter()
    for i in ia:
        ret = first(i, 1)
        opp = first(i, -1)
        ser = tuple(int(M[t, i, i]) for t in range(30))
        d[(ret, opp, tuple(sorted(Counter(ser).items())), int(sum(ser)))] += 1
    t5[k] = d
    P(f"   {k:>13} ({len(ia)}):")
    for (ret, opp, hist, sm), n in d.items():
        P(f"        {n:3d} roots: return t = {ret}, opposite self at t = {opp}, histogram of M {dict(hist)}, sum = {sm}")
ex = {}
for k in ("W", "gluon", "e^c", "L", "Q"):
    i = next(i for i in range(N) if kind[i] == k)
    ex[k] = [int(M[t, i, i]) for t in range(30)]
    P(f"   example {k}: M_t(a,a) =", ex[k], " f =", int(f[i]))
P("   sum over a day of M_t(a,a) == f(a)^2 for all roots:", all(int(M[:, i, i].sum()) == f[i] ** 2 for i in range(N)))
# first self-return times overall
P("   roots with M = -2 at some t (opposite self), t values:", Counter(first(i, -1) for i in range(N)))
P("   roots by orbit length:", Counter(first(i, 1) for i in range(N)))
RES["orbits"] = {str(k): v for k, v in Counter(first(i, 1) for i in range(N)).items()}
json.dump(RES, open(os.path.join(HERE, "results.json"), "w"), indent=1, default=str)

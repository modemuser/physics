import sys; sys.dont_write_bytecode = True
import sys, json, itertools, math
sys.dont_write_bytecode = True
sys.path.insert(0, "<local-path>")
import numpy as np
from fractions import Fraction as F
from collections import Counter, defaultdict
import lib_batch9 as L9

W = L9.W_MAT.astype(object); TH = L9.THETA8; C8 = L9.C8
ROOTS = [np.array(r, dtype=object) for r in L9.ROOTS]; IDX = L9.ROOT_INDEX
RA = L9.RA
def ip(u, v): return int(np.array(u, dtype=np.int64) @ C8 @ np.array(v, dtype=np.int64))
Wn = L9.W_MAT.astype(np.int64)
def mpow(M, k):
    R = np.eye(8, dtype=np.int64)
    for _ in range(k): R = R @ M
    return R
Wp = [mpow(Wn, k) for k in range(31)]
assert (Wp[30] == np.eye(8, dtype=np.int64)).all()
R = [np.array(r, dtype=np.int64) for r in L9.ROOTS]
def bit(Mat, a): return int((Mat @ a) @ C8 @ TH)
def ring_of(a):
    out = [a]; x = Wn @ a
    while not (x == a).all(): out.append(x); x = Wn @ x
    return out
# spectral pieces (times 30)
def ram(p): return lambda k: (p - 1 if k % p == 0 else -1)
coef = {0: lambda k: 1, 2: lambda k: (-1) ** k, 3: ram(3), 5: ram(5)}
P = {p: sum(coef[p](k) * Wp[k] for k in range(30)) for p in coef}  # = 30 * projector
assert (sum(P.values()) == 30 * np.eye(8, dtype=np.int64)).all()
def norm2(Pm, a):  # |P a|^2 = <a, P a> with P self-adjoint wrt C8, times 30 -> Fraction
    return F(int(a @ C8 @ (Pm @ a)), 30)
pieces_a = [{p: norm2(P[p], a) for p in P} for a in R]
feels = [frozenset(p for p in (2, 3, 5) if pieces_a[i][p] != 0) for i in range(240)]
ringlen = []
for i, a in enumerate(R): ringlen.append(len(ring_of(a)))
for i in range(240):
    l = 1
    for p in feels[i]: l = l * p
    assert l == ringlen[i], (i, feels[i], ringlen[i])  # L = product (lcm) of clocks felt
dimP = {p: int(np.trace(P[p]) // 30) for p in P}
print("piece dims", dimP)
# theta pieces
print("theta pieces |P theta|^2:", {p: norm2(P[p], np.array(TH, dtype=np.int64)) for p in P})
g1 = np.array([bit(Wp[1], a) for a in R]); print("g counts", sorted(Counter(g1).items()))

# rings
def rings_of(Mbit_power):
    seen = set(); rings = []
    for i in range(240):
        if i in seen: continue
        rr = ring_of(R[i]); ids = [IDX[tuple(int(x) for x in a)] for a in rr]
        seen.update(ids); rings.append(ids)
    return rings
RINGS = rings_of(1)
assert len(RINGS) == 23
def pattern(ids, k):  # bits along ring for the tick W^k acting (g_t = <W^k W^t a, theta>)
    return [bit(Wp[k % 30] if False else mpow_cache(k), R[i]) for i in ids]
_mc = {}
def mpow_cache(k):
    k %= 30
    return Wp[k]
def canon(seq):
    n = len(seq); rots = [tuple(seq[j:] + seq[:j]) for j in range(n)]
    return min(rots)
def pat_signless(seq):
    return min(canon(seq), canon([-x for x in seq]))
def frac(a, b): return F(a, b)
kinds_A = [RA["labels"][i]["kind"] for i in range(240)]
kinds_B = [L9.RB["labels"][i]["cls"] for i in range(240)]
res = {}

def table(k, name):
    byL = defaultdict(lambda: [0, 0])
    for ids in RINGS:
        L = len(ids); s = [bit(Wp[k], R[i]) for i in ids]
        byL[L][0] += L; byL[L][1] += sum(1 for x in s if x != 0)
    return {L: (v[0], F(v[1], v[0])) for L, v in sorted(byL.items())}
T1 = table(1, "W")
print("TABLE W:", {L: (n, str(s)) for L, (n, s) in T1.items()})
res["table_W"] = {str(L): [n, str(s)] for L, (n, s) in T1.items()}

# weights
def wshare(T, w):
    num = sum(w(L) * n * s for L, (n, s) in T.items()); den = sum(w(L) * n for L, (n, s) in T.items())
    return num / den if den else None
def wfun(a, b, c): return lambda L: a * (L % 2 == 0) + b * (L % 3 == 0) + c * (L % 5 == 0)
print("w(2,3,0):", wshare(T1, wfun(2, 3, 0)), " (2,3,5):", wshare(T1, wfun(2, 3, 5)))
sol = [(a, b, c) for a in range(0, 7) for b in range(0, 7) for c in range(0, 7) if (a, b, c) != (0, 0, 0) and wshare(T1, wfun(a, b, c)) == F(1, 2)]
print("solutions 0..6:", sol)
S = {p: sum(n * (s - F(1, 2)) for L, (n, s) in T1.items() if L % p == 0) for p in (2, 3, 5)}
print("S_p = sum over roots feeling p of (omega-1/2):", S)
res["S_p"] = {str(p): str(v) for p, v in S.items()}
sol12 = [(a, b, c) for a in range(13) for b in range(13) for c in range(13) if (a, b, c) != (0, 0, 0) and a * S[2] + b * S[3] + c * S[5] == 0]
print("solutions 0..12 from plane:", len(sol12))
chk = [(a, b, c) for (a, b, c) in sol12 if wshare(T1, wfun(a, b, c)) != F(1, 2)]
assert not chk
res["plane_solutions_0_12"] = sol12
# sub-shares by clock felt and by exact type
def share_over(sel, k=1):
    n = c = 0
    for ids in RINGS:
        for i in ids:
            if sel(i): n += 1; c += bit(Wp[k], R[i]) != 0
    return (n, F(c, n) if n else None, c)
sub = {}
for p in (2, 3, 5):
    sub["feels%d" % p] = share_over(lambda i, p=p: p in feels[i])
for t in sorted(set(feels), key=lambda s: sorted(s)):
    sub["type" + "".join(map(str, sorted(t)))] = share_over(lambda i, t=t: feels[i] == t)
print("SUBSHARES (roots, share, carrying)"); 
for k, v in sub.items(): print(" ", k, v[0], str(v[1]), v[2])
res["subshares"] = {k: [v[0], str(v[1]), v[2]] for k, v in sub.items()}

# bit patterns by type
pats = defaultdict(Counter)
for ids in RINGS:
    seq = [bit(Wp[1], R[i]) for i in ids]
    pats[tuple(sorted(feels[ids[0]]))][(canon(seq), len(ids))] += 1
print("PATTERNS by type: (pattern up to rotation) : rings")
res["patterns"] = {}
for t, c in sorted(pats.items()):
    print(" type", t)
    res["patterns"][str(t)] = []
    for (pt, L), m in sorted(c.items()):
        fq = sum(pt) // 1
        zero = sum(1 for x in pt if x == 0)
        print("   L=%d f-sum=%d empty=%d/%d  %s x%d" % (L, sum(pt), zero, L, pt, m))
        res["patterns"][str(t)].append([list(pt), L, m])
# fixed-line coefficient and Dirichlet pieces: g_t = c0 + c2 s + h3 + h5; check via DFT numerically
def decomp(ids):
    L = len(ids); s = np.array([bit(Wp[1], R[i]) for i in ids], float)
    return s
# kinds A per ring and per pattern
print("KINDS A per ring: L, kinds, pattern, share")
rowsA = []
for ids in RINGS:
    seq = [bit(Wp[1], R[i]) for i in ids]
    kA = Counter(kinds_A[i] for i in ids); kB = Counter(str(kinds_B[i]) for i in ids)
    rowsA.append(dict(L=len(ids), type=sorted(feels[ids[0]]), pat=list(canon(seq)), kindA=dict(kA), kindB=dict(kB),
                      f=ip(R[ids[0]], L9.B_A), omega=str(F(sum(1 for x in seq if x), len(ids)))))
    print(" ", len(ids), sorted(feels[ids[0]]), canon(seq), dict(kA), dict(kB), "f=", rowsA[-1]["f"], "omega", rowsA[-1]["omega"])
res["rings"] = rowsA

# general formula check: ring with pieces: number of empty ticks. Test hypothesis from data below.
# amplitude test: sum g^2 over ring = L * ( c0^2 + c2^2... ) via piece norms: compute from pieces and compare
def sumsq_pred(i):
    a = R[i]; th = np.array(TH, dtype=np.int64)
    # fixed and -1 lines: g_t = <P0 W a,th> + (-1)^t...; plane pieces: amplitude product of norms in each eigenplane
    # we only verify sum g^2 over ring equals L*(f^2/900*|b-comp|... ) done numerically below
    return None
# weighted 2(b)
def rootw(scheme):
    ws = []
    for i in range(240):
        w = F(0)
        for p in (2, 3, 5): w += scheme(p, i)
        ws.append(w)
    return ws
def wshare_root(ws, k=1):
    num = sum(ws[i] * (bit(Wp[k], R[i]) != 0) for i in range(240)); den = sum(ws)
    return num / den
thetasq = {2: F(1, 2), 3: F(2, 3), 5: F(4, 5)}
schemes = {
 "orders (2,3,5)": lambda p, i: p * (p in feels[i]),
 "orders on 2,3 only": lambda p, i: p * (p in feels[i] and p < 5),
 "dim p-1 (1,2,4)": lambda p, i: (p - 1) * (p in feels[i]),
 "1/p": lambda p, i: F(1, p) * (p in feels[i]),
 "(p-1)/p": lambda p, i: F(p - 1, p) * (p in feels[i]),
 "root's squared piece |P_p a|^2": lambda p, i: pieces_a[i][p],
 "root's piece times theta's piece": lambda p, i: pieces_a[i][p] * thetasq[p],
 "root's piece, 2 and 3 only": lambda p, i: pieces_a[i][p] * (p < 5),
 "indicator weights 1 each": lambda p, i: (p in feels[i]),
}
print("WEIGHTINGS (per-root, summed over clocks felt)")
res["weightings"] = {}
for nm, sc in schemes.items():
    v = wshare_root(rootw(sc)); print("  ", nm, v, float(v)); res["weightings"][nm] = str(v)

# Item 3: stopped clocks
print("ITEM 3")
res["item3"] = {}
for name, k in [("W^1 (tick)", 1), ("W^25 (five's clock stopped, order 6)", 25), ("W^6 (only five, order 5)", 6),
                ("W^10 (only three, order 3)", 10), ("W^15 (only two, order 2)", 15), ("W^5 (order 6)", 5),
                ("W^20 (order 3 = W^-10)", 20), ("W^16", 16), ("W^21", 21)]:
    gs = [bit(Wp[k], a) for a in R]; cnt = sorted(Counter(gs).items())
    z = sum(1 for x in gs if x == 0)
    print("  %-40s counts %s  empty %d carrying %d  alpha=%s" % (name, cnt, z, 240 - z, F(z, 240)))
    res["item3"][name] = dict(counts=[[int(a), b] for a, b in cnt], alpha=str(F(z, 240)))
# all k
allk = {}
for k in range(30):
    gs = [bit(Wp[k], a) for a in R]; allk[k] = sum(1 for x in gs if x == 0)
print("empty counts by k=0..29:", allk)
res["empty_by_k"] = allk
# which k give exactly 120
print("k with exactly 120 empty:", [k for k in range(30) if allk[k] == 120])
# by feels-type for W^25
print("  W^25 shares by exact type:")
for t in sorted(set(feels), key=lambda s: sorted(s)):
    ids = [i for i in range(240) if feels[i] == t]
    z = sum(1 for i in ids if bit(Wp[25], R[i]) == 0)
    print("    ", sorted(t), len(ids), "empty", z, "omega", F(len(ids) - z, len(ids)))
# 3(a) bit of theta with W_23 vs stopping applied to theta's pieces: g_still etc
th = np.array(TH, dtype=np.int64)
def gproj(a, pieces):
    return F(sum(int(a @ C8 @ (P[p] @ (Wp[1] @ th))) for p in pieces), 30)  # <a, P W theta>-type: placeholder
# theta_still bit: <W a, P_{0,2,3} theta> (non-integer) 
print("  theta_still bit (pieces 2,3) <W a, (P2+P3) th>/30:")
vals = Counter(); vals_f = Counter()
for a in R:
    v = F(int((Wp[1] @ a) @ C8 @ ((P[2] + P[3]) @ th)), 30); vals[v] += 1
    v2 = F(int((Wp[1] @ a) @ C8 @ ((P[0] + P[2] + P[3]) @ th)), 30); vals_f[v2] += 1
print("   without fixed line:", sorted((str(k), c) for k, c in vals.items()))
print("   with fixed line:   ", sorted((str(k), c) for k, c in vals_f.items()))
res["theta_still"] = {"no_fixed": {str(k): c for k, c in vals.items()}, "with_fixed": {str(k): c for k, c in vals_f.items()}}
# bit of the full tick restricted: g = (W a, th); shares by 'non-zero' of the still-part: 
z0 = vals[F(0)]; print("   still part (2,3) empty (=0):", z0, "of 240")
z1 = vals_f[F(0)]; print("   still part+fixed empty:", z1)
# item 4 : per-kind shares with W and with W^25
print("ITEM 4: shares by kind A: W, W^25")
res["item4"] = {}
byk = defaultdict(list)
for i in range(240): byk[kinds_A[i]].append(i)
for kd, ids in sorted(byk.items()):
    wz = sum(1 for i in ids if bit(Wp[1], R[i]) == 0); w25 = sum(1 for i in ids if bit(Wp[25], R[i]) == 0)
    Q = RA["labels"][ids[0]]["Q"]; f = [RA["labels"][i]["f"] for i in ids]
    print("  %-14s n=%3d  omega(W)=%s  omega(W25)=%s  Q=%s f=%s  Y2=%s" % (kd, len(ids), F(len(ids) - wz, len(ids)), F(len(ids) - w25, len(ids)), Q, sorted(set(f)), RA["labels"][ids[0]]["Y"]))
    res["item4"][kd] = dict(n=len(ids), omegaW=str(F(len(ids) - wz, len(ids))), omegaW25=str(F(len(ids) - w25, len(ids))), Q=str(Q), f=sorted(set(f)))
# per ring under W^25 (rings of W^25 = rings of W refined): shares per W-ring
print("W^25 shares per W-ring:")
for ids in RINGS:
    s25 = [bit(Wp[25], R[i]) for i in ids]
    print("  L=%2d type %s kinds %s  omega25=%s pattern %s" % (len(ids), sorted(feels[ids[0]]), dict(Counter(kinds_A[i] for i in ids)), F(sum(1 for x in s25 if x), len(ids)), canon(s25)))
json.dump(res, open("<local-path>", "w"), indent=1, default=str)

# ---------------- Part 2: the mean-square formula and the explanation ----------------
print("PART 2: mean-square formula ms(a) = f^2/900 + |P2a|^2/2 + |P3a|^2/3 + |P5a|^2/5")
# plane splits of theta in the two five-planes: projector onto {z, z^-1} pair (times 30)
def planeP(p, j):
    return sum(int(round(2 * math.cos(2 * math.pi * j * k / p) * 1e9)) * Wp[k] for k in range(30)) if False else None
# use exact integer route: 2cos(2 pi j k/5) = (-1 +- sqrt5)/2 irrational -> check numerically in floats
Cf = L9.C8.astype(float)
def planeP_f(p, j):
    return sum(2 * math.cos(2 * math.pi * j * k / p) * Wp[k].astype(float) for k in range(30)) / 30
def n2f(Pm, v): return float(v @ Cf @ (Pm @ v))
thf = th.astype(float)
print(" theta in the two five-planes (j=1,2):", n2f(planeP_f(5, 1), thf), n2f(planeP_f(5, 2), thf), "(expect 0.4, 0.4)")
res["theta_five_planes"] = [n2f(planeP_f(5, 1), thf), n2f(planeP_f(5, 2), thf)]
res["ms_check"] = []
ok = True
for ids in RINGS:
    seq = [bit(Wp[1], R[i]) for i in ids]; L = len(ids); a = R[ids[0]]
    f = ip(a, L9.B_A)
    ms = F(f * f, 900) + pieces_a[ids[0]][2] / 2 + pieces_a[ids[0]][3] / 3 + pieces_a[ids[0]][5] / 5
    lhs = F(sum(x * x for x in seq), L)
    n2 = sum(1 for x in seq if abs(x) == 2)
    emp = sum(1 for x in seq if x == 0)
    pred_emp = L * (1 - ms) + 3 * n2
    ok &= (lhs == ms) and (pred_emp == emp)
    print("  L=%2d type %-9s f=%2d |P2|^2=%s |P3|^2=%s |P5|^2=%s ms=%s  meanSq=%s empty=%d predicted=%s" % (L, sorted(feels[ids[0]]), f, pieces_a[ids[0]][2], pieces_a[ids[0]][3], pieces_a[ids[0]][5], ms, lhs, emp, pred_emp))
    res["ms_check"].append(dict(L=L, f=f, P2=str(pieces_a[ids[0]][2]), P3=str(pieces_a[ids[0]][3]), P5=str(pieces_a[ids[0]][5]), ms=str(ms), empty=emp))
print(" formula holds on all 23 rings:", ok)
res["ms_formula_ok"] = bool(ok)
print(" |g|=2 only for W a = +-theta:", [bit(Wp[1], a) for a in R].count(2) + [bit(Wp[1], a) for a in R].count(-2), "roots;",
      "check W a == +-theta:", all((bit(Wp[1], a) in (2, -2)) == (any((Wn @ a == s * th).all() for s in (1, -1))) for a in R))
print(" sum g^2 =", sum(bit(Wp[1], a) ** 2 for a in R), " mean over roots", F(sum(bit(Wp[1], a) ** 2 for a in R), 240))
# the identity alpha = 1/2 + 3*2/240 ... : sum over roots of omega_ring
print(" sum over roots of ms =", sum(F(sum(bit(Wp[1], R[j]) ** 2 for j in ids), len(ids)) * len(ids) for ids in RINGS))

# per-root piece norms by type (values taken)
vals = defaultdict(set)
for i in range(240): vals[tuple(sorted(feels[i]))].add(tuple(str(pieces_a[i][p]) for p in (0, 2, 3, 5)))
print("piece norms (P0,P2,P3,P5) by type:"); 
for t, v in sorted(vals.items()): print("  ", t, sorted(v))

# ---- Part 3: variants of theta (the still part) ----
print("PART 3: bit with theta replaced by pieces of it (not integer): share nonzero by L, overall, weighted (2,3,0)")
res["thetavariants"] = {}
Pd = {0: P[0], 2: P[2], 3: P[3], 5: P[5]}
for name, ps in [("P0+P2+P3", (0, 2, 3)), ("P2+P3", (2, 3)), ("P3", (3,)), ("P2", (2,)), ("P5", (5,)), ("P0+P5", (0, 5)), ("P2+P3+P5", (2, 3, 5))]:
    tv = sum(Pd[p] for p in ps) @ th  # 30 * piece vector
    byL = defaultdict(lambda: [0, 0])
    for ids in RINGS:
        L = len(ids)
        for i in ids:
            v = int((Wp[1] @ R[i]) @ C8 @ tv)
            byL[L][0] += 1; byL[L][1] += (v != 0)
    T = {L: (n, F(c, n)) for L, (n, c) in sorted(byL.items())}
    tot = F(sum(n * s for n, s in T.values()), 240)
    w230 = wshare(T, wfun(2, 3, 0))
    print("  %-10s overall omega=%s weighted(2,3,0)=%s  byL=%s" % (name, tot, w230, {L: str(s) for L, (n, s) in T.items()}))
    res["thetavariants"][name] = dict(omega=str(tot), w230=str(w230), byL={str(L): str(s) for L, (n, s) in T.items()})
# ---- kinds: u vs ms ----
print("PART 4: kinds, u = 2 omega - 1 and ms")
for ids in RINGS[:0]: pass
bykind = {}
for ids in RINGS:
    kd = kinds_A[ids[0]]; L = len(ids)
    seq = [bit(Wp[1], R[i]) for i in ids]
    om = F(sum(1 for x in seq if x), L); ms = F(sum(x * x for x in seq), L)
    bykind.setdefault(kd, set()).add((str(om), str(2 * om - 1), str(ms), str(2 * ms - 1), ip(R[ids[0]], L9.B_A), str(RA["labels"][ids[0]]["Y"]), str(RA["labels"][ids[0]]["Q"])))
res["kinds"] = {k: sorted(v) for k, v in bykind.items()}
for k, v in sorted(bykind.items()): print("  ", k, sorted(v))
# is u(omega) vs f: omega = ms except on theta rings; ms vs f^2: fit?

# exact check that theta is equidistributed over the two five-planes: sum_k eps_k <W^k th, th> = 0
eps = {0: 0, 1: 1, 4: 1, 2: -1, 3: -1}
ex = sum(eps[k % 5] * int(th @ C8 @ (Wp[k] @ th)) for k in range(30))
print("EXACT five-plane split of theta: integer sum eps_k <W^k th,th> =", ex, "(0 => equal halves, 2/5 each)")
res["five_plane_exact_sum"] = ex
# nu (the -1 eigenvector) is a root?  P2 th and roots feeling 2
Pnu = P[2]
vec = [r for r in R if not (Pnu @ r == 0).all()]
print("roots feeling 2:", len(vec), " of those |P2 a|^2==2 (a = +-nu):", sum(1 for a in vec if norm2(P[2], a) == 2))
# E7/E6/A4 sizes of not-feeling sets
print("not feeling 2/3/5:", [240 - sum(1 for i in range(240) if p in feels[i]) for p in (2, 3, 5)])
# list of bit patterns count: ring is theta ring
res["notes"] = "see lab_notes.md"
json.dump(res, open("<local-path>", "w"), indent=1, default=str)

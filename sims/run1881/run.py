"""Run 1881: the rule 1 + 10, + 9, + 8 for the windows 11, 20, 28. Stages: pre (no measured numbers), post (PDG fetch + comparisons).
Usage: run.py pre | run.py post.  Writes pre.json / results.json / out.txt (via redirection)."""
import sys, json, itertools, math, random, urllib.request
sys.dont_write_bytecode = True
sys.path.insert(0, "<local-path>")
from fractions import Fraction as Fr
import numpy as np
from tower import e8

HERE = "<local-path>"
D = 13
random.seed(1881); np.random.seed(1881)

# ---------- linear algebra on python ints ----------
def bareiss(M):
    n = len(M); A = [r[:] for r in M]; sign = 1; prev = 1
    for k in range(n - 1):
        if A[k][k] == 0:
            sw = next((i for i in range(k + 1, n) if A[i][k] != 0), None)
            if sw is None: return 0
            A[k], A[sw] = A[sw], A[k]; sign = -sign
        for i in range(k + 1, n):
            for j in range(k + 1, n):
                A[i][j] = (A[i][j] * A[k][k] - A[i][k] * A[k][j]) // prev
        prev = A[k][k]
    return sign * A[n - 1][n - 1]

def mat(n, f): return [[f(i, j) for j in range(n)] for i in range(n)]
def mv(M, v): return [sum(M[i][j] * v[j] for j in range(len(v))) for i in range(len(M))]
def mmul(A, B):
    return [[sum(A[i][k] * B[k][j] for k in range(len(B))) for j in range(len(B[0]))] for i in range(len(A))]

EDGES = [(1, 3), (3, 4), (4, 2), (4, 5)] + [(i, i + 1) for i in range(5, D)]
CN = mat(D, lambda i, j: 2 if i == j else 0)
for a, b in EDGES: CN[a - 1][b - 1] = CN[b - 1][a - 1] = -1
C8 = [row[:8] for row in CN[:8]]
assert [list(r) for r in e8.CARTAN] == C8

def refl(i):  # node i (1-based) reflection matrix in D coords
    M = mat(D, lambda a, b: int(a == b))
    for j in range(D): M[i - 1][j] -= CN[i - 1][j]
    return M
def prod_seq(nodes):  # apply nodes in the order listed (first listed applied first)
    M = mat(D, lambda a, b: int(a == b))
    for k in nodes: M = mmul(refl(k), M)
    return M
def bip_c(n):
    F = [i for i in range(1, n + 1) if i in (2, 3) or (i >= 5 and i % 2 == 1)]
    G = [i for i in range(1, n + 1) if i not in F]
    return mmul(prod_seq(G), prod_seq(F))
def ring_turn(n): return prod_seq(list(range(5, n + 1)))
def hubless(n): return prod_seq([3, 1] + [2] + list(range(5, n + 1)))

# C8 inverse (exact, unimodular)
import sympy as sp
C8inv = [[int(x) for x in row] for row in sp.Matrix(C8).inv().tolist()]
def proj(v): return tuple(mv(C8inv, mv(CN, list(v))[:8]))
def trunc(v): return tuple(v[:8])
def embed(v): return list(v) + [0] * (D - 8)

def Vseq_from_vectors(ws, kmax=None):
    """V_k = det(C8 sum_{j<k} w_j w_j^T), k=1..len(ws). """
    G = [[0] * 8 for _ in range(8)]; out = []
    for w in ws:
        for i in range(8):
            if w[i]:
                for j in range(8): G[i][j] += w[i] * w[j]
        out.append(bareiss(mmul(C8, G)))
    return out

def orbit(M, v, K):
    o = [list(v)]
    for _ in range(K - 1): o.append(mv(M, o[-1]))
    return o

def order(M, cap=200):
    I = mat(D, lambda a, b: int(a == b)); P = M
    for k in range(1, cap + 1):
        if P == I: return k
        P = mmul(M, P)
    return None

# ---------- patterns ----------
def in_dec(k1, k2, k3): return (k2 - k1) >= 2 and (k3 - k2) == (k2 - k1) - 1
def in_inc(k1, k2, k3): return (k3 - k2) == (k2 - k1) + 1
def in_either(k1, k2, k3): return in_dec(k1, k2, k3) or in_inc(k1, k2, k3)
def in_F1(k1, k2, k3): return in_dec(k1, k2, k3) and k1 == (k2 - k1) + 2
def in_F110(k1, k2, k3): return in_F1(k1, k2, k3) and (k2 - k1) == 9

def pattern_fractions(N, kmin):
    tot = d = i = e = f1 = f110 = 0
    for k1, k2, k3 in itertools.combinations(range(kmin, N + 1), 3):
        tot += 1; d += in_dec(k1, k2, k3); i += in_inc(k1, k2, k3); e += in_either(k1, k2, k3)
        f1 += in_F1(k1, k2, k3); f110 += in_F110(k1, k2, k3)
    return dict(N=N, kmin=kmin, total=tot, dec=d, inc=i, either=e, F1=f1, F110=f110,
                frac_dec=d / tot, frac_either=e / tot, frac_F1=f1 / tot)

TICK = [1, 20, 144, 364, 833, 1680, 3312, 6480, 10593, 17250, 27508, 42688, 65536, 95040, 137396, 198414, 282625, 397100, 547200, 753984, 1036800, 1425600, 1944000]  # k=8..30, COPIED from sims/run1878/out.txt line 440 (data only)

def err_array(Vs, kmin, kmax, Rmu, Rtau):
    """Vs dict-like list indexed by k (0 index unused). Return array err[k1,k2,k3] (inf where invalid)."""
    ks = list(range(kmin, kmax + 1)); n = len(ks)
    v = np.array([float(Vs[k]) if Vs[k] and Vs[k] > 0 else np.nan for k in ks])
    r1 = v[None, :] / v[:, None]            # [k1,k2] V_k2/V_k1
    e1 = np.abs(r1 / Rmu - 1)               # [k1,k2]
    e2 = np.abs(r1 / Rtau - 1)              # [k1,k3]
    err = np.maximum(e1[:, :, None], e2[:, None, :])
    ii = np.arange(n)
    mask = (ii[:, None, None] < ii[None, :, None]) & (ii[None, :, None] < ii[None, None, :])
    err = np.where(mask & ~np.isnan(err), err, np.inf)
    return ks, err

def triples_within(Vs, kmin, kmax, Rmu, Rtau, x):
    ks, err = err_array(Vs, kmin, kmax, Rmu, Rtau)
    idx = np.argwhere(err <= x)
    out = [(ks[a], ks[b], ks[c], float(err[a, b, c])) for a, b, c in idx]
    best = None
    if np.isfinite(err).any():
        a, b, c = np.unravel_index(np.argmin(err), err.shape); best = (ks[a], ks[b], ks[c], float(err[a, b, c]))
    return out, best

def fetch(node):
    req = urllib.request.Request("https://pdgapi.lbl.gov/summaries/" + node, headers={"User-Agent": "research-client"})
    return json.load(urllib.request.urlopen(req, timeout=30))

# ================= stage pre =================
def stage_pre():
    out = {}
    P = lambda *a: print(*a, flush=True)
    # sanity: E8 count
    c8 = bip_c(8); th = embed(e8.THETA)
    assert order(c8, 40) == 30 and mmul(c8, [[int(a == b) for b in range(D)] for a in range(D)]) == c8
    orb = orbit(c8, th, 120)
    V8 = [None] + Vseq_from_vectors([trunc(w) for w in orb])
    P("E8 count V_k: first nonzero", next(k for k in range(1, 121) if V8[k]), "V_8..", V8[8:12], "V11,V20,V28 =", V8[11], V8[20], V8[28])
    assert (V8[11], V8[20], V8[28]) == (80, 16625, 278208)
    out["V8"] = V8
    # order of H_n
    ords = {n: order(hubless(n)) for n in range(8, 14)}
    P("orders of H_n n=8..13:", ords)
    out["orders_H"] = ords
    # 1a
    pf = {}
    for N in (30, 120):
        for kmin in (1, 8):
            r = pattern_fractions(N, kmin); pf[f"{N}_{kmin}"] = r
            P("1a", r)
    out["1a"] = pf
    # 1d freedom list
    rules = []
    for a in range(0, 16):
        for s in range(2, 17):
            k1 = a + s
            rules.append(("dec", a, s, (k1, k1 + s - 1, k1 + s - 1 + s - 2)))
            rules.append(("inc", a, s, (k1, k1 + s + 1, k1 + s + 1 + s + 2)))
    P("1d freedom: number of candidate rules", len(rules))
    out["1d_rules"] = [(d, a, s, list(t)) for d, a, s, t in rules]
    # 2a enumerations
    fams = {f"n-{c}": (lambda n, c=c: n - c) for c in range(10)}; fams["2n-11"] = lambda n: 2 * n - 11
    cand = []
    for name, f in fams.items():
        for T in (10, 11, 12, 13):
            for a in (0, 1, 2):
                s1 = a + f(T); s2 = s1 + f(T - 1); s3 = s2 + f(T - 2)
                cand.append(("down", name, T, a, (s1, s2, s3)))
        for L in (8, 9, 10, 11):
            for a in (0, 1, 2):
                s1 = a + f(L); s2 = s1 + f(L + 1); s3 = s2 + f(L + 2)
                cand.append(("up", name, L, a, (s1, s2, s3)))
    hits = [c for c in cand if c[4] == (11, 20, 28)]
    part = [c for c in cand if set(c[4]) & {11, 20, 28}]
    P("2a candidates", len(cand), "full hits", len(hits), hits)
    P("2a partial hits (any window equal to 11, 20, 28):", len(part))
    for c in part: P("   ", c)
    P("2a special: ring up from E11, a=1:", [1 + 8, 1 + 8 + 9, 1 + 8 + 9 + 10])
    out["2a"] = dict(n=len(cand), hits=[list(map(str, h)) for h in hits], partial=[[str(x) for x in c] for c in part])
    # 2b sequences
    seqs = {}
    for n in range(8, 14):
        for xn, M in (("c", bip_c(n)), ("H", hubless(n))):
            orbn = orbit(M, th, 60)
            for mn, m in (("proj", proj), ("trunc", trunc)):
                ws = [m(w) for w in orbn]
                seqs[f"{xn}{n}_{mn}"] = [None] + Vseq_from_vectors(ws)
    P("2b number of sequences", len(seqs))
    for name, Vs in seqs.items():
        exact = (Vs[11], Vs[20], Vs[28]) == (80, 16625, 278208)
        P(f"  {name:12s} V8..V12={Vs[8:13]} V11={Vs[11]} V20={Vs[20]} V28={Vs[28]} exact={exact}")
    out["2b"] = seqs
    # 2c returns
    ret = {}
    for n in (8, 10, 11, 12, 13):
        H = hubless(n)
        for label, v0 in (("theta", th), ("alpha5", [0, 0, 0, 0, 1] + [0] * (D - 5))):
            ob = orbit(H, v0, 61)
            rs = [k for k in range(1, 61) if all(x == 0 for x in ob[k][8:])]
            seg = [b - a for a, b in zip([0] + rs, rs)]
            ret[f"H{n}_{label}"] = dict(returns=rs, segments=seg)
            P(f"2c H_{n} orbit of {label}: returns to E8 span at k={rs}; segments {seg}")
    out["2c_returns"] = ret
    # 2c combined paths
    def path(Ms, lens):
        v = th; ws = [v]
        for M, L in zip(Ms, lens):
            for _ in range(L):
                v = mv(M, v); ws.append(v)
        return ws
    paths = {}
    for xn, fn in (("H", hubless), ("r", ring_turn)):
        Mdown = [fn(13), fn(12), fn(11)]
        Mup = [fn(11), fn(12), fn(13)]
        for mn, m in (("proj", proj), ("trunc", trunc)):
            wsd = path(Mdown, (10, 9, 8)); wsu = path(Mup, (8, 9, 10))
            paths[f"down_{xn}_{mn}"] = [None] + Vseq_from_vectors([m(w) for w in wsd])
            paths[f"up_{xn}_{mn}"] = [None] + Vseq_from_vectors([m(w) for w in wsu])
    P("2c combined paths", len(paths))
    for name, Vs in paths.items():
        wins = (11, 20, 28) if name.startswith("down") else (9, 18, 28)
        P(f"  {name:14s} windows {wins}: V = {[Vs[k] for k in wins]}   (V_k for k=8..12: {Vs[8:13]})")
    out["2c_paths"] = paths
    # 3a E8 values
    P("3a E8 V_k at 35,41,46,50,53,55,56:", [V8[k] for k in (35, 41, 46, 50, 53, 55, 56)])
    P("3b V_1..V_10:", V8[1:11])
    # 4: D7 (bip, theta, orbit), exact Fractions
    c = c8
    orbD = orbit(c, th, 30); orbD8 = [trunc(w) for w in orbD]
    u = list(e8.THETA)
    Cu = mv(C8, u)  # form row: <x,u> = Cu . x
    # kernel basis of x -> Cu.x over Q (integers): pick pivot with unit coefficient if any
    piv = next(i for i in range(8) if abs(Cu[i]) == 1)
    K = []
    for i in range(8):
        if i == piv: continue
        col = [0] * 8; col[i] = 1; col[piv] = -Cu[i] * Cu[piv]  # Cu[piv]=+-1 so 1/Cu[piv]=Cu[piv]
        K.append(col)
    Km = sp.Matrix(K).T   # 8x7
    Cs = sp.Matrix(C8)
    gram_perp = (Km.T * Cs * Km).det()
    D7 = {}
    G = sp.zeros(8, 8)
    for k, w in enumerate(orbD8, 1):
        wv = sp.Matrix(w); G += wv * wv.T
        if k >= 7:
            D7[k] = (Km.T * Cs * G * Cs * Km).det() / gram_perp
    P("4 D7 at 11,20,28:", [float(D7[k]) for k in (11, 20, 28)], "(run 1880: 23.5, 2812.5, 37536)")
    assert float(D7[11]) == 23.5 and float(D7[20]) == 2812.5 and float(D7[28]) == 37536
    out["D7"] = {k: str(v) for k, v in D7.items()}
    out["TICK"] = TICK
    # counts frozen
    out["counts"] = dict(n_1d=len(rules), n_2a=len(cand), n_2b=len(seqs), n_2c_paths=len(paths), n_2c_returns=len(ret))
    json.dump(out, open(HERE + "pre.json", "w"), default=str)
    P("COUNTS", out["counts"])

# ================= stage post =================
def stage_post():
    P = lambda *a: print(*a, flush=True)
    pre = json.load(open(HERE + "pre.json"))
    V8 = pre["V8"]
    # PDG
    m = {}
    for key, node in (("e", "S003M"), ("mu", "S004M"), ("tau", "S035M")):
        j = fetch(node); pv = j["pdg_values"][0]
        val = pv["value"] * (1.0 if pv["unit"] == "MeV" else 1.0)
        m[key] = val; P("PDG", node, j["description"], pv["value_text"], pv["unit"], "edition", j.get("edition"))
    Rmu = m["mu"] / m["e"]; Rtau = m["tau"] / m["e"]
    P("guide ratios: mu/e =", Rmu, " tau/e =", Rtau, " tau/mu =", m["tau"] / m["mu"])
    res = dict(masses_MeV=m, Rmu=Rmu, Rtau=Rtau)
    # 1b real
    for N in (30, 120):
        for x in (0.01, 0.02, 0.05):
            tr, best = triples_within(V8, 8, N, Rmu, Rtau, x)
            nd = sum(in_dec(*t[:3]) for t in tr); ne = sum(in_either(*t[:3]) for t in tr)
            P(f"1b E8 N={N} x={x}: triples within = {len(tr)}, in F_dec {nd}, in F_either {ne}; best {best}, best in F_dec {in_dec(*best[:3])}")
            res[f"1b_{N}_{x}"] = dict(n=len(tr), dec=nd, either=ne, best=best, triples=tr[:12])
    # 1c nulls
    def null_stats(gen, ntrial, label):
        agg = {x: dict(any=0, anyDec=0, anyEither=0, bestDec=0, bestEither=0) for x in (0.01, 0.02, 0.05)}
        for _ in range(ntrial):
            Vs = gen()
            ks, err = err_array(Vs, 8, 30, Rmu, Rtau)
            if not np.isfinite(err).any(): continue
            for x in agg:
                idx = np.argwhere(err <= x)
                if len(idx) == 0: continue
                trs = [(ks[a], ks[b], ks[c]) for a, b, c in idx]
                agg[x]["any"] += 1
                agg[x]["anyDec"] += any(in_dec(*t) for t in trs)
                agg[x]["anyEither"] += any(in_either(*t) for t in trs)
                a, b, c = np.unravel_index(np.argmin(err), err.shape); bt = (ks[a], ks[b], ks[c])
                agg[x]["bestDec"] += in_dec(*bt); agg[x]["bestEither"] += in_either(*bt)
        for x, g in agg.items():
            n = g["any"]
            P(f"1c {label} x={x}: P(any triple) = {n/ntrial:.4f}; P(any in F_dec) = {g['anyDec']/ntrial:.5f}; P(any in F_either) = {g['anyEither']/ntrial:.5f}; given any: best in F_dec {g['bestDec']/max(n,1):.3f}, best in F_either {g['bestEither']/max(n,1):.3f}  (n_any={n})")
        return {str(x): g for x, g in agg.items()}
    def gen_poly():
        a = np.random.uniform(-8, 7, 8)
        ks = np.arange(0, 31)
        v = [None] + [float(np.prod(k - a)) for k in range(1, 31)]
        return [x if (x is None or x > 0) else 0 for x in v]
    roots = list(e8.ROOTS)
    def gen_roots():
        ws = random.sample(roots, 30)
        return [None] + Vseq_from_vectors(ws)
    res["1c_poly"] = null_stats(gen_poly, 20000, "N1 smooth degree-8")
    res["1c_roots"] = null_stats(gen_roots, 2000, "N2 random E8 roots")
    # 1d rank
    rules = pre["1d_rules"]
    Vfull = V8
    scored = []
    for d, a, s, t in rules:
        k1, k2, k3 = t
        if k3 > 120: continue
        v1, v2, v3 = Vfull[k1], Vfull[k2], Vfull[k3]
        if not (v1 and v2 and v3) or v1 <= 0: continue
        e = max(abs(v2 / v1 / Rmu - 1), abs(v3 / v1 / Rtau - 1))
        scored.append((e, d, a, s, t))
    scored.sort()
    P("1d: valid rules", len(scored), "best 6:", [(round(e, 5), d, a, s, t) for e, d, a, s, t in scored[:6]])
    rank = next(i for i, x in enumerate(scored) if x[1:4] == ("dec", 1, 10)) + 1
    P("1d: rank of (dec, a=1, s=10):", rank, "; number within 1 per cent:", sum(1 for x in scored if x[0] <= 0.01), "; within 5 per cent:", sum(1 for x in scored if x[0] <= 0.05))
    res["1d"] = dict(valid=len(scored), best=scored[:6], rank=rank)
    # 3c stops at the day: windows <= 30 for each dec (a,s)
    cnt = {}
    for a in range(0, 16):
        for s in range(2, 17):
            w = []; k = a + s; step = s - 1
            while k <= 30 and step >= 1:
                w.append(k); k += step; step -= 1
            cnt[(a, s)] = len(w)
    n3 = [as_ for as_, c in cnt.items() if c == 3]
    P("3c: (a, s) dec-rules with exactly three windows <= 30:", len(n3), "of", len(cnt), "; (1,10) among them:", (1, 10) in n3)
    # 2b best triples
    for name, Vs in pre["2b"].items():
        Vs = [None if x is None else int(x) for x in Vs]
        tr, best = triples_within(Vs, 8, 60, Rmu, Rtau, 0.02)
        e11 = None
        if Vs[11] and Vs[11] > 0: e11 = max(abs(Vs[20] / Vs[11] / Rmu - 1), abs(Vs[28] / Vs[11] / Rtau - 1))
        P(f"2b {name:12s} err at (11,20,28) = {e11 if e11 is None else round(e11,5)}; best triple k<=60 {best and (best[:3], round(best[3],5))}; in F_dec {best and in_dec(*best[:3])}; within 2 per cent: {len(tr)}")
        res["2b_" + name] = dict(err_11_20_28=e11, best=best, n2=len(tr))
    for name, Vs in pre["2c_paths"].items():
        Vs = [None if x is None else int(x) for x in Vs]
        wins = (11, 20, 28) if name.startswith("down") else (9, 18, 28)
        ok = all(Vs[k] and Vs[k] > 0 for k in wins)
        e = max(abs(Vs[wins[1]] / Vs[wins[0]] / Rmu - 1), abs(Vs[wins[2]] / Vs[wins[0]] / Rtau - 1)) if ok else None
        tr, best = triples_within(Vs, 8, 28, Rmu, Rtau, 0.02)
        P(f"2c path {name:14s} err at windows {wins} = {e if e is None else round(e,5)}; best triple k<=28 {best and (best[:3], round(best[3],5))}")
        res["2c_" + name] = dict(err=e, best=best)
    # 3a predictions
    P("3a windows 35,41,46,50,53,55,56:")
    rows = []
    for k in (35, 41, 46, 50, 53, 55, 56):
        v = V8[k]
        m1 = m["e"] * v / V8[11] / 1000.0; m2 = m["tau"] * v / V8[28] / 1000.0
        P(f"   k={k}: V={v} V/V28={v/V8[28]:.4g} V/V11={v/V8[11]:.5g}; m = m_e V/V11 = {m1:.4g} GeV; m = m_tau V/V28 = {m2:.4g} GeV")
        rows.append((k, v, m1, m2))
    res["3a"] = rows
    # 3a check of the three
    P("   check: m_e V20/V11 =", m["e"] * V8[20] / V8[11], "MeV vs mu", m["mu"], "; m_e V28/V11 =", m["e"] * V8[28] / V8[11], "vs tau", m["tau"])
    # 4 tick and D7
    tick = [None] * 8 + [int(x) for x in pre["TICK"]]; tick = tick[:31]
    D7 = {int(k): Fr(v) for k, v in pre["D7"].items()}
    d7 = [None] * 31
    for k in range(7, 31): d7[k] = float(D7[k])
    for nm, Vs, kmin in (("tick W", tick, 8), ("D7", d7, 7), ("E8 V", V8[:31], 8)):
        tr, best = triples_within(Vs, kmin, 30, Rmu, Rtau, 0.05)
        top = sorted(tr, key=lambda t: t[3])[:6]
        P(f"4 {nm}: best triple k<=30 {best and (best[:3], round(best[3],5))}, in F_dec {in_dec(*best[:3])}, in F_either {in_either(*best[:3])}; triples within 5 per cent: {len(tr)}; top: {[(t[:3], round(t[3],4)) for t in top]}")
        r = (Vs[20] / Vs[11], Vs[28] / Vs[20]); P(f"   {nm} ratios at 11,20,28: V20/V11 = {r[0]:.4f}, V28/V20 = {r[1]:.4f} (guides {Rmu:.3f}, {Rtau/Rmu:.3f}); error at (11,20,28) = {max(abs(Vs[20]/Vs[11]/Rmu-1), abs(Vs[28]/Vs[11]/Rtau-1)):.4f}")
        res["4_" + nm] = dict(best=best, n5=len(tr))
    json.dump(res, open(HERE + "results.json", "w"), default=str, indent=1)


# ================= stage supp (ADDED after pre showed V = 0 for every H_n and path sequence; exploratory, counted) =================
def rank_of(ws):
    return sp.Matrix([list(w) for w in ws]).rank()

def stage_supp():
    P = lambda *a: print(*a, flush=True)
    pre = json.load(open(HERE + "pre.json")); post = json.load(open(HERE + "results.json"))
    Rmu, Rtau = post["Rmu"], post["Rtau"]
    th = embed(e8.THETA)
    # (i) ranks
    for n in (8, 9, 10, 13):
        ob = orbit(hubless(n), th, 60)
        P(f"supp rank of E8-image (proj) of the H_{n}-orbit of theta, 60 vectors: {rank_of([proj(w) for w in ob])}; trunc: {rank_of([trunc(w) for w in ob])}")
    for xn, fn in (("H", hubless), ("r", ring_turn)):
        v = th; ws = [v]
        for M, L in zip([fn(13), fn(12), fn(11)], (10, 9, 8)):
            for _ in range(L): v = mv(M, v); ws.append(v)
        P(f"supp rank of combined path ({xn}, down, proj) = {rank_of([proj(w) for w in ws])}, trunc = {rank_of([trunc(w) for w in ws])}")
    # (ii) E9's projected orbit vs the tick's count
    Vc9 = [0] + [int(x) for x in pre["2b"]["c9_proj"][1:]]
    TICK = [int(x) for x in pre["TICK"]]
    P("supp c9_proj V_k equals the tick's count (copied, k=8..30):", Vc9[8:31] == TICK)
    # (iii) other starts for H_n
    starts = {f"alpha{i}": [1 if j == i - 1 else 0 for j in range(D)] for i in range(1, 9)}
    starts["root17"] = embed(e8.ROOTS[17]); starts["theta"] = th
    rows = []
    for n in range(8, 14):
        H = hubless(n)
        for sn, v0 in starts.items():
            ob = orbit(H, v0, 40)
            for mn, m in (("proj", proj), ("trunc", trunc)):
                Vs = [None] + Vseq_from_vectors([m(w) for w in ob])
                nz = next((k for k in range(1, 41) if Vs[k] > 0), None)
                if Vs[11] and Vs[11] > 0 and Vs[20] and Vs[28]:
                    e = max(abs(Vs[20] / Vs[11] / Rmu - 1), abs(Vs[28] / Vs[11] / Rtau - 1))
                else: e = None
                rows.append((n, sn, mn, nz, Vs[11], Vs[20], Vs[28], e))
    P("supp H_n orbits from 10 starts, 2 maps (120 sequences): number with V_11>0:", sum(1 for r in rows if r[4] and r[4] > 0), "; exact (80, 16625, 278208):", [r[:3] for r in rows if (r[4], r[5], r[6]) == (80, 16625, 278208)])
    ok = [r for r in rows if r[7] is not None]
    ok.sort(key=lambda r: r[7])
    P("supp best 6 by error at (11,20,28):", [(r[0], r[1], r[2], r[3], round(r[7], 4)) for r in ok[:6]])
    P("supp first nonzero k for the H orbits (distribution):", sorted(set(r[3] for r in rows), key=lambda x: (x is None, x)))
    json.dump(rows, open(HERE + "supp.json", "w"))

if __name__ == "__main__":
    {"pre": stage_pre, "post": stage_post, "supp": stage_supp}[sys.argv[1]]()

"""Run 1882: the exact facts of runs 1877-1881, one by one.  See lab_notes.md.
Usage: .venv/bin/python sims/run1882/run.py [A|B|all]   (exact; no network; nothing imported from another run)"""
import sys, json, itertools, math, collections, time
sys.dont_write_bytecode = True
import numpy as np
import sympy as sp
from fractions import Fraction as Fr

D = "<local-path>"
PART = sys.argv[1] if len(sys.argv) > 1 else "all"
OUTF = open(D + "out.txt", "w" if PART == "all" else "a")
def say(*a):
    s = " ".join(str(x) for x in a); print(s, flush=True); OUTF.write(s + "\n"); OUTF.flush()
RES = {}
T0 = time.time()

# ---------------------------------------------------------------- exact linear algebra
def bareiss(M):
    n = len(M); A = [[int(x) for x in r] for r in M]; sign = 1; prev = 1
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
def eye(n): return np.eye(n, dtype=np.int64)
def mm(*Ms):
    out = Ms[0]
    for M in Ms[1:]: out = out @ M
    return out
def edges(n): return [(1, 3), (3, 4), (4, 2), (4, 5)] + [(i, i + 1) for i in range(5, n)]
def cartan(n):
    C = 2 * eye(n)
    for a, b in edges(n): C[a - 1, b - 1] = C[b - 1, a - 1] = -1
    return C
def refl_simple(C, i):
    n = len(C); M = eye(n); M[i - 1, :] -= C[i - 1, :]; return M
def word(C, order):       # first listed applied first
    M = eye(len(C))
    for k in order: M = refl_simple(C, k) @ M
    return M
def order_of(M, cap=400):
    P = M.copy(); I = eye(len(M))
    for k in range(1, cap + 1):
        if (P == I).all(): return k
        P = M @ P
    return None
def rank(vs): return sp.Matrix([list(map(int, v)) for v in vs]).rank()

C8 = cartan(8); I8 = eye(8)
THETA = np.array((2, 3, 4, 6, 5, 4, 3, 2), dtype=np.int64)
def ip(u, v): return int(np.asarray(u) @ C8 @ np.asarray(v))
def s_root(r): r = np.asarray(r, dtype=np.int64); return I8 - np.outer(r, C8 @ r)
assert ip(THETA, THETA) == 2 and (C8 @ THETA == np.array([0, 0, 0, 0, 0, 0, 0, 1])).all()

# roots
roots = set(); fr = [tuple(int(x) for x in I8[i]) for i in range(8)]
roots.update(fr)
while fr:
    new = []
    for r in fr:
        for i in range(1, 9):
            t = tuple(int(x) for x in refl_simple(C8, i) @ np.array(r))
            if t not in roots: roots.add(t); new.append(t)
    fr = new
ROOTS = sorted(roots); assert len(ROOTS) == 240
for r in list(ROOTS):
    pass
OUT8 = [4, 2, 3, 5, 1, 6, 7, 8]
C_OUT = word(C8, OUT8)
W = s_root(THETA) @ C_OUT
H0 = word(C8, [2, 3, 5, 1, 6, 7, 8])     # hub-less (node 4 left out), as in the project's lib

def Gram_seq(vecs, kmax):          # S_k = det(C sum_{j<k} v_j v_j^T), k = 1..kmax, v_j = vecs[j % len]
    G = [[0] * 8 for _ in range(8)]; out = []
    L = len(vecs)
    for k in range(kmax):
        v = [int(x) for x in vecs[k % L]]
        for i in range(8):
            if v[i]:
                for j in range(8): G[i][j] += v[i] * v[j]
        CG = (C8 @ np.array(G, dtype=object)).tolist()
        out.append(bareiss(CG))
    return out
def Gmat(vecs, k):
    G = np.zeros((8, 8), dtype=object)
    for j in range(k):
        v = np.array([int(x) for x in vecs[j % len(vecs)]], dtype=object); G += np.outer(v, v)
    return G
def orbit(M, v, K):
    o = [np.array(v, dtype=np.int64)]
    for _ in range(K - 1): o.append(M @ o[-1])
    return o
def rings_of(M):
    seen = set(); rings = []
    for r in ROOTS:
        if r in seen: continue
        ring = [r]; x = np.array(r)
        while True:
            x = M @ x; t = tuple(int(a) for a in x)
            if t == r: break
            ring.append(t)
        seen.update(ring); rings.append(ring)
    return rings

def partA():
    say("=" * 70); say("PART A: the tick's own count"); say("=" * 70)
    say("W = s_theta c_out: order", order_of(W), "; det", round(np.linalg.det(W)), "; trace", int(np.trace(W)))
    RW = rings_of(W); say("rings of W on the 240 roots (lengths):", sorted(collections.Counter(len(r) for r in RW).items()))
    rings30 = [r for r in RW if len(r) == 30]
    spans = [rank(r) for r in rings30]; say("the rings of thirty: ranks", spans)
    r1 = rings30[0]; r2 = next(r for r in rings30 if r != r1 and set(r) != set(r1))
    neg1 = {tuple(-x for x in r) for r in r1}
    say("second ring of thirty is the negative of the first:", set(r2) == neg1, "; the two rings are disjoint:", not (set(r1) & set(r2)))
    # fixed vector b
    ns = sp.Matrix((W - I8).tolist()).nullspace(); assert len(ns) == 1
    b = ns[0]; den = sp.ilcm(*[x.q for x in b]); b = [int(x * den) for x in b]; g = math.gcd(*b); b = [x // g for x in b]
    if b[0] < 0: b = [-x for x in b]
    nb = ip(b, b); say("fixed vector b of W (primitive, simple-root coordinates):", b, "norm <b,b> =", nb)
    RES["b"] = b; RES["b_norm"] = nb
    W15 = np.linalg.matrix_power(W, 15); say("W^15 = a reflection? rank(I - W^15) =", rank((I8 - W15).tolist()), "; trace", int(np.trace(W15)))
    gam = sp.Matrix((I8 - W15).tolist()).columnspace()[0]; den = sp.ilcm(*[x.q for x in gam]); gam = [int(x * den) for x in gam]
    gg = math.gcd(*gam); gam = [x // gg for x in gam]
    say("  the root of that reflection gamma =", gam, "norm", ip(gam, gam))
    # eigenvalues of W: charpoly factors
    x = sp.symbols('x'); cp = sp.Matrix(W.tolist()).charpoly(x).as_expr()
    say("char poly of W:", sp.factor(cp))
    cpc = sp.Matrix(C_OUT.tolist()).charpoly(x).as_expr(); say("char poly of c_out:", sp.factor(cpc))

    # ---- (3) start independence
    r0 = r1[0]; K = 62
    S = Gram_seq(r1, K)               # S[k-1]
    Sd = {k: S[k - 1] for k in range(1, K + 1)}
    say("S_k, k = 8..60 (ring of thirty of W from its first root):")
    say("  ", [Sd[k] for k in range(8, 61)])
    known = [1, 20, 144, 364, 833, 1680, 3312, 6480, 10593, 17250, 27508, 42688, 65536, 95040, 137396, 198414, 282625, 397100, 547200, 753984, 1036800, 1425600, 1944000]
    say("matches the count of run 1878 (k = 8..30, copied from its notes as a check target):", [Sd[k] for k in range(8, 31)] == known)
    say("S_11, S_20, S_28, S_30 =", Sd[11], Sd[20], Sd[28], Sd[30])
    # other starts / orders / turns
    tests = {}
    for name, ring in (("start = ring[7]", r1[7:] + r1[:7]), ("second ring (negative)", r2),
                       ("second ring start 11", r2[11:] + r2[:11]), ("W^-1 order", [r1[0]] + r1[1:][::-1])):
        tests[name] = (Gram_seq(ring, 40) == S[:40])
    # hub-less turn H0: its rings of thirty
    RH = rings_of(H0); h30 = [r for r in RH if len(r) == 30]
    say("hub-less H0: order", order_of(H0), "; rings of thirty:", len(h30), "ranks", [rank(r) for r in h30], "; mixed (neither contains theta-type?)")
    for i, ring in enumerate(h30): tests[f"H0 ring {i}"] = (Gram_seq(ring, 40) == S[:40])
    RHi = rings_of(np.round(np.linalg.inv(H0)).astype(np.int64)); hi30 = [r for r in RHi if len(r) == 30]
    for i, ring in enumerate(hi30): tests[f"H0^-1 ring {i}"] = (Gram_seq(ring, 40) == S[:40])
    say("start-independence tests (sequence equal to S_k for k <= 40):", tests)
    # conjugacy of W and H0
    cpH = sp.factor(sp.Matrix(H0.tolist()).charpoly(x).as_expr()); say("char poly of H0:", cpH)
    say("char poly of H0 equals that of W:", sp.expand(sp.Matrix(H0.tolist()).charpoly(x).as_expr() - cp) == 0)
    # H0 = g W g^-1 with g in W(E8)?  search an element g of the Weyl group with g W = H0 g (random words, then BFS over the 696729600 is too big): solve linear system g W = H0 g for g and test orthogonality
    RES["tests_start"] = tests

    # ---- factor S_k
    say("\nfactorisation of S_k:")
    fac = {}
    for k in range(8, 61):
        f = sp.factorint(Sd[k]); fac[k] = f
        say(f"  S_{k} = {Sd[k]} = " + " * ".join(f"{p}^{e}" if e > 1 else str(p) for p, e in sorted(f.items())))
    pure = [(k, f) for k, f in fac.items() if len(f) == 1]
    say("S_k a pure prime power (k = 8..60):", [(k, f) for k, f in pure], "; S_8 = 1 is trivial")
    RES["S"] = {k: Sd[k] for k in range(1, 61)}

    # ---- class polynomials
    say("\nclass polynomials: S_{30n+r} for r = 0..29 (exact interpolation n = 0..8, check n = 9..), sides")
    KK = 30 * 12 + 30
    SL = Gram_seq(r1, KK); SL = {k: SL[k - 1] for k in range(1, KK + 1)}; SL[0] = 0
    nn = sp.symbols('n'); polys = {}
    for r in range(30):
        pts = [(n, SL[30 * n + r]) for n in range(9)]
        P = sp.expand(sp.interpolate(pts, nn)); ok = all(P.subs(nn, n) == SL[30 * n + r] for n in range(9, 13))
        polys[r] = P; fl = sp.factor_list(P)
        sides = []
        for fct, m in fl[1]:
            if sp.degree(fct, nn) == 1:
                a, bb = sp.Poly(fct, nn).all_coeffs(); sides += [(sp.Rational(bb, a), m)]   # factor a(n + bb/a)
        lead = sp.Poly(P, nn).all_coeffs()[0]
        deg = sp.degree(P, nn)
        isplit = all(sp.degree(f_, nn) == 1 for f_, _ in fl[1])
        say(f"  r = {r:2d}: deg {deg}, lead {lead}, check {ok}, split {isplit}; P(0) = {P.subs(nn,0)}; factors: " + " ".join(f"[{f_}]^{m}" for f_, m in fl[1]) + f" const {fl[0]}")
        polys[r] = (P, fl, isplit)
    RES["class_split"] = {r: bool(polys[r][2]) for r in range(30)}
    # mirror law: S_{k+15}? and period
    say("lead coefficient S_30 = det(C A) =", SL[30], "=", sp.factorint(SL[30]))
    # sides as multisets for the split classes, in the form prod (n + lambda)
    say("\nsides lambda (P_r(n) = 1944000 prod (n + lambda)) for split classes; k = 20 is r = 20, n = 0:")
    for r in range(30):
        P, fl, isp = polys[r]
        if isp:
            lam = []
            for f_, m in fl[1]:
                a, bb = sp.Poly(f_, nn).all_coeffs(); lam += [sp.Rational(bb, a)] * m
            lam.sort(); say(f"  r={r:2d}: {[str(l) for l in lam]}   const*prod a: {fl[0]}")
            RES.setdefault("sides", {})[r] = [str(l) for l in lam]
    # k=20 specifically
    P20 = polys[20][0]; say("class of k = 20: P(n) =", sp.factor(P20), "; P(0) =", P20.subs(nn, 0), "= 2^16:", P20.subs(nn, 0) == 2 ** 16)
    # which k in 8..60 are 2-power pure, which have all prime factors small
    # period test
    say("\nperiod test: is S_{pn+r} a polynomial of degree <= 8 in n for every r (p a divisor of 30)?  (n = 0..8 interpolate; check on the rest up to k = 360)")
    for p in (1, 2, 3, 5, 6, 10, 15, 30):
        okall = True
        for r in range(p):
            pts = [(n, SL[p * n + r]) for n in range(9)]; P = sp.interpolate(pts, nn)
            for n in range(9, (360 - r) // p + 1):
                if P.subs(nn, n) != SL[p * n + r]: okall = False; break
            if not okall: break
        say(f"  p = {p:2d}: polynomial on every class: {okall}")
    return dict(r1=r1, r2=r2, S=SL, b=b, polys=polys)

def partA2(info):
    r1, r2, SL, b = info["r1"], info["r2"], info["S"], info["b"]
    say("\n--- A(2): the 8 x 8 minors of the first k vectors of the ring ---")
    R = np.array(r1, dtype=np.float64)
    for k in (11, 20, 28, 30):
        t0 = time.time(); cnt = collections.Counter(); sq = collections.Counter()
        it = itertools.combinations(range(k), 8)
        while True:
            chunk = list(itertools.islice(it, 400000))
            if not chunk: break
            idx = np.array(chunk, dtype=np.int16)
            d = np.linalg.det(R[idx]); di = np.rint(d)
            assert np.max(np.abs(d - di)) < 1e-6
            vals, cs = np.unique(np.abs(di).astype(int), return_counts=True)
            for v, c in zip(vals, cs): cnt[int(v)] += int(c)
        tot = sum(cnt.values()); ssq = sum(v * v * c for v, c in cnt.items())
        say(f"  k = {k}: {tot} minors; |minor| counts {dict(sorted(cnt.items()))}; sum of squares {ssq} (S_k = {SL[k]}: {ssq == SL[k]}); contribution by |m|: " + str({v: v * v * c for v, c in sorted(cnt.items())}) + f"  [{time.time()-t0:.0f}s]")
        RES.setdefault("minors", {})[k] = dict(counts=dict(cnt), ssq=ssq)
    say("--- A(4): union of the two rings, and the ring with b ---")
    # time-major union
    uni = []
    for t in range(30): uni += [r1[t], r2[t]]
    SU = Gram_seq(uni, 60)
    say("  union (r1[t], r2[t] interleaved), m = 2k vectors: S^U_{2k} / S_k =", sorted(set(Fr(SU[2 * k - 1], SL[k]) for k in range(8, 31))))
    r2a = [tuple(-x for x in v) for v in r1]; uni_a = []
    for t in range(30): uni_a += [r1[t], r2a[t]]
    SUa = Gram_seq(uni_a, 60)
    say("  union aligned (r1[t], -r1[t]): S^U_{2k} / S_k =", sorted(set(Fr(SUa[2 * k - 1], SL[k]) for k in range(8, 31))), "(G doubles: 2^8)")
    say("  S'_{30n}/S_{30n} = 1 + 30/n (b^T G_{30n}^-1 b = <b,b>/eigenvalue 1 = 30/n): n = 1, 2:", "31 =", 1 + 30, "; k = 60:", next(str(f) for k, d2, f in [(60, 0, Fr(0))]) if False else "see table")
    uni2 = r1 + r2; SU2 = Gram_seq(uni2, 60)
    say("  union ring 1 then ring 2: first nonzero m =", next(m for m in range(1, 61) if SU2[m - 1]), "; S^U_60 =", SU2[59], " 2^8 S_30 =", 256 * SL[30], " S^U_30 = S_30:", SU2[29] == SL[30])
    # ring + b
    Sb = []
    for k in range(8, 61):
        G = Gmat(r1, k); bb = np.array(b, dtype=object); G2 = G + np.outer(bb, bb)
        d1 = bareiss((C8 @ G).tolist()); d2 = bareiss((C8 @ G2).tolist()); Sb.append((k, d2, Fr(d2, d1)))
    say("  ring plus b (once): S'_k and S'_k/S_k = 1 + b^T G_k^-1 b:")
    say("   ", [(k, str(f)) for k, d2, f in Sb[:12]], "...")
    say("   k = 30:", next((d2, str(f)) for k, d2, f in Sb if k == 30), "; k = 20:", next((d2, str(f)) for k, d2, f in Sb if k == 20))
    G30 = Gmat(r1, 30); bb = np.array(b, dtype=object)
    # is b an eigenvector of C G_30 ?
    M30 = sp.Matrix((C8 @ G30).tolist()); vb = sp.Matrix(b)
    say("  C G_30 b = lambda b ?", [sp.Rational((M30 * vb)[i], vb[i]) if vb[i] != 0 else None for i in range(8)])
    x = sp.symbols('x'); say("  char poly of C G_30 (ring of W):", sp.factor(M30.charpoly(x).as_expr()))
    RES["S_with_b"] = {k: str(f) for k, d2, f in Sb}
    say("--- A(3'): why the sequence is what it is: the eigenvalues of C G_30 and the leverage ---")
    Wx = sp.Matrix(W.tolist()); xs = sp.symbols('x')
    facs = [xs - 1, xs + 1, xs ** 2 + xs + 1, xs ** 4 + xs ** 3 + xs ** 2 + xs + 1]
    rho = sp.Matrix(r1[0]); Cx = sp.Matrix(C8.tolist()); tot = 0; shares = {}
    for f in facs:
        q = sp.prod([g for g in facs if g != f]); inv_ = sp.invert(q, f, xs); h = sp.rem(sp.expand(inv_ * q), sp.prod(facs), xs)
        P = sp.zeros(8, 8)
        for i, cf in enumerate(reversed(sp.Poly(h, xs).all_coeffs())): P += cf * Wx ** i
        dim = int(P.rank()); sh = (rho.T * Cx * P * rho)[0] / (rho.T * Cx * rho)[0]
        shares[str(f)] = (dim, sh); tot += sh
        say(f"  isotypic component of W for factor {f}: dim {dim}, share of the squared length of a ring root p = {sh}, eigenvalue of G C there 30 p<rho,rho>/dim = {30 * sh * 2 / dim}")
    say("  shares add to", tot, "; product of eigenvalues = S_30:", sp.prod([(30 * sh * 2 / dim) ** dim for dim, sh in shares.values()]), "=", SL[30])
    say("  <theta, b> =", ip(THETA, b), "(constant along the ring since b is fixed): eigenvalue on b's line = <rho,b>^2 =", ip(r1[0], b) ** 2)
    G30 = Gmat(r1, 30); Gq = sp.Matrix(G30.tolist()); Ginv = Gq.inv()
    Hs = [(sp.Matrix(r1[0]).T * Ginv * sp.Matrix(r1[m % 30]))[0] for m in range(30)]
    say("  H(m) = rho_0^T G_30^-1 rho_m, m = 0..29:", [str(h_) for h_ in Hs])
    say("  leverage H(0) = 8/30:", Hs[0] == sp.Rational(8, 30), "; S_{30n+-1} = S_30n (1 +- 8/(30n)) checked at n = 1..3:", all(SL[30 * n - 1] * 30 * n == SL[30 * n] * (30 * n - 8) and SL[30 * n + 1] * 30 * n == SL[30 * n] * (30 * n + 8) for n in (1, 2, 3)))
    # the sides are eigenvalues of the r x r Toeplitz-like matrix (rho_i^T G^-1 rho_j) (the ring is not antiperiodic, so no Toeplitz in i - j: use the actual vectors)
    xl = sp.symbols('xl')
    for r in (1, 2, 3, 4, 5, 6, 12, 18, 25, 28):
        M = sp.Matrix(r, r, lambda i, j: (sp.Matrix(r1[i]).T * Ginv * sp.Matrix(r1[j]))[0])
        fl = sp.factor_list(sp.Poly(M.charpoly(xl).as_expr(), xl))[1]
        say(f"  class r = {r}: nonzero part of the characteristic polynomial of (rho_i^T G^-1 rho_j)_(i,j<r): {[str(f_) for f_, _ in fl]}")


def partA5(info):
    SL = info["S"]
    say("\n--- A(5): relation with the Coxeter count V_k ---")
    # V_k: orbit of theta under c_out (and the bipartite one for a check)
    orb = orbit(C_OUT, THETA, 30)
    VL = Gram_seq([tuple(int(x) for x in v) for v in orb], 400); VL = {k: VL[k - 1] for k in range(1, 401)}
    Fset = [i for i in (1, 2, 3, 4, 5, 6, 7, 8) if i in (2, 3, 5, 7)]; Gset = [i for i in range(1, 9) if i not in Fset]
    CB = word(C8, Gset) @ word(C8, Fset); orb2 = orbit(CB, THETA, 30)
    VB = Gram_seq([tuple(int(x) for x in v) for v in orb2], 60)
    say("  V_k (outward c) = V_k (bipartite) for k <= 60:", all(VL[k] == VB[k - 1] for k in range(1, 61)), "; V_11, V_20, V_28, V_30 =", VL[11], VL[20], VL[28], VL[30])
    say("  k : S_k / V_k  (reduced) | factorisation of numerator and denominator")
    rows = []
    for k in range(8, 61):
        fr_ = Fr(SL[k], VL[k]); rows.append((k, fr_))
        say(f"  {k:2d}: {fr_.numerator}/{fr_.denominator} = " + str(sp.factorint(fr_.numerator)) + " / " + str(sp.factorint(fr_.denominator)))
    say("  distinct values of S_k/V_k at k = 30, 60:", [str(Fr(SL[30], VL[30])), str(Fr(SL[60], VL[60]))])
    say("  differences S_k - V_k (k = 8..20):", [SL[k] - VL[k] for k in range(8, 21)])
    # spectra of C G_30 for both
    G30S = Gmat(info["r1"], 30); G30V = Gmat([tuple(int(x) for x in v) for v in orb], 30)
    x = sp.symbols('x')
    say("  C G_30 (S, ring of W): charpoly", sp.factor(sp.Matrix((C8 @ G30S).tolist()).charpoly(x).as_expr()))
    say("  C G_30 (V, orbit of theta under c): charpoly", sp.factor(sp.Matrix((C8 @ G30V).tolist()).charpoly(x).as_expr()))
    RES["S_over_V"] = {k: str(f) for k, f in rows}
    return VL

def partB1(info):
    say("\n" + "=" * 70); say("PART B1: the stack's turn carried to E8"); say("=" * 70)
    C9 = cartan(9); delta = np.array([2, 3, 4, 6, 5, 4, 3, 2, 1])
    say("E9 = affine E8: Cartan singular; null vector delta = (theta, 1):", (C9 @ delta == 0).all())
    T9 = word(C9, OUT8 + [9])
    say("T9 = s_9 s_8 s_7 s_6 s_1 s_5 s_3 s_2 s_4 (4 applied first, alpha_0 = node 9 last)  [exact 9 x 9 integer matrix]:")
    for row in T9.tolist(): say("   ", row)
    say("T9 fixes delta:", (T9 @ delta == delta).all(), "; order of T9 (None = infinite up to 400):", order_of(T9, 400))
    Pi = np.hstack([I8, -THETA.reshape(8, 1)])      # alpha_i -> alpha_i, alpha_0 = delta - theta -> -theta
    say("quotient map Pi (E9 root lattice -> E8, delta -> 0): Pi delta = 0:", (Pi @ delta == 0).all())
    say("Pi T9 = W Pi   (W = s_theta c_out):", (Pi @ T9 == W @ Pi).all())
    say("W (8 x 8):")
    for row in W.tolist(): say("   ", row)
    # linear part directly: s_9 acts mod delta as s_theta
    s9 = refl_simple(C9, 9); say("Pi s_9 = s_theta Pi:", (Pi @ s9 == s_root(THETA) @ Pi).all(), "; Pi s_i = s_i Pi for i <= 8:", all((Pi @ refl_simple(C9, i) == refl_simple(C8, i) @ Pi).all() for i in range(1, 9)))
    # bipartite affine Coxeter element
    Fs = [2, 3, 5, 7, 9]; Gs = [1, 4, 6, 8]
    TB = word(C9, Gs) @ word(C9, Fs)
    E = np.vstack([I8, np.zeros((1, 8), dtype=np.int64)])
    Lb = Pi @ TB @ E
    say("bipartite affine Coxeter element TB (F = {2,3,5,7,9} first, then G = {1,4,6,8}): Pi TB = L Pi with L =", (Pi @ TB == Lb @ Pi).all(), "; order of L:", order_of(Lb), "; det", round(np.linalg.det(Lb)))
    x = sp.symbols('x')
    say("  char poly of L equals that of W:", sp.expand(sp.Matrix(Lb.tolist()).charpoly(x).as_expr() - sp.Matrix(W.tolist()).charpoly(x).as_expr()) == 0)
    ringL = [tuple(int(t) for t in v) for v in orbit(Lb, THETA, 30)]
    say("  orbit of theta under L: length (returns at 30):", len(set(ringL)), "; rank", rank(ringL), "; counts equal S_k (k <= 40):", Gram_seq(ringL, 40) == [info["S"][k] for k in range(1, 41)])
    ringW = [tuple(int(t) for t in v) for v in orbit(W, THETA, 30)]
    say("  orbit of theta under W itself (outward order): distinct", len(set(ringW)), "; rank", rank(ringW), "; counts equal S_k (k <= 40):", Gram_seq(ringW, 40) == [info["S"][k] for k in range(1, 41)])
    # conjugator: find the Q-type start in L's ring structure: L is conjugate to W in the full orthogonal group? test: exists g in W(E8) with L g = g W : solve the linear system g W - L g = 0 for g (8x8 rational), see dimension and whether an integer isometry exists
    gs = sp.symbols('g0:64'); Gm = sp.Matrix(8, 8, gs)
    eqs = list(Gm * sp.Matrix(W.tolist()) - sp.Matrix(Lb.tolist()) * Gm)
    sol = sp.linsolve(eqs, gs); sol = list(sol)[0]
    free = set().union(*[s.free_symbols for s in sol]); say("  intertwiners g with g W = L g: solution space dimension", len(free))
    RES["B1"] = dict(Pi_T9_eq_W_Pi=bool((Pi @ T9 == W @ Pi).all()))

def partB2(info):
    say("\n" + "=" * 70); say("PART B2: the factor on the count when a bit is added as a link part"); say("=" * 70)
    ring = info["r1"]; orb = [tuple(int(x) for x in v) for v in orbit(C_OUT, THETA, 30)]   # the Coxeter orbit of theta (the count of runs 1873-1880)
    gam = (1, 2, 2, 3, 2, 2, 1, 1); a4 = tuple(int(x) for x in I8[3]); b = tuple(info["b"])
    vs = {"theta": tuple(int(x) for x in THETA), "gamma": gam, "alpha_4": a4, "b": b}
    for nm, v in vs.items(): say(f"  closing vector {nm}: {v} norm <v,v> = {ip(v, v)}")
    nus = [Fr(-7, 8), Fr(-1), Fr(-2), Fr(1, 2), Fr(0), Fr(3)]
    x = sp.symbols('x'); bad = 0; n = 0
    def pdet(vecs, k, v, nu):
        # 9-vectors (rho_j, <rho_j, v>), form diag(C, nu); S9 = sum w w^T; pseudo-determinant = e_8 of Gm S9 (sum of principal 8-minors of the product), via charpoly coefficient of x^1
        Gm = sp.zeros(9, 9)
        for i in range(8):
            for j in range(8): Gm[i, j] = int(C8[i, j])
        Gm[8, 8] = sp.Rational(nu.numerator, nu.denominator)
        S9 = sp.zeros(9, 9)
        for j in range(k):
            w = sp.Matrix(list(vecs[j % len(vecs)]) + [ip(vecs[j % len(vecs)], v)]); S9 += w * w.T
        cpoly = sp.Poly((Gm * S9).charpoly(x).as_expr(), x)
        co = cpoly.all_coeffs()      # degree 9 ... 0
        return co[-2]   # coefficient of x^1 = (+1) e_8
    rows = []
    for nm, v in vs.items():
        for nu in nus:
            for k in (11, 20):
                Vk = bareiss((C8 @ Gmat(orb, k)).tolist())
                pd = pdet(orb, k, v, nu)
                predicted = (1 + sp.Rational(nu.numerator, nu.denominator) * ip(v, v))
                ratio = sp.nsimplify(pd) / Vk
                n += 1; ok = (ratio == predicted)
                if not ok: bad += 1
                rows.append((nm, str(nu), k, str(ratio), str(predicted), bool(ok)))
    say(f"  {n} cases (4 closing vectors x 6 norms x k = 11, 20): factor pdet/V equals 1 + <v,v><u,u> in all but {bad}")
    for r_ in rows[:8]: say("    ", r_)
    say("   (theta, u = N_8/8: <u,u> = -7/8, <theta,theta> = 2: 1 + 2(-7/8) = -3/4)")
    say("   null u (norm 0): factor 1 exactly: the null link adds nothing; time-like u of norm -1/2 would give 0 for <v,v> = 2 (degenerate)")
    RES["B2"] = dict(cases=n, bad=bad)
    # the same with the tick's ring and the bit g_j = <r_j, theta>
    S9ring = [pdet(ring, k, vs["theta"], Fr(-7, 8)) / bareiss((C8 @ Gmat(ring, k)).tolist()) for k in (11, 20)]
    say("  the tick's ring with the same bit: factor", [str(sp.nsimplify(t)) for t in S9ring])

def e_n_hubless(n): return word(cartan(n), [3, 1, 2] + list(range(5, n + 1)))
def partB3():
    say("\n" + "=" * 70); say("PART B3: the first return of theta to E8 under the hub-less turn H_n"); say("=" * 70)
    out = {}
    for n in range(8, 22):
        Cn = cartan(n); H = word(Cn, [3, 1, 2] + list(range(5, n + 1)))
        th = np.zeros(n, dtype=np.int64); th[:8] = THETA
        o = [th]
        for _ in range(100): o.append(H @ o[-1])
        rets = [t for t in range(1, 101) if all(x == 0 for x in o[t][8:])]
        N = n - 3
        # the chain coordinates 5..n and the constant c_4
        c4 = {int(v[3]) for v in o}
        back = [t for t in range(1, 101) if (o[t][4:] == o[0][4:]).all()]
        back_all = [t for t in range(1, 101) if (o[t] == o[0]).all()]
        say(f"  n = {n:2d}: order of H = {order_of(H)}; c_4 values along the orbit {c4}; returns to the span of E8 (coordinates 9..n zero) at t = {rets[:4]}; coordinates 5..n back to their start at t = {back[:3]}; whole vector back at t = {back_all[:2]}; n - 3 = {N}")
        out[n] = dict(first_return=rets[0] if rets else None, coords5n_back=back[:2])
    RES["B3"] = out
    # the sum 1 + h + ... + h^(N-1) = 0 on the root space of A_{N-1}: no eigenvalue 1: det(1 - h) = N
    for N in (5, 6, 7, 8, 10):
        m = N - 1; Ca = 2 * eye(m)
        for i in range(m - 1): Ca[i, i + 1] = Ca[i + 1, i] = -1
        h = word(Ca, list(range(1, m + 1)))
        S = sum(np.linalg.matrix_power(h, j) for j in range(N))
        say(f"  A_{m} Coxeter h: order {order_of(h)}; det(1 - h) = {round(np.linalg.det(eye(m) - h))} (= {N}); 1 + h + ... + h^{N-1} = 0: {(S == 0).all()}")

def partB4():
    say("\n" + "=" * 70); say("PART B4: the golden ratio on a ring of five"); say("=" * 70)
    P = sp.zeros(5, 5)
    for i in range(5): P[i, (i + 1) % 5] = 1
    Lpent = 2 * sp.eye(5) - P ** 2 - (P ** 2).T
    ev = Lpent.eigenvals(); say("  L_pent = 2 - P^2 - P^-2 eigenvalues:", {sp.simplify(k): v for k, v in ev.items()})
    e_hi = (5 + sp.sqrt(5)) / 2; e_lo = (5 - sp.sqrt(5)) / 2
    say("  ratio of the two non-zero eigenvalues (5 + sqrt5)/(5 - sqrt5) = ", sp.simplify(e_hi / e_lo), "= phi^2:", sp.simplify(e_hi / e_lo - ((1 + sp.sqrt(5)) / 2) ** 2) == 0)
    K = P - P.T; evK = [sp.simplify(sp.im(sp.N(v, 30))) for v in K.eigenvals()]
    say("  K = P - P^-1 (skew circulant): eigenvalues 2i sin(2 pi k/5): |.| = 2 sin 72 = 1.902, 2 sin 36 = 1.176; ratio sin72/sin36 =", sp.nsimplify(sp.sin(2 * sp.pi / 5) / sp.sin(sp.pi / 5)), "=", sp.N(sp.sin(2 * sp.pi / 5) / sp.sin(sp.pi / 5)), " phi =", sp.N((1 + sp.sqrt(5)) / 2))
    say("  K^2 = -(...)^2 has the ratio phi^2 = the Laplacian's; so L_pent ~ -K^2/... : check -(P^2 + P^-2 - 2)?  K^2 = P^2 + P^-2 - 2 =", (K ** 2 - (P ** 2 + (P ** 2).T - 2 * sp.eye(5))).is_zero_matrix, "so L_pent = -K^2 exactly")
    say("  general skew circulant K = b(P - P^-1) + c(P^2 - P^-2): ratio |lambda_1|/|lambda_2| = |b s1 + c s2|/|b s2 - c s1| (s1 = sin 72, s2 = sin 36):")
    s1 = sp.sin(2 * sp.pi / 5); s2 = sp.sin(sp.pi / 5)
    for (bq, cq) in ((1, 0), (0, 1), (1, 1), (1, -1), (2, 1), (1, 2)):
        r = sp.N(abs(bq * s1 + cq * s2) / abs(bq * s2 - cq * s1))
        say(f"     (b, c) = ({bq}, {cq}): ratio {r}  golden (phi or 1/phi): {abs(r - 1.6180339887) < 1e-9 or abs(r - 0.6180339887) < 1e-9}")
    # the quartic of the Lean header
    l = sp.symbols('l', positive=True); sol = sp.solve(50000 * l ** 4 - 500 * l ** 2 + 1, l)
    sol = sorted(sol, key=lambda t: float(t)); say("  50000 l^4 - 500 l^2 + 1 = 0: positive roots", [sp.N(t, 8) for t in sol], "; l2/l1 =", sp.N(sol[1] / sol[0], 12), "; phi =", sp.N((1 + sp.sqrt(5)) / 2, 12))

def ramanujan(N, m):
    return sum(sp.mobius(N // d) * d for d in sp.divisors(sp.gcd(m, N))) if True else 0

def partB6():
    say("\n" + "=" * 70); say("PART B6: Toeplitz matrices of Ramanujan sums c_N(i - j): which sizes r give whole eigenvalues"); say("=" * 70)
    x = sp.symbols('x')
    def c(N, m): return int(sum(sp.mobius(N // d) * d for d in sp.divisors(math.gcd(abs(m), N))) if m != 0 else sp.totient(N))
    say("  c_30(m), m = 0..29:", [c(30, m) for m in range(30)])
    say("  c_30(m + 15) = -c_30(m):", all(c(30, m + 15) == -c(30, m) for m in range(30)))
    out = {}
    for N in (6, 10, 12, 30, 42, 60):
        phi = int(sp.totient(N)); res = {}
        top = N // 2 if N % 2 == 0 else N
        for r in range(1, top + 1):
            T = sp.Matrix(r, r, lambda i, j: c(N, i - j))
            cp = sp.Poly(T.charpoly(x).as_expr(), x)
            fl = sp.factor_list(cp)[1]
            split = all(sp.degree(f, x) == 1 for f, _ in fl)
            maxdeg = max(sp.degree(f, x) for f, _ in fl)
            res[r] = (split, maxdeg, [str(f) for f, _ in fl] if not split else None)
        out[N] = res
        say(f"  N = {N:2d} (phi = {phi}, lines N/2 = {N // 2}): sizes r that split: {[r for r in res if res[r][0]]}; not split (r: largest irreducible degree): {[(r, res[r][1]) for r in res if not res[r][0]]}")
    RES["B6"] = {N: {r: (v[0], v[1]) for r, v in d.items()} for N, d in out.items()}
    # mirror law
    N = 30
    say("  mirror r <-> 15 - r (N = 30): split pattern symmetric:", all(out[30][r][0] == out[30][15 - r][0] for r in range(1, 15)))
    # the eigenvalues for N=30 split classes
    say("  N = 30 eigenvalues of T_r (r = 1..5) :")
    for r in range(1, 6):
        T = sp.Matrix(r, r, lambda i, j: c(30, i - j)); say("     r =", r, sorted(T.eigenvals().items(), key=lambda t: float(t[0])))
    say("  N = 30, r = 6, 7 irreducible parts:", out[30][6][2], out[30][7][2])
    # Gauss-sum form: T_r = V V^*, V = (zeta^(i g))_{i<r, g in units}; nonzero eigenvalues = eigenvalues of the group-circulant f(g/h) = sum_{j<r} zeta^{(g-h)j}; check numerically for N = 30, r = 6
    N = 30; units = [g for g in range(1, N) if math.gcd(g, N) == 1]
    for r in (3, 6):
        T = np.array([[c(N, i - j) for j in range(r)] for i in range(r)], dtype=float)
        Vm = np.array([[np.exp(2j * np.pi * g * i / N) for g in units] for i in range(r)])
        assert np.allclose(Vm @ Vm.conj().T, T)
        M = Vm.conj().T @ Vm
        say(f"  N = 30: T_{r} = V V^* with V the {r} x 8 matrix of primitive roots of unity: verified; eigenvalues of T_{r}:", np.round(sorted(np.linalg.eigvalsh(T)), 6).tolist()[-8:])

    say("\n  B6b: numerical test (all eigenvalues integers within 1e-7) for more even N; split pattern in r = 1..N/2:")
    def cn(N, m):
        g = math.gcd(abs(m), N) if m != 0 else N
        return int(sum(int(sp.mobius(N // d)) * d for d in sp.divisors(g)))
    tab = {}
    for N in (6, 10, 12, 14, 18, 20, 22, 24, 26, 28, 30, 36, 42, 48, 54, 60, 66, 70, 78, 84, 90, 102, 210):
        lines = N // 2; bad = []
        cvals = [cn(N, m) for m in range(N)]
        for r in range(1, lines + 1):
            T = np.array([[cvals[(i - j) % N] for j in range(r)] for i in range(r)], dtype=float)
            ev = np.linalg.eigvalsh(T)
            if np.max(np.abs(ev - np.rint(ev))) > 1e-7: bad.append(r)
        tab[N] = (bad[0], bad[-1], len(bad)) if bad else None
        say(f"   N = {N:3d} = {dict(sp.factorint(N))}: non-split r = {bad[:1] + ['..'] + bad[-1:] if bad else 'none'} ({len(bad)} of {lines}); N/6 = {N/6:.2f}, N/3 = {N/3:.2f}")
    RES["B6b"] = {N: v for N, v in tab.items()}

def main():
    info = None
    if PART in ("A", "all"):
        info = partA(); partA2(info); partA5(info)
    if PART in ("B", "all"):
        if info is None:
            r1 = rings_of(W); r1 = [r for r in r1 if len(r) == 30][0]
            S = Gram_seq(r1, 400); info = dict(r1=r1, S={k: S[k - 1] for k in range(1, 401)}, b=RES.get("b"))
        partB1(info)
        ns = sp.Matrix((W - I8).tolist()).nullspace()[0]; den = sp.ilcm(*[t.q for t in ns]); bv = [int(t * den) for t in ns]; g = math.gcd(*bv); bv = [t // g for t in bv]
        if bv[0] < 0: bv = [-t for t in bv]
        info["b"] = bv
        partB2(info); partB3(); partB4(); partB6()
    json.dump(RES, open(D + "results.json", "w"), indent=1, default=str)
    say(f"done in {time.time()-T0:.0f}s")
main()

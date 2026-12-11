"""Run 1883: the day's count by the clocks.  See lab_notes.md.  Usage: .venv/bin/python sims/run1883/run.py
Exact (sympy rationals / integers); mpmath 60 digits only for the closed Dirichlet-kernel formula (compared with exact integers).
Nothing imported from another run."""
import sys, json, math, collections, itertools, time
sys.dont_write_bytecode = True
import numpy as np, sympy as sp
from sympy import Matrix, Rational, symbols, Poly, cyclotomic_poly, factorint, factor_list
import mpmath as mp
mp.mp.dps = 60
D = "<local-path>"
OUTF = open(D + "out.txt", "w")
def say(*a):
    s = " ".join(str(x) for x in a); print(s, flush=True); OUTF.write(s + "\n"); OUTF.flush()
RES = {}
x = symbols('x')

# ------------------------------------------------------------ lattices
def edges(n): return [(1, 3), (3, 4), (4, 2), (4, 5)] + [(i, i + 1) for i in range(5, n)]
def cartan(n):
    C = sp.eye(n) * 2
    for a, b in edges(n): C[a - 1, b - 1] = C[b - 1, a - 1] = -1
    return C
def refl(C, i):
    n = C.shape[0]; M = sp.eye(n)
    for j in range(n): M[i - 1, j] -= C[i - 1, j]
    return M
def word(C, order):
    M = sp.eye(C.shape[0])
    for k in order: M = refl(C, k) * M
    return M
def sroot(C, r): return sp.eye(C.shape[0]) - r * (r.T * C)
def ip(C, u, v): return (u.T * C * v)[0, 0]
def order_of(M, cap=200):
    P = M; I = sp.eye(M.shape[0])
    for k in range(1, cap + 1):
        if P == I: return k
        P = M * P
    return None
def orbit(M, v, L=None):
    o = [v]
    while True:
        w = M * o[-1]
        if w == v: return o
        o.append(w)
        if L and len(o) > L: return o
def gram(vs):
    n = vs[0].shape[0]; G = sp.zeros(n, n)
    for v in vs: G += v * v.T
    return G
def charpoly_strip(A):
    co = Poly(A.charpoly(x).as_expr(), x).all_coeffs()
    while co and co[-1] == 0: co = co[:-1]
    return co          # leading first; deg = len-1 ... of the stripped polynomial (x^m removed)
def pdet(A):
    co = charpoly_strip(A); d = len(co) - 1
    return (-1) ** d * co[-1], d
def fac(n):
    n = abs(int(n))
    return "0" if n == 0 else " ".join(f"{p}^{e}" for p, e in sorted(factorint(n).items())) or "1"
def facq(q):
    q = Rational(q); return fac(q.p) + (" / (" + fac(q.q) + ")" if q.q != 1 else "")

C8 = cartan(8)
THETA = Matrix([2, 3, 4, 6, 5, 4, 3, 2])
assert ip(C8, THETA, THETA) == 2
OUT8 = [4, 2, 3, 5, 1, 6, 7, 8]
c8 = word(C8, OUT8); sth = sroot(C8, THETA); W = sth * c8
assert order_of(W) == 30 and order_of(c8) == 30
roots = set(); fr = [tuple(sp.eye(8)[i, :]) for i in range(8)]; roots.update(fr)
while fr:
    new = []
    for r in fr:
        for i in range(1, 9):
            t = tuple(refl(C8, i) * Matrix(r))
            if t not in roots: roots.add(t); new.append(t)
    fr = new
ROOTS = sorted(roots); assert len(ROOTS) == 240
H0 = word(C8, [2, 3, 5, 1, 6, 7, 8])

# ------------------------------------------------------------ isotypic pieces (rational: Phi_d)
def pieces(X, h):
    out = {}
    n = X.shape[0]
    for d in sp.divisors(h):
        phi = cyclotomic_poly(d, x)
        q = sp.quo(x ** h - 1, phi, x)
        inv = sp.invert(q, phi, x)
        e = Poly(sp.rem(sp.expand(q * inv), x ** h - 1, x), x)
        co = e.all_coeffs()
        E = sp.zeros(n, n)
        for c in co: E = E * X + c * sp.eye(n)      # Horner
        out[d] = E
    return out
def analyse(C, X, h, r, ell=None, label=""):
    """day's count of the orbit of r (period ell, default order of r under X): pseudo-determinant by pieces."""
    n = C.shape[0]
    o = orbit(X, r); ell = len(o)
    G = gram(o); A = G * C
    pd, dd = pdet(A)
    P = pieces(X, h)
    # orthogonality of pieces
    ds = sorted(P)
    orth = all((P[a].T * C * P[b]).is_zero_matrix for a in ds for b in ds if a < b)
    nr = ip(C, r, r)
    rows = []; prod = Rational(1); span = 0
    for d in ds:
        pr = P[d] * r
        if pr.is_zero_matrix: continue
        nd = ip(C, pr, pr); ph = sp.totient(d); span += ph
        Ad = A * P[d]
        co = charpoly_strip(Ad); deg = len(co) - 1
        lam = Rational(ell) * nd / ph
        scal = (Poly(co, x) == Poly((x - lam) ** deg, x)) if deg else True
        detd = (-1) ** deg * co[-1]
        prod *= detd
        rows.append(dict(d=d, dim=int(ph), share=(nd / nr if nr != 0 else None), n_d=nd, lam=lam, scalar=bool(scal), det=detd))
    ok = (prod == pd) and (span == dd)
    return dict(label=label, ell=ell, span=span, pdet=pd, rows=rows, orth=orth, ok=bool(ok), norm=nr)
def show(a):
    pcs = "; ".join(f"d={r['d']}(dim {r['dim']}) share={r['share']} {'scalar' if r['scalar'] else 'NOT scalar'} lam={r['lam']} det={r['det']}" for r in a['rows'])
    say(f"  {a['label']}: ring {a['ell']}, span {a['span']}, pieces orthogonal {a['orth']}, product-over-pieces = pdet {a['ok']}; pdet = {a['pdet']} = {facq(a['pdet'])}")
    say("      " + pcs)

# ================================================================ PART 1
def part1():
    say("=" * 70); say("PART 1: the formula for a full orbit, by isotypic pieces"); say("=" * 70)
    say("Proof (also in lab_notes.md): X isometry of C, X^h = 1, orbit {X^j r} of period l | h, G = sum_{j<l} X^j r r^T X^-j, A = G C acts v -> sum_j X^j r <X^j r, v>.")
    say(" (i) A X = X A (X permutes the orbit); so A preserves each rational isotypic piece V_d = ker Phi_d(X) (Phi_d cyclotomic, d | h).")
    say(" (ii) pieces are C-orthogonal: <v,w> = <Xv,Xw>; eigenvalues lam, mu of X with lam mu != 1 give <v,w> = lam mu <v,w> = 0; lam mu = 1 means mu = conj lam, same Phi_d.")
    say(" (iii) so <X^j r, v> = <X^j P_d r, v> for v in V_d, and tr(A|V_d) = sum_j <X^j P_d r, X^j P_d r> = l <P_d r, P_d r>.")
    say(" (iv) a single orbit generates in V_d only the cyclic module Q[x]/Phi_d, dimension phi(d), so A is nonzero on a phi(d)-dim subspace; there A is X-commuting and C-self-adjoint, i.e. an element of the real field Q(zeta_d)^+ acting by multiplication: its eigenvalues are the conjugates of one number lam_d with trace l <P_d r, P_d r>.")
    say(" (v) hence pdet(G C) = prod_d N_{Q(zeta_d)^+/Q}(lam_d) (d = 1, 2: lam = l <Pr,Pr>/1); it equals prod_d (l n_d / phi(d))^phi(d) exactly when all conjugates are equal (the real planes have equal shares) -- 'scalar'. No Gram factor: the pieces are orthogonal, A is block-diagonal.")
    say("")
    # --- W rings
    say("-- W (tick, order 30) on all rings of the 240 roots")
    ns = (W - sp.eye(8)).nullspace()[0]; b = ns * sp.ilcm(*[q.q for q in ns]); b = b / sp.igcd(*[int(t) for t in b]); b = b if b[0] > 0 else -b
    say("  fixed vector b =", list(b), " <b,b> =", ip(C8, b, b))
    seen = set(); rings = []
    for r in ROOTS:
        if r in seen: continue
        o = orbit(W, Matrix(r)); rings.append(o); seen.update(tuple(v) for v in o)
    say("  number of rings:", len(rings), " lengths:", sorted(collections.Counter(len(o) for o in rings).items()))
    rows = []
    for i, o in enumerate(rings):
        r = o[0]; f = ip(C8, r, b)
        a = analyse(C8, W, 30, r, label=f"ring {i} (f={f})")
        show(a)
        rows.append(dict(ring=i, f=int(f), ell=a['ell'], span=a['span'], pdet=int(a['pdet']), scalar=all(q['scalar'] for q in a['rows']), ok=a['ok']))
    RES['W_rings'] = rows
    # exponent rule on the big ring
    big = [rw for rw in rows if rw['ell'] == 30][0]
    say("  ring of thirty:", fac(big['pdet']), "  = prod_p (30/p)^(p-1) = 15 x 10^2 x 6^4 =", 15 * 100 * 6 ** 4)
    say("  exponent of prime q in prod_{p|30} (30/p)^(p-1) (the fixed line gives 1): 7 - (q - 1) = 8 - q:", {q: sum(p - 1 for p in (2, 3, 5)) - (q - 1) for q in (2, 3, 5)})
    # --- hub-less
    say("-- H0 (hub-less turn of E8, order 30), orbit of theta and of alpha_4 (the hub), and of alpha_8")
    for nm, r in (("theta", THETA), ("alpha_4", sp.eye(8)[:, 3]), ("alpha_8", sp.eye(8)[:, 7])):
        a = analyse(C8, H0, 30, r, label="H0 on " + nm); show(a)
    # --- c
    say("-- c = Coxeter element of E8 (order 30, no fixed line), orbit of theta")
    a = analyse(C8, c8, 30, THETA, label="c on theta"); show(a)
    RES['c_theta'] = dict(pdet=int(a['pdet']), scalar=a['rows'][0]['scalar'])
    # shares of the four real planes (numerical, to show unequal), via eigen-decomposition in the orthonormal frame
    Cn = np.array(C8.tolist(), dtype=float); L = np.linalg.cholesky(Cn)
    cn = L.T @ np.array(c8.tolist(), dtype=float) @ np.linalg.inv(L.T)
    w, v = np.linalg.eig(cn)
    u0 = L.T @ np.array(THETA.tolist(), dtype=float).ravel()
    al = (v.conj().T @ u0); ang = np.angle(w) / (2 * np.pi) * 30
    pl = {}
    for a_, e_ in zip(abs(al) ** 2, ang):
        k_ = int(round(e_)) % 30; k_ = min(k_, 30 - k_); pl[k_] = pl.get(k_, 0) + a_
    say("  shares of theta in the four real planes (exponent pairs 1/29, 7/23, 11/19, 13/17), total 2:", {k_: round(v_, 9) for k_, v_ in sorted(pl.items())}, " sum", round(sum(pl.values()), 9))
    say("  exact: eigenvalues of C G_30 are 15 x (plane share), each twice; minimal polynomial of 15 s:")
    G30 = gram(orbit(c8, THETA)); chp = sp.factor(Matrix(G30 * C8).charpoly(x).as_expr()); say("   charpoly(C G_30) =", chp)
    # --- E7, E6
    for n, tcol, nm in ((7, 1, "E7"), (6, 2, "E6")):
        Cn_ = cartan(n); e = sp.zeros(n, 1); e[tcol - 1] = 1; th = Cn_.inv() * e
        assert all(t.q == 1 for t in th) and ip(Cn_, th, th) == 2, (nm, th.T)
        cc = word(Cn_, [4, 2, 3, 5, 1, 6, 7][:n] if n == 7 else [4, 2, 3, 5, 1, 6])
        Wn = sroot(Cn_, th) * cc
        h = order_of(Wn)
        say(f"-- {nm}: theta = {list(th)}, W_{n} = s_theta c of order {h}, charpoly {sp.factor(Wn.charpoly(x).as_expr())}")
        a = analyse(Cn_, Wn, h, th, label=f"{nm} turn on theta"); show(a)
        RES[nm] = dict(order=int(h), pdet=int(a['pdet']), span=a['span'])
        # all rings too
        rs = []
        for rr in sorted(set(tuple(t) for t in [list(Matrix(r_)) for r_ in itertools.islice(_roots(Cn_), 10000)])):
            pass
    # --- H_n E10..E13
    for n in (10, 11, 12, 13):
        Cn_ = cartan(n); Hn = word(Cn_, [2, 3, 5, 1] + list(range(6, n + 1))); h = order_of(Hn)
        th = sp.zeros(n, 1)
        for i in range(8): th[i] = THETA[i]
        a9 = sp.eye(n)[:, 8]
        say(f"-- H_{n} (hub-less) order {h}: charpoly {sp.factor(Hn.charpoly(x).as_expr())}")
        for nm, r in (("theta(E8)", th), ("alpha_9", a9), ("alpha_%d" % n, sp.eye(n)[:, n - 1])):
            a = analyse(Cn_, Hn, h, r, label=f"H_{n} on {nm}"); show(a)
            RES[f"H{n}_{nm}"] = dict(order=int(h), ell=a['ell'], span=a['span'], pdet=int(a['pdet']), scalar=all(q['scalar'] for q in a['rows']), ok=a['ok'])
def _roots(C):
    n = C.shape[0]; rts = set(); fr = [tuple(sp.eye(n)[i, :]) for i in range(n)]; rts.update(fr)
    while fr:
        new = []
        for r in fr:
            for i in range(1, n + 1):
                t = tuple(refl(C, i) * Matrix(r))
                if t not in rts: rts.add(t); new.append(t)
        fr = new
    return [list(r) for r in rts]

# ================================================================ shared: windows
EW = [0, 15, 10, 20, 6, 12, 18, 24]            # exponents (of zeta_30) of W's eigenvalues: 1, -1, w, w^2, zeta5^(1,2,3,4)
EC = [1, 7, 11, 13, 17, 19, 23, 29]            # c's
def Tk(E, k):
    n = len(E); M = mp.matrix(n, n)
    for a in range(n):
        for b in range(n):
            d = E[a] - E[b]
            M[a, b] = mp.mpf(k) if d % 30 == 0 else mp.sin(mp.pi * d * k / 30) / mp.sin(mp.pi * d / 30)
    return mp.det(M)
RW = orbit(W, THETA); RC = orbit(c8, THETA)
def Gk_list(vs, K):
    out = [sp.zeros(8, 8)]; G = sp.zeros(8, 8)
    for j in range(K):
        v = vs[j % len(vs)]
        if len(vs) == 30 and j >= 30 and vs is RC: pass
        G = G + v * v.T; out.append(G)
    return out
GW = Gk_list(RW, 91); GC = Gk_list(RC, 91)
def det8(M): return int(M.det(method='bareiss'))
S = {k: det8(GW[k]) for k in range(0, 91)}; V = {k: det8(GC[k]) for k in range(0, 91)}

def part2():
    say("=" * 70); say("PART 2: partial days by the clocks"); say("=" * 70)
    say("checks: S_20, S_28, S_30 =", S[20], S[28], S[30], " V_11, V_20, V_28, V_30 =", V[11], V[20], V[28], V[30])
    assert S[30] == 1944000 and V[30] == 518400 and V[11] == 80 and V[20] == 16625 and V[28] == 278208 and S[20] == 65536
    # closed form: the count over any window depends only on the spectrum
    say("closed form: S_k / S_30 = T_k(E_W) / 30^8 with T_k(E) = det[ sin(pi (e_a - e_b) k / 30) / sin(pi (e_a - e_b) / 30) ]  (diagonal k), E_W =", EW)
    mx = 0
    for k in range(1, 61):
        t = Tk(EW, k); ex = mp.mpf(S[k]) * mp.mpf(30) ** 8 / S[30]; mx = max(mx, abs(t - ex) / max(1, abs(ex)))
    say("  max relative deviation over k = 1..60 (60 digits):", mp.nstr(mx, 3))
    mx = 0
    for k in range(1, 61):
        t = Tk(EC, k); ex = mp.mpf(V[k]) * mp.mpf(30) ** 8 / V[30]; mx = max(mx, abs(t - ex) / max(1, abs(ex)))
    say("  c: V_k / V_30 = T_k(E_c) / 30^8, E_c =", EC, " max rel deviation k = 1..60:", mp.nstr(mx, 3))
    RES['closed_form_ok'] = True
    # start independence: other start vectors with all coordinates nonzero (ring of 30)
    other = [Matrix(r) for r in ROOTS][:0]
    # the ring of thirty containing another root
    for r in ROOTS:
        o = orbit(W, Matrix(r))
        if len(o) == 30 and tuple(o[0]) != tuple(THETA):
            r2o = o; break
    Gk2 = Gk_list(r2o, 31)
    say("  other ring of thirty of W: S_k ratio to S_k of theta's ring, k = 8..30:", sorted(set(Rational(det8(Gk2[k]), S[k]) for k in range(8, 31))))
    # -------- blocks
    P = pieces(W, 30); Pd = {d: P[d] for d in (1, 2, 3, 5)}
    expo = {1: [0], 2: [15], 3: [10, 20], 5: [6, 12, 18, 24]}
    bad = 0; tab = []
    for k in range(0, 60):
        row = {}
        for i, j in itertools.combinations_with_replacement((1, 2, 3, 5), 2):
            Bk = Pd[i] * GW[k] * Pd[j].T
            if i == j:
                Bk = Bk - Rational(k, 30) * Pd[i] * GW[30] * Pd[i].T          # the scalar (k/30) part
            actual_zero = Bk.is_zero_matrix
            pred_zero = all(((e - e2) * k) % 30 == 0 for e in expo[i] for e2 in expo[j] if (i != j or e != e2))
            if actual_zero != pred_zero: bad += 1
            row[(i, j)] = actual_zero
        tab.append(row)
    say("  block vanishing (rational pieces b=1, clock 2, 3, 5; off-diagonal blocks, and the non-scalar part of the diagonal blocks) vs the rule 'ratio of eigenvalues has order dividing k': mismatches over k = 0..59:", bad)
    RES['block_rule_mismatches'] = bad
    # -------- classes
    G30 = GW[30]; G30i = G30.inv()
    say("  classes k = 30 n + r: sides of S (n + eigenvalue of G30^-1 G_r), irreducible factor degrees; remainders (k mod 2, k mod 3, k mod 5)")
    cls = []
    t = symbols('t')
    for r in range(30):
        M = G30i * GW[r]
        cp = Poly(M.charpoly(t).as_expr(), t)
        fl = sp.factor_list(cp.as_expr())[1]
        degs = sorted(Poly(f, t).degree() for f, m in fl for _ in range(m))
        split = all(dg == 1 for dg in degs)
        inc = [p for p in (2, 3, 5) if r % p]
        cls.append(dict(r=r, rem=(r % 2, r % 3, r % 5), inc=inc, degs=degs, split=split))
        say(f"   r={r:2d} rem=({r%2},{r%3},{r%5}) incomplete clocks {inc!s:10s} degrees {degs} {'SPLIT' if split else ''}")
    RES['classes'] = cls
    spl = [c['r'] for c in cls if c['split']]
    say("  split classes:", spl, "  expected from run 1882: [0,1,2,4,5,12,18,25,26,28,29]:", spl == [0, 1, 2, 4, 5, 12, 18, 25, 26, 28, 29])
    # by incomplete set
    byinc = collections.defaultdict(list)
    for c in cls: byinc[tuple(c['inc'])].append((c['r'], 'S' if c['split'] else '-'))
    say("  by the set of incomplete clocks:")
    for kk, vv in sorted(byinc.items()): say("    ", kk, vv)
    # -------- Schur formulas for single/two complete structure
    say("-- Schur decomposition: S_k = det(G_cc) det(G_ii - G_ic G_cc^-1 G_ci); complete pieces decoupled from each other")
    k_ = symbols('k')
    Bm = sp.zeros(8, 8); idx = {}; col = 0
    for d in (1, 2, 3, 5):
        cs = Pd[d].columnspace(); idx[d] = list(range(col, col + len(cs)))
        for c_ in cs: Bm[:, col] = c_; col += 1
    detB2 = Bm.det() ** 2
    Bi = Bm.inv()
    def Gp(Gm): return Bi * Gm * Bi.T
    G30p = Gp(GW[30])
    say("  det(B)^2 =", detB2, "(B = bases of the four rational pieces, so S_k = det(B)^2 det G'_k)")
    out = {}
    for r in (6, 12, 18, 24, 10, 20, 15, 20):
        inc = [p for p in (2, 3, 5) if r % p]
        # pieces: b=1 always complete in the decoupled sense? b couples to incomplete clocks only
        I = [{2: 2, 3: 3, 5: 5}[p] for p in inc]; K_ = [d for d in (1, 2, 3, 5) if d not in I]
        iI = sum([idx[d] for d in I], []); iK = sum([idx[d] for d in K_], [])
        Gr = Gp(GW[r]); G30_ = G30p
        # polynomial in k: G'_k = (k - r)/30 G'_30 + G'_r
        Gk_ = (k_ - r) / 30 * G30_ + Gr
        Gcc = Gk_.extract(iK, iK); Gii = Gk_.extract(iI, iI); Gic = Gk_.extract(iI, iK)
        offcc = sp.simplify(Gcc - sp.diag(*[Gcc.extract(idx2, idx2) for idx2 in [[iK.index(q) for q in idx[d]] for d in K_]]))
        detcc = sp.factor(sp.simplify(Gcc.det()))
        sch = sp.simplify(Gii - Gic * Gcc.inv() * Gic.T)
        part_i = sp.factor(sp.simplify(sch.det()))
        total = sp.factor(sp.simplify(detB2 * Gk_.det()))
        chk = sp.simplify(detB2 * detcc * part_i - total) == 0
        out[r] = (detcc, part_i)
        say(f"  r={r}: incomplete {inc}, complete pieces {K_} decoupled: {offcc.is_zero_matrix}; S_k = [det(B)^2 det G_cc] x [det Schur] ; identity {chk}")
        say(f"       det(B)^2 det G_cc = {sp.factor(detB2*detcc)}")
        say(f"       Schur determinant of the incomplete piece(s) = {part_i}")
        say(f"       S_k = {total}")
    # n-form for class 20
    n_ = symbols('n')
    p20 = sp.factor(sp.expand(out[20][0] * detB2 * out[20][1]).subs(k_, 30 * n_ + 20))
    say("  class 20 in n:", p20, " ; at n = 0:", sp.factor(p20.subs(n_, 0)))
    c20, i20 = out[20]
    say("  S_20 = (complete part) x (3-part):", sp.nsimplify(detB2 * c20.subs(k_, 20)), "=", fac(sp.nsimplify(detB2 * c20.subs(k_, 20))), "  x ", sp.nsimplify(i20.subs(k_, 20)), "=", facq(sp.nsimplify(i20.subs(k_, 20))), " -> product", sp.nsimplify(detB2 * c20.subs(k_, 20) * i20.subs(k_, 20)))
    # ---- c: classes mod 15 and splitting
    say("-- c: classes k = 15 n + r, V_k = det(n G_15 + G_r)")
    G15 = GC[15]; G15i = G15.inv()
    cc_ = []
    for r in range(15):
        M = G15i * GC[r]; cp = Poly(M.charpoly(t).as_expr(), t)
        fl = sp.factor_list(cp.as_expr())[1]; degs = sorted(Poly(f, t).degree() for f, m in fl for _ in range(m))
        cc_.append(dict(r=r, rem=(r % 3, r % 5), degs=degs, split=all(dg == 1 for dg in degs)))
        say(f"   r={r:2d} (k mod 3, k mod 5) = ({r%3},{r%5}) degrees {degs} {'SPLIT' if all(dg==1 for dg in degs) else ''}")
    spc = [c['r'] for c in cc_ if c['split']]
    say("  split classes of c:", spc, " expected 0..5, 10..14:", spc == [0, 1, 2, 3, 4, 5, 10, 11, 12, 13, 14])
    RES['c_classes'] = cc_
    # translate: which (r3, r5) split, in both
    say("  c split by (k mod 3, k mod 5):", sorted(c['rem'] for c in cc_ if c['split']), " not split:", sorted(c['rem'] for c in cc_ if not c['split']))

def part3():
    say("=" * 70); say("PART 3: the windows 11, 20, 28 in clock language"); say("=" * 70)
    say("V_k = (prod_a |alpha_a|^2) T_k(E_c), T_k = det[D_k(e_a - e_b)] (Dirichlet kernel, diagonal k); the root enters only through the constant prod|alpha|^2 = V_30/30^8 = 1/1265625 = 1/(3^4 5^6). The ratios V_28/V_11 etc. are the same for any start vector with all eight coordinates nonzero.")
    say("  1265625 =", fac(1265625), ";  V_30 / 30^8 =", Rational(V[30], 30 ** 8))
    # start independence check: other starting vector
    u = Matrix([1, 0, 0, 0, 0, 0, 0, 0]); o = orbit(c8, u); Gu = Gk_list(o, 40)
    vals = {k: det8(Gu[k]) for k in (11, 20, 28, 30)}
    say("  other start (alpha_1) under c: counts at 11, 20, 28, 30:", vals, " ratios to V:", [Rational(vals[k], V[k]) for k in (11, 20, 28, 30)])
    say("  (equal ratio would mean start independence; alpha_1's orbit has the same period 30 and the same spectrum)")
    for k in (11, 20, 28):
        zs = [(EC[a], EC[b]) for a in range(8) for b in range(a + 1, 8) if ((EC[a] - EC[b]) * k) % 30 == 0]
        say(f"  k = {k}: (k mod 2, mod 3, mod 5) = ({k%2},{k%3},{k%5}), gcd(k,30) = {math.gcd(k,30)}; vanishing entries of the 8 x 8 kernel matrix (pairs of exponents): {len(zs)} {zs}")
    say("  number of vanishing pairs of exponents (of 28) as a function of k mod 15:",
        {r: sum(1 for a in range(8) for b in range(a + 1, 8) if ((EC[a] - EC[b]) * r) % 30 == 0) for r in range(15)})
    # planes: pairs (plane P, plane Q) with differences a-b, a+b
    pl = [1, 7, 11, 13]
    for i in range(4):
        for j in range(i + 1, 4):
            say(f"    planes {pl[i]},{pl[j]}: orders of the ratios", sorted(30 // math.gcd(30, abs(d)) for d in (pl[i] - pl[j], pl[i] + pl[j])), end="") if False else None
    say("  orders of the eigenvalue ratios between planes (differences a-b and a+b): " + "; ".join(f"{pl[i]}-{pl[j]}: {sorted(30 // math.gcd(30, abs(d)) for d in (pl[i]-pl[j], pl[i]+pl[j]))}" for i in range(4) for j in range(i + 1, 4)) + "; inside a plane (2a): 15")
    # windows rule test across families
    say("-- candidate (after the fact) rule from clock language: windows k = 11, 20, 28 have residues (k mod 3, k mod 5) = (2,1), (2,0), (1,3); 3 does not divide any; test what it predicts")
    fam = {}
    fam['c (E8 Coxeter)'] = V
    fam['W (tick)'] = S
    # E7 and E6 rings
    C7 = cartan(7); e = sp.zeros(7, 1); e[0] = 1; th7 = C7.inv() * e; W7 = sroot(C7, th7) * word(C7, [4, 2, 3, 5, 1, 6, 7]); o7 = orbit(W7, th7)
    C6 = cartan(6); e = sp.zeros(6, 1); e[1] = 1; th6 = C6.inv() * e; W6 = sroot(C6, th6) * word(C6, [4, 2, 3, 5, 1, 6]); o6 = orbit(W6, th6)
    def pd_seq(Cm, o, K):
        n = Cm.shape[0]; G = sp.zeros(n, n); out = {}
        for k in range(1, K + 1):
            v = o[(k - 1) % len(o)]; G = G + v * v.T
            out[k] = pdet(G * Cm)[0]
        return out
    fam['E7 turn W_7 (day 12)'] = pd_seq(C7, o7, 90)
    fam['E6 turn W_6 (day 6)'] = pd_seq(C6, o6, 90)
    fam['H0 (hub-less) on alpha_4'] = None
    o_h = orbit(H0, sp.eye(8)[:, 3]); Gh = Gk_list(o_h, 62); fam['H0 (hub-less) on alpha_4'] = {k: det8(Gh[k]) for k in range(0, 62)}
    L1, L2, L3 = 206.768, 16.817, 3477.48
    for nm, sq in fam.items():
        trip = []
        ks = [k for k in range(8, 61) if sq.get(k, 0) not in (0,)]
        for a in ks:
            for b in ks:
                if b <= a: continue
                for c_ in ks:
                    if c_ <= b: continue
                    if abs(sq[c_] / sq[a] / L3 - 1) < 0.01 and abs(sq[b] / sq[a] / L1 - 1) < 0.02: trip.append((a, b, c_))
        say(f"  {nm}: triples (k1<k2<k3 in 8..60) with count(k3)/count(k1) within 1% of 3477.48 and count(k2)/count(k1) within 2% of 206.768: {trip[:12]} ({len(trip)})")
        if nm.startswith('c') or nm.startswith('W'):
            say("     ratios at (11,20,28):", [float(sq[k]) for k in (11, 20, 28)], " 20/11, 28/20, 28/11 =", float(sq[20] / sq[11]), float(sq[28] / sq[20]), float(sq[28] / sq[11]))
    fam_out = {nm: [int(sq[k]) for k in range(8, 41)] for nm, sq in fam.items()}
    RES['families_8_40'] = fam_out
    say("  E7 counts k = 8..24:", fam_out['E7 turn W_7 (day 12)'][:17])
    say("  E6 counts k = 8..24:", fam_out['E6 turn W_6 (day 6)'][:17])

def part5():
    say("=" * 70); say("PART 5: the two sides: c (pure turning) and W = s_theta c"); say("=" * 70)
    rc = [tuple(v) for v in RC]; rw = [tuple(v) for v in RW]
    say("  <c^j theta, theta> and <W^j theta, theta>, j = 0..29:")
    ic = [ip(C8, RC[j], THETA) for j in range(30)]; iw = [ip(C8, RW[j], THETA) for j in range(30)]
    say("   c:", ic); say("   W:", iw)
    first = next(j for j in range(30) if rc[j] != rw[j])
    say("  first j with r_j != rho_j:", first, "; r_j = rho_j for j <", first)
    say("  agreement r_j == rho_j positions:", [j for j in range(30) if rc[j] == rw[j]], "; r_j == -rho_j:", [j for j in range(30) if tuple(-v for v in RC[j]) == rw[j]])
    pos = {}
    for jc, v in enumerate(rc): pos[v] = jc
    tab = []
    for j in range(30):
        v = rw[j]; m = pos.get(v); mn = pos.get(tuple(-t for t in v))
        tab.append((j, m, mn))
    say("  r_j = rho_j' : (j, j' with +, j' with -):", tab)
    # as lines
    lin = {}
    for jc, v in enumerate(rc):
        lin[v] = jc; lin[tuple(-t for t in v)] = jc
    say("  r_j as a line of the c-orbit (index mod 15 of rho):", [lin.get(rw[j]) for j in range(30)])
    say("  the c-orbit has 30 distinct roots (rho_{j+15} = -rho_j, 15 lines); the W-ring of thirty has", len(set(rw)), "roots; lines of the W-ring:", len({frozenset([v, tuple(-t for t in v)]) for v in rw}), "; common roots:", len(set(rc) & set(rw)))
    # (b) counts
    say("(b) S_k, V_k, ranks of G^W_k - G^c_k, k = 1..30")
    rows = []
    for k in range(1, 31):
        dG = GW[k] - GC[k]
        rows.append((k, S[k], V[k], dG.rank(), None if V[k] == 0 else str(Rational(S[k], V[k]))))
        say(f"   k={k:2d} S={S[k]:>9} V={V[k]:>9} rank(G^W-G^c)={dG.rank()} S/V={rows[-1][4]}")
    say("  k with S_k = V_k (k = 8..90):", [k for k in range(8, 91) if S[k] == V[k]])
    say("  S_k / V_k = (S_30/V_30) T_k(E_W)/T_k(E_c) =", Rational(S[30], V[30]), "x T_k(E_W)/T_k(E_c); S_30 = 2^6 3^5 5^3, V_30 = 2^8 3^4 5^2 ->", fac(S[30]), "|", fac(V[30]))
    # shares product
    say("  prod |alpha_a|^2 for W: (1/30)(1/2)(1/3)^2(1/5)^4 =", Rational(1, 30) * Rational(1, 2) * Rational(1, 9) * Rational(1, 625), "; x 30^8 =", Rational(1, 30) * Rational(1, 2) * Rational(1, 9) * Rational(1, 625) * 30 ** 8, "; for c: 1/1265625; ratio =", Rational(1265625, 337500))
    say("  15/4 = (1265625/337500): c's four plane shares multiply to 1/(3^2 5^3) per plane-pair, W's pieces to 1/(2.3^3.5^5 ... ) see shares: fixed line 1/60 -> alpha_b^2 = f^2/30 = 1/30; the -1 line 1/2; plane of three 1/3 each; five-planes 1/5 each (4 numbers)")
    # (c) windows as lines
    def lines(vs): return {frozenset([v, tuple(-t for t in v)]) for v in vs}
    for w in (11, 20, 28):
        Lc = lines(rc[:w])
        small = next((k for k in range(w, 61) if Lc <= lines(rw[j % 30] for j in range(k))), None)
        samec = [k for k in range(8, 91) if S[k] == V[w]]
        say(f"(c) c-window {w}: lines {len(Lc)}; V_{w} = {V[w]}; smallest W-window k' containing the same lines: {small}; common lines of the windows {w} (c) and {w} (W): {len(Lc & lines(rw[:w]))}; W-windows with S = V_{w}: {samec}")
    Lw = lines(rw[:20]); small = next((k for k in range(20, 61) if Lw <= lines(rc[j % 30] for j in range(k))), None)
    say(f"    W-window 20 (S = 2^16): lines {len(Lw)}; smallest c-window containing them: {small}; common lines with c-window 20: {len(Lw & lines(rc[:20]))}; c-windows with V = 65536: {[k for k in range(8,91) if V[k]==65536]}; V_k nearest:", [(k, V[k]) for k in (19, 20, 21)])
    for w in (11, 28):
        Lw2 = lines(rw[:w]); say(f"    W-window {w}: S = {S[w]}, common lines with c-window {w}: {len(Lw2 & lines(rc[:w]))}")
    # (d) powers
    say("(d) powers: c^m vs W^m")
    for m in (1, 2, 3, 5, 6, 10, 15, 30):
        cm = c8 ** m; Wm = W ** m
        say(f"   m={m:2d}: equal {cm == Wm}; charpoly c^m = {sp.factor(cm.charpoly(x).as_expr())} ; W^m = {sp.factor(Wm.charpoly(x).as_expr())}; rank(c^m - W^m) = {(cm - Wm).rank()}; order c^m {order_of(cm)}, W^m {order_of(Wm)}")
    # group order via permutations of roots
    from sympy.combinatorics import Permutation, PermutationGroup
    idx = {r: i for i, r in enumerate(ROOTS)}
    def perm(M): return Permutation([idx[tuple(M * Matrix(r))] for r in ROOTS])
    Pc = perm(c8); Ps = perm(sth); PW = perm(W)
    Gp = PermutationGroup([Pc, Ps])
    say("  order of <c, s_theta> acting on the 240 roots:", Gp.order(), "; |W(E8)| = 696729600; contains W:", PW in Gp)
    RES['group_order'] = int(Gp.order())
    # conjugacy: W^m vs c^m through class sizes? use cycle types of perms
    for m in (1, 2, 3, 5, 6, 10, 15):
        ctc = sorted(collections.Counter(len(cy) for cy in (Pc ** m).full_cyclic_form).items()); ctw = sorted(collections.Counter(len(cy) for cy in (PW ** m).full_cyclic_form).items())
        say(f"   m={m:2d}: cycle types on the 240 roots c^m {ctc} ; W^m {ctw} ; same: {ctc == ctw}")
    # char poly of c, W: eigen exponents
    say("  exponents of eigenvalues: c", EC, "; W", EW, "; c x W combined cannot be simultaneous (no common fixed structure)")
    # first reflection count: reflections between orbits
    say("  Sum of |<rho_j, theta>| structure: s_theta acts on rho_j as rho_j - <rho_j,theta> theta; positions with <c r_j, theta> != 0:")
    nz = [j for j in range(30) if ip(C8, c8 * RW[j], THETA) != 0]
    say("   j with <c r_j, theta> != 0:", nz, " values:", [ip(C8, c8 * RW[j], THETA) for j in nz])

def part4():
    say("=" * 70); say("PART 4: counts by kind (f = <r,b>) and by ring"); say("=" * 70)
    rows = RES['W_rings']
    byf = collections.defaultdict(list)
    for rw in rows: byf[abs(rw['f'])].append((rw['ell'], rw['span'], rw['pdet'], fac(rw['pdet'])))
    for f in sorted(byf): say(f"  |f| = {f}: (ring length, span, count, factorisation) {byf[f]}")
    say("  fixed-line eigenvalue = ell f^2 / 30:", {f: [Rational(e[0] * f * f, 30) for e in byf[f]] for f in sorted(byf)})
    say("  kinds Q, d^c, L, u^c, e^c = f of 1, 2, 3, 4, 6 (shares f^2/60 = 1,4,9,16,36 sixtieths); roots per |f|:", dict(collections.Counter(abs(int(ip(C8, Matrix(r), Matrix(RES['b'])))) for r in ROOTS)) if 'b' in RES else "")
    # H0 rings and generations: rings of H0, count, with f from W
    ns = (W - sp.eye(8)).nullspace()[0]; b = ns * sp.ilcm(*[q.q for q in ns]); b = b / sp.igcd(*[int(t) for t in b]); b = b if b[0] > 0 else -b
    say("  roots per |f| (240):", sorted(collections.Counter(abs(int(ip(C8, Matrix(r), b))) for r in ROOTS).items()))
    seen = set(); hr = []
    for r in ROOTS:
        if r in seen: continue
        o = orbit(H0, Matrix(r)); seen.update(tuple(v) for v in o); hr.append(o)
    say("  rings of H0 (hub-less, ring of five = generation ring in reading B): lengths", sorted(collections.Counter(len(o) for o in hr).items()))
    tabh = collections.defaultdict(list)
    for o in hr:
        G = gram(o); pdv, dd = pdet(G * C8)
        fs = sorted(set(abs(int(ip(C8, v, b))) for v in o))
        tabh[(len(o), dd)].append((pdv, tuple(fs)))
    for key in sorted(tabh):
        say(f"   H0 rings of length {key[0]}, span {key[1]}: counts {sorted(collections.Counter((fac(p), f) for p, f in tabh[key]).items())}")
    say("  five of the ring of five of H0 as generation ring: the count of each ring of five (all 5 places at once) is 6 (span 5) or 25 (span 4):",
        sorted(set(int(p) for key in tabh if key[0] == 5 for p, f in tabh[key])))

if __name__ == "__main__":
    which = sys.argv[1] if len(sys.argv) > 1 else "all"
    t0 = time.time()
    if which in ("1", "all"): part1()
    if which in ("2", "all"): part2()
    if which in ("3", "all"): part3()
    if which in ("5", "all"): part5()
    if which in ("4", "all"): part4()
    say("time", round(time.time() - t0, 1))
    json.dump(RES, open(D + "results.json", "w"), default=str)

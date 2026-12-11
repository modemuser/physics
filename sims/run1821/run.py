"""Run 1821: the turn of E12's twelve reflections (and E10, E11, E13, E16) on links, seats, cuts, places; the boost, its growth.
Head of sims/run1815/run.py exec'd (E12 form, s_1..s_12, seats, rho, 35 cuts, E8 roots). See lab_notes.md."""
import sys, itertools, json, io, contextlib, random, time
import numpy as np, sympy as sp, mpmath as mp
from fractions import Fraction as Fr
src15 = open('<local-path>').read().split("# ---------- 1. the tick's orbit")[0]
with contextlib.redirect_stdout(io.StringIO()):
    exec(src15)
out.clear(); RES = {}
def say(*a):
    s = " ".join(str(x) for x in a); print(s); out.append(s)
mp.mp.dps = 60
t0 = time.time()
x_ = sp.symbols('x')
THETA = (2, 3, 4, 6, 5, 4, 3, 2)
TAU8 = {1: (Fr(1,2),1,1,Fr(3,2),1,1,0,0), 2: (Fr(1,2),1,1,Fr(3,2),1,1,1,0), 3: (Fr(1,2),1,1,Fr(3,2),1,1,1,1),
        4: (Fr(-3,2),-2,-3,Fr(-9,2),-4,-3,-2,-1)}
EDG_N = lambda N: [(1,3),(3,4),(4,2),(4,5),(5,6),(6,7),(7,8)] + [(k, k+1) for k in range(8, N)]
EDG_HUB = [(4,3),(3,1),(4,2),(4,5),(5,6),(6,7),(7,8)] + [(k, k+1) for k in range(8, 12)]   # (hub side, far side), E12: 11 edges
def cartan(N):
    Cc_ = np.zeros((N, N), dtype=np.int64)
    for i in range(N): Cc_[i, i] = 2
    for a, b in EDG_N(N): Cc_[a-1, b-1] = Cc_[b-1, a-1] = -1
    return Cc_
def smat(N, k, Cm_):
    M = np.eye(N, dtype=np.int64); M[k-1, :] -= Cm_[k-1, :]; return M
def prodN(N, Sx, ws):
    M = np.eye(N, dtype=np.int64)
    for k in ws: M = M @ Sx[k]
    return M
class St:
    """E_N in the basis (e1..e8, n_1..n_L), L = N-8; vectors = (E8 root coords, link coords)."""
    def __init__(s, N):
        s.N = N; s.L = L = N - 8; s.d = L - 1
        s.C = cartan(N); s.Sx = {k: smat(N, k, s.C) for k in range(1, N+1)}
        dl = [np.array(list(THETA) + [1] + [0]*(N-9), dtype=np.int64)]
        for j in range(L-1):
            v = dl[-1].copy(); v[9+j] += 1; dl.append(v)
        s.n = [-v for v in dl]
        P = np.zeros((N, N), dtype=np.int64)
        for i in range(8): P[i, i] = 1
        for j in range(L): P[:, 8+j] = s.n[j]
        s.P = P; Pi = sp.Matrix(P.tolist()).inv(); assert all(v == int(v) for v in Pi)
        s.Pi = np.array(Pi.tolist(), dtype=np.int64)
        G = P.T @ s.C @ P
        s.G = G
        assert (G[:8, :8] == s.C[:8, :8]).all() and (G[:8, 8:] == 0).all()
        assert (G[8:, 8:] == np.eye(L, dtype=np.int64) - np.ones((L, L), dtype=np.int64)).all()
        s.C8 = s.C[:8, :8]
        s.tau = [sp.Matrix([sp.Rational(v.numerator, v.denominator) if isinstance(v, Fr) else sp.Integer(v) for v in TAU8[j]]) for j in (1, 2, 3, 4)]
        s.Tm = sp.Matrix.hstack(*s.tau)                      # 8x4
        s.C8s = sp.Matrix(s.C8.tolist())
        s.Gt = s.Tm.T * s.C8s * s.Tm
        s.Gs = sp.Matrix(G.tolist())
    def vec(s, z, a): return sp.Matrix(list(z) + list(a))
    def ip(s, x, y): return (sp.Matrix(x).T * s.Gs * sp.Matrix(y))[0, 0]
    def seat(s, i):                    # i = 1..d+4
        N, L = s.N, s.L
        if i <= 3: return s.vec(s.tau[i-1], [0]*L)
        a = [0]*L; a[i-4] = -1
        return s.vec(s.tau[3], a)
    def w(s): return s.vec([0]*8, [1]*s.L)
    def rho(s): return s.vec(-s.d * s.tau[3], [1]*s.L)
    def u(s): return s.vec(sum(s.tau, sp.zeros(8, 1)) / 2, [0]*s.L)
    def b(s): return s.vec([sp.Integer(int(v)) for v in Tvec], [0]*s.L)
    def link(s, j): return s.vec([0]*8, [1 if i == j-1 else 0 for i in range(s.L)])
    def tick_order(s, order):          # order = application order, first listed applied first
        return prodN(s.N, s.Sx, list(reversed(order)))
    def new(s, Mo): return s.Pi @ Mo @ s.P
    def describe(s, v):
        """v new-basis vector (sympy). Returns (tau-coefs, |perp|^2, link coords, <v,v>)."""
        z = sp.Matrix(v[:8]); a = list(v[8:])
        rhs = s.Tm.T * s.C8s * z
        c = s.Gt.LUsolve(rhs)
        zp = z - s.Tm * c
        perp = (zp.T * s.C8s * zp)[0, 0]
        return [str(q) for q in c], str(perp), [str(q) for q in a], str(s.ip(v, v))
    def frac(s, v):
        """positive-norm split of a (possibly complex) vector in numpy: (tau, perp, space, time)."""
        v = np.asarray(v, dtype=object)
        L = s.L
        z = sp.Matrix([sp.nsimplify(0)]*8)
        return None

def numeric_parts(S, v):
    """v complex numpy N-vector (mp or float). Returns dict of positive parts (tau, perp, space) and time part (Hermitian)."""
    N, L = S.N, S.L
    Tm = np.array(S.Tm.tolist(), dtype=float); C8 = np.array(S.C8.tolist(), dtype=float)
    z = np.array([complex(q) for q in v[:8]]); a = np.array([complex(q) for q in v[8:]])
    Gt = Tm.T @ C8 @ Tm
    c = np.linalg.solve(Gt, Tm.T @ C8 @ z)
    zt = Tm @ c; zp = z - zt
    h = lambda p: float(np.real(np.conj(p) @ C8 @ p))
    tau_ = h(zt); perp = h(zp)
    t = a.mean(); sp_ = a - t
    space = float(np.real(np.conj(sp_) @ sp_)); time_ = L*(L-1)*abs(t)**2
    return dict(tau=tau_, perp=perp, space=space, time=time_)

def pct(d):
    P = d['tau'] + d['perp'] + d['space']
    return {k: (d[k]/P if k != 'time' else d[k]/P) for k in d}

# ================================================================== 0. setup, checks against the head
S12 = St(12)
assert all((S12.Sx[k] == Sm[k]).all() for k in range(1, 13))
assert (S12.P[:, 8:].T == np.array(n_int)).all()
say("0. generic storey code reproduces the head's s_1..s_12 and links n_1..n_4 (E12); basis (e1..e8, n_1..n_4), Gram diag(C_E8, I-J): checked")
# seats and rho agree with the head
for a in range(7):
    v_head = np.array([int(2*q) for q in rowE[a]])
    v_mine = (S12.P @ np.array([2*q for q in S12.seat(a+1)], dtype=object)).astype(np.int64) if False else None
for a in range(7):
    mine = S12.P @ np.array([int(2*q) for q in S12.seat(a+1)], dtype=np.int64)
    assert (mine == np.array([int(2*q) for q in rowE[a]])).all()
assert (S12.P @ np.array([int(2*q) for q in S12.rho()], dtype=np.int64) == np.array([int(2*q) for q in rho])).all()
say("   seats E_1..E_7 and rho (new basis) = the head's (root basis): checked")

OUT_ORDER = lambda N: [4, 2, 3, 5, 1, 6, 7, 8, 9] + list(range(10, N+1))
def Mnew_of(S, order): return S.new(S.tick_order(order))

def fmtvec(S, v):
    c, p, a, nn = S.describe(v)
    return f"tau-coefs {c}, perp^2 {p}, links {a}"

# ================================================================== 1. the turn on links, seats, rho, u, w, E8 (E10, E11, E12, E13, E16, outward)
say("\n=== 1. the outward turn C_N = s_N .. s_10 (s_9 .. s_1 tick); N = 10, 11, 12, 13, 16")
STO = {N: (S12 if N == 12 else St(N)) for N in (10, 11, 12, 13, 16)}
OUTM = {}
for N in (10, 11, 12, 13, 16):
    S = STO[N]; L = S.L
    Mo = S.tick_order(OUT_ORDER(N)); Mn = S.new(Mo); OUTM[N] = (Mo, Mn)
    say(f"\nE{N}: links L = {L}, d = {S.d}; orientations of the diagram: 2^{N-1} = {2**(N-1)}; det C = {round(np.linalg.det(Mo))}")
    img = [Mn @ np.eye(N, dtype=np.int64)[8+j] for j in range(L)]
    for j in range(L):
        v = sp.Matrix(img[j].tolist())
        c, p, a, nn = S.describe(v)
        say(f"   C n_{j+1} = links {a} + E8 part (tau-coefs {c}, perp^2 {p})")
    D = Mn[8:, 8:]; B = Mn[:8, 8:]; Cx = Mn[8:, :8]; A_ = Mn[:8, :8]
    say(f"   link block D (rows = new link coordinates):\n{D}")
    isperm = ((D >= 0).all() and (D.sum(0) == 1).all() and (D.sum(1) == 1).all())
    say(f"   D a permutation matrix: {isperm}; det D = {round(np.linalg.det(D))}; charpoly D = {sp.factor(sp.Matrix(D.tolist()).charpoly(x_).as_expr())}")
    cols = {tuple(B[:, j].tolist()) for j in range(L)}
    say(f"   distinct E8 parts of the links' images: {len(cols)}; rank of E8->links block {np.linalg.matrix_rank(Cx)}; rank of links->E8 block {np.linalg.matrix_rank(B)}")
    # E8 set
    imgR = [(A_ @ r[:8], Cx @ r[:8]) for r in R8I]
    keep = sum(1 for z, a in imgR if not a.any())
    say(f"   E8 roots r with C r still in E8 (no link part): {keep} of 240; C(E8) = E8 as a set: {keep == 240}")
    # seats
    say("   seats:")
    for i in range(1, S.d + 5):
        v = S.seat(i); w2 = sp.Matrix((Mn @ np.array([int(2*q) for q in v], dtype=np.int64)).tolist()) / 2
        isseat = [k for k in range(1, S.d+5) if w2 == S.seat(k)]
        c, p, a, nn = S.describe(w2)
        say(f"     C E_{i} = seat {isseat if isseat else 'none'}; tau-coefs {c}, perp^2 {p}, links {a}")
    for nm, v in (("w", S.w()), ("rho", S.rho()), ("u", S.u()), ("b", S.b())):
        w2 = sp.Matrix((Mn @ np.array([int(2*q) for q in v], dtype=np.int64)).tolist()) / 2
        c, p, a, nn = S.describe(w2)
        say(f"   C {nm} = tau-coefs {c}, perp^2 {p}, links {a}; <C{nm},C{nm}> = {nn} (= <{nm},{nm}> = {S.ip(v, v)})")
    RES[f"E{N}_out_D_perm"] = bool(isperm)
# cut relations at E12
say("\n--- E12 outward turn against the 35 cuts of the row (links, E8)")
Mo12, Mn12 = OUTM[12]
def cut_hits(Mo, kmax=12):
    res = []
    M = np.eye(12, dtype=np.int64)
    for k in range(1, kmax + 1):
        M = Mo @ M
        L_img = [tuple((M @ x).tolist()) for x in n_int]
        E_img = frozenset(map(tuple, (R8I @ M.T).tolist()))
        key = (frozenset(L_img), E_img)
        S = cutkey.get(key)
        lo = [Sx for Sx in subsets if linkset[Sx] == key[0]]
        eo = [Sx for Sx in subsets if E8S[Sx] == E_img]
        # translate of a cut's link set by a common vector
        tr_ = []
        for Sx in subsets:
            Ls = sorted(linkset[Sx])
            for p in Ls:
                X = tuple(a - b for a, b in zip(L_img[0], p))
                if frozenset(tuple(a - b for a, b in zip(l, X)) for l in L_img) == linkset[Sx]:
                    tr_.append((Sx, X)); break
        best = max(((len(E_img & E8S[Sx]), Sx) for Sx in subsets))
        res.append(dict(k=k, cut=S, links_equal=lo, e8_equal=eo, link_translates=[(t[0], any(t[1])) for t in tr_], maxshared=best))
    return res
for nm, Mo in (("outward C_12", Mo12), ("inverse (inward)", S12.tick_order(OUT_ORDER(12)[::-1]))):
    H = cut_hits(Mo)
    say(f"   {nm}: k | cut hit | links equal a cut | E8 equals a cut's | links = a cut's translate by X != 0 (cut, X nonzero) | max roots shared with a cut's E8 (S)")
    for h in H:
        say(f"     {h['k']:2d} | {h['cut']} | {h['links_equal']} | {h['e8_equal']} | {[t for t in h['link_translates'] if t[1]]} | {h['maxshared']}")
    RES[f"cuts_{nm.split()[0]}"] = H
# project tick for comparison
Hc = cut_hits(Mc, 4)
say("   (the nine-reflection tick c for comparison, k=1..4: hits", [h['cut'] for h in Hc], ")")

# ================================================================== 2. the boost at E12
say("\n=== 2. the boost: diagonalising C_12 (outward), 60 digits")
def boost_report(N, tag="", full=True):
    S = STO[N]; Mo, Mn = OUTM[N]; L = S.L
    cp = sp.Matrix(Mn.tolist()).charpoly(x_).as_expr()
    form = sp.cancel((x_**(N-2)*(x_**3 - x_ - 1) + x_**3 + x_**2 - 1)/(x_ - 1))
    fl = sp.factor_list(cp)
    say(f"E{N}: charpoly = {sp.factor(cp)}; equals the CRY-774 formula: {sp.expand(cp - form) == 0}")
    Em, ER = mp.eig(mp.matrix(Mn.tolist()))
    Em = [Em[i] for i in range(N)]
    reals = [(i, mp.re(e)) for i, e in enumerate(Em) if abs(mp.im(e)) < mp.mpf(10)**-40]
    lam_i = max(reals, key=lambda p: p[1]); lam = lam_i[1]
    ilam_i = min(reals, key=lambda p: abs(p[1] - 1/lam))
    # minimal polynomial of lam
    minp = None
    for f, mult in fl[1]:
        if abs(sp.N(sp.Poly(f, x_).eval(sp.Float(str(lam), 50)), 50)) < 1e-30: minp = f
    say(f"   lambda = {mp.nstr(lam, 30)}; 1/lambda = {mp.nstr(Em[ilam_i[0]].real, 30)}; minimal polynomial (degree {sp.degree(minp, x_)}): {minp}")
    # vectors
    G = mp.matrix(S.G.tolist())
    def col(i):
        v = mp.matrix(N, 1)
        for r in range(N): v[r] = ER[r, i]
        # make real
        ph = None
        for r in range(N):
            if abs(v[r]) > mp.mpf(10)**-20: ph = v[r]/abs(v[r]); break
        return v/ph
    vp = col(lam_i[0]); vm = col(ilam_i[0])
    vp = mp.matrix([mp.re(q) for q in vp]); vm = mp.matrix([mp.re(q) for q in vm])
    ipm = lambda x, y: (x.T*G*y)[0]
    wv = mp.matrix([float(q) for q in S.w()]);
    wv = mp.matrix([mp.mpf(int(q)) for q in S.w()])
    if ipm(vp, wv) > 0: vp = -vp
    if ipm(vm, wv) > 0: vm = -vm
    pm = ipm(vp, vm)
    say(f"   <v+,v+> = {mp.nstr(ipm(vp, vp), 5)}, <v-,v-> = {mp.nstr(ipm(vm, vm), 5)} (null); <v+,v-> = {mp.nstr(pm/mp.sqrt(ipm(vp,vp)**2+0) if False else pm, 6)} (nonzero: {abs(pm) > 1e-20}); both future ({mp.nstr(ipm(vp, wv), 6)}, {mp.nstr(ipm(vm, wv), 6)} against w)")
    res = {}
    for nm, v in (("v+ (expanding)", vp), ("v- (contracting)", vm)):
        d = numeric_parts(S, [v[r] for r in range(N)])
        P = d['tau'] + d['perp'] + d['space']
        say(f"   {nm}: positive-norm shares: E8 tau-span {d['tau']/P:.4f}, E8 rest (orthogonal to the four tau) {d['perp']/P:.4f}, link space {d['space']/P:.4f}; the link-time part balances it: {d['time']/P:.6f} (=1)")
        res[nm] = {k: d[k]/P for k in d}
    # plane overlaps
    def planeproj(x):
        x = mp.matrix([mp.mpf(int(q.p))/int(q.q) if hasattr(q, 'p') else mp.mpf(q) for q in x])
        al = ipm(x, vm)/pm; be = ipm(x, vp)/pm
        pl = al*vp + be*vm
        return (ipm(pl, pl), ipm(x, x))
    ov = {}
    for nm, v in (("w", S.w()), ("rho", S.rho()), ("u", S.u()), ("b", S.b())) + tuple((f"tau_{j+1}", S.vec(S.tau[j], [0]*L)) for j in range(4)) + tuple((f"E_{i}", S.seat(i)) for i in range(1, S.d+5)) + tuple((f"n_{j+1}", S.link(j+1)) for j in range(L)):
        pp, nn = planeproj(v); ov[nm] = (pp, nn)
    say("   overlap with the boost plane, <x_plane,x_plane> (and <x,x>): " + "; ".join(f"{k}: {mp.nstr(a, 6)} ({mp.nstr(b_, 4)})" for k, (a, b_) in ov.items()))
    # decomposition of v+ on the row and rho: coefficients on E_a, rho
    coefE = [ipm(vp, mp.matrix([mp.mpf(int(2*q))/2 for q in S.seat(i)])) for i in range(1, S.d+5)]
    coefR = ipm(vp, mp.matrix([mp.mpf(int(2*q))/2 for q in S.rho()])) / (-S.d if S.d else 1)
    say(f"   v+ on the orthonormal seats <v+,E_a> = {[mp.nstr(c, 6) for c in coefE]}; coefficient of rho (v+.rho / <rho,rho>) = {mp.nstr(coefR if S.d else 0, 6)}")
    # rotations
    rot = []
    if full:
        say("   the other eigenvalues (unit circle), angle/pi, share of the plane's positive norm: tau-span | E8 rest | link space | link time (of tau+rest+space):")
        used = set()
        angs = []
        for i, e in enumerate(Em):
            if i in (lam_i[0], ilam_i[0]): continue
            if mp.im(e) > 1e-30 or (abs(mp.im(e)) < 1e-30 and False):
                angs.append(i)
            elif abs(mp.im(e)) < 1e-30:
                angs.append(i)       # real +-1
        for i in angs:
            e = Em[i]; v = [col(i)[r] for r in range(N)]
            d = numeric_parts(S, v); P = d['tau'] + d['perp'] + d['space'] + d['time']
            ang = float(mp.arg(e)/mp.pi)
            say(f"     |lam|-1 = {mp.nstr(abs(e)-1, 3)}, angle/pi = {ang:+.10f}: tau {d['tau']/P:.4f} | rest {d['perp']/P:.4f} | space {d['space']/P:.4f} | time {d['time']/P:.4f}")
            rot.append((ang, {k: d[k]/P for k in d}))
    # lambda numerics
    ll = float(lam)
    say(f"   lambda = {ll:.12f}; lambda^2 = {ll**2:.6f}; lambda^3 = {ll**3:.8f}; log2(lambda) = {np.log2(ll):.8f}; ln lambda = {np.log(ll):.8f}; 1/(2 log2 lambda) = {1/(2*np.log2(ll)):.6f}; 1/log2 lambda = {1/np.log2(ll):.6f}")
    return dict(lam=mp.nstr(lam, 40), minpoly=str(minp), shares=res, rot=rot, overlaps={k: (mp.nstr(a, 12), str(b_)) for k, (a, b_) in ov.items()}, charpoly=str(sp.factor(cp)))
RES["boost"] = {}
for N in (12,):
    RES["boost"][N] = boost_report(N)
# cyclotomic content of the E12 charpoly: orders
cp12 = sp.Matrix(Mn12.tolist()).charpoly(x_).as_expr()
cyc = []
for f, mult in sp.factor_list(cp12)[1]:
    for m in range(1, 61):
        if sp.expand(f - sp.cyclotomic_poly(m, x_)) == 0: cyc.append((m, mult))
say(f"   cyclotomic factors of the E12 charpoly (order, multiplicity): {cyc}; the tick's turning part on E8 has orders 1, 2, 3, 5 only (run 1815) and its E9 part orders 1,2,3,5")
RES["cyclotomic_E12"] = cyc

# ================================================================== 3. places and labels
say("\n=== 3. the E12 turn on places: C(lambda + x) = label' + place' (outward C_12 = (4-cycle)(tick))")
D12 = Mn12[8:, 8:]; B12 = Mn12[:8, 8:]; C12x = Mn12[8:, :8]; A12 = Mn12[:8, :8]
say("link block D (new place coordinates a' = D a + Cx z):\n" + str(D12))
say("links -> E8 block B (columns = E8 root-coordinates of the label shift of n_j):\n" + str(B12))
say("E8 -> links block Cx (rows = link coordinates):\n" + str(C12x))
say("A (E8->E8) = the tick's projection on E8: order", next(k for k in range(1, 61) if (np.linalg.matrix_power(A12, k) == np.eye(8, dtype=np.int64)).all()))
say("place map on link coordinates alone (z = 0): a'_1 = a_2+a_3+a_4 ... exact rows of D:")
for r in range(4): say(f"   a'_{r+1} = " + " + ".join(f"{D12[r, c]}*a_{c+1}" for c in range(4) if D12[r, c]))
say("   T' = sum a' as a function of (a, z): T' = " + " + ".join(f"{int(D12[:, c].sum())}*a_{c+1}" for c in range(4)) + " + <Cx-sum, z> with Cx column sums (E8 root coords of z): " + str(C12x.sum(0).tolist()))

# ---- 3b: the turn as (4-cycle of links) x (tick)
Kn = S12.new(S12.Sx[12] @ S12.Sx[11] @ S12.Sx[10]); Tn = S12.new(Mc)
say("\n--- 3b: C_12 = K * tick with K = s_12 s_11 s_10 (applied 10, 11, 12 after the tick), in the basis (E8, links)")
say(f"   C_12 = K c: {(Kn @ Tn == Mn12).all()}; K fixes E8 pointwise: {(Kn[:8,:8] == np.eye(8, dtype=np.int64)).all() and not Kn[:8,8:].any() and not Kn[8:,:8].any()}; K on links (rows a', cols a):\n{Kn[8:,8:]}")
Dt = Tn[8:, 8:]
say(f"   tick's own link block (c n_j = n_j + (tau_3 - tau_4 + n_1) for j >= 2):\n{Dt}\n   tick's E8->links block rows: {Tn[8:, :8].tolist()}")
RES["K_c"] = True
# powers: C^k on links, w, rho; C^4 and C^30
for k in (2, 3, 4, 8, 12):
    Mk_ = np.linalg.matrix_power(Mn12, k)
    Dk = Mk_[8:, 8:]; Bk = Mk_[:8, 8:]
    cols = {tuple(Bk[:, j].tolist()) for j in range(4)}
    say(f"   C^{k}: link block = {Dk.tolist()}; distinct E8 shifts of links {len(cols)}; C^{k} w = links {(Mk_ @ np.array(list(np.zeros(8, dtype=np.int64)) + [1,1,1,1]))[8:].tolist()}, E8 part {(Mk_ @ np.array(list(np.zeros(8, dtype=np.int64)) + [1,1,1,1]))[:8].tolist()}")
# the four turns as shear^4 ?
D4 = np.linalg.matrix_power(D12, 4)
say(f"   D^4 = {D4.tolist()}; is D^4 = identity: {(D4 == np.eye(4, dtype=np.int64)).all()}; eigenvalues of D: {np.round(np.linalg.eigvals(D12.astype(float)), 6).tolist()}")
RES["D"] = D12.tolist(); RES["D4"] = D4.tolist()
# world line of a body at rest: the staircase 'one hop on each link in turn' vs the turn's action on a place
say("   a place x = n_1 (one hop) and its images under the turn (label 0): ")
v = np.zeros(12, dtype=np.int64); v[8] = 1
for k in range(1, 9):
    v = Mn12 @ v
    a = v[8:]; z = v[:8]
    say(f"     C^{k} n_1: links {a.tolist()}, T = {a.sum()}, E8 part {z.tolist()}, norm {int(v @ S12.Gs.tolist() @ v) if False else int(v @ np.array(S12.G) @ v)}")

# ================================================================== 4. growth: electron roots
say("\n=== 4. growth: C_12^k on real roots at the origin")
eroots = [r for r in R8 if copy_of(r) is not None and name(r) == 'e']
say(f"   electron roots (name 'e', the four copies): {len(eroots)}; roots of E8 total {len(R8I)}")
Gnp = np.array(S12.G)
def worldline(z0, K=60):
    v = np.concatenate([np.array(z0, dtype=np.int64), np.zeros(4, dtype=np.int64)])
    rows = []
    for k in range(0, K+1):
        z = v[:8]; a = v[8:]
        nz = int(z @ S12.C8 @ z); xx = int(a @ (np.eye(4, dtype=np.int64) - np.ones((4, 4), dtype=np.int64)) @ a)
        tau2 = -xx
        assert nz + xx == 2, (k, nz, xx)
        rows.append((k, nz, tau2, int(a.sum()), a.tolist(), z.tolist()))
        v = Mn12 @ v
    return rows
lam12 = float(RES["boost"][12]["lam"][:25]) if False else float(mp.mpf(RES["boost"][12]["lam"]))
for z0 in eroots[:1]:
    rows = worldline(z0)
    say(f"   electron root E8 coords {tuple(int(q) for q in z0[:8])}; each C^k r is a real root (|z|^2 - tau^2 = 2 checked k = 0..60)")
    say("     k | |E8 part|^2 | tau^2 = -<x,x> | T = sum a | link coordinates | ratios |z|^2_k/|z|^2_(k-1), T_k/T_(k-1)")
    for r in rows:
        k = r[0]
        if k <= 14 or k % 5 == 0:
            rz = rows[k][1]/rows[k-1][1] if k > 0 and rows[k-1][1] else float('nan')
            rt = rows[k][3]/rows[k-1][3] if k > 0 and rows[k-1][3] else float('nan')
            say(f"     {k:2d} | {r[1]} | {r[2]} | {r[3]} | {r[4]} | {rz:.5f}, {rt:.5f}")
    RES["electron_worldline"] = [(r[0], r[1], r[2], r[3], r[4]) for r in rows]
    k1, k2 = 50, 60
    gz = (rows[k2][1]/rows[k1][1])**(1/(k2-k1)); gt = (rows[k2][3]/rows[k1][3])**(1/(k2-k1)) if rows[k1][3] else None
    say(f"   growth per turn k=50..60: E8-part norm^2 x{gz:.6f} (lambda^2 = {lam12**2:.6f}); tau^2 x{(rows[k2][2]/rows[k1][2])**(1/(k2-k1)):.6f}; T x{gt if gt is None else round(gt, 6)} (lambda = {lam12:.6f}); doubling of the norms: {np.log(2)/np.log(gz):.4f} turns; of T: {np.log(2)/np.log(gt) if gt else None}")
# all 240 roots
ratios = []
for z0 in R8I:
    rows = worldline(z0[:8], 60)
    ratios.append(((rows[60][1]/rows[50][1])**0.1 if rows[50][1] else 0.0, rows[60][1]))
gr = np.array([r[0] for r in ratios])
say(f"   all 240 roots at the origin: growth/turn of the E8-part norm^2 over k=50..60: min {gr.min():.6f}, max {gr.max():.6f}; number within 1e-3 of lambda^2: {(abs(gr - lam12**2) < 1e-3).sum()}; stuck (norm^2 not growing): {(gr < 1.1).sum()}")
RES["growth_all240"] = dict(min=float(gr.min()), max=float(gr.max()), n_lambda2=int((abs(gr - lam12**2) < 1e-3).sum()))
# a place at rest with no label? the vector w and a link: T growth of a body 'at rest' along w
v = np.concatenate([np.zeros(8, dtype=np.int64), np.ones(4, dtype=np.int64)])
say("   w (the world-line direction of a body at rest) under the turn: T_k, E8 part norm^2 (null vector n_1 for comparison)")
for nm, v0 in (("w", v), ("n_1", np.array([0]*8 + [1, 0, 0, 0], dtype=np.int64)), ("b", np.array(list(Tvec) + [0]*4, dtype=np.int64))):
    u_ = v0.copy(); rr = []
    for k in range(0, 41):
        a = u_[8:]; z = u_[:8]
        rr.append((k, int(z @ S12.C8 @ z), int(a.sum()), int(u_ @ Gnp @ u_)))
        u_ = Mn12 @ u_
    say(f"     {nm}: k=0..: " + "; ".join(f"{r[0]}: |z|^2 {r[1]}, T {r[2]}, norm {r[3]}" for r in rr if r[0] in (0, 1, 2, 3, 4, 8, 12, 20, 30, 40)))
    RES[f"growth_{nm}"] = rr

# ================================================================== 5. E10, E11, E13, E16 boost reports
say("\n=== 5. the same at E10, E11, E13, E16")
for N in (10, 11, 13, 16):
    RES["boost"][N] = boost_report(N, full=(N in (10, 11)))
    S = STO[N]; Mo, Mn = OUTM[N]
    eroots_ = eroots[0]
    v = np.concatenate([np.array(eroots_[:8], dtype=np.int64), np.zeros(S.L, dtype=np.int64)])
    rr = []
    for k in range(61):
        z = v[:8]; a = v[8:]
        rr.append((k, int(z @ S.C8 @ z), int(a.sum())))
        v = Mn @ v
    gz = (rr[60][1]/rr[50][1])**0.1
    say(f"   E{N}: electron-root world line: |z|^2 at k = 0, 10, 20, 60: {[rr[k][1] for k in (0, 10, 20, 60)]}; T: {[rr[k][2] for k in (0, 10, 20, 60)]}; growth/turn over 50..60 {gz:.6f} (lambda^2 = {float(mp.mpf(RES['boost'][N]['lam']))**2:.6f})")

# ================================================================== 6. orientations of E12
say("\n=== 6. 32 orientations of E12's diagram (2^11 = 2048): which statements change")
def order12(bits):
    before = {k: set() for k in range(1, 13)}
    for (a, b_), s_ in zip(EDG_HUB, bits):
        if s_: before[b_].add(a)
        else: before[a].add(b_)
    order = []; left = set(range(1, 13))
    while left:
        nxt = sorted(k for k in left if before[k] <= set(order)); order.append(nxt[0]); left.remove(nxt[0])
    return order
def orient12(order):
    pos = {k: i for i, k in enumerate(order)}
    return tuple(1 if pos[a] < pos[b_] else 0 for a, b_ in EDG_HUB)
assert orient12(OUT_ORDER(12)) == (1,)*11
named = {"all outward (the project's, extended)": (1,)*11, "all inward (inverse)": (0,)*11}
for tail in itertools.product((1, 0), repeat=3):
    if tail != (1, 1, 1): named[f"tick outward, tail (9-10,10-11,11-12) = {''.join(map(str, tail))}"] = (1,)*8 + tail
bip_even = orient12([1, 4, 6, 8, 10, 12, 2, 3, 5, 7, 9, 11]); bip_odd = orient12([2, 3, 5, 7, 9, 11, 1, 4, 6, 8, 10, 12])
named["bipartite, even class first"] = bip_even; named["bipartite, odd class first"] = bip_odd
rng = random.Random(1821)
allbits = list(itertools.product((1, 0), repeat=11))
pool = [b_ for b_ in allbits if b_ not in named.values()]
rng.shuffle(pool)
sample = list(named.items()) + [(f"random {i+1}", b_) for i, b_ in enumerate(pool[:32 - len(named)])]
assert len(sample) == 32
# one flip checked
bt_ = (1,)*11
M_flip = Sm[4] @ Mo12 @ Sm[4]
say(f"   conjugacy, one flip: s_4 C_12 s_4 = C of the order 2,3,5,1,6,7,8,9,10,11,12,4: {(M_flip == S12.tick_order([2,3,5,1,6,7,8,9,10,11,12,4])).all()}; its orientation bits {''.join(map(str, orient12([2,3,5,1,6,7,8,9,10,11,12,4])))}")
cp_ref = sp.Matrix(Mn12.tolist()).charpoly(x_).as_expr()
Rin = np.array(R8I)
Ld_hdr = "orientation | bits | charpoly same | link block D | #distinct E8 shifts | rank(E8->L) | roots kept in E8 | cut hits k=1..12 (equal; translate) | v+ shares tau/rest/space | w overlap with plane | electron growth/turn"
say("   " + Ld_hdr)
sample_rows = []
for nm, bt in sample:
    od = order12(bt); Mo = S12.tick_order(od); Mn = S12.new(Mo)
    same = (sp.Matrix(Mn.tolist()).charpoly(x_).as_expr() - cp_ref) == 0
    D = Mn[8:, 8:]; B = Mn[:8, 8:]; Cx = Mn[8:, :8]
    isperm = bool(((D >= 0).all() and (D.sum(0) == 1).all() and (D.sum(1) == 1).all()))
    if isperm:
        perm = [int(np.argmax(D[:, j])) for j in range(4)]
        seen_ = set(); ct = []
        for j in range(4):
            if j in seen_: continue
            c_ = 0; q = j
            while q not in seen_: seen_.add(q); q = perm[q]; c_ += 1
            ct.append(c_)
        dtxt = f"perm cycles {sorted(ct)}"
    else:
        dtxt = f"not a permutation (nonzeros {int((D != 0).sum())}, det {round(np.linalg.det(D))})"
    # shear / shift description
    nsh = len({tuple(B[:, j].tolist()) for j in range(4)})
    rk = int(np.linalg.matrix_rank(Cx))
    keep = int(sum(1 for r in Rin if not (Cx @ r[:8]).any()))
    H = cut_hits(Mo)
    eq = [h['k'] for h in H if h['cut'] is not None]
    lo = [h['k'] for h in H if h['links_equal']]
    tr_ = [h['k'] for h in H if any(t[1] for t in h['link_translates'])]
    # boost vectors (float)
    Ef, ERf = np.linalg.eig(Mn.astype(float))
    ri = [i for i in range(12) if abs(Ef[i].imag) < 1e-9]
    ip_ = max(ri, key=lambda i: Ef[i].real); vp = ERf[:, ip_].real
    im_ = min(ri, key=lambda i: Ef[i].real if Ef[i].real > 0 else 9); vm = ERf[:, im_].real
    Gf = np.array(S12.G, dtype=float)
    wv = np.array([0]*8 + [1]*4, dtype=float)
    if vp @ Gf @ wv > 0: vp = -vp
    if vm @ Gf @ wv > 0: vm = -vm
    d = numeric_parts(S12, list(vp)); Pp = d['tau'] + d['perp'] + d['space']
    pm = vp @ Gf @ vm
    al = (wv @ Gf @ vm)/pm; be = (wv @ Gf @ vp)/pm
    pl = al*vp + be*vm; wov = (pl @ Gf @ pl)/(wv @ Gf @ wv)
    v0 = np.concatenate([np.array(eroots[0][:8], dtype=np.int64), np.zeros(4, dtype=np.int64)])
    v1 = v0.copy(); r_ = []
    for k in range(61):
        r_.append(int(v1[:8] @ S12.C8 @ v1[:8])); v1 = Mn @ v1
    gz = (r_[60]/r_[50])**0.1
    Dch = str(sp.factor(sp.Matrix(D.tolist()).charpoly(x_).as_expr()))
    Dsame = bool((D == D12).all()); Bsame = bool((B == B12).all()); Csame = bool((Cx == C12x).all())
    row = dict(name=nm, Dchar=Dch, Dsame=Dsame, Bsame=Bsame, Csame=Csame, bits=''.join(map(str, bt)), order=od, same=bool(same), D=dtxt, shifts=nsh, rankCx=rk, keep=keep, hits=eq, linkeq=lo, transl=tr_,
               shares=[round(d['tau']/Pp, 4), round(d['perp']/Pp, 4), round(d['space']/Pp, 4)], wov=round(float(wov), 6), growth=round(gz, 5), lam=round(float(Ef[ip_].real), 6))
    sample_rows.append(row)
    say(f"   {nm} | {row['bits']} | {same} | {dtxt} | {nsh} | {rk} | {keep} | cuts {eq}, links-only {lo}, translates {tr_} | {row['shares']} | {row['wov']} | {row['growth']}")
RES["orientations"] = sample_rows
say(f"   link block D equal to the outward one: {sum(r['Dsame'] for r in sample_rows)} of 32; B equal: {sum(r['Bsame'] for r in sample_rows)}; Cx equal: {sum(r['Csame'] for r in sample_rows)}; charpoly of D values: {sorted({r['Dchar'] for r in sample_rows})}")
say(f"   distinct values over the 32: link block types {sorted({r['D'] for r in sample_rows})}; rank(E8->L) {sorted({r['rankCx'] for r in sample_rows})}; roots kept {sorted({r['keep'] for r in sample_rows})}; v+ shares (tau, rest, space) {len({tuple(r['shares']) for r in sample_rows})} distinct; w overlaps {len({r['wov'] for r in sample_rows})} distinct; all charpolys same {all(r['same'] for r in sample_rows)}; growth values {sorted({r['growth'] for r in sample_rows})}")
say(f"\nruntime {time.time()-t0:.0f} s")
open('<local-path>', 'w').write("\n".join(out))
json.dump(RES, open('<local-path>', 'w'), default=lambda o: str(o), indent=0)

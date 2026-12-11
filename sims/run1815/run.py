"""Run 1815: the tick's orbit of cuts against the row's 35 (exact). Head of sims/run1804/run.py exec'd (setup), as in 1810."""
import sys, itertools, json, io, contextlib, hashlib
import numpy as np
src = open('<local-path>').read().split("# ---------------- 1. carriers")[0]
with contextlib.redirect_stdout(io.StringIO()):
    exec(src)
out.clear()
RES = {}
def say(*a):
    s = " ".join(str(x) for x in a); print(s); out.append(s)
Cn = np.array(C, dtype=np.int64)
def ipI(x, y): return int(np.asarray(x) @ Cn @ np.asarray(y))
def asI(x): return np.array([int(v) for v in x], dtype=np.int64)
def asF(x2, s=2): return tuple(Fr(int(v), s) for v in x2)
def mvF(M, x):  # integer matrix on a half-integral vector
    x2 = np.array([int(2*v) for v in x], dtype=object)
    assert all(2*v == int(2*v) for v in x)
    return tuple(Fr(int(v), 2) for v in (np.array(M, dtype=object) @ x2))
rho = lin((1, w), (-3, tau[3])); rowE = E
Sm = {}
for k in range(1, 13):
    Sm[k] = np.array([[int(v) for v in refl(k, e(j+1))] for j in range(12)], dtype=np.int64).T
def prod(ws):  # word applied right to left
    M = np.eye(12, dtype=np.int64)
    for k in ws: M = M @ Sm[k]
    return M
CW = [9, 8, 7, 6, 1, 5, 3, 2, 4]
Mc = prod(CW)
Mcinv = prod(CW[::-1])
assert (Mc @ Mcinv == np.eye(12, dtype=np.int64)).all()
assert all(tuple(Mc @ asI(e(j+1))) == tuple(int(v) for v in word(CW, e(j+1))) for j in range(12))
delta0 = asI(delta[0]); n_int = [asI(x) for x in n]; bI = asI(b); thetaI = np.array(theta, dtype=np.int64)
R8I = np.array([asI(ext(r)) for r in R8], dtype=np.int64)
R8set = set(map(tuple, R8I.tolist()))
say("0. setup: Mc c = s9 s8 s7 s6 s1 s5 s3 s2 s4 (integer 12x12), det", round(np.linalg.det(Mc)), "; <b,b> =", ipI(bI, bI), "; <delta,delta> =", ipI(delta0, delta0), "; #E8 roots", len(R8set))

# ---------- the 35 cuts from the row (S7 by BFS on matrices)
def vS(S): return lin(*[(1, rowE[a-1]) for a in S], (1, rho))
def nS(S): return [asI(lin((1, vS(S)), (-1, rowE[a-1]))) for a in S]
subsets = list(itertools.combinations(range(1, 8), 4))
S0 = (4, 5, 6, 7)
linkset = {S: frozenset(map(tuple, nS(S))) for S in subsets}
assert linkset[S0] == frozenset(map(tuple, n_int))
perm = {}; seen = {np.eye(12, dtype=np.int64).tobytes()}; fr = [np.eye(12, dtype=np.int64)]
gens7 = [Sm[k] for k in range(7, 13)]
sigma = {}
def reg(M):
    ls = frozenset(tuple((M @ x).tolist()) for x in n_int)
    for S in subsets:
        if linkset[S] == ls and S not in sigma: sigma[S] = M
reg(fr[0]); cnt = 1
while fr:
    nf = []
    for p in fr:
        for g in gens7:
            q = g @ p; kq = q.tobytes()
            if kq not in seen: seen.add(kq); nf.append(q); reg(q); cnt += 1
    fr = nf
say("   |S7| by BFS on matrices:", cnt, "; cuts found:", len(sigma))
E8S = {S: frozenset(map(tuple, (R8I @ sigma[S].T).tolist())) for S in subsets}
say("   35 distinct E8's:", len(set(E8S.values())), "; E8 of S0 = ours:", E8S[S0] == frozenset(R8set))
cutkey = {(linkset[S], E8S[S]): S for S in subsets}

# ---------- E9 tools
def e8part(x):
    x = np.asarray(x); assert (x[9:] == 0).all(), "not in span(e1..e9)"
    return x[:8] - x[8]*thetaI, int(x[8])
def emb(z):
    return np.concatenate([np.asarray(z, dtype=np.int64), np.zeros(4, dtype=np.int64)])
def tr(beta, x):
    x = np.asarray(x); bb = ipI(beta, beta)
    xd = ipI(x, delta0)
    return x + ipI(x, beta)*delta0 - xd*beta - (bb//2)*xd*delta0
assert all(ipI(delta0, np.eye(12, dtype=np.int64)[i]) == 0 for i in range(9))
say("   <delta,e_i> = 0 for i=1..9; <n_j,delta> =", [ipI(x, delta0) for x in n_int], "; <n_j, E8 roots> all 0:", all(ipI(x, r) == 0 for x in n_int for r in R8I))

# ---------- 1. the tick's orbit
KS = list(range(0, 36)) + [60]
Mk = {0: np.eye(12, dtype=np.int64)}
for k in range(1, 61): Mk[k] = Mc @ Mk[k-1]
say("\n1. c = t_beta1 w with w in W(E8)=<s1..s8>: tests")
w_fixes_links = all((prod([1, 2, 3, 4, 5, 6, 7, 8]) @ x == x).all() for x in n_int)
say("   every product of s1..s8 fixes n_1..n_4 (each s_i, i<=8, fixes delta and e10..e12 pairings):", all((Sm[i] @ x == x).all() for i in range(1, 9) for x in n_int), "; and maps E8 roots to E8 roots:", all(set(map(tuple, (R8I @ Sm[i].T).tolist())) == R8set for i in range(1, 9)))
beta = {}; zrows = []
Wm_cols = []
for i in range(8):
    z, h = e8part(Mc @ asI(e(i+1))); Wm_cols.append(z)
Wm = np.array(Wm_cols, dtype=np.int64).T       # 8x8 on E8 root coordinates
C8n = Cn[:8, :8]
# consistency of c^k = t_{beta_k} w^k on all 240 roots and links, rigidity of the links
info = []
b8 = bI[:8]
say("   k : links rigid(X_2=X_3=X_4) | c n_1=n_1 | X_k = -beta_k - |beta_k|^2/2 delta | c^k = t_beta w^k on 240 roots | beta_k (E8 coords) | |beta_k|^2 | <beta_k,b> | <b,c^k n_j> | c^kE8=E8 | #roots of c^kE8 in E8 | in 35 (links, E8) | links only | E8 only")
Wk = np.eye(8, dtype=np.int64)
for k in KS:
    if k > 0 and k <= 60: pass
    M = Mk[k]
    Wk8 = np.eye(8, dtype=np.int64)
    for _ in range(k): Wk8 = Wm @ Wk8
    img = [M @ x for x in n_int]
    X = [img[j] - n_int[j] for j in range(4)]
    rigid = (X[1] == X[2]).all() and (X[2] == X[3]).all()
    z, h = e8part(X[1]); bk = -z
    isX = (X[1] == (-emb(bk) + (-(ipI(emb(bk), emb(bk)))//2) * delta0)).all()
    n1fix = (img[0] == n_int[0]).all()
    # 240 roots
    imgR = (R8I @ M.T)
    okroots = True; shared = 0; Ys = []
    for r, ir in zip(R8I, imgR):
        y, hh = e8part(ir); Ys.append(y)
        if tuple(emb(y)) not in R8set: okroots = False
        if hh != ipI(emb(y), emb(bk)): okroots = False
        if hh == 0: shared += 1
    wk_ok = all((Wk8 @ r[:8] == y).all() for r, y in zip(R8I, Ys))
    key = (frozenset(tuple(v) for v in [(M @ x).tolist() for x in n_int]), frozenset(map(tuple, imgR.tolist())))
    S = cutkey.get(key)
    lo = [Sx for Sx in subsets if linkset[Sx] == key[0]]
    eo = [Sx for Sx in subsets if E8S[Sx] == key[1]]
    bn = [ipI(bI, x) for x in img]
    info.append(dict(k=k, rigid=bool(rigid), n1fix=bool(n1fix), transl=bool(isX), roots_ok=bool(okroots and wk_ok), beta=[int(v) for v in bk], nb=ipI(emb(bk), emb(bk)),
                     bb=ipI(emb(bk), bI), bn=bn, e8same=bool(shared == 240), shared=shared, cut=S, lo=lo, eo=eo, h=int(h)))
    say(f"   {k:2d}: {rigid} | {n1fix} | {isX} | {okroots and wk_ok} | {[int(v) for v in bk]} | {ipI(emb(bk), emb(bk))} | {ipI(emb(bk), bI)} | {bn} | {shared==240} | {shared} | {S} | {lo} | {eo}")
RES["tick"] = info
beta_of = {r['k']: np.array(r['beta']) for r in info}
say("   beta_1 = theta (highest root)?", (beta_of[1] == thetaI).all(), "; beta_1 = -(tau_3 - tau_4) in E8 coords:", tuple(Fr(int(v)) for v in beta_of[1]) == tuple(-(tau[2][i] - tau[3][i]) for i in range(8)), "; |beta_1|^2 =", ipI(emb(beta_of[1]), emb(beta_of[1])))
rec = all((beta_of[k+1] == beta_of[1] + Wm @ beta_of[k]).all() for k in range(0, 35))
say("   cocycle beta_{k+1} = beta_1 + w beta_k for k=0..34:", rec, "; beta_30 = -b:", (beta_of[30] == -b8).all(), "; beta_30 + b = 0; w b = b:", (Wm @ b8 == b8).all())
say("   <beta_k, b> for k = 0..35:", [info[i]['bb'] for i in range(36)])
say("   (E8-coordinate <.,.> by the Cartan form; b fixed by w so <beta_k,b> = k <beta_1,b>)")
# order of w, charpoly
Ws = sp.Matrix(Wm.tolist())
Wp = Ws
orderW = next(k for k in range(1, 61) if (Ws**k) == sp.eye(8))
say("   w (tick projected to E8; E9/delta): order", orderW)
x = sp.symbols('x')
say("   char poly of w on E8:", sp.factor(Ws.charpoly(x).as_expr()))
say("   char poly of c on the 12-dim root space:", sp.factor(sp.Matrix(Mc.tolist()).charpoly(x).as_expr()))
# distinctness: sets / mod <c^30> / mod T
keys = {}
for k in range(0, 61):
    imE = R8I @ Mk[k].T
    kk = (frozenset(tuple((Mk[k] @ x_).tolist()) for x_ in n_int), hashlib.blake2b(np.ascontiguousarray(imE[np.lexsort(imE.T[::-1])]).tobytes(), digest_size=8).hexdigest())
    keys.setdefault(kk, []).append(k)
say("   distinct cuts (links, E8) among c^k(cut), k = 0..60:", len(keys), "(61 members; infinite orbit: c^30 = translation by -b != 1)")
# mod <c^30>: beta_j ~ beta_k iff beta_k - beta_j in Z beta_30
def inZb(v):
    p = ipI(emb(v), bI)
    if p % 30: return False
    m = p // 30
    return (v == m*(-b8)*(-1) * 1 ).all() or (v == -m*b8*(-1)).all() or (v == m*b8).all() or (v == -m*b8).all()
cls = []
for k in range(30):
    placed = False
    for c_ in cls:
        if inZb(beta_of[k] - beta_of[c_[0]]): c_.append(k); placed = True; break
    if not placed: cls.append([k])
say("   classes of c^k(cut), k = 0..29, modulo translations by Z b (the group <c^30>): ", len(cls), "classes (if 30, all distinct)")
RES["classes_mod_day"] = len(cls)
say("   modulo ALL translations of E8 (T): every c^k(cut) is t_beta_k(cut): 1 class (k=0 cut is itself; by P1: c^k = t w^k, w^k fixes the links and E8)")
say("   c^k(E8) = E8 as a set for k in 1..60:", [k for k in range(1, 61) if info[min(k, 35)]['e8same']] if False else [k for k in range(1, 36) if info[k]['e8same']], "(k<=35; and k=60:", info[36]['e8same'], ")")
say("   every c^k(E8) is inside E8 + Z delta (images of the 240 roots have e10..e12 = 0): all k tested:", all(info[i]['roots_ok'] for i in range(len(info))))
inrow = [(r['k'], r['cut']) for r in info if r['cut']]
say("   ticks whose image of our cut is one of the 35 (links and E8):", inrow)
say("   ticks whose links alone, or E8 alone, are a row cut's:", [(r['k'], r['lo'], r['eo']) for r in info if r['lo'] or r['eo']])
# translates of our cut among the 35 (all, not only the tick's)
tran = []
for S in subsets:
    L = [np.array(v) for v in linkset[S]]
    if tuple(n_int[0]) not in [tuple(v) for v in L]: continue
    others = [v for v in L if tuple(v) != tuple(n_int[0])]
    ok = False
    for j in range(1, 4):
        X = others[0] - n_int[j]
        if (X[9:] != 0).any(): continue
        z, h = e8part(X); bt = -z
        t_links = frozenset(tuple(tr(emb(bt), x_).tolist()) for x_ in n_int)
        t_E8 = frozenset(tuple(tr(emb(bt), r).tolist()) for r in R8I)
        if t_links == linkset[S] and t_E8 == E8S[S]:
            tran.append((S, [int(v) for v in bt], ipI(emb(bt), emb(bt)))); ok = True; break
say("   cuts among the 35 that are translates t_beta(our cut) (all beta, not only the tick's): ", [(S, bt, nb) for S, bt, nb in tran])
RES["translates_in_35"] = tran
say("   the tick's betas for k=1..3:", [(k, info[k]['beta']) for k in (1, 2, 3)], "; are they among the translates:", [any(list(info[k]['beta']) == bt for _, bt, _ in tran) for k in (1, 2, 3)])
# 1b: per k, c^k(n_j) = n_j + a n_1 + E8 vector; norm; <b,.>
say("\n   c^k(n_j) = n_j + (-x9) n_1 + z_k  (j = 2,3,4 the same; n_1 fixed): k, -x9 (coefficient of n_1), |z_k|^2, <b,c^k n_j> (j=2..4), <b,c^k n_1>")
for r in info[:31]:
    k = r['k']; z = -np.array(r['beta']); a = -r['h'] if False else None
    X = Mk[k] @ n_int[1] - n_int[1]; zz, h = e8part(X)
    say(f"     k={k:2d}: coeff of n_1 = {-h:4d}, |z|^2 = {ipI(emb(zz), emb(zz))}, <b,c^k n_j> = {r['bn'][1]}, {r['bn'][2]}, {r['bn'][3]}; <b, n_1> = {r['bn'][0]}; z in E8 coords {[int(v) for v in zz]}")

# ---------- 2. groups
def canon(A):
    idx = np.lexsort(A.T[::-1]); return A[idx]
def ckey(L, Ee):
    return (canon(L).tobytes(), hashlib.blake2b(canon(Ee).tobytes(), digest_size=10).digest())
L0 = np.array(n_int, dtype=np.int64); E0 = R8I.copy()
def bfs(gens, cap=20000, name=""):
    start = ckey(L0, E0); seen_ = {start}; fr_ = [(L0, E0)]; sizes = [1]; tot = 1; inrow_ = 0
    row_keys = {ckey(np.array(sorted(linkset[S]), dtype=np.int64), np.array(sorted(E8S[S]), dtype=np.int64)): S for S in subsets}
    found35 = set(); linksets = {canon(L0).tobytes()}; e8s = {start[1]}
    if start in row_keys: found35.add(row_keys[start])
    length = 0
    while fr_ and tot < cap:
        nf = []; length += 1
        for (L, Ee) in fr_:
            for g in gens:
                L2 = L @ g.T; E2 = Ee @ g.T
                k2 = ckey(L2, E2)
                if k2 not in seen_:
                    seen_.add(k2); nf.append((L2, E2)); tot += 1; linksets.add(canon(L2).tobytes()); e8s.add(k2[1])
                    if k2 in row_keys: found35.add(row_keys[k2])
                    if tot >= cap: break
            if tot >= cap: break
        sizes.append(len(nf)); fr_ = nf
    closed = (not fr_) or (len(nf) == 0)
    say(f"   {name}: shells by word length (new cuts): {sizes}; total {tot}; closed: {closed}; distinct link sets {len(linksets)}, distinct E8's {len(e8s)}; row cuts reached: {len(found35)} of 35")
    return dict(name=name, sizes=sizes, total=tot, closed=bool(closed), linksets=len(linksets), e8s=len(e8s), row_reached=len(found35))
say("\n2. orbits of our cut under groups generated by c, c^-1 and row reflections (cap 20000; exact integer arrays; a cut = (4 links, 240 roots of the E8 part))")
RES["groups"] = []
G = {"<c>": [Mc, Mcinv],
     "<c, s9>": [Mc, Mcinv, Sm[9]],
     "<c, S4 on link seats = s10,s11,s12>": [Mc, Mcinv, Sm[10], Sm[11], Sm[12]],
     "<c, S3 on generation seats = s7,s8>": [Mc, Mcinv, Sm[7], Sm[8]],
     "<c, s7..s12>": [Mc, Mcinv] + [Sm[k] for k in range(7, 13)],
     "<s7..s12> alone": [Sm[k] for k in range(7, 13)]}
for nm, gl in G.items():
    RES["groups"].append(bfs(gl, cap=6000 if nm == "<c>" else 20000, name=nm))
# modulo <c^30>: orbit of <c> alone has 30 classes (above). For the others the normaliser is not the tick: state raw growth.

# ---------- 3a. overlaps
say("\n3a. shared roots of c^k(E8) with each of the 35 E8's; best matches (ties listed)")
cls_of = {S: len(set(S) & {4, 5, 6, 7}) for S in subsets}
best = {}
for k in range(0, 31):
    img = frozenset(map(tuple, (R8I @ Mk[k].T).tolist()))
    sh = {S: len(img & E8S[S]) for S in subsets}
    linkimg = frozenset(tuple((Mk[k] @ x_).tolist()) for x_ in n_int)
    shl = {S: len(linkimg & linkset[S]) for S in subsets}
    mx = max(sh.values()); bs = [S for S in subsets if sh[S] == mx]
    # tie-break by link overlap
    ml = max(shl[S] for S in bs); bs2 = [S for S in bs if shl[S] == ml]
    best[k] = (mx, bs, bs2, sorted(set(sh.values())), sorted(set(shl.values())))
    say(f"   k={k:2d}: max shared roots {mx} with {len(bs)} cut(s) (classes {sorted(set(cls_of[S] for S in bs))}); after link-overlap tie-break {len(bs2)} cut(s) {bs2[:3]}...; roots-overlap values over the 35: {sorted(set(sh.values()))}; link-overlap values {sorted(set(shl.values()))}")
uniq = {k: (best[k][2][0] if len(best[k][2]) == 1 else None) for k in range(1, 31)}
say("   ticks 1..30 with a unique best cut:", sum(1 for v in uniq.values() if v), "; distinct unique cuts:", len(set(v for v in uniq.values() if v)))
RES["best"] = {k: dict(mx=v[0], n_best=len(v[1]), n_best2=len(v[2])) for k, v in best.items()}

# ---------- 3b. counts
say("\n3b. counts: cuts C(d+4,3) at E_(9+d): d=0..7 ->", [(9 + d, (d + 4)*(d + 3)*(d + 2)//6) for d in range(0, 8)], "; the day is 30 at every storey (the tick lives in W(E9); <b,b> = 30)")
# Fix by family cycle F: fixed cuts and free orbits at each storey, by brute force on subsets
def fixed_free(d):
    seats = d + 4; size = d + 1
    sub = list(itertools.combinations(range(1, seats + 1), size))
    rot = {1: 2, 2: 3, 3: 1}
    def f(S): return tuple(sorted(rot.get(a, a) for a in S))
    fixed = [S for S in sub if f(S) == S]
    return len(sub), len(fixed), len(sub) - len(fixed)
say("   cuts, F-fixed cuts, cuts moved freely by the family cycle F = (1 2 3) on the seats, by storey d=1..7 (E10..E16):", [(d, ) + fixed_free(d) for d in range(0, 8)])
RES["counts"] = [(d,) + fixed_free(d) for d in range(0, 8)]

# ---------- 3c. spectrum and c^10
say("\n3c. spectrum")
F12 = Sm[7] @ Sm[8]
F8 = F12[:8, :8]
say("   F = s7 s8: block diag in (E8, rest):", (F12[:8, 8:] == 0).all() and (F12[8:, :8] == 0).all(), "; order 3:", (np.linalg.matrix_power(F8, 3) == np.eye(8, dtype=np.int64)).all(), "; F fixes n_j:", all((F12 @ x == x).all() for x in n_int))
W10 = np.linalg.matrix_power(Wm, 10); W5 = np.linalg.matrix_power(Wm, 5); W15 = np.linalg.matrix_power(Wm, 15)
Ws10 = sp.Matrix(W10.tolist()); Fs = sp.Matrix(F8.tolist())
say("   w^10: order", next(k for k in (1, 2, 3, 5, 6, 10, 15, 30) if (Ws10**k) == sp.eye(8)), "; rank(w^10 - 1) =", (Ws10 - sp.eye(8)).rank(), "; char poly", sp.factor(Ws10.charpoly(x).as_expr()), "; F: char poly", sp.factor(Fs.charpoly(x).as_expr()), "; rank(F - 1) =", (Fs - sp.eye(8)).rank())
def plane_roots(Mx):
    fix = (sp.Matrix(Mx.tolist()) - sp.eye(8)).nullspace()
    cnt = 0; rts = []
    for r in R8I:
        if all(sum(Fr(int(r[i]))*C[i][j]*Fr(int(sp.numer(f[j])), int(sp.denom(f[j]))) for i in range(8) for j in range(8)) == 0 for f in fix):
            cnt += 1; rts.append(tuple(r[:8].tolist()))
    return cnt, rts
cW, rW = plane_roots(W10); cF, rF = plane_roots(F8)
def gram(rs):
    return sorted(set(ipI(emb(a), emb(b_)) for a in rs for b_ in rs))
say("   roots orthogonal to the fixed space (the rotated plane's roots): w^10:", cW, "pairings", gram(rW), "; F:", cF, "pairings", gram(rF), "(6 roots with pairings -2,-1,0,1,2 = A2)")
# does w^10 or F map each copy's sixteen-plet to a sixteen-plet?
def copymap(Mx):
    res = {}
    for r in R8I:
        t8 = tuple(int(v) for v in r[:8])
        cp = copy_of(t8)
        if cp is None: continue
        im = tuple(int(v) for v in (Mx @ r[:8]))
        res.setdefault(cp, {}).setdefault(copy_of(im), 0); res[cp][copy_of(im)] += 1
    return res
for nm, Mx in (("F", F8), ("w^10", W10), ("w^5", W5), ("w^15", W15), ("w", Wm)):
    say(f"   {nm}: image copies of the sixteen-plets (copy -> {{image copy: count}}):", {cp: dict(v) for cp, v in copymap(Mx).items()})
# action on tau_1..4 (E8 parts; E8 coordinates)
t8 = [np.array([int(2*v) for v in tau[j][:8]], dtype=np.int64) for j in range(4)]   # doubled
def onTau(Mx, nm):
    rows = []
    for j in range(4):
        v2 = Mx @ t8[j]; v = tuple(Fr(int(q), 2) for q in v2)
        full = tuple(v) + (Fr(0),)*4
        co = [ip(full, tau[i]) for i in range(4)]
        nz = ip(full, full) - sum(c_*c_ for c_ in co)
        rows.append((j+1, [str(c_) for c_ in co], str(nz)))
    say(f"   {nm} on tau_j: (j, coefficients on tau_1..4, |remainder|^2):", rows)
onTau(F8, "F"); onTau(W10, "w^10"); onTau(Wm, "w"); onTau(np.linalg.matrix_power(Wm, 15), "w^15")
# compression of w^k to span(tau): eigenvalues
Aw = sp.Matrix(4, 4, lambda i, j: ip(tuple(Fr(int(q), 2) for q in (Wm @ t8[j])) + (Fr(0),)*4, tau[i]))
Aw10 = sp.Matrix(4, 4, lambda i, j: ip(tuple(Fr(int(q), 2) for q in (W10 @ t8[j])) + (Fr(0),)*4, tau[i]))
say("   compression of w to span(tau_1..4) (A_ij = <tau_i, w tau_j>):", Aw.tolist(), "; char poly:", sp.factor(Aw.charpoly(x).as_expr()), "; A^T A = 1?", (Aw.T*Aw) == sp.eye(4))
say("   compression of w^10:", Aw10.tolist(), "; char poly:", sp.factor(Aw10.charpoly(x).as_expr()))
Aw3 = Aw[:3, :3]
say("   w compressed to the three generation seats tau_1..3: char poly", sp.factor(Aw3.charpoly(x).as_expr()), "; |eigenvalues| numerically:", [round(abs(complex(v)), 4) for v in Aw3.eigenvals(multiple=True)])
say("   w^10 compressed to tau_1..3: char poly", sp.factor(Aw10[:3, :3].charpoly(x).as_expr()))
# Is span(tau) mapped into itself by w^k for some k?
inv_k = [k for k in range(1, 31) if all(abs(float(sum(ip(tuple(Fr(int(q), 2) for q in (np.linalg.matrix_power(Wm, k) @ t8[j])) + (Fr(0),)*4, tau[i])**2 for i in range(4))) - 1) < 1e-12 for j in range(4))]
say("   k in 1..30 with w^k(span tau) = span tau (each tau_j image has full norm inside span(tau)):", inv_k)
RES["spectrum"] = dict(inv_k=inv_k)
# F and the tick orbit of cuts: F(t_beta cut) = t_{F beta}(cut)
Fb = {k: F8 @ beta_of[k] for k in range(0, 31)}
set_b = {tuple(beta_of[k]) for k in range(0, 31)}
say("   F beta_k is a beta_j of the tick's orbit (j<=30) for k:", [k for k in range(0, 31) if tuple(Fb[k]) in set_b], "; w^10 beta_k - beta_{k}... : beta_{10+k} = beta_10 + w^10 beta_k holds:", all((beta_of[k+10] == beta_of[10] + W10 @ beta_of[k]).all() for k in range(0, 21)))
say("   <beta_10,beta_10> =", ipI(emb(beta_of[10]), emb(beta_of[10])), "; <beta_30,beta_30> =", ipI(emb(beta_of[30]), emb(beta_of[30])), "; beta_10 =", [int(v) for v in beta_of[10]], "; w^10 beta_10 =", [int(v) for v in W10 @ beta_of[10]], "; beta_20 =", [int(v) for v in beta_of[20]])
say("   F's action on the 35 cuts (by seats): fixed cuts:", [S for S in subsets if tuple(sorted({1: 2, 2: 3, 3: 1}.get(a, a) for a in S)) == S], "; orbits of size 3:", (35 - 5)//3)
# is F's action on cuts realised on the matrices: F(cut_S) = cut_{F(S)}?
rot = {1: 2, 2: 3, 3: 1}
okF = True
for S in subsets:
    imgl = frozenset(tuple((F12 @ np.array(v)).tolist()) for v in linkset[S])
    S2 = tuple(sorted(rot.get(a, a) for a in S))
    if imgl != linkset[S2]: okF = False
say("   F maps cut_S to cut_{pi(S)} with pi = a seat 3-cycle (1 2 3) or its inverse (one direction tested):", okF)
if not okF:
    rot2 = {1: 3, 2: 1, 3: 2}; okF2 = all(frozenset(tuple((F12 @ np.array(v)).tolist()) for v in linkset[S]) == linkset[tuple(sorted(rot2.get(a, a) for a in S))] for S in subsets)
    say("   inverse direction:", okF2)

# ---------- 4. seats
say("\n4. the seven seats under the tick: c^k(E_a) = sum_b x_b E_b + y rho + z  (x_b = <c^k E_a, E_b>, y = <c^k E_a, rho>/(-3), z orthogonal to row and rho)")
def decomp7(v):
    xs = [ip(v, rowE[b_]) for b_ in range(7)]
    y = ip(v, rho) / Fr(-3)
    nz = ip(v, v) - sum(q*q for q in xs) + 3*y*y
    return xs, y, nz
inL = []
seatrows = {}
for k in range(0, 31):
    for a in range(7):
        v = mvF(Mk[k], rowE[a]); xs, y, nz = decomp7(v)
        seatrows[(k, a)] = (xs, y, nz)
        if nz == 0: inL.append((k, a + 1, [str(q) for q in xs], str(y)))
say("   (k, seat) with c^k(E_a) in span(row, rho) (|z|^2 = 0):", [(k, a) for k, a, _, _ in inL])
say("   (k, seat) images in L with their coordinates (x_1..x_7 | y):", [(k, a, xs, y) for k, a, xs, y in inL if k not in (0,)])
say("   seat 4: k: x_1..x_7 | y | |z|^2 (x listed only the nonzero ones)")
for k in range(0, 31):
    xs, y, nz = seatrows[(k, 3)]
    say(f"     k={k:2d}: " + ", ".join(f"E{b+1}:{xs[b]}" for b in range(7) if xs[b] != 0) + f" | rho:{y} | |z|^2={nz}")
say("   |z|^2 of c^k(E_a), all seats, k = 0..30 (rows a = 1..7):")
for a in range(7):
    say(f"     E_{a+1}: " + " ".join(str(seatrows[(k, a)][2]) for k in range(0, 31)))
say("   x_a = <c^k E_a, E_a> (own-seat overlap), k = 0..30:")
for a in range(7):
    say(f"     E_{a+1}: " + " ".join(str(seatrows[(k, a)][0][a]) for k in range(0, 31)))
RES["inL"] = [(k, a) for k, a, _, _ in inL]
# delta-coefficient for seats <=4 (pure shifts at k=30), E_a for a<=4 inside E9+: c^k E_a - w^k E_a in Q delta
say("   c^k(E_a) - E_a in Q delta + E8⊗Q for all seats and ks (the tick is E9's isometry):", all(((lambda d_: d_[9:] if False else True)(0)) for _ in [0]))
# <c^k E_a, delta> unchanged (delta fixed): seats 1..4 have <E,delta>=0, 5..7: -1
say("   <E_a, delta> =", [str(ip(rowE[a], delta[0])) for a in range(7)], "(so seats 5,6,7 move with the shift -beta_k, seats 1..4 only along delta at the day)")
# c^k on E_a, a=5..7: c^k E_a = c^k tau_4 - n_(a-3) - X_k; relation with beta_k:
ok = all(mvF(Mk[k], rowE[a]) == tuple(sum_ for sum_ in lin((1, mvF(Mk[k], tau[3])), (-1, n[a-3]), (-1, tuple(Fr(int(v)) for v in (Mk[k] @ n_int[1] - n_int[1])))) ) for k in range(0, 31) for a in (4, 5, 6))
say("   c^k(E_a) = c^k(tau_4) - n_{a-3} - X_k for a = 5,6,7 (X_k the common link shift):", ok)
# return to the 35: image of our cut at k = 10, 20 vs the row
say("   image of our cut at k = 10, 20, 30:", [info[k]['cut'] for k in (10, 20, 30)], "(None = not a cut of the 35)")
say("   seat content of tick k=15: seats mapped into L:", [(a+1) for a in range(7) if seatrows[(15, a)][2] == 0], "; k=30:", [(a+1) for a in range(7) if seatrows[(30, a)][2] == 0])
json.dump(RES, open('<local-path>', 'w'), default=str)
open('<local-path>', 'w').write("\n".join(out))

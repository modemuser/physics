"""Run 1846: u_k = (k-1) theta + 2 N_k beside the tail A_k of E_(8+k); u against b; null vectors; democratic null direction (E14?).
Exact integers / Fractions / sympy. Split coordinates: (E8 simple roots, n_1..n_k), Gram diag(C8, 1-J_k)."""
import sys, json, itertools, math
sys.path.insert(0, '<local-path>')
from lib_batch9 import *
import numpy as np, sympy as sp
from fractions import Fraction as F
RES = {}; OUT = []
def say(*a):
    s = " ".join(str(x) for x in a); print(s); OUT.append(s)

def Gk(k):
    G = np.zeros((8 + k, 8 + k), dtype=np.int64); G[:8, :8] = C8
    for i in range(k):
        for j in range(k): G[8 + i, 8 + j] = 0 if i == j else -1
    return G
def ipk(G, x, y): return int(np.asarray(x) @ G @ np.asarray(y))
def vec(k, e8=None, l=None):
    v = np.zeros(8 + k, dtype=np.int64)
    if e8 is not None: v[:8] = e8
    if l is not None: v[8:] = l
    return v
def prim(v):
    g = int(np.gcd.reduce([abs(int(x)) for x in v])); return np.array([int(x) // g for x in v], dtype=np.int64), g
def cartan_E(k):
    n = 8 + k; Cm = np.zeros((n, n), dtype=np.int64)
    for i in range(n): Cm[i, i] = 2
    ed = [(1, 3), (3, 4), (4, 2), (4, 5), (5, 6), (6, 7), (7, 8)] + [(m, m + 1) for m in range(8, n)]
    for a, b in ed: Cm[a - 1, b - 1] = Cm[b - 1, a - 1] = -1
    return Cm

# ============================================================ 1. u_k
say("== 1. u_k = (k-1) theta + 2 N_k, k = 1..6")
R1 = {}
for k in range(1, 7):
    G = Gk(k); n = 8 + k
    th = vec(k, e8=THETA8); nl = [vec(k, l=[int(i == j) for i in range(k)]) for j in range(k)]
    N = sum(nl); Id = np.eye(n, dtype=np.int64)
    beta = [-nl[j] - th for j in range(k)]
    # simple roots of E_(8+k) in split coordinates: e_1..e_8, then beta_1, beta_2-beta_1, ...
    simple = [Id[i] for i in range(8)] + [beta[0]] + [beta[j] - beta[j - 1] for j in range(1, k)]
    Gram_simple = [[ipk(G, a, b) for b in simple] for a in simple]
    assert Gram_simple == cartan_E(k).tolist(), k
    u = (k - 1) * th + 2 * N
    nu = ipk(G, u, u)
    assert nu == -2 * (k * k - 1)
    up, g = prim(u)
    # orthogonal complement of E7 (nodes 1..7) + tail A_k (nodes 9..8+k)
    cons = [simple[i] for i in range(7)] + [simple[8 + j] for j in range(k)]
    A = sp.Matrix([[ipk(G, c, Id[i]) for i in range(n)] for c in cons])
    ns = A.nullspace()
    assert len(ns) == 1
    w = ns[0]; w = w * sp.ilcm(*[x.q for x in w]); w = [int(x) for x in w]
    wp, _ = prim(w)
    same = bool((wp == up).all() or (wp == -up).all())
    # pairing with all E8 roots
    prs = {}
    for r in ROOTS:
        val = ipk(G, vec(k, e8=r), u); prs[val] = prs.get(val, 0) + 1
    link_pair = [ipk(G, nl[j], u) for j in range(k)]
    beta_pair = [ipk(G, b, u) for b in beta]
    nstep = [ipk(G, nl[i] - nl[j], u) for i in range(k) for j in range(k) if i != j]
    # complement lattice determinant
    ker = sp.Matrix(A).nullspace()   # only used for rank; do the full complement (to the tail A_k alone)
    A2 = sp.Matrix([[ipk(G, simple[8 + j], Id[i]) for i in range(n)] for j in range(k)])
    # integer-saturated complement of the tail A_k: use Smith-like route via nullspace of A2 then saturate by LLL-free method
    ns2 = A2.nullspace()
    Km = sp.Matrix.hstack(*[v * sp.ilcm(*[x.q for x in v]) for v in ns2]).T   # rows: rational-span basis, integer
    # saturate: Hermite normal form via sympy's smith not trivial; use the fact that complement lattice = kernel of integer matrix:
    # compute det via det(Gram of a Z-basis); get Z-basis from column-style Euclid
    def int_kernel(Am):
        A_ = [list(map(int, r)) for r in Am.tolist()]; r_ = len(A_); n_ = len(A_[0])
        U = [[int(i == j) for j in range(n_)] for i in range(n_)]; col = 0
        for row in range(r_):
            while True:
                nz = [c for c in range(col, n_) if A_[row][c] != 0]
                if len(nz) <= 1: break
                p = min(nz, key=lambda c: abs(A_[row][c]))
                for c in nz:
                    if c == p: continue
                    q = A_[row][c] // A_[row][p]
                    for rr in range(r_): A_[rr][c] -= q * A_[rr][p]
                    for rr in range(n_): U[rr][c] -= q * U[rr][p]
            nz = [c for c in range(col, n_) if A_[row][c] != 0]
            if nz:
                p = nz[0]
                for rr in range(r_): A_[rr][col], A_[rr][p] = A_[rr][p], A_[rr][col]
                for rr in range(n_): U[rr][col], U[rr][p] = U[rr][p], U[rr][col]
                col += 1
        return [[U[rr][c] for rr in range(n_)] for c in range(col, n_)]
    Kb = int_kernel(A2)
    GM = sp.Matrix(len(Kb), len(Kb), lambda i, j: ipk(G, Kb[i], Kb[j]))
    detM = int(GM.det())
    # index of E7 + Z u_prim in M
    Bm = sp.Matrix([list(map(int, simple[i])) for i in range(7)] + [list(map(int, up))])
    Kmat = sp.Matrix(Kb)
    coef = (Kmat * Kmat.T).inv() * Kmat * Bm.T
    idx = abs(coef.det())
    R1[k] = dict(u_norm=nu, formula=-2 * (k * k - 1), gcd=g, prim_norm=ipk(G, up, up), is_generator_of_complement=same, pair_E8=dict(sorted(prs.items())),
                 pair_links=link_pair, pair_beta=beta_pair, pair_steps_zero=all(x == 0 for x in nstep), det_complement_of_tail=detM, rank_complement=len(Kb), index_E7_Zu=str(idx),
                 u_coords=[int(x) for x in u])
    say(f"k={k} (E{8+k}): norm u = {nu} (= -2(k^2-1) = {-2*(k*k-1)}); gcd of coordinates {g} -> primitive norm {ipk(G, up, up)}; generator of (E7 + tail A_k)-perp: {same};",
        f"<alpha,u> over the 240 roots {dict(sorted(prs.items()))} (= (k-1)<alpha,theta>); <n_j,u> = {link_pair}; <beta_j,u> = {beta_pair}; <n_i-n_j,u> all 0: {all(x==0 for x in nstep)};",
        f"complement of tail A_k: rank {len(Kb)}, det {detM}; [M : E7 + Z u_prim] = {idx}")
RES['u_k'] = R1

# ============================================================ 2. gain formula, W, b
say("\n== 2. the tick's gain and W, b (k = 4)")
B = BASIS_MAT12; Bt = B.T.astype(float); Bti = np.linalg.inv(Bt)
def split(M): return np.rint(Bti @ M @ Bt).astype(np.int64)
G4 = Gk(4); assert (G4 == G_SPLIT12).all()
I12_ = np.eye(12, dtype=np.int64)
Ts1 = split(T_MAT12)
Wm = W_MAT
assert (Wm.T @ C8 @ Wm == C8).all()
def mpow(M, k):
    R = np.eye(M.shape[0], dtype=np.int64)
    for _ in range(k): R = M @ R
    return R
assert (mpow(Wm, 30) == np.eye(8, dtype=np.int64)).all()
ordW = min(m for m in range(1, 31) if (mpow(Wm, m) == np.eye(8, dtype=np.int64)).all())
cpW = sp.Matrix(Wm.tolist()).charpoly().as_expr()
x_ = sp.symbols('x')
cpW = sp.factor(sp.Matrix(Wm.tolist()).charpoly(x_).as_expr())
say("W (label turn of the tick): order", ordW, "; char poly", cpW)
fix = sp.Matrix((Wm - np.eye(8, dtype=np.int64)).tolist()).nullspace()
say("fixed space of W in E8: dim", len(fix), "; basis", [list(v.T) for v in fix])
b = B_1815.copy()      # (3,6,8,15,10,6,3,1) = -B_A
say("b =", b.tolist(), "; <b,b> =", ip8(b, b), "; W b = b:", bool((Wm @ b == b).all()))
# gain g(alpha): n_1 coordinate of T_1 alpha, E8 part == W alpha
gvals = []
ok_part = True
for r in ROOTS:
    im = Ts1 @ vec(4, e8=r)
    if not (im[:8] == Wm @ np.array(r)).all(): ok_part = False
    if not (im[9:] == 0).all(): ok_part = False
    gvals.append(int(im[8]))
mult = {v: gvals.count(v) for v in sorted(set(gvals))}
say("T_1 alpha = W alpha + g(alpha) n_1 on all 240 roots:", ok_part, "; g multiplicities", mult)
# v with g(alpha) = <alpha, v>
cvec = np.array([int((Ts1 @ vec(4, e8=np.eye(8, dtype=np.int64)[i]))[8]) for i in range(8)])
vsol = sp.Matrix(C8.tolist()).inv() * sp.Matrix(cvec.tolist())
vroot = [int(x) for x in vsol]
say("g(alpha) = <alpha, v>, v (root coordinates) =", vroot, "; <v,v> =", ip8(np.array(vroot), np.array(vroot)), "; linear fit exact on 240:", all(ip8(np.array(r), np.array(vroot)) == gv for r, gv in zip(ROOTS, gvals)))
vv = np.array(vroot)
# compare with orbit of theta under W (and under W^-1), and with theta, -theta
Wi = np.rint(np.linalg.inv(Wm.astype(float))).astype(np.int64)
th8 = THETA8
orb = {}
for sgn in (1, -1):
    for m in range(30):
        orb[(sgn, m, 'W')] = sgn * (mpow(Wm, m) @ th8)
hits = [(s, m) for (s, m, _), x in orb.items() if (x == vv).all()]
say("v = sgn W^m theta for (sgn, m) =", hits, "(g = <alpha, v>);  theta =", th8.tolist(), "; Wtheta =", (Wm @ th8).tolist(), "= -alpha_8:", bool((Wm @ th8 == -np.eye(8, dtype=np.int64)[7]).all()))
# also g(alpha) = <W^a alpha, W^c theta>?  test every a, c, sign
forms = []
for a in range(30):
    Wa = mpow(Wm, a)
    for c in range(30):
        Wc_th = mpow(Wm, c) @ th8
        for sgn in (1, -1):
            if all(sgn * ip8(Wa @ np.array(r), Wc_th) == gv for r, gv in zip(ROOTS, gvals)): forms.append((sgn, a, c))
say("(sgn, a, c) with g(alpha) = sgn <W^a alpha, W^c theta> on all 240:", forms[:12], "... total", len(forms))
# simple relations: g(alpha) = -<alpha, theta> + something?
dth = [gv + ip8(np.array(r), th8) for r, gv in zip(ROOTS, gvals)]
say("g + <alpha,theta> takes values", sorted(set(dth)), "(not identically 0: g is not -<alpha,theta>)")
# v vs theta
say("<v, theta> =", ip8(vv, th8), "; <v, b> =", ip8(vv, b), "; v - (-theta)... v + theta =", (vv + th8).tolist(), "norm", ip8(vv + th8, vv + th8))
f_theta_std = ip8(th8, b)
say("f(theta) = <theta, b> at the project's order =", f_theta_std, "; f(alpha) = <alpha, b> distribution over roots:", {v_: [ip8(np.array(r), b) for r in ROOTS].count(v_) for v_ in sorted(set(ip8(np.array(r), b) for r in ROOTS))})
RES['gain'] = dict(mult=mult, v=vroot, hits=hits, forms=forms[:12], n_forms=len(forms), f_theta=f_theta_std, Wb_eq_b=bool((Wm @ b == b).all()), fixdim=len(fix))

# ============================================================ 3. f(theta) over the 256 orders; u +- b null?
say("\n== 3. f(theta) for the 256 orders of the tick (run 1828 rows: b coordinates)")
rows = json.load(open('<local-path>'))['rows']
fth = {}
for r in rows:
    bb_ = np.array([int(x) for x in r['b_E8_simple_root_coords'].split()])
    assert ip8(bb_, bb_) == 30
    fth.setdefault(ip8(th8, bb_), []).append(r['bits'])
say("<theta, b> over 256 orders:", {k_: len(v_) for k_, v_ in sorted(fth.items())})
say("orders with f(theta) = 0:", len(fth.get(0, [])), "; the project's all-outward 11111111 has f(theta) =", [k_ for k_, v_ in fth.items() if '11111111' in v_])
RES['f_theta_256'] = {int(k_): len(v_) for k_, v_ in fth.items()}
RES['f_theta_zero_orders'] = fth.get(0, [])
# at k = 4: u = 3 theta + 2 N, <u,b> = 3 f(theta)
th4 = vec(4, e8=THETA8); N4 = vec(4, l=[1, 1, 1, 1]); u4 = 3 * th4 + 2 * N4; b4 = vec(4, e8=b)
say("k=4: <u,b> =", ipk(G4, u4, b4), "= 3 f(theta); norms: u+b", ipk(G4, u4 + b4, u4 + b4), "u-b", ipk(G4, u4 - b4, u4 - b4), "(= -+ 6 f(theta) when 30-30 cancel: 6 f =", 6 * f_theta_std, ")")
# the rank-2 lattice Z b + Z u: Gram, null vectors, saturation
for fval in sorted(fth):
    Gr = sp.Matrix([[30, 3 * fval], [3 * fval, -30]])
    nulls = []
    for x in range(-60, 61):
        for y in range(-60, 61):
            if (x, y) != (0, 0) and math.gcd(x, y) == 1 and 30 * x * x + 6 * fval * x * y - 30 * y * y == 0: nulls.append((x, y))
    say(f"  f(theta) = {fval}: Gram of (b,u) = {Gr.tolist()}, det {Gr.det()}; primitive null (x,y) with x b + y u null, |x|,|y| <= 60: {nulls}")
    RES.setdefault('null_in_bu', {})[int(fval)] = nulls
# the standard order's span: saturation of b, u in E12 (split coordinates, unimodular)
M2 = sp.Matrix([list(map(int, b4)), list(map(int, u4))])
d = sp.ilcm(1, 1)
# saturation index = gcd of 2x2 minors
minors = [abs(M2[0, i] * M2[1, j] - M2[0, j] * M2[1, i]) for i in range(12) for j in range(i + 1, 12)]
say("span{b, u}: gcd of 2x2 minors (saturation index) =", int(np.gcd.reduce(minors)), "; Gram det of (b,u) =", 30 * -30 - (3 * f_theta_std) ** 2)
# null vectors in span{b, theta, N} (rank 3): small search
cnt = []
for x in range(-30, 31):
    for y in range(-30, 31):
        for z in range(-30, 31):
            if (x, y, z) == (0, 0, 0) or math.gcd(math.gcd(x, y), z) != 1: continue
            if 30 * x * x + 2 * f_theta_std * x * y + 2 * y * y - 12 * z * z == 0: cnt.append((x, y, z))
say("null vectors x b + y theta + z N (primitive triples, |.| <= 30) at the project's order, f(theta) =", f_theta_std, ":", len(cnt), "; first", cnt[:10])
# of those, which are fixed by S_4 (links): all (x,y,z) are (link perms fix b, theta, N); fixed by W: needs y theta fixed: W theta != theta
fixedW = [t for t in cnt if t[1] == 0]
say("   fixed by the S_4 of links: all of them (b, theta, N are fixed); fixed by W (W b = b, W theta = -alpha_8, W N = N): only y = 0:", fixedW[:10], "; with y = 0 null: 30x^2 = 12 z^2 i.e. 5x^2 = 2 z^2: no rational solution:", len(fixedW) == 0)

# ============================================================ 4. span{b, N_k}: 30 k(k-1) square? Pell
say("\n== 4. span{b, N_k}: 30 x^2 = k(k-1) y^2")
sol = []
for k in range(1, 400):
    s = 30 * k * (k - 1)
    if s >= 0 and int(math.isqrt(s)) ** 2 == s: sol.append(k)
say("k with 30 k (k-1) a perfect square, k <= 399:", sol)
# Pell x^2 - 120 y^2 = 1 with x = 2k - 1
x, y = 11, 1; pell = []
for _ in range(4):
    pell.append(((x + 1) // 2, y)); x, y = 11 * x + 120 * y, 11 * y + x
    # (x + y sqrt120)(11 + sqrt120) = 11x + 120y + (x + 11 y) sqrt120 : keep consistent below
say("Pell x^2 - 120 y^2 = 1, x = 2k - 1: (k, y) =", pell)
# recompute properly
pe = []; x, y = 11, 1
for _ in range(5):
    pe.append(((x + 1) // 2, y)); x, y = 11 * x + 120 * y, x + 11 * y
say("   corrected recursion (x, y) -> (11 x + 120 y, x + 11 y): (k, y) =", pe)
RES['pell_k'] = pe; RES['square_k_below_400'] = sol
# k = 6 : b + N_6 null
k = 6; G6 = Gk(6)
b6 = vec(6, e8=b); N6 = vec(6, l=[1] * 6); n6 = b6 + N6
say("k=6 (E14): <N,N> =", ipk(G6, N6, N6), "; <b+N,b+N> =", ipk(G6, n6, n6), "; primitive (gcd of coordinates):", int(np.gcd.reduce(n6)),
    "; <b+N, E8 roots> = f(alpha): nonzero (the null vector has a label part b)")
# fixed by W (x) 1 and S_6
W6 = np.eye(14, dtype=np.int64); W6[:8, :8] = Wm
def refl(G, r):
    n_ = G.shape[0]; M = np.zeros((n_, n_), dtype=np.int64)
    for i in range(n_): M[:, i] = np.eye(n_, dtype=np.int64)[i] - ipk(G, np.eye(n_, dtype=np.int64)[i], r) * r
    return M
nl6 = [vec(6, l=[int(i == j) for i in range(6)]) for j in range(6)]
sw = [refl(G6, nl6[i] - nl6[i + 1]) for i in range(5)]
say("   W (x) 1 and the S_6 of links (reflections n_i - n_j) are isometries:", all((M.T @ G6 @ M == G6).all() for M in sw + [W6]),
    "; fix b+N:", all((M @ n6 == n6).all() for M in sw + [W6]))
# Eichler maps
def eich(G, n, v):
    n_ = G.shape[0]; M = np.zeros((n_, n_), dtype=np.int64)
    vv_ = ipk(G, v, v); assert vv_ % 2 == 0 and ipk(G, v, n) == 0 and ipk(G, n, n) == 0
    for i in range(n_):
        x = np.eye(n_, dtype=np.int64)[i]; xn = ipk(G, x, n); xv = ipk(G, x, v)
        M[:, i] = x + xn * v - xv * n - (vv_ // 2) * xn * n
    return M
res_e = {}
# (i) v = n_1 - n_2 in L
v1 = nl6[0] - nl6[1]
E1 = eich(G6, n6, v1)
T1 = W6 @ E1
say("   E(b+N, n_1-n_2): isometry", bool((E1.T @ G6 @ E1 == G6).all()), "; T* = (W (x) 1) E: on the 240 roots the E8 part of T* alpha is W alpha:",
    all((T1 @ vec(6, e8=r))[:8].tolist() == (Wm @ np.array(r)).tolist() for r in ROOTS),
    "; link part of T* alpha = f(alpha) (n_1 - n_2):", all((T1 @ vec(6, e8=r))[8:].tolist() == (ip8(np.array(r), b) * np.array([1, -1, 0, 0, 0, 0])).tolist() for r in ROOTS),
    "; commutes with W (x) 1:", bool((W6 @ E1 == E1 @ W6).all()), "; commutes with the S_6 reflections s_(n_i-n_i+1):", [bool((s @ E1 == E1 @ s).all()) for s in sw], "(only those fixing n_1 - n_2: S_2 x S_4)")
res_e['v_in_L'] = dict(isometry=True)
# (ii) v in E8 orthogonal to b, a root or the like
rb0 = [r for r in ROOTS if ip8(np.array(r), b) == 0]
say("   roots of E8 with <alpha,b> = 0:", len(rb0), "(these are not moved by the shear part)")
v2 = vec(6, e8=np.array(rb0[0])) if rb0 else None
if v2 is not None:
    E2 = eich(G6, n6, v2)
    bad = sum(1 for r in ROOTS if ipk(G6, (E2 @ vec(6, e8=r)) * 1, (E2 @ vec(6, e8=r))) and (lambda im: ipk(Gk(8)[:8,:8] if False else G6, np.concatenate([im[:8], np.zeros(6, dtype=np.int64)]), np.concatenate([im[:8], np.zeros(6, dtype=np.int64)])) != 2)(E2 @ vec(6, e8=r)))
    say("   E(b+N, v) with v = a root of E8 orthogonal to b: E8-part of image has norm != 2 for", bad, "of 240 roots (the label leaves E8 roots: not 'label part W')")
    # S_6-symmetric: v must be fixed by S_6: v_E + c N
    res_e['v_E8_bad'] = bad
# (iii) the pure shear lemma: T alpha = W alpha + g(alpha) n*, n* = b+N: isometry on E8 forces g f = 0
# unknowns g_i = g(e_i), i=1..8; conditions <T e_i, T e_j> = <e_i, e_j> -> g_i f(W e_j) + g_j f(W e_i) = 0  (f(W x) = f(x) since W b = b)
fe = [ip8(np.eye(8, dtype=np.int64)[i], b) for i in range(8)]
gs = sp.symbols('g1:9')
eqs = [gs[i] * fe[j] + gs[j] * fe[i] for i in range(8) for j in range(i, 8)]
solg = sp.solve(eqs, gs, dict=True)
say("   pure shear T alpha = W alpha + g(alpha)(b + N) on E8: isometry conditions g_i f_j + g_j f_i = 0 (all i <= j) with f_i =", fe, "-> solutions:", solg, "(only g = 0)")
res_e['pure_shear_solutions'] = str(solg)
RES['E14'] = res_e

# ============================================================ 5. u under the ticks (k = 4)
say("\n== 5. the four ticks and W acting on u (k = 4), split coordinates")
Ts = []
C8o = word12(OUT_ORDER_8)
th12 = np.zeros(12, dtype=np.int64); th12[:8] = THETA8
for j in range(4):
    bj = -LINKS_INT[j] - th12
    Ts.append(split(refl12_root(bj) @ C8o))
assert (Ts[0] == Ts1).all()
Ti = [np.rint(np.linalg.inv(M.astype(float))).astype(np.int64) for M in Ts]
say("T_j isometries:", all((M.T @ G4 @ M == G4).all() for M in Ts))
Tu = [Ts[j] @ u4 for j in range(4)]
say("T_j u - u (j=1..4):", [(t - u4).tolist() for t in Tu])
say("<T_j u, u>:", [ipk(G4, t, u4) for t in Tu], "; norms of T_j u:", [ipk(G4, t, t) for t in Tu])
# A_5 generated by T_i T_j^-1 fixes u
Adiff = [Ts[i] @ Ti[j] for i in range(4) for j in range(4) if i != j]
say("T_i T_j^-1 u = u for all 12:", all((M @ u4 == u4).all() for M in Adiff), "; T_i T_j^-1 fix N?", all((M @ N4 == N4).all() for M in Adiff), "; fix theta?", [bool((M @ th4 == th4).all()) for M in Adiff[:3]])
T30u = [mpow(Ts[j], 30) @ u4 for j in range(4)]
# expected E(n_j, B_A) = E(n_j, -b): x -> x - f(x) n_j ... compute
say("T_j^30 u - u:", [(t - u4).tolist() for t in T30u])
E_day1 = eich(G4, vec(4, l=[1, 0, 0, 0]), -b4)
say("T_1^30 = E(n_1, -b) exactly:", bool((mpow(Ts[0], 30) == E_day1).all()), "; E(n_1,-b) u = u + <u,n_1>(-b) - <u,-b> n_1 - 15 <u,n_1> n_1:", (E_day1 @ u4 - u4).tolist(), "with <u,n_1> =", ipk(G4, u4, vec(4, l=[1,0,0,0])))
# W (x) 1 on u
W4 = np.eye(12, dtype=np.int64); W4[:8, :8] = Wm
Wu = W4 @ u4
say("(W (x) 1) u - u =", (Wu - u4).tolist(), "; <W u, u> =", ipk(G4, Wu, u4), "; norm W u =", ipk(G4, Wu, Wu))
orbW = [mpow(W4, m) @ u4 for m in range(30)]
S = sum(orbW)
Sc = S.copy()
say("sum of the 30 images W^m u =", Sc.tolist(), "= 60 N + 3 * (sum W^m theta) ; norm", ipk(G4, S, S), "; = 30 * (2 N + 3 P theta) with P theta = projection of theta on b:", "(f(theta)/30) b = ", F(f_theta_std, 30), "b")
chk = 60 * N4 + 3 * 30 * F(f_theta_std, 30) * b4
say("   check 60 N + 90 (f/30) b =", [str(x) for x in chk])
Sphi = [ipk(G4, S, x) for x in [N4, b4, th4]]
# fixed vectors of T_j^30 = E(n_j, -b): kernel of E - I
for j in range(4):
    Ej = mpow(Ts[j], 30)
    ker = sp.Matrix((Ej - np.eye(12, dtype=np.int64)).tolist()).nullspace()
    say(f"fixed space of T_{j+1}^30 = E(n_{j+1}, -b): dim {len(ker)}; basis", [list(map(int, v.T * sp.ilcm(*[x_.q for x_ in v]))) for v in ker][:12])
    break
kerE = sp.Matrix((mpow(Ts[0], 30) - np.eye(12, dtype=np.int64)).tolist()).nullspace()
RES['fixed_T1_30_dim'] = len(kerE)
# fixed space of T_1 itself, T_1 W-part
kerT = sp.Matrix((Ts[0] - np.eye(12, dtype=np.int64)).tolist()).nullspace()
say("fixed space of T_1 (one tick): dim", len(kerT), "; basis", [list(map(int, v.T * sp.ilcm(*[x_.q for x_ in v]))) for v in kerT])

# ============================================================ 6. mechanism candidates for -30 = -<b,b>
say("\n== 6. mechanism candidates for -30 = -<b,b>")
rows6 = {}
for k in range(1, 13):
    nu = -2 * (k * k - 1)
    dk = (k * k - 1)
    rows6[k] = dict(u_norm=nu, dimSU_k=k * k - 1, det_tail=k + 1, det_L=-(k - 1) if k > 1 else 0, product=(k + 1) * (k - 1))
say("k: norm u_k = -2 dim SU(k) =", {k: v['u_norm'] for k, v in rows6.items()}, "; equals -h(E8) = -30 only at k = 4:", [k for k, v in rows6.items() if v['u_norm'] == -30])
# det of L_k and tail A_k
for k in range(1, 7):
    Lg = sp.Matrix(k, k, lambda i, j: 0 if i == j else -1)
    say(f"  k={k}: det Gram(L_k) = {Lg.det()} (= -(k-1) = {-(k-1)}); det A_k = {k+1}; |det A_k det L_k| = {(k+1)*abs(Lg.det())} = k^2-1 = {k*k-1}; det complement from item 1 = {R1[k]['det_complement_of_tail']}")
# split vector norms p q (p+q)
vecs = {(p, 5 - p): p * (5 - p) * 5 for p in range(1, 5)}
say("A4 vectors (q^p, (-p)^q), p + q = 5: norms pq(p+q):", {f"({p},{q})": v for (p, q), v in vecs.items()}, "; (3,2) -> 30 (the tick's b = (2,2,2,-3,-3)); (4,1) -> 20 (the links' split inside the tail A4); u has no such form: u is orthogonal to the tail A4 (item 1)")
# half day
W15 = mpow(Wm, 15)
rs = [r for r in ROOTS if (refl8_root(np.array(r)) == W15).all()]
say("W^15 = s_gamma for gamma =", rs, "; <gamma, theta> =", [ip8(np.array(r), th8) for r in rs], "; <gamma, b> =", [ip8(np.array(r), b) for r in rs])
RES['half_day_gamma'] = [list(r) for r in rs]
json.dump(RES, open('<local-path>', 'w'), indent=1, default=str)
open('<local-path>', 'w').write("\n".join(OUT))

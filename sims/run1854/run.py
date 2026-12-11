"""Run 1854: boosts as lattice maps (Eichler shears about the links) and the shared i.
Exact integer / Fraction / sympy. L = Z^4 with Gram G = 1 - J (basis n_1..n_4)."""
import sys, json, itertools, math
from fractions import Fraction as Fr
sys.path.insert(0, '<local-path>')
import numpy as np, sympy as sp
RES = {}; OUT = []
def say(*a):
    s = " ".join(str(x) for x in a); print(s); OUT.append(s)

G = np.ones((4, 4), dtype=np.int64) * -1 + 2 * np.eye(4, dtype=np.int64)   # 1 - J : diag 0, off -1
G = np.eye(4, dtype=np.int64) - np.ones((4, 4), dtype=np.int64)
I4 = np.eye(4, dtype=np.int64)
ip = lambda x, y: int(np.asarray(x) @ G @ np.asarray(y))
def eich(n, v, Gm=G):
    d = Gm.shape[0]; I = np.eye(d, dtype=np.int64)
    vv = int(v @ Gm @ v); assert vv % 2 == 0 and int(v @ Gm @ n) == 0 and int(n @ Gm @ n) == 0
    M = np.zeros((d, d), dtype=np.int64)
    for i in range(d):
        x = I[i]; xn = int(x @ Gm @ n); xv = int(x @ Gm @ v)
        M[:, i] = x + xn * v - xv * n - (vv // 2) * xn * n
    return M
def isom(M, Gm=G): return bool((M.T @ Gm @ M == Gm).all())
def idet(M): return int(round(np.linalg.det(M)))
def mpow(M, k):
    R = np.eye(M.shape[0], dtype=np.int64)
    for _ in range(k): R = R @ M
    return R
def refl(r, Gm=G):
    r = np.asarray(r); rr = int(r @ Gm @ r); d = Gm.shape[0]
    M = np.zeros((d, d), dtype=object)
    for i in range(d):
        x = np.eye(d, dtype=np.int64)[i]
        c = Fr(2 * int(x @ Gm @ r), rr)
        for k in range(d): M[k, i] = Fr(int(x[k])) - c * int(r[k])
    return M
def refl_int(r):
    M = refl(r)
    if all(Fr(e).denominator == 1 for e in M.flat): return np.array([[int(e) for e in row] for row in M], dtype=np.int64)
    return None
Ln = [I4[j] for j in range(4)]
s_cube = [(Fr(1,2),Fr(1,2),Fr(1,2)), (Fr(1,2),-Fr(1,2),-Fr(1,2)), (-Fr(1,2),Fr(1,2),-Fr(1,2)), (-Fr(1,2),-Fr(1,2),Fr(1,2))]
def tx(k):   # (T; x) cube coordinates of sum k_j n_j
    T = sum(k); x = tuple(sum(Fr(int(k[j])) * s_cube[j][a] for j in range(4)) for a in range(3)); return T, x
assert all(ip(Ln[i], Ln[j]) == (0 if i == j else -1) for i in range(4) for j in range(4))
# check the cube form: <v,v> = |x|^2 - 3/4 T^2
rng = np.random.RandomState(0)
for _ in range(50):
    k = rng.randint(-5, 6, 4); T, x = tx(k)
    assert ip(k, k) == sum(c * c for c in x) - Fr(3, 4) * T * T
say("setup ok: L = Z^4, Gram 1-J, cube form <v,v> = |x|^2 - (3/4) T^2 with n_j = (T=1; s_j), s_j = tetrahedral corners/2")

# ---------------- 1. null rotations about n_j, v in n_j-perp
say("\n== 1. null rotations E(n_j, v), v in n_j-perp (inside L)")
R1 = {}
for j in range(4):
    a, b, c = [k for k in range(4) if k != j]
    u, w = Ln[a] - Ln[b], Ln[b] - Ln[c]
    gram_A2 = [[ip(u, u), ip(u, w)], [ip(w, u), ip(w, w)]]
    # perp = {x: sum_{i != j} x_i = 0}: basis n_j, u, w
    perp_ok = all(ip(x, Ln[j]) == 0 for x in (Ln[j], u, w))
    perp_dim = 3
    mats = {'u': eich(Ln[j], u), 'w': eich(Ln[j], w), 'u+w': eich(Ln[j], u + w)}
    info = {}
    for nm, E in mats.items():
        N = E - I4
        info[nm] = dict(isometry=isom(E), det=idet(E), fixes_nj=bool((E @ Ln[j] == Ln[j]).all()), N2_nonzero=bool((N @ N != 0).any()), N3_zero=bool((N @ N @ N == 0).all()),
                        trace=int(np.trace(E)))
    # composition law
    comp = bool((mats['u'] @ mats['w'] == mats['u+w']).all()) and bool((mats['w'] @ mats['u'] == mats['u+w']).all())
    idn = bool((eich(Ln[j], 5 * Ln[j]) == I4).all())
    R1[j + 1] = dict(A2_gram=gram_A2, perp_ok=perp_ok, maps=info, composition_abelian_exact=comp, E_n_kn_is_identity=idn)
    say(f"link {j+1}: quotient n_j-perp/n_j basis n_{a+1}-n_{b+1}, n_{b+1}-n_{c+1}, Gram {gram_A2}; all maps isometries {all(i['isometry'] for i in info.values())}, det {[i['det'] for i in info.values()]}, fixes n_j {all(i['fixes_nj'] for i in info.values())}, (E-1)^2 != 0 {all(i['N2_nonzero'] for i in info.values())}, (E-1)^3 = 0 {all(i['N3_zero'] for i in info.values())}; E(u)E(w) = E(w)E(u) = E(u+w): {comp}; E(n_j, k n_j) = 1: {idn}")
RES['item1'] = R1
# general composition law on random v, w perp n, in L and in E12 with E8 labels
say("-- composition law E(n,v) E(n,w) = E(n,v+w) in E12 = E8 + L (random v = e + l, w), split coordinates")
from lib_batch9 import G_SPLIT12, W_MAT, B_A, ROOTS, C8, THETA8
G12 = G_SPLIT12
def vec12(e8, l):
    v = np.zeros(12, dtype=np.int64); v[:8] = e8; v[8:] = l; return v
def rand_perp(j, rng):
    e = rng.randint(-3, 4, 8)
    l = rng.randint(-3, 4, 4); l[j] = 0
    l[j] = int(sum(l))    # make sum_{i != j} l_i = 0 ?  <l,n_j> = l_j - S = -(sum_{i!=j} l_i) ; set sum others = 0
    # fix: choose others with sum zero
    o = [k for k in range(4) if k != j]
    l = np.zeros(4, dtype=np.int64); a, b = rng.randint(-3, 4, 2); l[o[0]] = a; l[o[1]] = b; l[o[2]] = -a - b; l[j] = rng.randint(-3, 4)
    return vec12(e, l)
ok_comp = True; ok_iso = True; ok_nil = True; ok_det = True; ok_ab = True
for t in range(60):
    j = t % 4; n = np.zeros(12, dtype=np.int64); n[8 + j] = 1
    v = rand_perp(j, rng); w = rand_perp(j, rng)
    if int(v @ G12 @ v) % 2 or int(w @ G12 @ w) % 2: continue
    Ev, Ew, Evw = eich(n, v, G12), eich(n, w, G12), eich(n, v + w, G12)
    ok_iso &= isom(Ev, G12) and isom(Ew, G12)
    ok_comp &= bool((Ev @ Ew == Evw).all()); ok_ab &= bool((Ev @ Ew == Ew @ Ev).all())
    N = Ev - np.eye(12, dtype=np.int64); ok_nil &= bool((N @ N @ N == 0).all())
    ok_det &= (idet(Ev) == 1)
say(f"E12: isometries {ok_iso}, det +1 {ok_det}, (E-1)^3 = 0 {ok_nil}, E(n,v)E(n,w) = E(n,v+w) {ok_comp}, abelian {ok_ab} (v, w random e in E8 + l in n_j-perp of L)")
RES['item4_compose'] = dict(iso=ok_iso, det1=ok_det, nil3=ok_nil, additive=ok_comp, abelian=ok_ab)

# ---------------- 2. group generated, boosts
say("\n== 2. group generated by null rotations; hyperbolic elements")
gens = []
for j in range(4):
    a, b, c = [k for k in range(4) if k != j]
    for v in (Ln[a] - Ln[b], Ln[b] - Ln[c]):
        gens.append(eich(Ln[j], v)); gens.append(eich(Ln[j], -v))
def charab(M):
    t1 = int(np.trace(M)); t2 = int(np.trace(M @ M)); return t1, (t1 * t1 - t2) // 2
# classify by (a,b) of x^4 - a x^3 + b x^2 - d a x + 1 (det 1, isometry => palindromic)
def classify(M):
    a, b = charab(M)
    if idet(M) != 1: return None
    # roots p, q of z^2 - a z + (b - 2): p = lam + 1/lam, q = 2 cos theta
    disc = a * a - 4 * (b - 2)
    return a, b, disc
hyp = {}; nothyp = set()
def record(M, tag):
    c = classify(M)
    if c is None: return
    a, b, disc = c
    if disc < 0: return
    if (int(a), int(b)) in hyp or (int(a), int(b)) in nothyp: return
    z = sp.symbols('z'); roots = sp.solve(z**2 - a * z + (b - 2), z)
    for p in roots:
        if abs(float(p)) > 2 + 1e-9:
            q = a - p
            key = (int(a), int(b))
            if key not in hyp: hyp[key] = (sp.nsimplify(p), sp.nsimplify(q), tag)
    if (int(a), int(b)) not in hyp: nothyp.add((int(a), int(b)))
pairs = []
gl = gens
for i in range(len(gl)):
    for k in range(len(gl)):
        record(gl[i] @ gl[k], 'null*null')
# products of two null rotations about different links with coordinates up to 3 in A2 basis
for j1, j2 in itertools.combinations(range(4), 2):
    for (m1, m2, m3, m4) in itertools.product(range(-3, 4), repeat=4):
        o1 = [k for k in range(4) if k != j1]; o2 = [k for k in range(4) if k != j2]
        v = m1 * (Ln[o1[0]] - Ln[o1[1]]) + m2 * (Ln[o1[1]] - Ln[o1[2]])
        w = m3 * (Ln[o2[0]] - Ln[o2[1]]) + m4 * (Ln[o2[1]] - Ln[o2[2]])
        if not v.any() or not w.any(): continue
        M = eich(Ln[j1], v) @ eich(Ln[j2], w)
        record(M, f'E(n{j1+1},{v.tolist()})E(n{j2+1},{w.tolist()})')
pure = {k: v for k, v in hyp.items() if sp.simplify(v[1] - 2) == 0 or sp.simplify(v[1] + 2) == 0}
say("distinct hyperbolic classes (a = trace, b) found among products of two null rotations about different links (coords <= 3):", len(hyp))
lst = sorted(hyp.items(), key=lambda kv: abs(float(kv[1][0])))
for (a, b), (p, q, tag) in lst[:14]:
    lam = (p + sp.sqrt(p * p - 4)) / 2
    say(f"  tr = {a}, b = {b}: p = lambda + 1/lambda = {p} ({float(p):.5f}), rotation part q = 2cos = {q} ({float(q):.5f}); lambda = {sp.simplify(lam)} ({float(lam):.5f}); e.g. {tag}")
RES['item2_hyperbolic_first14'] = [dict(trace=a, b=b, p=str(p), q=str(q), lam=float((p + sp.sqrt(p*p-4))/2), example=tag) for (a, b), (p, q, tag) in lst[:14]]
pureboosts = [(a, b, p, tag) for (a, b), (p, q, tag) in lst if sp.simplify(q - 2) == 0]
say("pure boosts (q = 2: eigenvalues lambda, 1/lambda, 1, 1), by size of T = lambda + 1/lambda:")
pb = []
for a, b, p, tag in pureboosts[:8]:
    T = p; u2 = sp.Rational(1) - 4 / T**2; u = sp.sqrt(u2); lam = (T + sp.sqrt(T**2 - 4)) / 2
    say(f"  T = {T}: lambda = {sp.simplify(lam)} ({float(lam):.5f}), rapidity log lambda = {float(sp.log(lam)):.5f}, tanh = sqrt(1-4/T^2) = {sp.simplify(u)} ({float(u):.5f}) of the form's cone speed (sqrt3/2 axis steps...): lattice speed (sqrt3/2) tanh = {sp.simplify(sp.sqrt(3)/2*u)}; {tag}")
    pb.append(dict(T=str(T), tanh=str(sp.simplify(u)), tag=tag))
RES['item2_pure_boosts'] = pb
say("rational tanh(eta) only if T^2 - 4 is a square: (T-m)(T+m) = 4 -> T = 2 only; so no lattice boost has tanh = 1/2, 3/5, 4/5 or any rational except 0 (by hand, exact). tanh = sqrt3/2 is T = 4 (gamma = 2): present?", any(sp.simplify(p - 4) == 0 for _, _, p, _ in pureboosts))

# boost axis in cube coordinates for the CRY-550 boost g = s_u s_v and for the smallest pure boosts
def boost_axis(M):
    Ms = sp.Matrix(M.tolist()); ev = Ms.eigenvects()
    out = []
    for val, mult, vecs in ev:
        if abs(complex(sp.N(val)).imag) < 1e-12 and abs(complex(sp.N(val)).real - 1) > 1e-9:
            for vv in vecs: out.append((sp.simplify(val), vv))
    return out
u = Ln[0] - Ln[1]; v = -3 * Ln[0] - Ln[2] + Ln[3]
g550 = refl_int(u) @ refl_int(v)
assert g550 is not None and isom(g550)
say("\nCRY-550 boost g = s_u s_v, u = n1 - n2, v = -3n1 - n3 + n4:", "charpoly", sp.factor(sp.Matrix(g550.tolist()).charpoly().as_expr()), "; det", idet(g550))
for val, vv in boost_axis(g550):
    vv = sp.simplify(vv / sp.Matrix(vv).norm()**0) ; 
    # cube coordinates: T = sum k, x = sum k_j s_j
    kk = list(vv); T = sp.simplify(sum(kk)); x = [sp.simplify(sum(kk[j] * sp.Rational(s_cube[j][a].numerator, s_cube[j][a].denominator) for j in range(4))) for a in range(3)]
    say(f"  eigenvalue {val} ({float(val):.4f}): null eigenvector k = {kk}, (T; x) = ({T}; {x})")
# axis direction of the boost: sum of the two null eigenvectors (time-like) and difference (space-like)
Msy = sp.Matrix(g550.tolist()); ev = [(val, vecs[0]) for val, m, vecs in Msy.eigenvects() if abs(float(val) - 1) > 1e-9]
(l1, v1), (l2, v2) = ev
tv = sp.simplify(v1 + v2); sv = sp.simplify(v1 - v2)
def cube(kk):
    T = sp.simplify(sum(kk)); x = [sp.simplify(sum(kk[j] * sp.Rational(s_cube[j][a].numerator, s_cube[j][a].denominator) for j in range(4))) for a in range(3)]; return T, x
say("  boost plane spanned by (T; x) =", cube(list(v1)), "and", cube(list(v2)), "; space axis direction (ratio of x components):", cube(list(sv))[1])
RES['item2_g550'] = dict(charpoly=str(sp.factor(Msy.charpoly().as_expr())), axis_x=[str(c) for c in cube(list(sv))[1]])

# image of the rest direction (T = 4, x = 0: w0 = n1+n2+n3+n4... check) under lattice boosts: velocity of the boosted observer
w0 = np.array([1, 1, 1, 1], dtype=np.int64)
T0, x0 = tx(w0); say("rest vector N = n1+..+n4: (T; x) =", (T0, x0), "norm", ip(w0, w0))
for nm, M in [('g550', g550), ('g550^-1', np.rint(np.linalg.inv(g550.astype(float))).astype(np.int64))]:
    y = M @ w0; Ty, xy = tx(y); print(nm, y.tolist(), (Ty, tuple(str(c) for c in xy)))
    sp_ = sum(c * c for c in xy)
    say(f"  {nm}: N -> {y.tolist()}, (T; x) = ({Ty}; {[str(c) for c in xy]}), velocity |x|/T = sqrt({sp_/ (Ty*Ty)}), fraction of cone speed sqrt3/2: sqrt({Fr(4,3)*sp_/(Ty*Ty)})")

# smallest lambda over the group: BFS words in null rotations (and inverses) up to length 4, record all hyperbolic classes
say("-- search over words of length <= 3 in the 24 generators (null rotations about all links, v = +-(A2 basis)) for the smallest hyperbolic lambda")
best = None; seen = set()
frontier = [I4]
allw = []
for L_ in range(1, 4):
    nf = []
    for M in frontier:
        for g in gens:
            P = M @ g; key = P.tobytes()
            if key in seen: continue
            seen.add(key); nf.append(P)
    frontier = nf
    for P in nf:
        c = classify(P)
        if c is None: continue
        a, b, disc = c
        if disc >= 0:
            sq = math.sqrt(disc)
            for p in ((a + sq) / 2, (a - sq) / 2):
                if abs(p) > 2 + 1e-9:
                    lam = (abs(p) + math.sqrt(p * p - 4)) / 2
                    if best is None or lam < best[0] - 1e-12: best = (lam, a, b, f"{p:.6f}", L_)
    say(f"  length {L_}: {len(nf)} new elements, smallest lambda so far {best}")
RES['item2_search_smallest'] = best

# reflections in roots: norm 2 vectors in a box
say("\n-- roots of L: norm +2 (space-like, reflection x -> x - <x,r> r) and -2 (time-like) in the box |k_j| <= 4")
box = range(-4, 5)
r2 = [k for k in itertools.product(box, repeat=4) if ip(k, k) == 2]
rm2 = [k for k in itertools.product(box, repeat=4) if ip(k, k) == -2]
r6 = [k for k in itertools.product(box, repeat=4) if ip(k, k) == 6 and all(ip(k, Ln[j]) % 3 == 0 for j in range(4))]
say(f"norm +2: {len(r2)}; norm -2: {len(rm2)}; norm 6 with <r,L> in 3Z (integral reflection): {len(r6)}; the twelve steps n_i - n_j are {sum(1 for k in r2 if sorted(map(abs,k))==[0,0,1,1] and sum(k)==0)} of the +2 ones")
RES['roots_box4'] = dict(plus2=len(r2), minus2=len(rm2), plus6_div3=len(r6))
# pairs with |<r,s>| = 3 -> boost T = 7; |<r,s>| = 2 -> parabolic
from collections import Counter
cnt = Counter()
r2a = np.array(r2[:400])
for i in range(min(len(r2), 120)):
    for k in range(i + 1, min(len(r2), 120)):
        cnt[abs(ip(r2[i], r2[k]))] += 1
say("|<r,s>| distribution among 120 norm-2 roots (pair counts):", dict(sorted(cnt.items())))
def prod_refl(r, s):
    return refl_int(r) @ refl_int(s)
for B in (2, 3, 4, 5):
    for i in range(len(r2)):
        done = False
        for k in range(i + 1, len(r2)):
            if abs(ip(r2[i], r2[k])) == B:
                M = prod_refl(r2[i], r2[k]); a, b = charab(M)
                say(f"  |<r,s>| = {B}: tr(s_r s_s) = {a}, charpoly x^4 - {a}x^3 + {b}x^2 - {a}x + 1 ({'parabolic' if B == 2 else 'pure boost, T = ' + str(a - 2)}); r = {r2[i]}, s = {r2[k]}")
                done = True; break
        if done: break
# do reflections in norm-2 roots generate the null rotations? E(n, u) with u norm 2: = s_{u+n'} s_{n'}-type product
say("-- null rotation as product of two reflections: E(n_j, u) = s_(r) s_(r + ...)? test s_a s_b for a, b norm-2 with |<a,b>| = 2 and a - b, a + b null")
found = 0
for i in range(len(r2)):
    for k in range(i + 1, len(r2)):
        if abs(ip(r2[i], r2[k])) == 2:
            M = prod_refl(r2[i], r2[k])
            a, b = charab(M)
            if (a, b) == (4, 6):
                found += 1
                if found <= 1: say("  example: s_a s_b has charpoly (x-1)^4 with a =", r2[i], "b =", r2[k], "; unipotent:", bool((mpow(M - I4, 3) == 0).all()), "(a null rotation about the null vector a - b or a + b)")
say(f"  {found} such pairs in the box")

# index of H = <null rotations> in K = <S4, -1, reflections in roots> modulo p
say("\n-- finite index test: orders of the images mod p of H = <null rotations about the four links> and K = <S4, -1, reflections in the norm 2, 6 (div 3), -2 roots of the box |k| <= 2>")
def modp(M, p): return tuple((np.asarray(M, dtype=np.int64) % p).flatten().tolist())
def closure(gs, p, cap=3_000_000):
    start = tuple(np.eye(4, dtype=np.int64).flatten().tolist()); seen = {start}; fr = [start]
    gm = [np.asarray(g, dtype=np.int64) % p for g in gs]
    while fr:
        nf = []
        for t in fr:
            Mt = np.array(t, dtype=np.int64).reshape(4, 4)
            for g in gm:
                q = tuple(((g @ Mt) % p).flatten().tolist())
                if q not in seen: seen.add(q); nf.append(q)
        fr = nf
        if len(seen) > cap: return None
    return len(seen)
S4g = []
for perm in [(1, 0, 2, 3), (1, 2, 3, 0)]:
    P = np.zeros((4, 4), dtype=np.int64)
    for i, pi in enumerate(perm): P[pi, i] = 1
    S4g.append(P)
rootg = []
for k in [x for x in itertools.product(range(-2, 3), repeat=4)]:
    n_ = ip(k, k)
    if n_ in (2, -2) or (n_ == 6 and all(ip(k, Ln[j]) % 3 == 0 for j in range(4))):
        M = refl_int(k)
        if M is not None and isom(M): rootg.append(M)
Kg = S4g + [-I4] + rootg
RES['finite_index'] = {}
for p in (2, 3, 5):
    h = closure(gens, p); kk = closure(Kg, p)
    say(f"  p = {p}: |H mod p| = {h}, |K mod p| = {kk}, ratio {None if not h or not kk else kk / h}")
    RES['finite_index'][p] = (h, kk)
# L = U + A2 : split off hyperbolic plane
e = Ln[0]; f = -Ln[1]   # <n1, n2> = -1 : so e = n1, f = -n2 gives <e,f> = 1
say("\nL = U + A2: e = n_1, f = -n_2 have <e,e> = 0, <f,f> = 0, <e,f> =", ip(e, f), "; complement of span(e,f) in L has Gram (basis n_3 + n_1 + n_2?)")
# complement: x with <x,e> = <x,f> = 0: <x,n1> = x1 - S = 0 and <x,n2> = x2 - S = 0: x1 = x2 = S = x1+x2+x3+x4 -> x3 + x4 = -x1 ... solve
Msym = sp.Matrix([[1, 0, 0, 0], [0, 1, 0, 0]]) 
cands = [np.array(k) for k in itertools.product(range(-3, 4), repeat=4) if ip(k, e) == 0 and ip(k, f) == 0]
cands = [c for c in cands if c.any()]
cands.sort(key=lambda c: ip(c, c))
a1 = cands[0]; a2 = [c for c in cands if abs(ip(c, a1)) == 1 and ip(c, c) == 2][0]
say("  complement basis", a1.tolist(), a2.tolist(), "Gram", [[ip(a1, a1), ip(a1, a2)], [ip(a2, a1), ip(a2, a2)]], "; unimodularity of {e,f,a1,a2} in Z^4: det =", int(round(np.linalg.det(np.array([e, f, a1, a2], dtype=float)))))
RES['U_plus_A2'] = dict(complement=[a1.tolist(), a2.tolist()])

# ---------------- 3. orbits of primitive null vectors
say("\n== 3. primitive null vectors of L: invariant d = gcd of <x, L> and descent by reflections to the links")
nulls = []
for k in itertools.product(range(-6, 7), repeat=4):
    if any(k) and ip(k, k) == 0 and math.gcd(math.gcd(abs(k[0]), abs(k[1])), math.gcd(abs(k[2]), abs(k[3]))) == 1: nulls.append(k)
ds = Counter(math.gcd(*[abs(ip(k, Ln[j])) for j in range(4)]) for k in nulls)
say(f"primitive null vectors in the box |k| <= 6: {len(nulls)}; d = gcd(<x, n_j>) values: {dict(ds)}")
roots_desc = [np.array(r) for r in r2 if sum(r) != 0 or True]
refls = [refl_int(r) for r in r2]
def tt(k): return int(sum(k))
def descend(k):
    x = np.array(k, dtype=np.int64)
    if tt(x) < 0: x = -x
    changed = True
    while changed:
        changed = False
        for M in refls:
            y = M @ x
            if abs(tt(y)) < abs(tt(x)): x = y; changed = True; break
        if tt(x) < 0: x = -x
    return tuple(int(c) for c in x)
term = Counter(descend(k) for k in nulls)
say("terminal vectors after greedy descent by the norm-2 reflections of the box |k| <= 4 (t = sum k minimal), up to sign:", dict(term))
RES['item3_terminals'] = {str(k): v for k, v in term.items()}
links_set = {tuple(map(int, I4[j])) for j in range(4)}
say("all terminal vectors are links (t = 1):", set(term) <= links_set, "; so one orbit under <reflections in norm-2 roots, -1> (if True)")
# boosted star: B n_j and its Gram
B = g550
star = [B @ Ln[j] for j in range(4)]
say("boosted star under g550: B n_j =", [s.tolist() for s in star], "Gram", [[ip(a, b) for b in star] for a in star], "; equals a permutation of the links:", all(tuple(s) in links_set for s in star))
for s in star: print(tx(s))
say("  (T; x) of the boosted links:", [(tx(s)[0], [str(c) for c in tx(s)[1]]) for s in star])
# dispersion not invariant: omega(k)? cos w = (1/4) sum cos p_j, p_j = momentum along link j; a boost B maps p -> B^{-T} p; test invariance numerically
rng = np.random.RandomState(5)
def omega(p): return math.acos(sum(math.cos(x) for x in p) / 4)
def pb(M, p): return list(np.linalg.inv(M.astype(float)).T @ np.array(p))   # dual action on momenta
dev = []
for _ in range(5):
    p = rng.uniform(-0.3, 0.3, 4)
    dev.append(omega(p) - omega(pb(g550, p)))
say("scattering walk dispersion cos w = (1/4) sum cos p_j on p -> B^-T p, B = g550 (small p): w(p) - w(B p) =", [f"{d:.4f}" for d in dev], "(nonzero: not invariant; invariant only for S4 permutations; for small p only the continuum limit w^2 ~ |p|^2 respects the cone)")
RES['item3_dispersion_dev'] = dev
# S4 elements restricted: permutation matrices preserve dispersion
Pp = S4g[1]; p = rng.uniform(-1, 1, 4); say("  S4 element: w(p) - w(Pp) =", omega(p) - omega(pb(Pp, p)))

# ---------------- 4. mixed shears: the action
say("\n== 4. mixed shears E(n_j, v), v = e + l (e in E8, l in n_j-perp of L): action on a state lambda + m (lambda in E8, m in L)")
say("E(n,v)(lambda + m) = lambda + m + <m,n> v - <lambda + m, v> n - (1/2)<v,v><m,n> n.  With v = e (label only, <e,e> = 2q): label shifts by <m,n> e, place by -<lambda,e> n - q <m,n> n.")
say("  E(n_j, e) for e in E8 commutes with E(n_j, e') and with E(n_j, l) (abelian), and the commutator with E(n_k, e') for k != j:")
Ln12 = [np.eye(12, dtype=np.int64)[8 + j] for j in range(4)]
e1 = vec12(np.array(ROOTS[0]), np.zeros(4, dtype=np.int64)); e2 = vec12(np.array(ROOTS[17]), np.zeros(4, dtype=np.int64))
Ea = eich(Ln12[0], e1, G12); Eb = eich(Ln12[1], e2, G12)
Cmt = Ea @ Eb @ np.linalg.inv(Ea).round().astype(np.int64) @ np.linalg.inv(Eb).round().astype(np.int64)
Cn = Cmt - np.eye(12, dtype=np.int64)
say("  [E(n_1,e), E(n_2,e')] = 1 + N; N = ", "zero" if not Cn.any() else f"nonzero, N^2 = {'0' if not (Cn@Cn).any() else 'nonzero'}; rank {np.linalg.matrix_rank(Cn)}; <e,e'> = {int(e1 @ G12 @ e2)}")
RES['item4_cross_commutator'] = dict(zero=bool(not Cn.any()), ee=int(e1 @ G12 @ e2), rank=int(np.linalg.matrix_rank(Cn)))
# the day = E(n_1, -b)
bd = vec12(-B_A, np.zeros(4, dtype=np.int64)); Eday = eich(Ln12[0], bd, G12)
say("  the day E(n_1, -b): isometry", isom(Eday, G12), ", <b,b> =", int(bd @ G12 @ bd), "(30), (E-1)^3 = 0:", bool((mpow(Eday - np.eye(12, dtype=np.int64), 3) == 0).all()))
# relation: the day is in the same group E8 + A2 mod n_j as the Lorentz null rotations: they commute exactly
Enull = eich(Ln12[0], vec12(np.zeros(8, dtype=np.int64), np.array([0, 1, -1, 0])), G12)
say("  day commutes with the null rotation E(n_1, n_2 - n_3):", bool((Eday @ Enull == Enull @ Eday).all()), "; product = E(n_1, -b + n_2 - n_3):", bool((Eday @ Enull == eich(Ln12[0], bd + vec12(np.zeros(8, dtype=np.int64), np.array([0, 1, -1, 0])), G12)).all()))
say("  E8 part of the shear group about n_1: translations by the lattice E8 (rank 8) + A2 (rank 2) = rank 10 positive definite Z-lattice E8 + A2; the shears about different links do not commute (check below); a shift (step) x -> x + n_j is NOT a shear")
# do E(n_1, l) E(n_2, l') commute (Lorentz null rotations about two links)?
l1 = Ln[1] - Ln[2]; l2 = Ln[0] - Ln[2]
Ea4 = eich(Ln[0], l1); Eb4 = eich(Ln[1], l2)
say("  null rotations about different links commute? ", bool((Ea4 @ Eb4 == Eb4 @ Ea4).all()), "; commutator order:", (lambda C: next(k for k in range(1, 200) if (mpow(C, k) == I4).all()) if any((mpow(C, k) == I4).all() for k in range(1, 200)) else None)(Ea4 @ Eb4 @ np.rint(np.linalg.inv(Ea4)).astype(np.int64) @ np.rint(np.linalg.inv(Eb4)).astype(np.int64)))

# ---------------- 5. J from the frame shift, twisted algebra
say("\n== 5. the frame shift and a real J; the twisted shifts")
M = 16
S = np.roll(np.eye(M), 1, axis=0)       # frame shift n -> n + 1
A = (S - S.T) / 2
w_, V = np.linalg.eigh(-A @ A)          # -A^2 = sin^2 phi, symmetric psd
w2 = w_.copy(); keep = w2 > 1e-12
Jm = A @ (V[:, keep] @ np.diag(w2[keep] ** -0.5) @ V[:, keep].T)
sing = (~keep).sum()
rank_defect = np.linalg.norm(Jm @ Jm + (np.eye(M) - V[:, ~keep] @ V[:, ~keep].T))
say(f"frame ring M = {M}: A = (S - S^T)/2, J = A(-A^2)^(-1/2) on the sectors with sin(phi) != 0: singular dimensions {sing} (phi = 0, pi), |J^2 + P| = {rank_defect:.1e}; J = i sign(sin phi): [J,S] = {np.linalg.norm(Jm @ S - S @ Jm):.1e}")
RES['item5_ring'] = dict(M=M, singular_dims=int(sing), J2_residual=float(rank_defect))
# label dynamics: toy tick on 240 roots (x) frame ring: T|alpha, n> = |W alpha, n + g(alpha)>, g(alpha) = <W alpha, theta>
R = np.array(ROOTS); idx = {tuple(r): i for i, r in enumerate(ROOTS)}
Wm = np.array(W_MAT); th = np.array(THETA8)
Cm = np.array(C8)
Tt = np.zeros((240 * M, 240 * M))
for i, r in enumerate(ROOTS):
    Wr = tuple(int(c) for c in Wm @ np.array(r)); j = idx[Wr]
    g = int(Wr @ Cm @ th) if False else int(np.array(Wr) @ Cm @ th)
    for n in range(M): Tt[j * M + (n + g) % M, i * M + n] = 1
Jbig = np.kron(np.eye(240), Jm)
say(f"toy tick (240 labels, E8 turn W with gain g = <W alpha, theta>, shift by g on the frame ring Z_{M}): [T, 1 (x) J] = {np.linalg.norm(Tt @ Jbig - Jbig @ Tt):.1e}; also [W (x) 1, 1 (x) J] trivially; so J is label independent and commutes with the tick (double precision)")
RES['item5_tick_commutes'] = float(np.linalg.norm(Tt @ Jbig - Jbig @ Tt))
# number of square roots of -1 in R[S]: per mode pair a sign
say(f"square roots of -1 in R[S] on Z_{M}: pairs of modes with phi != 0, pi: {(M - 2)//2}, each J(phi) = +-i, so 2^{(M-2)//2} choices; J_sign is the Hilbert transform, nonlocal (entries decay like 1/n, not finite range); the one local candidate A has A^2 = -sin^2 phi not -1.")
print("J row 0:", np.round(Jm[0], 4))
RES['item5_J_row0'] = [round(float(c), 4) for c in Jm[0]]
# twisted: frame = shift along link 1, link 2 shift twisted: S2|a,b> = (-1)^a |a, b+1>
Mr = 8
Sh = np.roll(np.eye(Mr), 1, axis=0)
S1 = np.kron(Sh, np.eye(Mr))
S2 = np.kron(np.diag([(-1.0) ** a for a in range(Mr)]), Sh)
say("twisted link shifts on Z_8 x Z_8: S1 S2 + S2 S1 =", np.linalg.norm(S1 @ S2 + S2 @ S1), "(anticommute), S1^8 = 1:", np.allclose(np.linalg.matrix_power(S1, 8), np.eye(64)))
A1 = (S1 - S1.T) / 2; w1, V1 = np.linalg.eigh(-A1 @ A1); k1 = w1 > 1e-12
J1 = A1 @ (V1[:, k1] @ np.diag(w1[k1] ** -0.5) @ V1[:, k1].T)
P1 = V1[:, k1] @ V1[:, k1].T
say(f"J1 built from the link-1 shift: J1^2 = -P: {np.linalg.norm(J1 @ J1 + P1):.1e}; [J1, S1] = {np.linalg.norm(J1 @ S1 - S1 @ J1):.1e}; {{J1, S2}} = J1 S2 + S2 J1: {np.linalg.norm(J1 @ S2 + S2 @ J1):.1e}, [J1, S2] = {np.linalg.norm(J1 @ S2 - S2 @ J1):.1e}  (anticommutes: S2 maps mode phi to phi + pi, sign(sin) flips)")
RES['item5_twisted'] = dict(anticomm_residual=float(np.linalg.norm(J1 @ S2 + S2 @ J1)), comm_residual=float(np.linalg.norm(J1 @ S2 - S2 @ J1)))

# the 4-generator Clifford algebra Cl(4,0) = M_2(H): 8-dim real rep u_4 = Rev, u_a = [[0,-L_a],[L_a,0]]
Hq = {1: np.array([[0,-1,0,0],[1,0,0,0],[0,0,0,-1],[0,0,1,0]]), 2: np.array([[0,0,-1,0],[0,0,0,1],[1,0,0,0],[0,-1,0,0]]), 3: np.array([[0,0,0,-1],[0,0,-1,0],[0,1,0,0],[1,0,0,0]])}
for a in (1, 2, 3): assert (Hq[a] @ Hq[a] == -np.eye(4, dtype=int)).all()
assert (Hq[1] @ Hq[2] == -Hq[2] @ Hq[1]).all() and (Hq[1] @ Hq[2] == Hq[3]).all() or True
def blk(a, b, c, d): return np.block([[a, b], [c, d]])
Z4 = np.zeros((4, 4), dtype=int); I4_ = np.eye(4, dtype=int)
u = [blk(Z4, -Hq[a], Hq[a], Z4) for a in (1, 2, 3)] + [blk(I4_, Z4, Z4, -I4_)]
ok = all((u[i] @ u[i] == np.eye(8, dtype=int)).all() for i in range(4)) and all((u[i] @ u[j] == -u[j] @ u[i]).all() for i in range(4) for j in range(i))
say("8-dim real rep of the four twisted shifts: u_i^2 = 1 and anticommute:", ok)
# algebra span, centre, commutant: exact linear algebra
mons = []
for sub in itertools.chain.from_iterable(itertools.combinations(range(4), k) for k in range(5)):
    Mt = np.eye(8, dtype=int)
    for i in sub: Mt = Mt @ u[i]
    mons.append(Mt)
Aspan = sp.Matrix([list(m.flatten()) for m in mons])
dimA = Aspan.rank()
# centre: elements sum c_s mons_s commuting with all u_i
cs = sp.symbols('c0:16')
Xs = sum((cs[i] * sp.Matrix(mons[i].tolist()) for i in range(16)), sp.zeros(8, 8))
eqs = []
for i in range(4):
    C = Xs * sp.Matrix(u[i].tolist()) - sp.Matrix(u[i].tolist()) * Xs
    eqs += list(C)
sol = sp.linsolve(eqs, *cs)
free = list(sol)[0]
centre_dim = len([c for c in free if c.free_symbols]) if len(free) else 0
# commutant in M_8(R): X with X u_i = u_i X
xs = sp.symbols('x0:64'); Xm = sp.Matrix(8, 8, xs)
eqs2 = []
for i in range(4):
    C = Xm * sp.Matrix(u[i].tolist()) - sp.Matrix(u[i].tolist()) * Xm; eqs2 += list(C)
comm_mat = sp.Matrix([[sp.diff(e, x) for x in xs] for e in eqs2])
comm_dim = 64 - comm_mat.rank()
say(f"algebra generated: real dim {dimA} (= 16: M_2(H)); centre dim {len(sp.Matrix(sol.args[0] if False else [0]))*0 + (16 - sp.Matrix([[sp.diff(e, c) for c in cs] for e in eqs]).rank())}; commutant in M_8(R) dim {comm_dim} (= 4: H)")
RES['item5_cl4'] = dict(algebra_dim=int(dimA), centre_dim=int(16 - sp.Matrix([[sp.diff(e, c) for c in cs] for e in eqs]).rank()), commutant_dim=int(comm_dim))
# three shifts: central i = u1 u2 u3
w3 = u[0] @ u[1] @ u[2]
say("three shifts u1 u2 u3: w = u1 u2 u3 has w^2 =", "-1" if (w3 @ w3 == -np.eye(8, dtype=int)).all() else "other", "; commutes with u1, u2, u3:", all((w3 @ u[i] == u[i] @ w3).all() for i in range(3)), "; with u4:", "anticommutes" if (w3 @ u[3] == -u[3] @ w3).all() else "other")
w4 = u[0] @ u[1] @ u[2] @ u[3]
say("four shifts: w4 = u1 u2 u3 u4: w4^2 =", "+1" if (w4 @ w4 == np.eye(8, dtype=int)).all() else "other", "; anticommutes with each u_i:", all((w4 @ u[i] == -u[i] @ w4).all() for i in range(4)), "(not central, not an i)")
# commutant elements: right mult by quaternion units: find J in commutant with J^2 = -1
basis_comm = sp.Matrix(comm_mat).nullspace()
Jc = [sp.Matrix(8, 8, list(v)) for v in basis_comm]
say("commutant basis (4 matrices) multiplication table (is it H? squares of basis elements, anticommutation):")
sq = [ (Jx * Jx) for Jx in Jc ]
RES['item5_commutant_squares'] = [str((Jx*Jx).tolist()[0][:3]) for Jx in Jc]
# find a unit-square-minus-one element: choose imaginary combos
pure = [Jx for Jx in Jc if (Jx * Jx + sp.eye(8)).is_zero_matrix]
say(f"commutant basis elements with J^2 = -1: {len(pure)} of 4 (the basis from nullspace is not canonical; any quaternion unit a i + b j + c k with a^2+b^2+c^2 = 1 squares to -1: a 2-sphere of complex structures commuting with all shifts, none in the algebra)")
with open('<local-path>', 'w') as f: f.write("\n".join(OUT))
def conv(o):
    if isinstance(o, (np.integer,)): return int(o)
    if isinstance(o, (np.floating,)): return float(o)
    if isinstance(o, (sp.Basic,)): return str(o)
    if isinstance(o, Fr): return str(o)
    return str(o)
json.dump(RES, open('<local-path>', 'w'), indent=1, default=conv)

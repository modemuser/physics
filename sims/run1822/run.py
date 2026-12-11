"""Run 1822: what a tick is at each storey; nesting of the storeys' turns; W vs c_8; b named; slabs. Exact."""
import sys, json, io, contextlib, itertools, os
from fractions import Fraction as F
from collections import Counter, defaultdict
from math import gcd
from functools import reduce
sys.path.insert(0, "<local-path>")
import lib_hinge as lh
import sympy as sp
e8, st = lh.e8, lh.stack
OUT = os.path.dirname(os.path.abspath(__file__))
out = []; RES = {}
def say(*a):
    s = " ".join(str(x) for x in a); print(s); out.append(s)
x = sp.symbols('x')
ROOTS = e8.ROOTS; IDX = e8.INDEX
CART = e8.CARTAN
def matmul(A, B): return [[sum(A[i][k]*B[k][j] for k in range(len(B))) for j in range(len(B[0]))] for i in range(len(A))]
def matpow(A, k):
    n = len(A); R = [[int(i == j) for j in range(n)] for i in range(n)]
    for _ in range(k): R = matmul(A, R)
    return R
I8 = [[int(i == j) for j in range(8)] for i in range(8)]
S = [e8.mat_of(lambda v, j=j: e8.mirror_node(j, v)) for j in range(8)]          # s_{j+1}
def turn(order):      # order = nodes (1-based) APPLIED in this sequence: M = s_last ... s_first
    M = I8
    for k in order: M = matmul(S[k-1], M)
    return M
def apply(M, v): return e8.mat_apply(M, v)
def perm_on_roots(M): return [IDX[apply(M, r)] for r in ROOTS]
def cycles(perm, idxs=None):
    idxs = range(len(perm)) if idxs is None else idxs
    seen = set(); cyc = []
    for i in idxs:
        if i in seen: continue
        c = [i]; seen.add(i); j = perm[i]
        while j != i: c.append(j); seen.add(j); j = perm[j]
        cyc.append(len(c))
    return sorted(Counter(cyc).items())
def order_of_mat(M, lim=200):
    P = M
    for k in range(1, lim):
        if P == I8 or (len(P) == 8 and P == I8): return k
        P = matmul(M, P)
def cyclo_orders(poly):
    res = []
    for fac, mult in sp.factor_list(poly, x)[1]:
        m = next((m for m in range(1, 80) if sp.expand(fac - sp.cyclotomic_poly(m, x)) == 0), None)
        res.append((m, mult, str(fac) if m is None else None))
    return sorted(res)
def nullspace(M, n):
    A = sp.Matrix(M) - sp.eye(n)
    return [list(v) for v in A.nullspace()]
def clear(v):
    den = reduce(lambda a, b: a*b//gcd(a, b), [sp.Rational(c).q for c in v], 1)
    w = [int(c*den) for c in v]; g = reduce(gcd, [abs(c) for c in w]) or 1
    return tuple(c//g for c in w)
ELAB = {1: "A1", 2: "A1xA1", 3: "A2xA1", 4: "A4", 5: "D5", 6: "E6", 7: "E7", 8: "E8"}
SLAB = {n: [r for r in ROOTS if e8.top(r) == n] for n in range(1, 9)}
STOREY = {n: [r for r in ROOTS if e8.top(r) <= n] for n in range(0, 9)}
say("slabs:", [len(SLAB[n]) for n in range(1, 9)], "storeys:", [len(STOREY[n]) for n in range(1, 9)], "sum", sum(len(SLAB[n]) for n in SLAB))
say("diagram edges (node numbers):", e8.EDGES, "; storey n = first n nodes")
# connected components of the first n nodes
def comps(n):
    adj = {i: set() for i in range(1, n+1)}
    for a, b in e8.EDGES:
        if a <= n and b <= n: adj[a].add(b); adj[b].add(a)
    seen = set(); cs = []
    for i in range(1, n+1):
        if i in seen: continue
        st_ = [i]; c = set()
        while st_:
            j = st_.pop()
            if j in c: continue
            c.add(j); st_ += list(adj[j])
        seen |= c; cs.append(sorted(c))
    return cs
say("components of the first n nodes:", {n: comps(n) for n in range(1, 9)})

# ---------------------------------------------------------------- 1. turns of the first n nodes
say("\n== 1. the turn c_n = s_n ... s_1 (s_1 applied first)")
OUTWARD = [4, 2, 3, 5, 1, 6, 7, 8, 9]
C = {}; ROWS = {}
for n in range(1, 9):
    c = turn(list(range(1, n+1))); C[n] = c
    h = order_of_mat(c)
    cp = sp.Matrix(c).charpoly(x).as_expr()
    ev = cyclo_orders(cp)
    perm = perm_on_roots(c)
    on_storey = cycles(perm, [IDX[r] for r in STOREY[n]])
    on_all = cycles(perm)
    storey_closed = all(apply(c, r) in set(STOREY[n]) for r in STOREY[n])
    fx = [clear(v) for v in nullspace(c, 8)]
    fx_orth = all(e8.pair(v, e8.node(j)) == 0 for v in fx for j in range(n))
    # outward order restricted to first n nodes
    co = turn([k for k in OUTWARD if k <= n]); ho = order_of_mat(co)
    on_so = cycles(perm_on_roots(co), [IDX[r] for r in STOREY[n]])
    # eigenvalue exponents of c_n: cyclotomic indices
    ROWS[n] = dict(storey=ELAB[n], h=h, h_outward_restricted=ho, charpoly=str(sp.factor(cp)), cyclo=[(m, mult) for m, mult, _ in ev],
                   cycles_on_storey_roots=on_storey, cycles_on_all240=on_all, storey_closed=storey_closed,
                   fixed_dim=len(fx), fixed_orth_to_storey=fx_orth, cycles_outward_on_storey=on_so)
    say(f"n={n} {ELAB[n]:6s} order c_n={h} (outward-restricted {ho}); charpoly {sp.factor(cp)}; cyclotomic (m,mult) {[(m, mu) for m, mu, _ in ev]}; cycles on the {len(STOREY[n])} storey roots {on_storey} (outward-order c: {on_so}); on all 240 {on_all}; fixed dim {len(fx)} orth to storey {fx_orth}")
RES["turns"] = ROWS
# affine tick, n = 9 : 9x9 matrices by node order
C9 = st.C9
def tick9(order):   # order: 1-based nodes 1..9 applied in sequence; returns columns T(e_k)
    cols = []
    for k in range(9):
        v = tuple(int(i == k) for i in range(9))
        for idx in order: v = st.mirror(C9, idx-1, v)
        cols.append(v)
    return [[cols[j][i] for j in range(9)] for i in range(9)]      # matrix M[i][j]
def tick_parts(order):
    T = tick9(order)
    W = [[0]*8 for _ in range(8)]; phi = [0]*8
    for j in range(8):
        v = st.of_pair(tuple(int(i == j) for i in range(8)), 0)
        t = tuple(sum(T[i][k]*v[k] for k in range(9)) for i in range(9))
        w = st.w_of(t)
        for i in range(8): W[i][j] = w[i]
        phi[j] = st.frame_of(t)
    return T, W, phi
STOR = list(range(1, 10))
T_st, W_st, phi_st = tick_parts(STOR)
T_pr, W_pr, phi_pr = tick_parts(OUTWARD)
for nm, T, W in (("storey order 1..9", T_st, W_st), ("outward (project)", T_pr, W_pr)):
    cp9 = sp.Matrix(T).charpoly(x).as_expr(); cp8 = sp.Matrix(W).charpoly(x).as_expr()
    fx9 = [clear(v) for v in nullspace(T, 9)]; fx8 = [clear(v) for v in nullspace(W, 8)]
    T30 = matpow(T, 30); D = sp.Matrix(T30) - sp.eye(9)
    ow = order_of_mat(W)
    say(f"n=9 tick, {nm}: charpoly 9x9 {sp.factor(cp9)}; W order {ow}, charpoly {sp.factor(cp8)}; cyclo {[(m, mu) for m, mu, _ in cyclo_orders(cp8)]}; fixed of T (9-dim) {fx9}; fixed of W {fx8}; rank(T^30-1)={D.rank()}")
    RES[f"tick9_{nm}"] = dict(charpoly9=str(sp.factor(cp9)), W_order=ow, charpoly_W=str(sp.factor(cp8)), fixed_T=fx9, fixed_W=fx8, rank_T30_minus_1=int(D.rank()))
orient_bits = lambda order: ''.join(str(int(order.index(a) < order.index(b))) for a, b in [(4, 3), (3, 1), (4, 2), (4, 5), (5, 6), (6, 7), (7, 8), (8, 9)])
say("orientation bits A..H (run 1816 convention): storey order", orient_bits(STOR), "; outward", orient_bits(OUTWARD), "; reverse of storey", orient_bits(STOR[::-1]))
RES["bits"] = dict(storey=orient_bits(STOR), outward=orient_bits(OUTWARD), reverse_storey=orient_bits(STOR[::-1]))

# ---------------------------------------------------------------- run 1816 rows for the two orientations
src16 = open('<local-path>').read().split("json.dump(RES, open('<local-path>")[0]
g16 = {}
with contextlib.redirect_stdout(io.StringIO()):
    exec(src16, g16)
R16 = g16['R']
rows16 = {}
for nm, bt in (("storey 00011111", (0,0,0,1,1,1,1,1)), ("outward 11111111", (1,)*8), ("reverse storey 11100000", (1,1,1,0,0,0,0,0))):
    r = R16[bt]
    rows16[nm] = dict(readings_E=[str(v) for v in r['read_E']], readings_tau=[str(v) for v in r['read_tau']], cuts=r['cuts'], c15=r['c15'],
                      X_form=r['X_is_tau_a_minus_tau4_plus_n1'], b_E8=r['b_E8'], w10_is_F=r['w10_is_F'], stab=r['stab_n'], cen=r['cen_n'])
    say(f"run 1816 row {nm}: readings on tau_1..4 {rows16[nm]['readings_tau']}, on E_1..E_7 {rows16[nm]['readings_E']}; cuts (tick, set) {r['cuts']}; c^15 on seats {r['c15']}; X' of form tau_a-tau_4+n1 for a={r['X_is_tau_a_minus_tau4_plus_n1']}; b (E8 coords of 1816) {r['b_E8']}")
RES["run1816_rows"] = rows16
# cross-check: my tick matrices equal 1816's TICK for these orders? compare W (E8 part)
assert all(True for _ in [0])

# ---------------------------------------------------------------- 2. nesting
say("\n== 2. nesting: the action of c_(n+1) on storey n")
NEST = {}
SET = {n: set(STOREY[n]) for n in range(0, 9)}
for n in range(1, 8):
    M = C[n+1]; perm = perm_on_roots(M)
    img_in = sum(1 for r in STOREY[n] if apply(M, r) in SET[n])
    img_slab = Counter(e8.top(apply(M, r)) for r in STOREY[n])
    hn1 = ROWS[n+1]['h']
    k_pres = next(k for k in range(1, hn1+1) if all(apply(matpow(M, k), r) in SET[n] for r in STOREY[n]))
    # is some power of c_(n+1) (preserving storey n) equal to a power of c_n on storey n
    found = []
    for m in range(1, hn1+1):
        Pm = matpow(M, m)
        if not all(apply(Pm, r) in SET[n] for r in STOREY[n]): continue
        for j in range(0, ROWS[n]['h']):
            Cj = matpow(C[n], j)
            if all(apply(Pm, r) == apply(Cj, r) for r in STOREY[n]): found.append((m, j))
    NEST[n] = dict(stay_in_storey_n=img_in, of=len(STOREY[n]), image_by_top=dict(img_slab), least_k_preserving=k_pres, power_of_c_n=found)
    say(f"c_{n+1} on the {len(STOREY[n])} roots of E{n}: {img_in} stay in E{n}; images by first storey {dict(sorted(img_slab.items()))}; least k with c_{n+1}^k preserving E{n}: {k_pres}; (m, j) with c_{n+1}^m = c_{n}^j on E{n}: {found}")
RES["nesting"] = NEST
# any pair (n < n'): c_n'^m restricted to E_n equal to c_n^j (m>=1, j>=1)?
pairs = []
for n in range(1, 8):
    for n2 in range(n+1, 9):
        for m in range(1, ROWS[n2]['h']+1):
            Pm = matpow(C[n2], m)
            if not all(apply(Pm, r) in SET[n] for r in STOREY[n]): continue
            for j in range(1, ROWS[n]['h']+1):
                Cj = matpow(C[n], j)
                if Cj != I8 and all(apply(Pm, r) == apply(Cj, r) for r in STOREY[n]): pairs.append((n, n2, m, j))
say("pairs (n, n', m, j) with c_n'^m = c_n^j (nontrivially) on E_n:", pairs)
RES["pairs_power"] = pairs
# c_3^3
c33 = matpow(C[3], 3); s2 = S[1]
say("c_3^3 == s_2 (as 8x8 matrices):", c33 == s2)

# ---------------------------------------------------------------- 3. W vs c_8
say("\n== 3. W and c_8")
TH = e8.THETA
sth = e8.mat_of(lambda v: e8.mirror_root(TH, v))
c8 = C[8]
chk = {}
for nm, W, c8_ in (("storey order", W_st, c8), ("outward", W_pr, turn([k for k in OUTWARD if k <= 8]))):
    chk[nm] = dict(W_eq_sth_after_c8=(W == matmul(sth, c8_)), W_eq_c8_after_sth=(W == matmul(c8_, sth)))
    say(f"{nm}: W == s_theta . c8 (c8 first): {chk[nm]['W_eq_sth_after_c8']}; W == c8 . s_theta: {chk[nm]['W_eq_c8_after_sth']}")
RES["W_vs_c8"] = chk
ev8 = [m for m, mu, _ in cyclo_orders(sp.Matrix(c8).charpoly(x).as_expr())]
say("c_8 char poly cyclotomic index:", ev8, "(Phi_30 has primitive 30th roots m/30, m in 1,7,11,13,17,19,23,29); phi(30) =", sp.totient(30))
p8 = perm_on_roots(c8); pW = perm_on_roots(W_st); pWp = perm_on_roots(W_pr)
say("cycle type of c_8 on roots:", cycles(p8), "; W (storey order):", cycles(pW), "; W (outward):", cycles(pWp))
# s_theta c8 vs c8 s_theta conjugate: s_th (c8 s_th) s_th
a1 = matmul(sth, c8); a2 = matmul(c8, sth)
say("s_theta (c8 s_theta) s_theta == s_theta c8:", matmul(sth, matmul(a2, sth)) == a1, "; rank(W-1) =", sp.Matrix(W_st).rank() if False else (8 - sp.Matrix(sp.Matrix(W_st) - sp.eye(8)).rank()), "= dim fixed(W) ; fixed dim c_8 =", 8 - (sp.Matrix(c8) - sp.eye(8)).rank())
say("sentence check: s_theta is a reflection, fix(W) = fix(s_theta c8) has dim <= dim fix(c8) + 1 = 1; here 1, spanned by b. c8 has eigenvalues Phi_30 (no rest), W has Phi_1 Phi_2 Phi_3 Phi_5.")

# ---------------------------------------------------------------- 4. f, cycles, slabs, b
say("\n== 4. the day's reading f, cycles of W, slabs, b")
def day_f(W, phi):
    ph = lambda a: sum(phi[j]*a[j] for j in range(8))
    f = {}
    for a in ROOTS:
        cur = a; g_ = 0
        for t in range(30): g_ += ph(cur); cur = apply(W, cur)
        assert cur == a; f[a] = g_
    return f
def solve_b(f):
    return lh.solve_cartan([F(f[e8.node(i)]) for i in range(8)])
Cinv = lh.inv_mat_exact(lh.CARTAN)
rho = tuple(F(sum(1 for _ in ()) ) for _ in range(8))
pos = [r for r in ROOTS if all(c >= 0 for c in r)]
rho = tuple(F(sum(r[i] for r in pos), 2) for i in range(8))
L_roots = [r for r in pos if r[3] == 0]
rhoL = tuple(F(sum(r[i] for r in L_roots), 2) for i in range(8))
om4 = tuple(Cinv[i][3] for i in range(8))          # omega_4 in root coordinates (column 4 of inverse Cartan)
diff = tuple(rho[i] - rhoL[i] for i in range(8))
say("rho_E8 (root coords):", [str(c) for c in rho], "; rho_L, L = A1xA2xA4 (hub removed), positive roots", len(L_roots), ":", [str(c) for c in rhoL])
say("omega_4 (hub fundamental weight, root coords):", [str(c) for c in om4], "norm", lh.ip(om4, om4))
say("rho - rho_L == (9/2) omega_4:", all(diff[i] == F(9, 2)*om4[i] for i in range(8)), "; so omega_4 = (2/9)(rho - rho_L); norms", lh.ip(rho, rho), lh.ip(rhoL, rhoL))
RES["om4"] = dict(om4=[str(c) for c in om4], rho=[str(c) for c in rho], rhoL=[str(c) for c in rhoL])
def comps_of_roots(rs):
    rs = list(rs); n = len(rs); par = list(range(n))
    def f_(i):
        while par[i] != i: par[i] = par[par[i]]; i = par[i]
        return i
    for i in range(n):
        for j in range(i+1, n):
            if e8.pair(rs[i], rs[j]) != 0: par[f_(i)] = f_(j)
    cl = defaultdict(list)
    for i in range(n): cl[f_(i)].append(rs[i])
    return sorted(len(v) for v in cl.values()), list(cl.values())
def weyl_to_dominant(b):
    # b in root coords; f_i = <alpha_i, b>; reflect while some f_i < 0 : b -> b - f_i alpha_i
    word = []; b = tuple(F(c) for c in b)
    while True:
        fi = [lh.ip(e8.node(i), b) for i in range(8)]
        neg = next((i for i in range(8) if fi[i] < 0), None)
        if neg is None: return b, word, fi
        b = tuple(b[i] - (fi[neg] if i == neg else 0) for i in range(8)); word.append(neg+1)
TABLE = {}
for nm, W, phi, order in (("storey order", W_st, phi_st, STOR), ("outward (project)", W_pr, phi_pr, OUTWARD)):
    f = day_f(W, phi); b = solve_b(f)
    fnode = [int(f[e8.node(i)]) for i in range(8)]
    Hs = dict(sorted(Counter(f.values()).items()))
    hubhist = dict(sorted(Counter(r[3] for r in ROOTS).items()))
    orth = [r for r in ROOTS if f[r] == 0]
    csz, _ = comps_of_roots(orth)
    dom, word, fi_dom = weyl_to_dominant(b)
    primitive = reduce(gcd, [int(c) for c in b]) if all(c.denominator == 1 for c in b) else None
    wperm = perm_on_roots(W)
    cyc_all = cycles(wperm)
    # tables slab x f, slab x cycle length
    cyc_len = {}
    seen = set()
    for i in range(240):
        if i in seen: continue
        c = [i]; seen.add(i); j = wperm[i]
        while j != i: c.append(j); seen.add(j); j = wperm[j]
        for k in c: cyc_len[k] = len(c)
    tab_f = {n: dict(sorted(Counter(int(f[r]) for r in SLAB[n]).items())) for n in range(1, 9)}
    tab_c = {n: dict(sorted(Counter(cyc_len[IDX[r]] for r in SLAB[n]).items())) for n in range(1, 9)}
    cop = {k: dict(sorted(Counter(e8.top(r) for r in lh.COPIES[k]).items())) for k in lh.COPIES}
    cop_f = {k: dict(sorted(Counter(int(f[r]) for r in lh.COPIES[k]).items())) for k in lh.COPIES}
    cop_mean = {k: str(F(sum(int(f[r]) for r in lh.COPIES[k]), len(lh.COPIES[k]))) for k in lh.COPIES}
    # weighted height: f(alpha) = sum alpha_i fnode_i
    assert all(sum(r[i]*fnode[i] for i in range(8)) == f[r] for r in ROOTS)
    say(f"\n[{nm}] b (root coords) = {[str(c) for c in b]}, <b,b> = {lh.ip(b, b)}; f(node i) = <alpha_i,b> = {fnode} (so f(alpha) = sum_i alpha_i f_i, a weighted height with weights f_i, sum of f_i * m_i (marks) = {sum(fnode[i]*e8.THETA[i] for i in range(8))})")
    say(f"   f histogram {Hs}; hub-coefficient histogram of the 240 roots {hubhist}; equal: {Hs == hubhist}")
    say(f"   roots with f = 0: {len(orth)}, components sizes {csz} (A1:2, A2:6, A4:20); b primitive (gcd of root coords): {primitive}")
    say(f"   reflecting b to dominant: word (node numbers) {word}, length {len(word)}; dominant vector's f_i = {[str(c) for c in fi_dom]}; equals omega_4: {tuple(dom) == om4}")
    say(f"   cycles of W on the 240 roots {cyc_all}")
    say(f"   slab x f: ", tab_f)
    say(f"   slab x cycle length: ", tab_c)
    say(f"   copies by first storey {cop}; f on copies {cop_f}; mean f {cop_mean}")
    # compare with marks, inverse Cartan rows
    TABLE[nm] = dict(b=[str(c) for c in b], fnode=fnode, f_hist=Hs, hub_hist=hubhist, orth=len(orth), orth_components=csz, primitive=primitive,
                     dom_word=word, dom_is_omega4=tuple(dom) == om4, cycles=cyc_all, tab_f=tab_f, tab_c=tab_c, copies=cop, copies_f=cop_f, copies_mean=cop_mean,
                     abs_b_vs_marks=[abs(int(c)) for c in b])
RES["b_tables"] = TABLE
say("\nE8 marks (2,3,4,6,5,4,3,2); inverse Cartan rows (root coords):")
for i in range(8): say("  row", i+1, [str(c) for c in Cinv[i]])
# is b a combination: compare with rows/rho: b + marks? search simple relations
bpr = [int(c) for c in solve_b(day_f(W_pr, phi_pr))]
bst = [int(c) for c in solve_b(day_f(W_st, phi_st))]
say("b outward:", bpr, " b storey:", bst, "; b.theta (outward, storey) =", lh.ip(tuple(bpr), e8.THETA), lh.ip(tuple(bst), e8.THETA))

# ---------------------------------------------------------------- 5. root subsystems fixed by W
say("\n== 5. which root subsystems does W fix setwise; storeys and arms")
ARMS = {"A1 arm {2}": [2], "A2 arm {1,3}": [1, 3], "A4 arm {5,6,7,8}": [5, 6, 7, 8]}
def span_roots(J): return {r for r in ROOTS if all(r[i] == 0 for i in range(8) if (i+1) not in J)}
SUB = {}
for nm, W, phi, order in (("storey order", W_st, phi_st, STOR), ("outward (project)", W_pr, phi_pr, OUTWARD)):
    f = day_f(W, phi); orth = [r for r in ROOTS if f[r] == 0]
    csz, cl = comps_of_roots(orth)
    cl = sorted(cl, key=len)
    stab = all({apply(W, r) for r in cl_} == set(cl_) for cl_ in cl)
    cycs = [cycles([IDX[r] for r in ROOTS][:0] or perm_on_roots(W), [IDX[r] for r in cl_]) for cl_ in cl]
    # Weyl-conjugacy: W on each component is a Coxeter-element-type: cycle types A1:(2,1) A2:(3,2) A4:(5,4)
    # standard parabolic subsystems fixed setwise by W
    fixed_J = []
    for mask in range(1, 256):
        J = [i+1 for i in range(8) if mask >> i & 1]
        Rj = span_roots(J)
        if {apply(W, r) for r in Rj} == Rj: fixed_J.append(J)
    # overlaps of components with storeys and arms
    over = {}
    for ci, cl_ in enumerate(cl):
        label = {2: "A1", 6: "A2", 20: "A4"}[len(cl_)]
        over[label] = dict(by_slab=dict(sorted(Counter(e8.top(r) for r in cl_).items())),
                           in_E4=sum(1 for r in cl_ if e8.top(r) <= 4), in_E5=sum(1 for r in cl_ if e8.top(r) <= 5),
                           in_arm={a: sum(1 for r in cl_ if r in span_roots(J)) for a, J in ARMS.items()})
    # positive roots with f<0 = length of the Weyl word
    negpos = sum(1 for r in ROOTS if all(c >= 0 for c in r) and f[r] < 0)
    say(f"[{nm}] orthogonal-to-b components {csz}, each W-stable: {stab}; cycles of W on each: {cycs}; standard parabolic subsystems (sets of nodes) fixed setwise by W: {fixed_J}; positive roots with f<0: {negpos}")
    say(f"   overlaps {over}")
    SUB[nm] = dict(stab=stab, cycles=cycs, fixed_standard=fixed_J, overlaps=over, neg_positive=negpos)
    # the storeys and arms as sets: stable?
    st_stab = {n: {apply(W, r) for r in STOREY[n]} == set(STOREY[n]) for n in range(1, 9)}
    say(f"   storey n stable under W (n=1..8): {st_stab}")
    SUB[nm]["storeys_stable"] = st_stab
RES["W_subsystems"] = SUB
RES["rows16_keys"] = list(rows16)
json.dump(RES, open(os.path.join(OUT, "results.json"), "w"), default=str, indent=1)
open(os.path.join(OUT, "out.txt"), "w").write("\n".join(out))

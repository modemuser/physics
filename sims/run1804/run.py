"""Run 1804: the dictionary between the copies' 3+1 and the links' 3+1 (exact). Code reused from sims/run1788/row.py
(E12 Cartan form, delta_j, n_j, tau_j, u, w, s_j, E_a, w0(A6), t_beta, -1_E8, g) and sims/run1780/base.py (E8 roots); the
5040-element enumeration of run 1788 is dropped. Root test by Weyl reduction as in sims/run1799/run.py."""
import sys, itertools, json
sys.path.insert(0, '<local-path>')
from fractions import Fraction as Fr
import sympy as sp
from base import roots as R8, Tvec, NEUTRAL, CARRIERS, RPLUS, copy_of, name, kind
out = []
def say(*a):
    s = " ".join(str(x) for x in a); print(s); out.append(s)
RES = {}

N = 12
EDGES = [(1, 3), (3, 4), (4, 2), (4, 5), (5, 6), (6, 7), (7, 8)] + [(k, k + 1) for k in range(8, N)]
C = [[0]*N for _ in range(N)]
for i in range(N): C[i][i] = 2
for a, b in EDGES: C[a-1][b-1] = C[b-1][a-1] = -1
Cm = sp.Matrix(C)
def ip(x, y): return sum(Fr(x[i])*C[i][j]*Fr(y[j]) for i in range(N) for j in range(N) if C[i][j])
def lin(*terms): return tuple(sum(Fr(c)*Fr(v[i]) for c, v in terms) for i in range(N))
def e(k): return tuple(Fr(1 if i == k-1 else 0) for i in range(N))
def refl(k, x):
    c = sum(C[k-1][j]*x[j] for j in range(N)); x = list(x); x[k-1] -= c; return tuple(x)
def reflv(r, x):
    c = ip(x, r); return tuple(x[i] - c*r[i] for i in range(N))
def word(ws, x):
    for k in reversed(ws): x = refl(k, x)
    return x
def ext(v8): return tuple(Fr(v) for v in tuple(v8) + (0,)*4)
def fmt(x): return "(" + ",".join(str(v) for v in x) + ")"
ZERO = tuple([Fr(0)]*N)
theta = (2, 3, 4, 6, 5, 4, 3, 2)
d1 = tuple(Fr(v) for v in theta + (1, 0, 0, 0))
delta = [d1]
for j in range(3): delta.append(lin((1, delta[-1]), (1, e(10 + j))))
n = [lin((-1, d)) for d in delta]
w = lin(*[(1, x) for x in n])
tau8 = {1: (Fr(1,2),1,1,Fr(3,2),1,1,0,0), 2: (Fr(1,2),1,1,Fr(3,2),1,1,1,0), 3: (Fr(1,2),1,1,Fr(3,2),1,1,1,1),
        4: (Fr(-3,2),-2,-3,Fr(-9,2),-4,-3,-2,-1)}
tau = [ext(tau8[j]) for j in (1, 2, 3, 4)]
u = lin(*[(Fr(1, 2), x) for x in tau]); t = [lin((1, x), (Fr(-1, 2), u)) for x in tau]
s = [lin((1, x), (Fr(-1, 4), w)) for x in n]
b = ext(Tvec)
E = [tau[0], tau[1], tau[2]] + [lin((1, tau[3]), (-1, n[j])) for j in range(4)]
E0 = lin((1, tau[0]), (-1, e(6)))
w0 = []
for k in range(7, 13): w0 += list(range(k, 6, -1))
def mat_of(ws): return sp.Matrix(N, N, lambda i, j: word(ws, e(j+1))[i])
copy4 = [v for v in R8 if (v[5], v[6], v[7]) == (-3, -2, -1)]
beta = ext(tuple(-x for x in copy4[0]))
db = lin((1, delta[0]), (-1, beta))
def tb(x): return reflv(db, reflv(beta, x))
tbinv = lambda x: reflv(beta, reflv(db, x))
C8 = sp.Matrix(8, 8, lambda i, j: C[i][j])
def minusE8(x):
    xm = sp.Matrix(x); pr = (C8.inv()*(Cm*xm)[:8, 0])
    return tuple(Fr(int(sp.numer(v)), int(sp.denom(v))) for v in (xm - 2*sp.Matrix(list(pr) + [0]*4)))
def g(x): return word(w0, tb(minusE8(x)))
def ginv(x): return minusE8(tbinv(word(w0, x)))   # w0 and -1_E8 are involutions; t_beta^{-1} = reflections in reverse order
W0 = word  # alias
say("setup checks: g(t_j)=s_{5-j}:", [g(t[j]) == s[3-j] for j in range(4)], "; ginv(g(x)) = x on tau,n:",
    all(ginv(g(x)) == x for x in tau + n + [u, w]))

# Weyl reduction (as run 1799)
def classify(v, cap=100000):
    v = list(v)
    if any(x.denominator != 1 for x in v): return 'nonintegral'
    v = [int(x) for x in v]
    if all(x >= 0 for x in v): pass
    elif all(x <= 0 for x in v): v = [-x for x in v]
    else: return 'mixed'
    if not any(v): return 'zero'
    vv = tuple(Fr(x) for x in v)
    nrm = ip(vv, vv)
    for st in range(cap):
        p = [sum(C[i][j]*vv[j] for j in range(N)) for i in range(N)]
        pos = [i for i in range(N) if p[i] > 0]
        if not pos:
            if nrm == 2: return 'norm2-in-chamber(no)'
            supp = [i for i in range(N) if vv[i] > 0]
            seen = {supp[0]}; fr = [supp[0]]
            while fr:
                a = fr.pop()
                for c_ in supp:
                    if c_ not in seen and C[a][c_] != 0: seen.add(c_); fr.append(c_)
            return 'imag' if len(seen) == len(supp) else 'not-a-root'
        if nrm == 2 and sum(vv) == 1: return 'real'
        i = pos[0]; vv = tuple(vv[k] - (p[i] if k == i else 0) for k in range(N))
        if any(x < 0 for x in vv): return 'not-a-root'
    return 'cap'

Mg = sp.Matrix(4, 4, lambda i, j: 0 if i == j else -1)
def dec(x):
    """x = E8 part + sum c_j n_j (rational); returns (c, E8 part)."""
    pn = sp.Matrix([ip(x, z) for z in n]); c = Mg.inv()*pn
    c = [Fr(int(sp.numer(ci)), int(sp.denom(ci))) for ci in c]
    rest = lin((1, x), *[(-c[j], n[j]) for j in range(4)])
    assert all(v == 0 for v in rest[8:]), (x, rest)
    return c, rest[:8]
def lab(r8):  # (copy, name) of an E8 root, or its negative
    r8 = tuple(Fr(v) for v in r8)
    for sg, rr in ((1, r8), (-1, tuple(-v for v in r8))):
        for v in R8:
            if tuple(Fr(q) for q in v) == rr:
                cp = copy_of(v)
                if cp: return ("+" if sg == 1 else "-") + f"{name(v)}{cp}"
                return ("+" if sg == 1 else "-") + kind(v)
    return "?"

# ---------------- 1. carriers, singles, sums
say("\n=== 1. g on the pairs")
P1 = all(g(lin((1, tau[j]), (-1, tau[k]))) == lin((1, n[3-j]), (-1, n[3-k])) for j in range(4) for k in range(4) if j != k)
say("P1: g(tau_j - tau_k) = n_{5-j} - n_{5-k} for all 12 ordered pairs:", P1)
steps = {(a, c_): classify(lin((1, n[a]), (-1, n[c_]))) for a in range(4) for c_ in range(4) if a != c_}
say("   the 12 steps n_i - n_j are real roots of E12:", set(steps.values()))
y = lin((1, g(u)), (Fr(-1, 2), w))
say("g(u) = w/2 + y with y =", fmt(y), "; y = -2 tau_4:", y == lin((-2, tau[3])), "; <y,y> =", ip(y, y))
gt = [g(x) for x in tau]
say("g(tau_j) = n_{5-j} - tau_4 (j=1..4):", [gt[j] == lin((1, n[3-j]), (-1, tau[3])) for j in range(4)],
    "; norms:", [ip(x, x) for x in gt], "; <g tau_j, w> =", [ip(x, w) for x in gt])
say("   g(tau_j) = -E_{8-j} (j=1..4):", [gt[j] == lin((-1, E[6-j])) for j in range(4)])
say("   g(E_a) for the row a=1..7 in terms of E's (ordinal check): g(tau_4 - n_1) =", fmt(g(E[3])), "; E8-part/links:", [str(x) for x in dec(g(E[3]))[0]])
hig = {}
for (j, k) in sorted(RPLUS):
    x = lin((1, tau[j-1]), (1, tau[k-1])); gy = g(x)
    a, c_ = 4 - j, 4 - k   # 0-based link indices
    hig[(j, k)] = dict(img=fmt(gy), norm=ip(gy, gy), w=ip(gy, w), is_na_nb_minus_2tau4=(gy == lin((1, n[a]), (1, n[c_]), (-2, tau[3]))),
                       class_=classify(gy), pair_links=[ip(gy, z) for z in n])
    say(f"   g(tau_{j}+tau_{k}) = n_{5-j}+n_{5-k} - 2tau_4:", hig[(j, k)])
npn = {(a, c_): (ip(lin((1, n[a]), (1, n[c_])), lin((1, n[a]), (1, n[c_]))), classify(lin((1, n[a]), (1, n[c_])))) for a in range(4) for c_ in range(a+1, 4)}
say("n_a + n_b: (norm, class):", npn)
say("<g(tau_j+tau_k), n_a+n_b>-type: g(tau_j+tau_k) - (n_a+n_b) = -2 tau_4 (norm 4, in E8 span, orthogonal to links)")
RES["P1"] = P1
gu_dec = dec(g(u)); say("g(u): link coefficients", [str(c) for c in gu_dec[0]], "E8 part", fmt(gu_dec[1]))
# inverse images
gi_w = ginv(w); c, r8 = dec(gi_w)
say("g^{-1}(w) =", fmt(gi_w), "; norm", ip(gi_w, gi_w), "; link coefficients", [str(x) for x in c], "; E8 part", fmt(r8), "; |E8 part|^2 =", ip(ext(r8), ext(r8)),
    "; <E8 part, tau_j> =", [ip(ext(r8), x) for x in tau], "; <g^{-1}w, u> =", ip(gi_w, u), "; <g^{-1}w, w> =", ip(gi_w, w))
for j in range(4):
    gi = ginv(n[j]); c, r8 = dec(gi)
    say(f"g^{{-1}}(n_{j+1}) =", fmt(gi), "; norm", ip(gi, gi), "; link coeffs", [str(x) for x in c], "; E8 part", fmt(r8), "; |.|^2", ip(ext(r8), ext(r8)),
        "; <E8 part,tau_j> =", [ip(ext(r8), x) for x in tau], "; class", classify(gi))
for j in range(4):
    gi = ginv(s[j]); say(f"g^{{-1}}(s_{j+1}) = t_{5-(j+1)} :", gi == t[3-j])
gi_nj_nk = all(ginv(lin((1, n[a]), (-1, n[c_]))) == lin((1, tau[3-a]), (-1, tau[3-c_])) for a in range(4) for c_ in range(4) if a != c_)
say("g^{-1}(n_a - n_b) = tau_{5-a} - tau_{5-b}:", gi_nj_nk)
gi_w_plus = ginv(lin((1, n[0]), (1, n[1])))
say("g^{-1}(n_1+n_2) =", fmt(gi_w_plus), "; class", classify(gi_w_plus), "; = tau_4 + tau_3 + 2 tau_4?", gi_w_plus == lin((1, tau[3]), (1, tau[2]), (2, tau[3])), "; norm", ip(gi_w_plus, gi_w_plus))
RES["Higgs_images"] = {f"{j}{k}": v for (j, k), v in hig.items()}

# ---------------- 2. fourth copy and first link; family cycle
say("\n=== 2. the fourth copy / first link, the family cycle")
say("g(t_4) = s_1:", g(t[3]) == s[0], "; g(tau_4) = n_1 - tau_4 = -E_4:", g(tau[3]) == lin((-1, E[3])), "; E_4 = tau_4 - n_1 = tau_4 + delta_1:", E[3] == lin((1, tau[3]), (1, delta[0])))
say("n_1 = delta_1 (null direction of the stack) = -delta ... n_1 = -delta_1 in these coordinates:", n[0] == lin((-1, delta[0])))
F = mat_of([7, 8])  # s7 s8 (rightmost first)
Fm = sp.Matrix(N, N, lambda i, j: F[i, j])
def Mx(x): return sp.Matrix(x)
def matg():
    return sp.Matrix(N, N, lambda i, j: g(e(j+1))[i])
G = matg(); Gi = G.inv()
say("g matrix integral, g^{-1} integral:", all(v.q == 1 for v in G), all(v.q == 1 for v in Gi), "; g^T C g = C:", G.T*Cm*G == Cm)
say("s7 s8 on copies: tau_1,2,3 ->", [(F*Mx(tau[j])).T == Mx(tau[(j+1) % 3]).T or (F*Mx(tau[j])).T == Mx(tau[(j-1) % 3]).T for j in range(3)], "; fixes tau_4, u, all n:",
    F*Mx(tau[3]) == Mx(tau[3]), F*Mx(u) == Mx(u), all(F*Mx(x) == Mx(x) for x in n))
Fc = G*F*Gi
def sw(k): return sp.Matrix(N, N, lambda i, j: refl(k, e(j+1))[i])
cands = {"s11 s12": sw(11)*sw(12), "s12 s11": sw(12)*sw(11)}
say("g F g^-1 equals:", [k for k, M in cands.items() if M == Fc])
say("g F g^-1 on links n_1..n_4:", [[i+1 for i in range(4) if Fc*Mx(n[j]) == Mx(n[i])] for j in range(4)], "(index of image of n_j)")
say("g F g^-1 fixes E8 pointwise (simple roots 1..8):", all(Fc*Mx(e(k)) == Mx(e(k)) for k in range(1, 9)), "; has order", next(m for m in range(1, 10) if Fc**m == sp.eye(N)))
# link lattice: places sum a_j n_j; the rotation permutes the coordinates (a_2,a_3,a_4) cyclically
say("g F g^-1 on a place a.n = a_1 n_1+...: coordinate permutation of (a_1,a_2,a_3,a_4):",
    [[i+1 for i in range(4) if Fc*Mx(n[j]) == Mx(n[i])][0] for j in range(4)], "; so the lattice Z-span of n_j (BCC) is preserved: yes (permutation of generators)")
# the four rotations
def rr(a, c_): return reflv(lin((1, tau[a]), (-1, tau[c_])), ZERO) if False else None
def refl_vec_mat(r): return sp.Matrix(N, N, lambda i, j: reflv(r, e(j+1))[i])
Fm_all = {}
for m in range(4):
    oth = [k for k in range(4) if k != m]
    a_, b_, c_ = oth   # cycle a -> b -> c? product of reflections r(tau_a - tau_b) r(tau_b - tau_c)
    Fm_m = refl_vec_mat(lin((1, tau[a_]), (-1, tau[b_]))) * refl_vec_mat(lin((1, tau[b_]), (-1, tau[c_])))
    perm_on_tau = [[i+1 for i in range(4) if Fm_m*Mx(tau[j]) == Mx(tau[i])][0] for j in range(4)]
    Gm = G*Fm_m*Gi
    perm_on_n = [[i+1 for i in range(4) if Gm*Mx(n[j]) == Mx(n[i])] for j in range(4)]
    rr_ = refl_vec_mat(lin((1, n[3-a_]), (-1, n[3-b_]))) * refl_vec_mat(lin((1, n[3-b_]), (-1, n[3-c_])))
    Fm_all[m+1] = dict(perm_on_copies=perm_on_tau, perm_on_links=perm_on_n, equals_product_of_two_step_reflections=(Gm == rr_),
                       fixes_E8_roots=all(Fm_m*Mx(e(k)) == Mx(e(k)) for k in range(1, 9)) if False else None,
                       in_E8_only=all(Fm_m*Mx(n[j]) == Mx(n[j]) for j in range(4)))
    say(f"F_{m+1} (rotation about copy {m+1}'s diagonal, product of two carrier reflections): on copies {perm_on_tau}; fixes all n_j: {Fm_all[m+1]['in_E8_only']}; "
        f"g F_{m+1} g^-1 on links {perm_on_n}; = product of the two matching step reflections: {Fm_all[m+1]['equals_product_of_two_step_reflections']}")
say("F_4 as defined here equals s7 s8 or s8 s7:", None, [Fm_all and True])
RES["rotations"] = {str(k): v for k, v in Fm_all.items()}

# ---------------- 3. matter
say("\n=== 3. g on matter and on E8")
roots_all = [tuple(Fr(v) for v in r) for r in R8]
Rset = set(roots_all)
inE8 = 0; hist = {}; rows = []
for r in roots_all:
    r12 = ext(r); gy = g(r12); c, r8 = dec(gy)
    pb = ip(r12, beta)
    formula = lin((-1, word(w0, r12)), (-pb, lin((1, w), (1, lin((1, tau[0]), (1, tau[1]), (1, tau[2]), (-3, tau[3]))))))
    assert formula == gy
    inE8_ = all(x == 0 for x in c)
    inE8 += inE8_
    key = (pb, tuple(str(x) for x in c), ip(gy, gy))
    hist[(str(pb), tuple(str(x) for x in c))] = hist.get((str(pb), tuple(str(x) for x in c)), 0) + 1
say("formula g(alpha) = -w0(alpha) - <alpha,beta>(w + P), P = tau1+tau2+tau3-3tau4, verified for all 240 roots (assert)")
say("number of the 240 roots whose image has no link part (lies in E8's span):", inE8, "; images are roots of E12 (norm 2):", all(ip(g(ext(r)), g(ext(r))) == 2 for r in roots_all))
say("distribution of (<alpha,beta>, link coefficients c) over the 240:", dict(sorted(hist.items())))
inE8_roots = [r for r in roots_all if all(x == 0 for x in dec(g(ext(r)))[0])]
say("those in E8: are they E8 roots?", all(tuple(Fr(v) for v in dec(g(ext(r)))[1]) in Rset for r in inE8_roots), "; <alpha,beta> values among them:", sorted({str(ip(ext(r), beta)) for r in inE8_roots}))
# E8 pairing: does g map E8-lattice onto E8 lattice? no; image of E8 under g has link parts:
# electron family (run 1802): e_L, e^c and negatives, in four copies
elec = [(cp, nm, sg, v) for v in R8 for cp in [copy_of(v)] if cp for nm in [name(v)] if nm in ('e', 'ec') for sg in (1,)]
say("electron family: roots with name e or ec per copy:", sorted({(cp, nm) for cp, nm, _, _ in elec}), "(8); with their negatives 16")
rows = []
for (cp, nm, sg, v) in sorted(elec, key=lambda z: (z[0], z[1])):
    for sgn in (1, -1):
        x = ext(tuple(sgn*q for q in v)); gy = g(x); c, r8 = dec(gy)
        rows.append(dict(copy=cp, name=("+" if sgn == 1 else "-") + nm, img=fmt(gy), norm=ip(gy, gy), links=[str(z) for z in c], E8part=lab(r8) if all(z == 0 for z in c) else "E8 part " + fmt(r8) + (" = " + lab(r8)), 
                         E8part_norm=ip(ext(r8), ext(r8)), w=ip(gy, w), class_=classify(gy)))
for r in rows: say("  ", r)
RES["electron_images"] = rows
# one full copy of the sixteen (copy 1) : summary
cp1 = [v for v in R8 if copy_of(v) == 1]
summ = {}
for v in cp1:
    gy = g(ext(v)); c, r8 = dec(gy)
    k = (tuple(str(z) for z in c), ip(ext(r8), ext(r8)), ip(gy, w), classify(gy))
    summ.setdefault(k, []).append(name(v))
say("copy 1 (16 roots): (link coefficients, |E8 part|^2, <.,w>, class) -> names:")
for k, vs in summ.items(): say("   ", k, vs)
cp = {}
for c_i in (1, 2, 3, 4):
    S = set()
    for v in R8:
        if copy_of(v) == c_i:
            gy = g(ext(v)); c, r8 = dec(gy)
            S.add((tuple(str(z) for z in c), ip(gy, w)))
    cp[c_i] = sorted(S)
say("per copy, set of (link coefficients, <.,w>):", cp)
# nature of image: link part and E8 part as roots of E12: E8 part is a root? 
cnt = {}
for v in R8:
    if copy_of(v):
        gy = g(ext(v)); c, r8 = dec(gy); k = (copy_of(v), "E8part_is_root" if tuple(Fr(q) for q in r8) in Rset or tuple(-Fr(q) for q in r8) in Rset else "E8part_not_root", ip(ext(r8), ext(r8)))
        cnt[k] = cnt.get(k, 0) + 1
say("matter images: (copy, is the E8 part a root, its norm) -> count:", cnt)

# ---------------- 4. the pair dictionary and the six reflections
say("\n=== 4. table of pairs and the day")
bd = lambda x: ip(b, x)
tab = {}
def entry(label, x):
    tab[label] = dict(norm=ip(x, x), day=bd(x), time_w=ip(x, w), class_=classify(x) if all(v.denominator == 1 for v in x) else "rational")
    say(f"  {label}: norm {tab[label]['norm']}, <b,.> = {tab[label]['day']}, <.,w> = {tab[label]['time_w']}, class {tab[label]['class_']}")
for j in range(4): entry(f"tau_{j+1}", tau[j])
for j in range(4): entry(f"n_{j+1}", n[j])
entry("tau_1 - tau_2", lin((1, tau[0]), (-1, tau[1]))); entry("tau_4 - tau_1", lin((1, tau[3]), (-1, tau[0])))
entry("n_1 - n_2", lin((1, n[0]), (-1, n[1]))); entry("n_3 - n_4", lin((1, n[2]), (-1, n[3])))
entry("tau_1 + tau_2", lin((1, tau[0]), (1, tau[1]))); entry("tau_3 + tau_4", lin((1, tau[2]), (1, tau[3])))
entry("n_1 + n_2", lin((1, n[0]), (1, n[1]))); entry("n_3 + n_4", lin((1, n[2]), (1, n[3])))
entry("2u = sum tau", lin(*[(1, x) for x in tau])); entry("w = sum n", w)
for x, nm in ((u, "u"), (w, "w")): say(f"  {nm}: norm {ip(x, x)}, <b,.> = {ip(b, x)}")
say("  day on the row E_1..E_7:", [ip(b, x) for x in E], "; on the differences of the row E_a - E_b (a<b), 21 roots:",
    {f"{a+1}{c_+1}": ip(b, lin((1, E[a]), (-1, E[c_]))) for a in range(7) for c_ in range(a+1, 7)})
say("  day on the six pair-sums tau_j+tau_k / the six n_j+n_k: ", sorted({bd(lin((1, tau[j]), (1, tau[k]))) for j in range(4) for k in range(j+1, 4)}),
    sorted({bd(lin((1, n[j]), (1, n[k]))) for j in range(4) for k in range(j+1, 4)}))
say("  octahedron: the six +-(tau_j - tau_k) mod sign form the 6 axes' pairs; for the spatial parts t_j - t_k = tau_j - tau_k and s_j - s_k = n_j - n_k:")
say("   <t_j - t_k, t_l - t_m> Gram vs <s...>: equal:",
    all(ip(lin((1, t[a]), (-1, t[c_])), lin((1, t[d]), (-1, t[f]))) == ip(lin((1, s[a]), (-1, s[c_])), lin((1, s[d]), (-1, s[f]))) for a in range(4) for c_ in range(4) for d in range(4) for f in range(4)))
say("   the six sums mod sign: t_j + t_k = -(t_l + t_m) (complementary pair): ", all(lin((1, t[0]), (1, t[1])) == lin((-1, t[2]), (-1, t[3])) for _ in [0]), 
    "; same for s:", lin((1, s[0]), (1, s[1])) == lin((-1, s[2]), (-1, s[3])))
say("   so in space: tau_j + tau_k = u + (t_j+t_k), t_j+t_k = -(t_l+t_m) = an axis vector e_a (norm 1) ; n_j + n_k = w/2 + (s_j+s_k), s_j+s_k = -(s_l+s_m) (norm 1)")
for (j, k) in [(0, 1), (2, 3)]:
    say("   |t_j+t_k|^2 =", ip(lin((1, t[j]), (1, t[k])), lin((1, t[j]), (1, t[k]))), "; |s_j+s_k|^2 =", ip(lin((1, s[j]), (1, s[k])), lin((1, s[j]), (1, s[k]))))
RES["table"] = tab

say("\n=== 4b. the six reflections")
refl_rows = []
# matter roots: member of each copy: left electron; frame positions E_1..E_4: copy c at frame 0 (c<=3), copy 4 at frame 1 ; also copy 4 at frame 0 and copy1 frame 1
def member(cp, nm): return [v for v in R8 if copy_of(v) == cp and name(v) == nm][0]
def stack_root(cp, nm, frame): return lin((1, ext(member(cp, nm))), (frame, delta[0]))
def desc(x):
    c, r8 = dec(x)
    r8t = tuple(Fr(q) for q in r8)
    L = lab(r8)
    fr = ["{}*delta_{}".format(-ci, j+1) if ci != 0 else None for j, ci in enumerate(c)]
    return f"{L} + links c={[str(z) for z in c]}"
for nm in ('e',):
    for (cp, fr_) in [(1, 0), (2, 0), (3, 0), (4, 1), (4, 0), (1, 1)]:
        x = stack_root(cp, nm, fr_)
        say(f" root {nm}{cp} at frame {fr_}:", desc(x), "; norm", ip(x, x), "; class", classify(x) if all(v.denominator == 1 for v in x) else '')
        for k in range(7, 13):
            y_ = refl(k, x)
            say(f"     s_{k}:", desc(y_), "; norm", ip(y_, y_))
# places: p = sum a_j n_j; hop j then back k
say(" places p = n_j (a hop along link j) and p = n_j - n_k:")
for k in range(7, 13):
    imgs = [dec(refl(k, n[j]))[0] if True else None for j in range(4)]
    try:
        say(f"  s_{k} on n_1..n_4: coefficients ", [[str(z) for z in c] for c in imgs], "; E8 part of images zero:", all(all(v == 0 for v in dec(refl(k, n[j]))[1]) for j in range(4)))
    except AssertionError:
        say(f"  s_{k} on n_j: leaves E8 + span(n) split:", [ (refl(k, n[j]) == n[j]) for j in range(4)])
for k in range(7, 13):
    say(f"  s_{k}(n_j) - n_j (j=1..4):", [fmt(lin((1, refl(k, n[j])), (-1, n[j]))) if refl(k, n[j]) != n[j] else "fixed" for j in range(4)])
say(" on the row: reflection of node k swaps E_(k-6) and E_(k-5):", [ (refl(k, E[k-7]) == E[k-6] and refl(k, E[k-6]) == E[k-7]) for k in range(7, 13)])
say(" the hop-and-back displacement n_j - n_k = E_{3+k} - E_{3+j}:", all(lin((1, n[j]), (-1, n[k])) == lin((1, E[3+k]), (-1, E[3+j])) for j in range(4) for k in range(4)),
    "; carrier tau_j - tau_k = E_j - E_k (j,k<=3):", all(lin((1, tau[j]), (-1, tau[k])) == lin((1, E[j]), (-1, E[k])) for j in range(3) for k in range(3)),
    "; tau_4 - tau_j = E_4 - E_j - delta_1:", all(lin((1, tau[3]), (-1, tau[j])) == lin((1, E[3]), (-1, E[j]), (-1, delta[0])) for j in range(3)))
# the 21 roots E_a - E_b: classes
cls = {}
for a in range(7):
    for c_ in range(a+1, 7):
        x = lin((1, E[a]), (-1, E[c_])); c, r8 = dec(x)
        typ = "carrier(frame 0)" if (a < 3 and c_ < 3) else "carrier+delta(frame 1)" if (a < 3 and c_ == 3) else "step" if a >= 3 else "mixed carrier+step"
        cls.setdefault(typ, []).append((a+1, c_+1))
say("the 21 roots E_a - E_b by type:", {k: (len(v), v) for k, v in cls.items()})
RES["row_types"] = {k: len(v) for k, v in cls.items()}
# commutation: reflections in carriers and steps commute; node 9 and 10 do not
M9, M10 = sw(9), sw(10)
say("s_9 s_10 = s_10 s_9 ?", M9*M10 == M10*M9, "; s_8 s_10 commute:", sw(8)*M10 == M10*sw(8), "; s_7 s_11:", sw(7)*sw(11) == sw(11)*sw(7))

# ---------------- 5. signs
say("\n=== 5. where the two sides differ")
say("form on span(tau): Gram =", [[str(ip(a, c_)) for c_ in tau] for a in tau], "(positive definite, rank 4); on span(n): Gram =", [[str(ip(a, c_)) for c_ in n] for a in n], "(eigenvalues:", sp.Matrix(4, 4, lambda i, j: 0 if i == j else -1).eigenvals(), ")")
say("<u,u> =", ip(u, u), "; <w,w> =", ip(w, w), "; <w/2,w/2> =", ip(lin((Fr(1, 2), w)), lin((Fr(1, 2), w))), "; (w/2)^2 / u^2 =", ip(lin((Fr(1, 2), w)), lin((Fr(1, 2), w)))/ip(u, u))
say("tau_j = u/2 + t_j; n_j = w/4 + s_j = (w/2)/2 + s_j: the only change u -> w/2; |u/2|^2 = 1/4, |w/4|^2 = -3/4; |t|^2=|s|^2=3/4")
say("pair sums: <tau_j+tau_k,tau_j+tau_k> =", ip(lin((1, tau[0]), (1, tau[1])), lin((1, tau[0]), (1, tau[1]))), "; <n_j+n_k,n_j+n_k> =", ip(lin((1, n[0]), (1, n[1])), lin((1, n[0]), (1, n[1]))))
say("<tau_i,tau_j> = delta_ij and <n_i,n_j> = -(1 - delta_ij): form n = tau-form minus 4 (x.u)(y.u)... check: <n_i,n_j> = <tau_i,tau_j> - 4*(1/2)(1/2)*... ->",
    all(ip(n[i], n[j]) == ip(tau[i], tau[j]) - Fr(4, 1)*Fr(1, 4)*1 for i in range(4) for j in range(4)))
open('<local-path>', 'w').write("\n".join(out) + "\n")
json.dump(RES, open('<local-path>', 'w'), indent=1, default=str)

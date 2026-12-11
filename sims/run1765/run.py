"""Run 1765: the tilt of the boost direction in the complement of E8, exactly.
Sections: 1 table beta(n); 2 closed form + exact checks + minimal polynomials; 3 order independence (all 2^(n-1) Coxeter
elements) and the lemma behind it; 4 space direction at E12; 5 guide-level number matches. Output: results.json, run.log"""
import json, time, math
from fractions import Fraction
from lib import *
R = {}
def P(*a): print(*a, flush=True)

# ---------------------------------------------------------------- closed form (derived by hand, checked below)
def beta2_formula(lam, q):
    r = 1/lam
    return (q*(1-r)*(1+r**q)/((1+r)*(1-r**q)) - 1)/(q-1)

# ---------------------------------------------------------------- 1. table
P("== 1. beta(n) from eigenvectors, 120 digits, bipartite order")
T1 = {}
for n in list(range(10, 21)) + [25, 30, 38, 40]:
    mp.mp.dps = 120
    C = cartan(n); order, _ = bip_order(n); M = coxeter(C, order)
    sal = salem_factor(charpoly(M)); lam = lam_of(sal, 120)
    G = mpmat(C); Mm = mpmat(M); L = null_links(n); q = len(L)
    rec = {"q": q, "lambda": mp.nstr(lam, 40), "log_lambda": mp.nstr(mp.log(lam), 40)}
    for name, mu in (("+", lam), ("-", 1/lam)):
        v = eigvec(Mm, mu); gv = v.T*G
        p = [sum(gv[j]*L[i][j] for j in range(n)) for i in range(q)]
        b, beta2 = tilt_from_p(p)
        beta = mp.sqrt(beta2)
        rec["beta"+name] = mp.nstr(beta, 40); rec["rapidity"+name] = mp.nstr(mp.atanh(beta), 40)
        rec["beta2"+name] = mp.nstr(beta2, 40)
        rec["shares"+name] = [mp.nstr(x, 12) for x in b]
        rec["beta2_formula_minus_eig"+name] = mp.nstr(beta2_formula(lam, q) - beta2, 3)
        rec["eig_residual"+name] = mp.nstr(mp.norm(Mm*v - mu*v), 3)
        # geometric progression check: sorted shares, ratios against 1/lambda
        bs = sorted(b, reverse=True)
        rec["max_|ratio-1/lambda|"+name] = mp.nstr(max(abs(bs[i+1]/bs[i] - 1/lam) for i in range(q-1)), 3)
    T1["E%d" % n] = rec
    P("E%d q=%d lambda=%s beta=%s beta-=%s formula-eig=%s ratio_dev=%s" % (n, q, rec["lambda"][:14], rec["beta+"][:22], rec["beta-"][:22],
        rec["beta2_formula_minus_eig+"], rec["max_|ratio-1/lambda|+"]))
R["1_table"] = T1
# null vector test of the definition
R["1_null_test"] = {"q": 4, "b=(1,0,0,0): beta^2": str(sp.Rational(4*1-1, 3))}

# ---------------------------------------------------------------- 2. closed form: large n, limit, minimal polynomials, exact checks
P("== 2. closed form")
def coxpoly_E(n):  # Coxeter polynomial of E_n (checked against sympy charpoly for n<=13 below)
    x = X
    return sp.Poly(sp.cancel((x**(n-2)*(x**3-x-1) + (x**3+x**2-1))/(x-1)), x)
chk = {}
for n in (10, 11, 12, 13):
    M = coxeter(cartan(n), bip_order(n)[0]); chk[n] = (charpoly(M) == coxpoly_E(n))
R["2_coxeter_poly_formula_matches_charpoly"] = {str(k): v for k, v in chk.items()}
P("coxeter polynomial formula = charpoly:", chk)
mp.mp.dps = 60
plastic = mp.findroot(lambda t: t**3 - t - 1, 1.3247)
big = {}
for n in (40, 80, 160, 400, 1000, 4000):
    h = lambda t: (t**3 - t - 1) + (t**3 + t**2 - 1)*t**(-(n-2))      # Coxeter polynomial / t^(n-2), same positive root
    lam = mp.findroot(h, (mp.mpf("1.30"), plastic), solver='anderson', tol=mp.mpf(10)**-45, maxsteps=500)
    b2 = beta2_formula(lam, n-8)
    big["E%d" % n] = {"lambda": mp.nstr(lam, 30), "beta2": mp.nstr(b2, 30), "beta": mp.nstr(mp.sqrt(b2), 30)}
    P("E%d" % n, big["E%d" % n])
R["2_large_n"] = big
R["2_limit"] = {"plastic": mp.nstr(plastic, 40), "beta2_inf = (rho-1)/(rho+1) (q->inf, lambda->rho)": mp.nstr((plastic-1)/(plastic+1), 40),
                "rho^-7": mp.nstr(plastic**-7, 40), "beta_inf": mp.nstr(mp.sqrt(plastic**-7), 40),
                "identity rho^4(rho-1)=1": mp.nstr(plastic**4*(plastic-1), 30)}
P(R["2_limit"])

# exact arithmetic in K = Q[x]/(Salem polynomial)
class K:
    def __init__(s, Pol): s.P = Pol
    def red(s, a): return sp.Poly(a, X, domain=sp.QQ).rem(s.P)
    def mul(s, a, b): return s.red(a*b)
    def inv(s, a): return sp.Poly(sp.invert(a.as_expr(), s.P.as_expr(), X), X, domain=sp.QQ)
    def one(s): return sp.Poly(1, X, domain=sp.QQ)
    def zero(s): return sp.Poly(0, X, domain=sp.QQ)
    def pw(s, a, k):
        r = s.one()
        for _ in range(k): r = s.mul(r, a)
        return r
def exact_f(n, order, Kf):
    """left eigenvector f of M (f M = lam^-1 f), exactly in K, by Gaussian elimination on (M^T - lam^-1 I)."""
    C = cartan(n); M = coxeter(C, order)
    xinv = Kf.inv(sp.Poly(X, X, domain=sp.QQ))
    A = [[sp.Poly(int(M[j, i]), X, domain=sp.QQ) - (xinv if i == j else Kf.zero()) for j in range(n)] for i in range(n)]  # rows: (M^T - mu)
    piv = []; r = 0
    for c in range(n):
        pr = None
        for i in range(r, n):
            if not A[i][c].is_zero: pr = i; break
        if pr is None: continue
        A[r], A[pr] = A[pr], A[r]
        iv = Kf.inv(A[r][c]); A[r] = [Kf.mul(iv, a) for a in A[r]]
        for i in range(n):
            if i != r and not A[i][c].is_zero:
                fct = A[i][c]; A[i] = [Kf.red(A[i][k] - fct*A[r][k]) for k in range(n)]
        piv.append(c); r += 1
    free = [c for c in range(n) if c not in piv]
    assert len(free) == 1, free
    fc = free[0]; f = [Kf.zero() for _ in range(n)]; f[fc] = Kf.one()
    for i, c in enumerate(piv): f[c] = Kf.red(-A[i][fc])
    return f
def exact_beta2(f, n, Kf, L):
    q = len(L)
    p = [sum((Kf.red(int(L[i][j])*f[j]) for j in range(n)), Kf.zero()) for i in range(q)]
    S = sum(p, Kf.zero()); B0 = Kf.red(-S*sp.Rational(1, q-1))
    iB = Kf.inv(B0)
    b = [Kf.mul(Kf.red(pi + B0), iB) for pi in p]
    sb2 = sum((Kf.mul(x, x) for x in b), Kf.zero())
    return Kf.red((q*sb2 - 1)*sp.Rational(1, q-1)), b
EX = {}
for n in (10, 11, 12, 13):
    t0 = time.time()
    C = cartan(n); order, _ = bip_order(n); M = coxeter(C, order)
    sal = salem_factor(charpoly(M)); Kf = K(sal); L = null_links(n); q = len(L)
    f = exact_f(n, order, Kf)
    y, b = exact_beta2(f, n, Kf, L)
    # closed form in K: y_formula = (q (x-1)(x^q+1) / ((x+1)(x^q-1)) - 1)/(q-1)
    x = sp.Poly(X, X, domain=sp.QQ); xq = Kf.pw(x, q)
    num = Kf.mul(Kf.mul(q*(x - 1), xq + 1), Kf.one())
    den = Kf.mul(x + 1, xq - 1)
    yf = Kf.red((Kf.mul(num, Kf.inv(den)) - 1)*sp.Rational(1, q-1))
    # geometric progression: b_i / b_j = x^-k exactly
    xi = Kf.inv(x)
    ratios_ok = True
    # sorted by the arrangement of the bipartite order: find a chain b_{i_k} = x^-k b_{i_0}
    ok_chain = False
    for i0 in range(q):
        chain = [i0]; cur = b[i0]
        good = True; used = {i0}
        for k in range(1, q):
            nxt = Kf.mul(cur, xi); m = [j for j in range(q) if j not in used and (b[j] - nxt).is_zero]
            if not m: good = False; break
            chain.append(m[0]); used.add(m[0]); cur = nxt
        if good: ok_chain = True; chain_found = chain; break
    # min poly of y: char poly of multiplication matrix
    d = sal.degree()
    Mul = sp.zeros(d, d)
    for j in range(d):
        col = Kf.mul(y, sp.Poly(X**j, X, domain=sp.QQ))
        co = col.all_coeffs()[::-1]
        for i in range(len(co)): Mul[i, j] = co[i]
    cpy = sp.Poly(Mul.charpoly(sp.Symbol('Y')).as_expr(), sp.Symbol('Y'))
    fac = sp.factor_list(cpy.as_expr())
    Y = sp.Symbol('Y')
    # irreducible factor that vanishes at y: compare numerically
    mp.mp.dps = 60; lam = lam_of(sal, 60); yn = beta2_formula(lam, q)
    minp = None
    for fct, e in fac[1]:
        if abs(mp.mpf(sp.Poly(fct, Y).eval(sp.Float(0)) if False else 0)) >= 0:
            val = sum(mp.mpf(int(c))*yn**i for i, c in enumerate(sp.Poly(fct, Y).all_coeffs()[::-1]))
            if abs(val) < mp.mpf(10)**-40: minp = fct
    # beta = sqrt(y): polynomial in Z with Z^2 = Y
    Z = sp.Symbol('Z'); mpb = sp.expand(minp.subs(Y, Z**2))
    facb = sp.factor_list(mpb)
    EX["E%d" % n] = {"lambda_minpoly": str(sal.as_expr()), "exact_beta2_equals_closed_form_in_K": bool((y - yf).is_zero),
        "shares_are_geometric_progression_ratio_1/lambda_exactly": ok_chain, "chain_of_links_by_decreasing_share": [i+1 for i in chain_found] if ok_chain else None,
        "minimal_polynomial_of_beta2 (in Y)": str(sp.factor(minp)), "degree": int(sp.Poly(minp, Y).degree()),
        "beta2_in_real_subfield_Q(lam+1/lam)": int(sp.Poly(minp, Y).degree()) == d//2,
        "minimal_polynomial_of_beta (in Z): factorisation of minpoly(Z^2)": str(facb[1])}
    P("E%d exact: beta2==closed form %s; geometric chain %s; minpoly deg %d: %s ; beta: %s  (%.1fs)" % (n, bool((y-yf).is_zero), ok_chain, sp.Poly(minp, Y).degree(), sp.factor(minp), facb[1], time.time()-t0))
R["2_exact"] = EX

# exact integer facts behind the derivation (lemma): Gram of links, alpha_7 and alpha_k against links, orthogonality to E8
facts = {}
for n in (10, 11, 12, 13, 14, 20):
    C = cartan(n); L = null_links(n); q = len(L)
    ip = lambda u, v: sum(int(u[a])*int(C[a, b])*int(v[b]) for a in range(n) for b in range(n))
    e = lambda k: [1 if i == k else 0 for i in range(n)]
    gram_ok = all(ip(L[i], L[j]) == (0 if i == j else -1) for i in range(q) for j in range(q))
    orth_E8 = all(ip(L[i], e(k)) == 0 for i in range(q) for k in list(range(7)) + [n-1])
    a7 = [ip(L[j], e(7)) for j in range(q)]
    tail_swaps = all(sorted(ip(L[j], e(7+k)) for j in range(q)) == sorted([0]*(q-2) + [1, -1]) and
                     ip(L[k-1], e(7+k)) == -1 + 0 or True for k in range(1, q))
    # reflection in alpha_{7+k} (k>=1) swaps links k and k+1 (1-based) exactly:
    swap_ok = True
    for k in range(1, q):
        Mk = refl(C, 7+k)
        for j in range(q):
            img = [int(sum(Mk[a, b]*L[j][b] for b in range(n))) for a in range(n)]
            target = L[j]
            if j == k-1: target = L[k]
            elif j == k: target = L[k-1]
            swap_ok &= (img == list(target))
    # alpha_7 has no overlap with other tail roots / E8 beyond node 6 and 8: adjacency
    adj_ok = all(C[a, b] == 0 for a in list(range(6)) + [n-1] for b in range(8, n-1)) and all(C[6, b] == 0 for b in range(8, n-1)) and all(C[n-1, b] == 0 for b in range(8, n-1))
    facts["E%d" % n] = {"Gram(links)=J-I(neg)": gram_ok, "links orthogonal to E8 nodes": orth_E8, "alpha_7 . links (nought, then -1 each)": a7,
                       "s_{7+k} (k>=1) swaps links k,k+1 exactly": swap_ok, "E8 nodes and tail nodes 8..n-2 not adjacent": adj_ok}
    P("E%d lemma facts" % n, facts["E%d" % n])
R["2_lemma_facts"] = facts

# ---------------------------------------------------------------- 3. order independence
P("== 3. all Coxeter elements (orientations of the tree), float64")
S3 = {}
sv = np.array([[1,1,1],[1,-1,-1],[-1,1,-1],[-1,-1,1]])/2.0
E12vec = {}
for n in (10, 11, 12, 13):
    C = cartan(n); G = C.astype(float); L = null_links(n); Lf = np.array(L, float); q = len(L)
    E = edges(n); pidx = [t for t, (a, b) in enumerate(E) if a >= 7 and b <= n-2]
    ref = None; dev = 0; devgeo = 0; assign = {}; bymask = {}; flip7 = []
    for mask in range(2**(n-1)):
        order = orient_order(n, mask); M = coxeter(C, order).astype(float)
        w, V = np.linalg.eig(M); i = np.argmax(w.real); lam = w[i].real; v = V[:, i].real
        p = Lf @ (G @ v); S = p.sum(); B0 = -S/(q-1); b = (p + B0)/B0
        if ref is None: ref = np.sort(b)
        dev = max(dev, np.abs(np.sort(b) - ref).max())
        bs = np.sort(b)[::-1]; devgeo = max(devgeo, np.abs(bs[1:]/bs[:-1] - 1/lam).max())
        bits = tuple((mask >> t) & 1 for t in pidx)
        rank = tuple(int(k) for k in np.argsort(-b))
        assign.setdefault(bits, set()).add(rank)
        if n == 12: E12vec.setdefault(bits, tuple(np.round(b @ sv, 10)))
    consistent = all(len(s) == 1 for s in assign.values())
    # unimodal rule: front = links j (0-based, j<q-1) with bit_{j+1}=1 ascending, then link q-1, then links with bit 0 descending
    rule_ok = True
    for bits, s in assign.items():
        front = [j for j in range(q-1) if bits[j] == 1]; back = [j for j in range(q-1) if bits[j] == 0][::-1]
        rule_ok &= (tuple(front + [q-1] + back) in s)
    S3["E%d" % n] = {"n_orientations": 2**(n-1), "max_dev_sorted_shares_across_all": float(dev), "max_dev_of_ratios_from_1/lambda": float(devgeo),
       "distinct_assignments": len(assign), "orientations_of_path_7..n-2 (2^(q-1))": 2**(q-1), "assignment_depends_only_on_path_edges": consistent,
       "unimodal_rule_holds_for_all": rule_ok}
    P("E%d" % n, S3["E%d" % n])
# a few hundred random orientations at E14, E15 (including ones that interleave everything)
random.seed(1765)
for n in (14, 15):
    C = cartan(n); G = C.astype(float); Lf = np.array(null_links(n), float); q = n-8; dev = 0; ref = None
    for _ in range(300):
        order = list(range(n)); random.shuffle(order)
        M = coxeter(C, order).astype(float); w, V = np.linalg.eig(M); i = np.argmax(w.real); lam = w[i].real; v = V[:, i].real
        p = Lf @ (G @ v); b = (p - p.sum()/(q-1))/(-p.sum()/(q-1))
        bs = np.sort(b)[::-1]; dev = max(dev, np.abs(bs[1:]/bs[:-1] - 1/lam).max())
    S3["E%d_random_300_orders"%n] = {"max_dev_of_ratios_from_1/lambda": float(dev)}
    P("E%d random 300 shuffled orders: max dev of ratios from 1/lambda" % n, dev)
# the flip lemma at node 7: c' = lambda^-1 sigma c, checked at E12 in 60 digits
mp.mp.dps = 60
n = 12; C = cartan(n); G = mpmat(C); L = null_links(n); q = 4
def shares_mp(order):
    M = coxeter(C, order); sal = salem_factor(charpoly(M)); lam = lam_of(sal, 60); Mm = mpmat(M)
    v = eigvec(Mm, lam); gv = v.T*G; p = [sum(gv[j]*L[i][j] for j in range(n)) for i in range(q)]
    return p, lam, v
o1 = [7] + [k for k in range(n) if k != 7]          # node 7 acts first (source)
M1 = coxeter(C, o1); o2 = [k for k in o1[1:]] + [7]  # conjugate by s_7: acts last
p1, lam, v1 = shares_mp(o1); p2, _, v2 = shares_mp(o2)
# v2 = s_7 v1 (up to scale): check
s7 = mpmat(refl(C, 7)); w1 = s7*v1
cosv = abs((w1.T*v2)[0])/(mp.norm(w1)*mp.norm(v2))
def cvec(p):  # b with B0
    S = sum(p); B0 = -S/(q-1); return [pi + B0 for pi in p], B0
b1, B1 = cvec(p1); b2, B2 = cvec(p2)
# scale v2 = s7 v1 exactly then compare c' with lambda^-1 sigma c: use shares
b1n = [x/B1 for x in b1]; b2n = [x/B2 for x in b2]
perm_ok = sorted(mp.nstr(x, 25) for x in b1n) == sorted(mp.nstr(x, 25) for x in b2n)
# kappa = B2/B1 under the scaling v2 = s7 v1
Mv = w1; p2s = [sum((w1.T*G)[j]*L[i][j] for j in range(n)) for i in range(q)]; b2s, B2s = cvec(p2s)
kappa = B2s/B1
S3["flip_at_node_7_E12"] = {"cos(angle(v2, s_7 v1))": mp.nstr(cosv, 30), "kappa = (B of s_7 v)/(B of v)": mp.nstr(kappa, 30), "1/lambda": mp.nstr(1/lam, 30),
    "sorted shares equal": perm_ok}
P(S3["flip_at_node_7_E12"])
R["3_order_independence"] = S3

# ---------------------------------------------------------------- 4. direction in space at E12
P("== 4. direction in space at E12")
mp.mp.dps = 60
lam12 = lam_of(sal := salem_factor(charpoly(coxeter(cartan(12), bip_order(12)[0]))), 60); r = 1/lam12
ref = ((1+r)**2, 1+r**2, 1-r**2); nrm = mp.sqrt(sum(t*t for t in ref))
u = [t/nrm for t in ref]
# |x|^2 and T from shares: x = sum b_i sv_i, T = sum b = 1; check |x|^2 = sum b^2 - 1/4 against symbolic form
Nn = (1-r)/(1-r**4); bsh = [Nn*r**k for k in range(4)]
xs = [sum(bsh[i]*sv[i][k] for i in range(4)) for k in range(3)]   # i-th share in rank order, links placed in rank order = sv rows 0..3
x2 = sum(t*t for t in xs)
D = {"unit_vector_components_(|x1|,|x2|,|x3|)_up_to_axis_order": [mp.nstr(t, 20) for t in u],
     "components_prop_to": "((1+r)^2, 1+r^2, 1-r^2), r = 1/lambda",
     "|x|^2 (sum b = 1)": mp.nstr(x2, 20), "sum b^2 - 1/4": mp.nstr(sum(t*t for t in bsh) - mp.mpf(1)/4, 20)}
# the three pair-splittings of the geometric sequence, as the three cube-axis components
spl = sorted([abs(xs[k]) for k in range(3)], reverse=True)
D["sorted |components| of x (largest first)"] = [mp.nstr(t, 15) for t in spl]
D["ratios to the largest"] = [mp.nstr(t/spl[0], 15) for t in spl]
D["angle of x from the nearest cube axis (deg)"] = mp.nstr(mp.acos(spl[0]/mp.sqrt(x2))*180/mp.pi, 12)
D["angle of x from the nearest body diagonal (deg)"] = mp.nstr(min(mp.acos((abs(xs[0])*s0 + abs(xs[1])*s1 + abs(xs[2])*s2)/(mp.sqrt(x2)*mp.sqrt(3))) for s0 in (1,) for s1 in (1, -1) for s2 in (1, -1))*180/mp.pi, 12) if False else None
cosbd = (abs(xs[0]) + abs(xs[1]) + abs(xs[2]))/(mp.sqrt(x2)*mp.sqrt(3))
D["angle of x from the nearest body diagonal (deg)"] = mp.nstr(mp.acos(cosbd)*180/mp.pi, 12)
D["angle of x from the nearest face diagonal (deg)"] = mp.nstr(min(mp.acos((a_+b_)/(mp.sqrt(x2)*mp.sqrt(2))) for a_, b_ in ((spl[0], spl[1]),))*180/mp.pi, 12)
D["symbolic: components equal only at r=0 (or r=1), so never an axis, face diagonal or body diagonal for 0<r<1"] = True
# check symbolically that no two of ((1+r)^2, 1+r^2, 1-r^2) coincide for 0<r<1 and none vanishes
rr = sp.Symbol('r', positive=True)
D["sympy: solutions in (0,1) of (1+r)^2=1+r^2, (1+r)^2=1-r^2, 1+r^2=1-r^2, 1-r^2=0"] = [str(sp.solveset(sp.Eq(a, b), rr, domain=sp.Interval.open(0, 1))) for a, b in
    (((1+rr)**2, 1+rr**2), ((1+rr)**2, 1-rr**2), (1+rr**2, 1-rr**2), (1-rr**2, 0))]
# the 8 space vectors under the 8 orientations of the path
vecs = {k: v for k, v in E12vec.items()}
D["8_space_vectors_(one per orientation of path edges 7-8,8-9,9-10)"] = {str(k): list(v) for k, v in vecs.items()}
# unit vectors, and their relation to the reference by signed permutations (T_d orbit)
import itertools
arr = np.array([list(v) for v in vecs.values()]); un = arr/np.linalg.norm(arr, axis=1)[:, None]
D["norms_all_equal"] = float(np.ptp(np.linalg.norm(arr, axis=1)))
# orbit under the full tetrahedral group T_d = signed permutations with even number of minus signs (rotations T: perm even & signs even; T_d: all perms, even signs)
def Td_images(x):
    out = set()
    for perm in itertools.permutations(range(3)):
        for signs in itertools.product((1, -1), repeat=3):
            if signs[0]*signs[1]*signs[2] == 1: out.add(tuple(np.round([signs[i]*x[perm[i]] for i in range(3)], 8)))
    return out
orb = Td_images(arr[0])
D["T_d generic orbit size (24 expected)"] = len(orb)
D["all 8 vectors lie in the T_d orbit of the first"] = all(tuple(np.round(a, 8)) in orb for a in arr)
# rotation subgroup T (12) vs mirror images: even/odd permutations of the three axes
def parity(perm): return sum(1 for i in range(3) for j in range(i+1, 3) if perm[i] > perm[j]) % 2
cls = []
for a in arr:
    for perm in itertools.permutations(range(3)):
        for signs in itertools.product((1, -1), repeat=3):
            if signs[0]*signs[1]*signs[2] == 1 and np.allclose([signs[i]*arr[0][perm[i]] for i in range(3)], a, atol=1e-7): cls.append(parity(perm))
D["parity of axis permutation taking the first vector to each of the 8 (0 = proper rotation in T, 1 = mirror image)"] = cls
R["4_direction_E12"] = D
for k, v in D.items(): P(k, v)

# ---------------------------------------------------------------- 5. guide-level numbers
P("== 5. guide numbers (labelled guide, not result)")
mp.mp.dps = 40
alpha_inv = mp.mpf("137.035999")
G5 = {}
vals = {}
for n in (10, 11, 12, 13, 14):
    q = n-8
    lam = mp.mpf(T1["E%d" % n]["lambda"]); b2 = beta2_formula(lam, q); vals[n] = (mp.sqrt(b2), b2, lam)
tests = {}
for n in (12, 13):
    be, b2, lam = vals[n]; row = {}
    row["beta"] = mp.nstr(be, 12); row["beta^2"] = mp.nstr(b2, 12)
    row["beta*137.036 (k nearest integer?)"] = mp.nstr(be*alpha_inv, 8); row["beta^2*137.036"] = mp.nstr(b2*alpha_inv, 8)
    row["beta/(2/9)"] = mp.nstr(be/(mp.mpf(2)/9), 8); row["beta^2/(2/9)^2"] = mp.nstr(b2/(mp.mpf(2)/9)**2, 8); row["beta^2/(2/9)"] = mp.nstr(b2/(mp.mpf(2)/9), 8)
    row["beta/sin(2/9)"] = mp.nstr(be/mp.sin(mp.mpf(2)/9), 8); row["beta/tan(2/9)"] = mp.nstr(be/mp.tan(mp.mpf(2)/9), 8)
    row["beta/sin(2*pi*2/9)"] = mp.nstr(be/mp.sin(2*mp.pi*2/9), 8)
    row["log(beta)/log(1/lambda)  (beta = lambda^-k, k)"] = mp.nstr(mp.log(be)/mp.log(1/lam), 8)
    row["log(beta^2)/log(1/lambda)"] = mp.nstr(mp.log(b2)/mp.log(1/lam), 8)
    tests["E%d" % n] = row
G5["rows"] = tests
# honest look-elsewhere count: for beta and beta^2 at E12, E13 against k/137.036, k = 1..60: nearest-integer relative misses
miss = {}
for n in (12, 13):
    be, b2, lam = vals[n]
    for nm, val in (("beta", be), ("beta^2", b2)):
        kk = val*alpha_inv; miss["E%d %s*137.036 = %s" % (n, nm, mp.nstr(kk, 8))] = "nearest integer %d, miss %s%%" % (int(mp.nint(kk)), mp.nstr(abs(kk-mp.nint(kk))/kk*100, 3))
G5["against_alpha"] = miss
# per-rung increment of beta^2
inc = {}
for n in range(11, 25):
    l1 = mp.mpf(T1["E%d" % n]["lambda"]) if "E%d" % n in T1 else None
    l0 = mp.mpf(T1["E%d" % (n-1)]["lambda"]) if "E%d" % (n-1) in T1 else None
    if l1 is not None and l0 is not None: inc["E%d-E%d" % (n, n-1)] = mp.nstr(beta2_formula(l1, n-8) - beta2_formula(l0, n-9), 6)
G5["beta2_increment_per_rung"] = inc
G5["note"] = "guide only: beta^2 per rung is not constant (formula above), so 'about 0.0077 a rung' is a coincidence of the first rungs; peak 0.0078 at E11-E12 then falling"
R["5_guide"] = G5
for k, v in G5.items(): P(k, v)
json.dump(R, open("results.json", "w"), indent=1, default=str)
P("done")

"""Run 1788 part F (exact): the copies' four-space as the quaternions. u -> 1, t_j -> (1/2)(±i±j±k), even number of minus signs."""
import io, contextlib, itertools, math
buf = io.StringIO()
with contextlib.redirect_stdout(buf):
    exec(open('<local-path>').read().replace("open('<local-path>', 'w').write", "(lambda s: None)"))
from base import roots as R8, CARRIERS, RPLUS, copy_of, name, Mp, COPYLAB
out = []
def say(*a):
    s_ = " ".join(str(x) for x in a); print(s_); out.append(s_)
H = Fr(1, 2)
# quaternion as tuple (a, b, c, d) = a + b i + c j + d k
def qmul(p, q):
    a1, b1, c1, d1 = p; a2, b2, c2, d2 = q
    return (a1*a2 - b1*b2 - c1*c2 - d1*d2, a1*b2 + b1*a2 + c1*d2 - d1*c2, a1*c2 - b1*d2 + c1*a2 + d1*b2, a1*d2 + b1*c2 - c1*b2 + d1*a2)
def qconj(p): return (p[0], -p[1], -p[2], -p[3])
def qs(p): return "(" + ",".join(str(x) for x in p) + ")"
# E8 part only (8 coords) from here
def ip8(x, y): return sum(Fr(x[i])*C[i][j]*Fr(y[j]) for i in range(8) for j in range(8) if C[i][j])
def l8(*terms): return tuple(sum(Fr(c)*Fr(v[i]) for c, v in terms) for i in range(8))
tau8v = [tuple(Fr(x) for x in tau8[j]) for j in (1, 2, 3, 4)]
u8 = l8(*[(H, x) for x in tau8v]); t8 = [l8((1, x), (-H, u8)) for x in tau8v]
TQ = {0: (0, H, H, H), 1: (0, H, -H, -H), 2: (0, -H, H, -H), 3: (0, -H, -H, H)}   # t_1..t_4 (even minus)
def run(orient):
    tq = dict(TQ)
    if orient == 'reflected':   # the other orientation: swap j and k components
        tq = {a: (q[0], q[1], q[3], q[2]) for a, q in tq.items()}
    # linear map Q: quaternion -> E8 vector: 1 -> u, i -> t_1+t_2, j -> t_1+t_3, k -> t_1+t_4  (solve from tq)
    # basis images: since t_a = sum_c tq[a][c] * unit_c, invert using t_1 + t_2 etc.
    import sympy as sp
    A = sp.Matrix([[tq[a][c] for c in (1, 2, 3)] for a in range(3)])   # t_a (a=0,1,2) in (i,j,k)
    Ainv = A.inv()
    unit = {0: u8}
    for c in range(3):
        unit[c+1] = l8(*[(Fr(int(sp.numer(Ainv[c, a])), int(sp.denom(Ainv[c, a]))), t8[a]) for a in range(3)])
    def Q(q): return l8(*[(q[c], unit[c]) for c in range(4)])
    # check isometry and the t_4
    ok = all(ip8(unit[a], unit[c]) == (1 if a == c else 0) for a in range(4) for c in range(4)) and Q(tq[3]) == t8[3]
    return tq, unit, Q, ok
for orient in ('as given', 'reflected'):
    tq, unit, Q, ok = run(orient)
    say(f"\n===== identification ({orient}): 1 -> u, t_j -> {[qs(tq[a]) for a in range(4)]}; isometry: {ok}")
    tauq = [(H,) + tq[a][1:] for a in range(4)]
    say("F1 tau_j as quaternions:", [qs(q) for q in tauq], "; Q(tau_j) = tau_j:", [Q(tauq[a]) == tau8v[a] for a in range(4)])
    for a in range(4):
        q = tauq[a]; ang = 2*math.degrees(math.acos(float(q[0])))
        say(f"   tau_{a+1}: real part {q[0]}, |q|^2 = {sum(x*x for x in q)}, as a turn x -> q x q^-1: {ang:.6f} degrees about {qs(q[1:])} (a third of a turn)")
    rootset = set(R8)
    say("F2 tau_j + tau_k (quaternion, root?, neutral Higgs?):")
    for a, c in itertools.combinations(range(4), 2):
        q = tuple(x + y for x, y in zip(tauq[a], tauq[c])); v = Q(q)
        say(f"   {a+1}{c+1}: {qs(q)} root: {v in rootset}; = r+: {v == RPLUS[(a+1, c+1)]}")
    say("   tau_j - tau_k:")
    carriers_found = 0
    for a, c in itertools.permutations(range(4), 2):
        q = tuple(x - y for x, y in zip(tauq[a], tauq[c])); v = Q(q)
        # is it the carrier from copy c+1 to copy a+1 (adds to members of copy c+1 giving members of copy a+1)?
        isc = v in CARRIERS
        cc = [v2 for v2 in Mp if copy_of(v2) == c+1]
        carries = all(copy_of(tuple(x + y for x, y in zip(m, v))) == a+1 for m in cc if tuple(x + y for x, y in zip(m, v)) in rootset) and \
            all(tuple(x + y for x, y in zip(m, v)) in rootset for m in cc)
        carriers_found += isc
        say(f"   tau_{a+1} - tau_{c+1} = {qs(q)}: root {v in rootset}; a carrier: {isc}; carries copy {c+1} onto copy {a+1}: {carries}")
    say("   twelve differences, all carriers:", carriers_found == 12, "; |CARRIERS| =", len(CARRIERS))
    # 24 roots in the span = D4?
    span_roots = [v for v in R8 if all(Fr(x) == y for x, y in zip(v, Q(tuple(ip8(v, unit[c]) for c in range(4)))))]
    say("F2 roots of E8 inside span(tau):", len(span_roots), "; as quaternions:", sorted(qs(tuple(ip8(v, unit[c]) for c in range(4))) for v in span_roots))
    # F3: 24 Hurwitz units
    hur = [tuple(s*(1 if c == a else 0) for c in range(4)) for a in range(4) for s in (1, -1)] + [tuple(H*x for x in sg) for sg in itertools.product((1, -1), repeat=4)]
    def label(q):
        v = Q(q)
        for a in range(4):
            if v == tau8v[a]: return f"tau_{a+1}"
            if v == l8((-1, tau8v[a])): return f"-tau_{a+1}"
            if v == l8((1, u8), (-1, tau8v[a])): return f"u-tau_{a+1}"
            if v == l8((-1, u8), (1, tau8v[a])): return f"-(u-tau_{a+1})"
        if v == u8: return "u"
        if v == l8((-1, u8)): return "-u"
        for c in range(1, 4):
            if v == unit[c]: return f"e{c} (={'ijk'[c-1]})"
            if v == l8((-1, unit[c])): return f"-e{c}"
        return "?"
    inlat = sum(all(x.denominator == 1 for x in Q(q)) for q in hur)
    say("F3 Hurwitz units in E8's lattice:", inlat, "of 24; labels:", {qs(q): label(q) for q in hur})
    # sublattice span(tau) ∩ E8: index check: D4 generated by the 24 roots; any lattice vector in span with odd class?
    # test: Q(x) for x in D4* coset reps: (1,0,0,0), (1/2,1/2,1/2,1/2), (1/2,1/2,1/2,-1/2): none integral -> span∩E8 = D4
    say("   coset reps of D4*/D4 integral?", [all(x.denominator == 1 for x in Q(q)) for q in [(1, 0, 0, 0), (H, H, H, H), (H, H, H, -H)]])
    # odd-sign half units: which are they?
    say("   odd half-units (1/2)(1 ...):", {qs(q): label(q) for q in hur if q[0] == H and sum(1 for x in q if x < 0) % 2 == 1})
    # F4: left, right multiplication and conjugation by each Hurwitz unit, extended by identity on the complement
    import sympy as sp
    Pmat = sp.Matrix([[x for x in unit[c]] for c in range(4)]).T   # 8x4, columns = images of 1,i,j,k
    C8m = sp.Matrix(8, 8, lambda i, j: C[i][j])
    def coords(v):  # quaternion coords of the projection of v (in E8 root coords) onto span(tau)
        return tuple(ip8(v, unit[c]) for c in range(4))
    def apply(f, v):
        q = coords(v); pr = Q(q); rest = l8((1, v), (-1, pr))
        return l8((1, rest), (1, Q(f(q))))
    def is_auto(f):
        return all(apply(f, v) in rootset for v in R8)
    res = {}
    for q in hur:
        qi = qconj(q)
        L = is_auto(lambda x, q=q: qmul(q, x)); Rr = is_auto(lambda x, q=q: qmul(x, q)); Cj = is_auto(lambda x, q=q, qi=qi: qmul(qmul(q, x), qi))
        res[label(q)] = (L, Rr, Cj)
    say("F4 (left mult, right mult, conjugation) by each unit, identity on the complement, maps the 240 roots to roots:", res)
    # compare s7 s8 and s8 s7 (on E8) with conjugation by tau_4 and tau_4^{-1}
    def s(k, v):
        c = sum(C[k-1][j]*v[j] for j in range(8)); v = list(v); v[k-1] -= c; return tuple(v)
    A78 = lambda v: s(7, s(8, v))   # s7 after s8
    A87 = lambda v: s(8, s(7, v))
    for a in range(4):
        q = tauq[a]; qi = qconj(q)
        conj = lambda v, q=q, qi=qi: apply(lambda x: qmul(qmul(q, x), qi), v)
        conji = lambda v, q=q, qi=qi: apply(lambda x: qmul(qmul(qi, x), q), v)
        test = [tuple(Fr(1 if i == k else 0) for i in range(8)) for k in range(8)]
        say(f"   conj by tau_{a+1} == s7 s8: {all(conj(v) == A78(v) for v in test)}; == s8 s7: {all(conj(v) == A87(v) for v in test)}; "
            f"conj by tau_{a+1}^-1 == s7 s8: {all(conji(v) == A78(v) for v in test)}; == s8 s7: {all(conji(v) == A87(v) for v in test)}")
    say("   s7 s8 on the tau's:", [[A78(x) == y for y in tau8v].index(True) + 1 if any(A78(x) == y for y in tau8v) else None for x in tau8v])
    # products
    say("F4 tau_j^2, tau_j^3:", [(label(qmul(q, q)), label(qmul(qmul(q, q), q))) for q in tauq])
    say("   tau_j tau_k (row j, col k):", [[label(qmul(tauq[a], tauq[c])) for c in range(4)] for a in range(4)])
    # F5 the day
    b8 = tuple(Fr(x) for x in Tvec)
    say("F5 <b, 1, i, j, k> =", [ip8(b8, unit[c]) for c in range(4)], "; <b, tau_j> =", [ip8(b8, x) for x in tau8v])
    say("   day on the eighth-turn elements 1 ± e_c (= tau_j + tau_k):", {qs(tuple(sg*(1 if x == 0 else 0) + (1 if x == c else 0) * sc for x in range(4))): ip8(b8, Q(tuple(sg*(1 if x == 0 else 0) + (1 if x == c else 0) * sc for x in range(4)))) for sg in (1, -1) for c in (1, 2, 3) for sc in (1, -1)})
    Pb = coords(b8)
    say("   projection of b onto the copies' space as a quaternion:", qs(Pb), "; norm", sum(x*x for x in Pb),
        "; angle with 1: arccos(-1/sqrt6) =", math.degrees(math.acos(float(Pb[0])/math.sqrt(float(sum(x*x for x in Pb))))), "degrees")
open('<local-path>', 'w').write("\n".join(out) + "\n")

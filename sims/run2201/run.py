"""Run 2201: the chronon's two squares against the storeys; the storey stretch against Fock's ladder;
the SO(4)s on one quaternionic pair and which fix the modem's u.  Exact (sympy, Fractions) except where 'digits'."""
import sys, itertools, math
from fractions import Fraction
from collections import Counter
import sympy as sp

sys.path.insert(0, '<local-path>')
from physics.spacetime import link_gram, signature, cartan

def say(*a):
    print(*a, flush=True)

def Z(e):
    return sp.simplify(sp.expand(e)) == 0

# ---------------------------------------------------------------- quaternions
def qmul(a, b):
    a0, a1, a2, a3 = a; b0, b1, b2, b3 = b
    return (a0*b0 - a1*b1 - a2*b2 - a3*b3,
            a0*b1 + a1*b0 + a2*b3 - a3*b2,
            a0*b2 - a1*b3 + a2*b0 + a3*b1,
            a0*b3 + a1*b2 - a2*b1 + a3*b0)
def qconj(a): return (a[0], -a[1], -a[2], -a[3])
def dot(a, b): return sum(x*y for x, y in zip(a, b))
ONE, I, J, K = (1, 0, 0, 0), (0, 1, 0, 0), (0, 0, 1, 0), (0, 0, 0, 1)

q0, q1, q2, q3 = sp.symbols('q0:4', real=True)
q = (q0, q1, q2, q3)
n2 = dot(q, q)

say("=" * 100); say("TEST 1: the two latitudes of one chronon, and the storeys' forms"); say("=" * 100)
h = q0**2 + q1**2 - q2**2 - q3**2          # Hopf: |z1|^2 - |z2|^2
p = qmul(q, q)[0]                          # plain: Re(q^2)
MH = sp.diag(1, 1, -1, -1); MP = sp.diag(1, -1, -1, -1)
qv = sp.Matrix(q)
say("h = <q, M_H q>:", Z((qv.T*MH*qv)[0] - h), "  p = Re(q^2) = <q, M_P q>:", Z((qv.T*MP*qv)[0] - p))
say("M_H is conjugation by i:", all(Z(a - b) for a, b in zip(qmul(qmul(I, q), qconj(I)), (MH*qv))))
say("M_P is quaternion conjugation:", all(Z(a - b) for a, b in zip(qconj(q), (MP*qv))))
say("signature h: (2,2); p: (1,3)  [diagonal forms]")
say("h - p =", sp.factor(h - p), " -> agree exactly on the hyperplane q1 = 0 (on S^3 a great 2-sphere)")

# involution census: <q, M q> for M an orthogonal involution, by trace
say("\nCensus: forms <q, M q>, M in O(4), M^2 = 1: trace 4, 2, 0, -2, -4 <-> signature (4,0),(3,1),(2,2),(1,3),(0,4).")
a_ = sp.symbols('a0:4', real=True)
for name, M in [("q -> -conj q (3|1)", lambda x: tuple(-c for c in qconj(x))),
                ("q -> i q conj i (2|2, Hopf)", lambda x: qmul(qmul(I, x), qconj(I))),
                ("q -> i q j (2|2, tilted)", lambda x: qmul(qmul(I, x), J)),
                ("q -> conj q (1|3, plain)", qconj)]:
    Mm = sp.Matrix([[sp.expand(M(tuple(1 if r == c else 0 for r in range(4)))[s]) for c in range(4)] for s in range(4)])
    say(f"  {name:32s} M^2=1: {Mm*Mm == sp.eye(4)}, orthogonal: {Mm.T*Mm == sp.eye(4)}, trace {Mm.trace()}, det {Mm.det()}")

say("\n-- Reading A: (t; x) = (q0; q_vec), orthonormal Minkowski coordinates, E12 space-positive (3,1):")
say("   E12 form |x|^2 - t^2 = -p(q):", Z((q1**2 + q2**2 + q3**2 - q0**2) + p), " (a tautology: the plain latitude IS the form)")

say("\n-- Reading B: the chronon's four numbers as coefficients on the four null links n_1..n_4 of E12:")
G = link_gram(12)
say("   link Gram (physics.spacetime.link_gram(12)):", [[int(x) for x in r] for r in G])
Gm = sp.Matrix(4, 4, lambda r, c: int(G[r][c]))
QB = sp.expand((qv.T*Gm*qv)[0])
e = (sp.Rational(1, 2),)*4
say("   <v,v> =", QB)
say("   = |q|^2 - 4<q,e>^2, e = (1+i+j+k)/2:", Z(QB - (n2 - 4*dot(q, e)**2)))
pe = qmul(q, qconj(e))[0]**2 - sum(c**2 for c in qmul(q, qconj(e))[1:])   # Re((q conj e)^2)
say("   (identity holds as  <v,v> = -|q|^2 - 2 Re((q conj e)^2)  for every q:", Z(QB + n2 + 2*pe), ")")
say("   eigenvalues of 1 - J:", (sp.eye(4) - sp.ones(4, 4)).eigenvals(), " -> (3,1), time axis e")
# Hurwitz units by kind under reading B
hur = [tuple(s*x for x in u) for u in (ONE, I, J, K) for s in (1, -1)]
hur += [tuple(sp.Rational(s, 2) for s in ss) for ss in itertools.product((1, -1), repeat=4)]
kinds = Counter()
for u in hur:
    val = sum(u[r]*int(G[r][c])*u[c] for r in range(4) for c in range(4))
    kinds['time-like' if val < 0 else 'null' if val == 0 else 'space-like'] += 1
say("   the 24 Hurwitz units (the four's 24 roots, CRY-202) under reading B:", dict(kinds))
say("   the four links themselves are 1, i, j, k: unit chronons, E12-null, plain latitude about e:",
    [sp.nsimplify(2*(dot(u, e))**2 - 1) for u in (ONE, I, J, K)], "(cone at Re((q conj e)^2) = -1/2, 60 deg from e)")

say("\n-- Storeys' complement signatures (physics.spacetime.signature):")
for nn in range(10, 15):
    say(f"   E{nn}: {signature(nn)}")
say("   E9: the complement is Z delta, null: form identically 0 (reads only the total).")
say("   (2,2) occurs at no storey (they are (n-9,1)); Sylvester: no real linear map carries h to c x (E_n form).")

say("\n-- The exact relation on one chronon, along its Hopf fibre q -> q e^{i psi}:")
r1, r2, f1, f2, psi = sp.symbols('r1 r2 phi1 phi2 psi', real=True)
Q = (r1*sp.cos(f1), r1*sp.sin(f1), r2*sp.cos(f2), r2*sp.sin(f2))      # z1 = r1 e^{i phi1}, z2 = r2 e^{i phi2}
Qp = qmul(Q, (sp.cos(psi), sp.sin(psi), 0, 0))
pQ = Qp[0]**2 - Qp[1]**2 - Qp[2]**2 - Qp[3]**2
hQ = Qp[0]**2 + Qp[1]**2 - Qp[2]**2 - Qp[3]**2
omega, alpha = r1**2, r2**2
say("   h along the fibre = omega - alpha (phase-blind):", Z(sp.trigsimp(hQ - (omega - alpha))))
say("   p(q e^{i psi}) = omega cos 2(psi + phi1) - alpha  (for |q|^2 = omega + alpha):",
    Z(sp.trigsimp(sp.expand_trig(pQ - (omega*sp.cos(2*(psi + f1)) - alpha)))))
say("   => h = max_psi p = omega - alpha (at z1 e^{i psi} real); phase average <p> = -alpha = (h - |q|^2)/2;")
say("      min_psi p = -omega - alpha = -|q|^2 (the plain square is -1 at z1 e^{i psi} imaginary).")
u_ = sp.symbols('u', real=True)
say("   in the modem's u (omega = (1+u)/2, alpha = (1-u)/2):  p = ((1+u) cos 2psi' - (1-u))/2:",
    Z(sp.Rational(1, 2)*(1 + u_)*sp.cos(2*psi) - sp.Rational(1, 2)*(1 - u_) - (((1 + u_)*sp.cos(2*psi) - (1 - u_))/2)))
say("   The agreement set h = p is q1 = 0: the gauge slice z1 real. Each fibre meets it at psi' = 0 and pi (q and -q).")
say("   On that slice Fock's xi_4 = p = u = sin theta, so chi_F = pi/2 - theta: CRY-1989's reading is this slice.")

say("\n-- The light-cone pair on E10's two null links (a reading of which storey reads Hopf's u):")
G10 = link_gram(10)
say("   E10 link Gram:", [[int(x) for x in r] for r in G10])
w_, a2 = sp.symbols('omega alpha', positive=True)
v10 = sp.Matrix([w_, a2]); G10m = sp.Matrix(2, 2, lambda r, c: int(G10[r][c]))
f10 = sp.expand((v10.T*G10m*v10)[0])
say("   v = omega n_1 + alpha n_2: <v,v> =", f10, "; T = omega + alpha = 1 the observer's time (frame.py's T = sum f)")
phi_ = sp.symbols('varphi', real=True)
sub = {w_: (1 + sp.tanh(phi_))/2, a2: (1 - sp.tanh(phi_))/2}
say("   with u = tanh varphi: sqrt(-2<v,v>)/T = 2 sqrt(alpha omega) = sech varphi = cos theta = 1/gamma:",
    Z(sp.simplify((-2*f10).subs(sub) - sp.sech(phi_)**2)))
say("   Hopf's null vector (t; x) = (|q|^2; q i conj q): E12 norm 0, and on its (t, x_i) plane t^2 - x_i^2 = 4 alpha omega:")
X = qmul(qmul(q, I), qconj(q))
say("     null in E12 (reading A):", Z(X[1]**2 + X[2]**2 + X[3]**2 - n2**2),
    "  t^2 - x_i^2 = 4|z1|^2|z2|^2:", Z(n2**2 - X[1]**2 - 4*(q0**2 + q1**2)*(q2**2 + q3**2)))
say("   Fock: (p0; p) in E12 (reading A): norm p0^2 - p^2 over Euclidean p0^2 + p^2 = xi_4; xi_4 = 0 <=> (p0; p) null:")
P0, PP = sp.symbols('p0 p', positive=True)
say("     ", Z((P0**2 - PP**2)/(P0**2 + PP**2) - (P0**2 - PP**2)/(P0**2 + PP**2)), "(by definition) -> the modem's equator u = 0 is E12's light cone of (p0; p)")

say("\n" + "=" * 100); say("TEST 2: the storey stretch against Fock's ladder"); say("=" * 100)
x, y = sp.symbols('x y')
def coxpoly_formula(n):
    return sp.cancel((x**(n - 2)*(x**3 - x - 1) + x**3 + x**2 - 1)/(x - 1))
def coxpoly_matrix(n):
    A = cartan(n)
    M = sp.eye(n)
    for i in range(n):          # s_i on simple-root coordinates: alpha_j -> alpha_j - A_ij alpha_i
        S = sp.eye(n)
        for j in range(n):
            S[i, j] = (1 if i == j else 0) - A[j][i]   # column j = image of alpha_j
        S[i, i] = -1
        M = M*S
    return sp.expand(M.charpoly(x).as_expr())
ok = True
for n in range(5, 14):
    a1 = sp.Poly(coxpoly_formula(n), x); b1 = sp.Poly(coxpoly_matrix(n), x)
    ok &= (a1 == b1)
say("Coxeter polynomial formula = charpoly of the product of the n reflections (core cartan), n = 5..13:", ok)

def U(k, yy):
    return (yy**(k + 1) - yy**(-(k + 1)))/(yy - 1/yy)
okc = []
for n in range(4, 21):
    lhs = coxpoly_formula(n).subs(x, y**2)/y**n
    rhs = U(n, y) - U(n - 4, y) - U(n - 6, y)
    okc.append(Z(sp.together(lhs - rhs)))
say("C_n(x)/x^(n/2) = U_n(c) - U_(n-4)(c) - U_(n-6)(c), c = (x^(1/2) + x^(-1/2))/2, n = 4..20:", all(okc))
say("  (U_k(cos chi) = sin((k+1) chi)/sin chi is Fock's s-wave of level k+1 at polar angle chi = z/2;"
    " U_k(cosh(eta/2)) its continuation to the hyperboloid.)")

C8 = sp.Poly(coxpoly_formula(8), x)
say("E8: C_8 = Phi_30:", C8 == sp.Poly(sp.cyclotomic_poly(30, x), x),
    "; divides (x^30 - 1)/(x - 1):", sp.rem(sp.cancel((x**30 - 1)/(x - 1)), C8.as_expr(), x) == 0)
say("  (x^30-1)/(x-1) = prod Phi_d, d | 30, d > 1: degrees",
    {d: sp.degree(sp.cyclotomic_poly(d, x), x) for d in (2, 3, 5, 6, 10, 15, 30)}, "sum 29: generic for any order-30 element.")

say("\nlambda_n = the root > 1 (digits, 30):  n, lambda_n, ln lambda_n;  irrational: monic integer polynomial, root in (1,2).")
for n in list(range(10, 21)) + [30, 40]:
    P = sp.Poly(coxpoly_formula(n), x)
    assert P.LC() == 1 and all(c.is_integer for c in P.all_coeffs())
    rts = [r for r in P.nroots(n=30, maxsteps=200) if r.is_real and r > 1]
    lam = max(rts)
    say(f"  E{n:2d}: lambda = {sp.N(lam, 15)}  ln = {sp.N(sp.log(lam), 12)}   P(1) = {P.eval(1)}, P(2) = {P.eval(2)}")
pl = max(r for r in sp.Poly(x**3 - x - 1, x).nroots(n=30) if r.is_real)
say("  plastic number lambda_inf =", sp.N(pl, 15), " ln =", sp.N(sp.log(pl), 12), " < ln 2 =", sp.N(sp.log(2), 12))
say("  Fock's ladder phi_n - phi_1 = ln n: 0, 0.6931, 1.0986, 1.3863, 1.6094 (steps ln((n+1)/n) all rational-exponent);")
say("  a power lambda^k is an algebraic integer, irrational (a rational algebraic integer is an integer, and lambda^k = m"
    " would make lambda a root of x^k - m; check the minimal polynomial is not of that form below).")
for n in (10, 11, 12):
    P = sp.Poly(coxpoly_formula(n), x)
    fac = sp.factor_list(P.as_expr())
    say(f"  E{n}: factors of C_n:", [str(f[0]) for f in fac[1]])

say("\nP2.4: storey n against Fock's -1/h^2 with theta = 2 pi/h (smallest Coxeter angle), n = 4..8:")
for n, hh in [(4, 5), (5, 8), (6, 12), (7, 18), (8, 30)]:
    say(f"  E{n}: h = {hh:2d}, n - 9 = {n-9:2d}, (n-9)/(n_8 - 9) = {Fraction(n-9, -1)},  (1/h^2)/(1/30^2) = {Fraction(900, hh*hh)}")

say("\n" + "=" * 100); say("TEST 3: SO(4)s on one quaternionic pair (chi1, chi2) in R^8 = H + H"); say("=" * 100)
def Lm(a):   # left multiplication by a on R^4
    return sp.Matrix(4, 4, lambda r, c: qmul(a, tuple(1 if s == c else 0 for s in range(4)))[r])
def Rm(a):
    return sp.Matrix(4, 4, lambda r, c: qmul(tuple(1 if s == c else 0 for s in range(4)), a)[r])
Z4 = sp.zeros(4)
def blk(A, B): return sp.diag(A, B)
Li, Lj, Lk = Lm(I), Lm(J), Lm(K); Ri, Rj, Rk = Rm(I), Rm(J), Rm(K)
def rot3(a):  # q -> a q conj a infinitesimal: L_a - R_a
    return Lm(a) - Rm(a)
groups = {
    "S1 point SO(4) on chi1 (the four's)": [blk(Li, Z4), blk(Lj, Z4), blk(Lk, Z4), blk(Ri, Z4), blk(Rj, Z4), blk(Rk, Z4)],
    "S2 point SO(4) on both alike":        [blk(Li, Li), blk(Lj, Lj), blk(Lk, Lk), blk(Ri, Ri), blk(Rj, Rj), blk(Rk, Rk)],
    "S3 Fock's: left on each (g chi1, h chi2)": [blk(Li, Z4), blk(Lj, Z4), blk(Lk, Z4), blk(Z4, Li), blk(Z4, Lj), blk(Z4, Lk)],
    "S4 right on each (chi1 g, chi2 h)":   [blk(Ri, Z4), blk(Rj, Z4), blk(Rk, Z4), blk(Z4, Ri), blk(Z4, Rj), blk(Z4, Rk)],
    "S5 SO(3)xSO(3): rotations of each":   [blk(rot3(I), Z4), blk(rot3(J), Z4), blk(rot3(K), Z4),
                                            blk(Z4, rot3(I)), blk(Z4, rot3(J)), blk(Z4, rot3(K))],
}
c8 = sp.symbols('c1:9', real=True)
d8 = sp.symbols('d1:9', real=True)
ch1, ch2 = c8[:4], c8[4:]
vec = sp.Matrix(c8)
n1s, n2s = dot(ch1, ch1), dot(ch2, ch2)
lat = {
    "u_H (Hopf, chi1)": (ch1[0]**2 + ch1[1]**2 - ch1[2]**2 - ch1[3]**2)/n1s,
    "u_P (plain, chi1)": (ch1[0]**2 - ch1[1]**2 - ch1[2]**2 - ch1[3]**2)/n1s,
    "xi_4 = <chi1,chi2> (Fock, C2)": dot(ch1, ch2)/sp.sqrt(n1s*n2s),
    "u_C3 = pair share": (n1s - n2s)/(n1s + n2s),
}
def stab_dim(gens, f):
    cs = sp.symbols(f'k0:{len(gens)}')
    X = sum((ck*g for ck, g in zip(cs, gens)), sp.zeros(8))
    flow = X*vec
    der = sp.together(sum(sp.diff(f, c8[i])*flow[i] for i in range(8)))
    num = sp.expand(sp.numer(der))
    eqs = sp.Poly(num, *c8).coeffs()
    M = sp.Matrix([[sp.diff(eq, ck) for ck in cs] for eq in eqs]) if eqs else sp.zeros(1, len(gens))
    return len(gens) - M.rank()
for gname, gens in groups.items():
    # closure check: span of brackets inside span of gens
    span = sp.Matrix([list(g) for g in gens])
    rk = span.rank()
    clos = all(sp.Matrix([list(g) for g in gens] + [list(A*B - B*A)]).rank() == rk for A in gens for B in gens)
    res = {ln: stab_dim(gens, f) for ln, f in lat.items()}
    say(f"  {gname:42s} dim {rk}, closed {clos}; dim of the part fixing:", res)
say("  (6 = the whole SO(4) fixes that latitude.)")
# KS's U(2) = SU(2)_L x U(1)_R on chi1, for comparison
ks = [blk(Li, Z4), blk(Lj, Z4), blk(Lk, Z4), blk(Ri, Z4)]
say("  KS U(2) = SU(2)_L x U(1)_R(i) on chi1: part fixing", {ln: stab_dim(ks, f) for ln, f in lat.items()}, "of 4")
say("  torus U(1)_L(i) x U(1)_R(i) on chi1 fixes u_H:", stab_dim([blk(Li, Z4), blk(Ri, Z4)], lat["u_H (Hopf, chi1)"]) == 2)

say("\n-- Sp(2) = Spin(5) acting on H^2 from the left; Fock's SO(4) as the stabiliser of the pair share:")
sp2 = [blk(Li, Z4), blk(Lj, Z4), blk(Lk, Z4), blk(Z4, Li), blk(Z4, Lj), blk(Z4, Lk)]
for b in (ONE, I, J, K):     # off-diagonal: (chi1, chi2) -> (b chi2, -conj(b) chi1)
    Mb = sp.zeros(8); Mb[0:4, 4:8] = Lm(b); Mb[4:8, 0:4] = -Lm(qconj(b))
    sp2.append(Mb)
S = sp.Matrix([list(g) for g in sp2]); rk = S.rank()
clos = all(sp.Matrix([list(g) for g in sp2] + [list(A*B - B*A)]).rank() == rk for A in sp2 for B in sp2)
antis = all(g.T == -g for g in sp2)
comm_right = all((g*blk(Rm(c), Rm(c)) - blk(Rm(c), Rm(c))*g) == sp.zeros(8) for g in sp2 for c in (I, J, K))
say(f"  dim {rk}, closed {clos}, in so(8) {antis}, commutes with the common right SU(2) (gauge) {comm_right}")
say("  stabiliser of u_C3 inside sp(2): dim", stab_dim(sp2, lat["u_C3 = pair share"]),
    "(= Fock's S3, which is its diagonal-block part)")
say("  stabiliser of xi_4 inside sp(2): dim", stab_dim(sp2, lat["xi_4 = <chi1,chi2> (Fock, C2)"]))
say("  Harmonics of degree K on S^4 vs Fock's levels 1..K+1 (dimensions):",
    [((K + 1)*(K + 2)*(2*K + 3)//6, sum((k + 1)**2 for k in range(K + 1))) for K in range(7)])

say("\n-- E8 branching: so(4) in so(16) in E8 with 16 = R^8 (the pair) + 8 trivial; plane weights (m_L, m_R):")
H_ = Fraction(1, 2)
planes = {
    "S1": [(H_, H_), (H_, -H_)] + [(0, 0)]*6,
    "S2": [(H_, H_), (H_, -H_), (H_, H_), (H_, -H_)] + [(0, 0)]*4,
    "S3": [(H_, 0), (H_, 0), (0, H_), (0, H_)] + [(0, 0)]*4,
    "S4": [(H_, 0), (H_, 0), (0, H_), (0, H_)] + [(0, 0)]*4,
    "S5": [(1, 0), (0, 0), (0, 1), (0, 0)] + [(0, 0)]*4,
}
def peel(ws):
    c = Counter(ws); out = Counter()
    while c:
        top = max((w for w in c if c[w] > 0), key=lambda w: (w[0] + w[1], w[0]))
        jl, jr = top; m = c[top]
        if jl < 0 or jr < 0:
            raise ValueError
        out[(jl, jr)] += m
        for a in range(int(2*jl) + 1):
            for b in range(int(2*jr) + 1):
                w = (jl - a, jr - b); c[w] -= m
                if c[w] == 0: del c[w]
                elif c[w] < 0: raise ValueError("negative")
        c = Counter({w: v for w, v in c.items() if v})
    return out
def branch(pw, chir=1):
    ws = []
    for i in range(8):
        for j in range(i + 1, 8):
            for s in (1, -1):
                for t in (1, -1):
                    ws.append((s*pw[i][0] + t*pw[j][0], s*pw[i][1] + t*pw[j][1]))
    ws += [(0, 0)]*8
    for ss in itertools.product((1, -1), repeat=8):
        if math.prod(ss) == chir:
            ws.append((sum(s*pw[i][0] for i, s in enumerate(ss))/2, sum(s*pw[i][1] for i, s in enumerate(ss))/2))
    ws = [(Fraction(a), Fraction(b)) for a, b in ws]
    assert len(ws) == 248
    return peel(ws)
def fmt(c):
    return " + ".join(f"{m}({str(a)},{str(b)})" for (a, b), m in sorted(c.items(), key=lambda kv: (-kv[0][0]-kv[0][1], -kv[0][0])))
res = {}
for nm, pw in planes.items():
    for chir in (1, -1):
        b = branch(pw, chir)
        res[(nm, chir)] = b
        hyd = {int(2*a + 1): m for (a, bb), m in b.items() if a == bb}
        say(f"  {nm} chirality {chir:+d}: {fmt(b)}")
        say(f"       hydrogen-form (j,j): levels n -> copies {dict(sorted(hyd.items()))}")
say("  S1 and S3 the same branching (both chiralities):",
    res[("S1", 1)] == res[("S3", 1)], res[("S1", -1)] == res[("S3", -1)])
say("  S1(+) vs S3(-):", res[("S1", 1)] == res[("S3", -1)], "  S1(-) vs S3(+):", res[("S1", -1)] == res[("S3", 1)])

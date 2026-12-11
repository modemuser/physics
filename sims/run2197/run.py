"""Run 2197: Fock's sphere on the modem. Exact algebra (sympy, rationals). Output to stdout (out.txt).

Quaternion convention (CRY-844): q = z1 + z2 j, z1 = q0 + q1 i, z2 = q2 + q3 i (z2 j = q2 j + q3 k);
M(q) = [[z1, z2], [-conj z2, conj z1]] is multiplicative; the phase is q -> q e^{i phi}.
"""
import itertools
from math import comb, factorial
import sympy as sp


def hdr(s):
    print("\n" + "=" * 8, s, flush=True)


# ---------------------------------------------------------------- quaternions
def qmul(p, q):
    a1, b1, c1, d1 = p
    a2, b2, c2, d2 = q
    return (a1*a2 - b1*b2 - c1*c2 - d1*d2,
            a1*b2 + b1*a2 + c1*d2 - d1*c2,
            a1*c2 - b1*d2 + c1*a2 + d1*b2,
            a1*d2 + b1*c2 - c1*b2 + d1*a2)


def qconj(q):
    return (q[0], -q[1], -q[2], -q[3])


def qnorm2(q):
    return sum(t**2 for t in q)


def ex(q):
    return tuple(sp.expand(t) for t in q)


def Mq(q):
    z1 = q[0] + sp.I*q[1]
    z2 = q[2] + sp.I*q[3]
    return sp.Matrix([[z1, z2], [-sp.conjugate(z2), sp.conjugate(z1)]])


def lap4(f, xs):
    return sp.expand(sum(sp.diff(f, x, 2) for x in xs))


I_ = (0, 1, 0, 0)
J_ = (0, 0, 1, 0)

q = sp.symbols('q0:4', real=True)
s = sp.symbols('s0:4', real=True)
xi = sp.symbols('xi0:4', real=True)            # xi0 = xi_4 (real part), xi1..3 the vector part

# =====================================================================================================
hdr("PART 0: the by-hand remark. Fock's xi_4 linear, the Hopf latitude constant on the phase circle")
th = sp.symbols('phi', real=True)
ephi = (sp.cos(th), sp.sin(th), 0, 0)
qp = qmul(q, ephi)
lin = sp.symbols('c0:4', real=True)
L = sum(lin[k]*qp[k] for k in range(4))
dL = sp.expand(sp.diff(L, th).subs(th, 0))
print("d/dphi of a linear function c.q along the fibre q e^{i phi}, at phi = 0:", dL)
sol = sp.solve([sp.Poly(dL, *q).coeff_monomial(m) for m in q], lin, dict=True)
print("  it vanishes for every q iff", sol, " -> only c = 0: no linear function is fibre-invariant (computed)")
hopf_u = sp.expand(q[2]**2 + q[3]**2 - q[0]**2 - q[1]**2)
print("  Hopf latitude u = |z2|^2 - |z1|^2 along the fibre: d/dphi =",
      sp.simplify(sp.diff(sp.expand(qp[2]**2 + qp[3]**2 - qp[0]**2 - qp[1]**2), th)))

# =====================================================================================================
hdr("PART 1 (C1): Fock's point is the quaternion square of eta = (p0 + p)/|p0 + p| (the Cayley transform)")
p0 = sp.symbols('p0', positive=True)
px, py, pz = sp.symbols('p_x p_y p_z', real=True)
P2 = px**2 + py**2 + pz**2
eta = (p0, px, py, pz)                       # unnormalised; |eta|^2 = p0^2 + p^2
fock = (( p0**2 - P2)/(p0**2 + P2), 2*p0*px/(p0**2 + P2), 2*p0*py/(p0**2 + P2), 2*p0*pz/(p0**2 + P2))
eta2 = qmul(eta, eta)
print("eta^2/|eta|^2 - Fock's xi =", [sp.simplify(eta2[k]/(p0**2 + P2) - fock[k]) for k in range(4)])
cay = qmul(eta, qconj((p0, -px, -py, -pz)))  # (p0 + p) * conj(p0 - p) / |p0 - p|^2 = (p0+p)/(p0-p)
print("Cayley (p0 + p)(p0 - p)^(-1) - xi =", [sp.simplify(cay[k]/(p0**2 + P2) - fock[k]) for k in range(4)])
om13 = p0**2/(p0**2 + P2)
al13 = P2/(p0**2 + P2)
print("1|3 split of eta: omega = eta0^2/|eta|^2, alpha = |eta_vec|^2/|eta|^2; omega - alpha - xi_4 =",
      sp.simplify(om13 - al13 - fock[0]), "; 4 alpha omega - |xi_vec|^2 =",
      sp.simplify(4*al13*om13 - sum(t**2 for t in fock[1:])))
phiM = sp.symbols('varphi', real=True)
print("with p/p0 = e^{-varphi}: omega/alpha = e^{2 varphi}:",
      sp.simplify((om13/al13).subs(px, 0).subs(py, 0).subs(pz, p0*sp.exp(-phiM)) - sp.exp(2*phiM)))
# the complex (Hopf) split of the same eta
uc = (py**2 + pz**2 - p0**2 - px**2)/(p0**2 + P2)
print("2|2 (Hopf) split of eta: u_c = (|z2|^2 - |z1|^2)/|eta|^2 =", sp.factor(uc))
print("   p along i (x):", sp.simplify(uc.subs({py: 0, pz: 0})),
      ";  p along j (y):", sp.simplify(uc.subs({px: 0, pz: 0})), " = -xi_4 :",
      sp.simplify(uc.subs({px: 0, pz: 0}) + fock[0].subs({px: 0, pz: 0})) == 0)
print("   so the Hopf latitude of eta is -xi_4 for p perpendicular to the Hopf axis and -1 along it (computed)")
# the other way round, the brief's gap: xi itself read with the Hopf split
uxi = sp.simplify(fock[2]**2 + fock[3]**2 - fock[0]**2 - fock[1]**2)
print("   the gap (xi itself read as a chronon): Hopf latitude of xi, p along x:",
      sp.factor(uxi.subs({py: 0, pz: 0})), "; p along y:", sp.factor(uxi.subs({px: 0, pz: 0})))
print("   in terms of xi_4: along x -> -1 identically? ",
      sp.simplify(uxi.subs({py: 0, pz: 0}) + 1) == 0,
      "; along y -> 1 - 2 xi_4^2 ?", sp.simplify(uxi.subs({px: 0, pz: 0}) - (1 - 2*fock[0].subs({px: 0, pz: 0})**2)) == 0)

# =====================================================================================================
hdr("PART 2: which split of a chronon gives Fock's sphere: xi = chi conj(M chi), M = 2P - 1")
def split_map(Pdiag, R=None):
    D = sp.diag(*[2*t - 1 for t in Pdiag])
    Mm = D if R is None else R * D * R.T
    v = sp.Matrix(q)
    Mv = Mm * v
    X = ex(qmul(q, qconj(tuple(Mv))))
    om = sp.expand((v.T * (R if R is not None else sp.eye(4)) * sp.diag(*Pdiag)
                    * (R if R is not None else sp.eye(4)).T * v)[0])
    return X, om, Mm

def cayley_orth(S):
    I4 = sp.eye(4)
    return (I4 - S) * (I4 + S).inv()

for name, Pd in [("1|3 (time | space)", [1, 0, 0, 0]), ("2|2 (z1 | z2, the Hopf split)", [1, 1, 0, 0]),
                 ("3|1", [1, 1, 1, 0])]:
    X, om, Mm = split_map(Pd)
    al = sp.expand(qnorm2(q) - om)
    print(f"{name}: xi =", X)
    print("   Re xi - (omega - alpha) =", sp.expand(X[0] - (om - al)),
          "; |xi|^2 - |q|^4 =", sp.expand(qnorm2(X) - qnorm2(q)**2))
    Jac = sp.Matrix(4, 4, lambda i, j: sp.diff(X[i], q[j]))
    pt = {q[0]: sp.Rational(1, 5), q[1]: sp.Rational(2, 5), q[2]: sp.Rational(2, 5), q[3]: sp.Rational(4, 5)}
    print("   Jacobian rank at (1,2,2,4)/5:", Jac.subs(pt).rank(), " (4: onto S^3 as a cone; 3: a great S^2)")
# a tilted 2|2 split (random rational rotation) and a tilted 1|3 split
S = sp.Matrix([[0, 1, -2, 3], [-1, 0, 1, -1], [2, -1, 0, 2], [-3, 1, -2, 0]]) / 3
R = cayley_orth(S)
assert sp.simplify(R * R.T - sp.eye(4)) == sp.zeros(4)
for name, Pd in [("tilted 2|2", [1, 1, 0, 0]), ("tilted 1|3", [1, 0, 0, 0])]:
    X, om, Mm = split_map(Pd, R)
    al = sp.expand(qnorm2(q) - om)
    Jac = sp.Matrix(4, 4, lambda i, j: sp.diff(X[i], q[j]))
    pt = {q[0]: sp.Rational(1, 5), q[1]: sp.Rational(2, 5), q[2]: sp.Rational(2, 5), q[3]: sp.Rational(4, 5)}
    print(f"{name}: Re xi - (omega - alpha) =", sp.simplify(X[0] - (om - al)),
          "; Jacobian rank:", Jac.subs(pt).rank())
# the Hopf split covers a great S^2: xi = (chi i conj chi) i, a planar atom's Fock sphere
X22, _, _ = split_map([1, 1, 0, 0])
Hx = ex(qmul(qmul(q, I_), qconj(q)))
mI = (0, -1, 0, 0)
print("2|2: xi = (chi i conj chi) conj(i) ?", ex(qmul(Hx, mI)) == X22, "; xi = conj(i) (chi i conj chi) ?",
      ex(qmul(mI, Hx)) == X22, "; i-component of xi:", X22[1])
print("  stereographic of a planar p = (p_y, p_z): eta = p0 + p_y j + p_z k, its Hopf square -> xi in the S^2 (xi4, 0, ., .)")
etaP = (p0, 0, py, pz)
Hp = ex(qmul(qmul(etaP, I_), qconj(etaP)))
xiP = ex(qmul(Hp, I_))
fockP = [t.subs(px, 0) for t in fock]
print("  (chi i conj chi) i / |eta|^2 with eta = p0 + p_y j + p_z k, minus Fock's xi (p_x = 0), up to signs of axes:",
      [sp.simplify(xiP[k]/(p0**2 + py**2 + pz**2)) for k in range(4)], " vs ", [sp.simplify(t) for t in fockP])

# =====================================================================================================
hdr("PART 3 (C2): Fock's point as the relative of two chronons, xi = chi1 conj(chi2)")
c1 = sp.symbols('a0:4', real=True)
c2 = sp.symbols('b0:4', real=True)
g = sp.symbols('g0:4', real=True)
h = sp.symbols('h0:4', real=True)
k_ = sp.symbols('k0:4', real=True)
X12 = ex(qmul(c1, qconj(c2)))
print("Re xi = <chi1, chi2> :", sp.expand(X12[0] - sum(c1[i]*c2[i] for i in range(4))) == 0)
lhs = ex(qmul(qmul(g, c1), qconj(qmul(h, c2))))
rhs = ex(qmul(qmul(g, X12), qconj(h)))
print("(g chi1) conj(h chi2) = g xi conj(h) :", all(sp.expand(lhs[i] - rhs[i]) == 0 for i in range(4)))
lhs = ex(qmul(qmul(c1, k_), qconj(qmul(c2, k_))))
print("common right turn (chi1 k, chi2 k): xi -> |k|^2 xi :",
      all(sp.expand(lhs[i] - qnorm2(k_)*X12[i]) == 0 for i in range(4)))
# matrix form: M(chi1) M(chi2)^dag = M(xi)
print("M(chi1) M(chi2)^dagger = M(chi1 conj chi2):",
      sp.simplify(Mq(c1) * Mq(c2).H - Mq(X12)) == sp.zeros(2))
# gauge: C1 is a gauge of C2 (exact radicals on rational unit chronons)
def qsqrt(w):
    w0 = w[0]
    cs = sp.sqrt((1 + w0)/2)
    return (cs,) + tuple(sp.nsimplify(t)/(2*cs) for t in w[1:])
examples = [((sp.Rational(1, 5), sp.Rational(2, 5), sp.Rational(2, 5), sp.Rational(4, 5)),
             (sp.Rational(2, 3), sp.Rational(-1, 3), sp.Rational(2, 3), 0)),
            ((0, sp.Rational(3, 5), 0, sp.Rational(4, 5)), (sp.Rational(1, 2),)*4),
            ((sp.Rational(6, 7), sp.Rational(2, 7), 0, sp.Rational(-3, 7)),
             (sp.Rational(1, 3), sp.Rational(2, 3), sp.Rational(-2, 3), 0))]
for A, B in examples:
    w = ex(qmul(qconj(A), B))
    m = qsqrt(w)
    kk = tuple(sp.simplify(t) for t in qmul(m, qconj(B)))
    lhs = [sp.simplify(t) for t in qmul(B, kk)]
    rhs = [sp.simplify(t) for t in qconj(qmul(A, kk))]
    et = tuple(sp.simplify(t) for t in qmul(A, kk))
    e2 = [sp.simplify(t) for t in qmul(et, et)]
    xx = list(qmul(A, qconj(B)))
    print(f"  chi1={A}, chi2={B}: |k|^2 = {sp.simplify(qnorm2(kk))}; chi2 k = conj(chi1 k): "
          f"{all(sp.simplify(lhs[i]-rhs[i]) == 0 for i in range(4))}; eta = chi1 k, eta^2 = xi: "
          f"{all(sp.simplify(e2[i]-xx[i]) == 0 for i in range(4))}")
print("  ends: chi2 = chi1 -> xi = 1 (p = 0); <chi1,chi2> = 0 -> xi_4 = 0 (p = p0); chi2 = -chi1 -> xi = -1 (p -> oo)")

# D^j: spin-j matrices from a 2 x 2 matrix by its action on degree-2j polynomials (unitary basis)
X_, Y_ = sp.symbols('X Y')
def Dj(U, twoj):
    basis = [X_**(twoj - r) * Y_**r for r in range(twoj + 1)]
    nrm = [sp.sqrt(sp.factorial(twoj - r) * sp.factorial(r)) for r in range(twoj + 1)]
    D = sp.zeros(twoj + 1, twoj + 1)
    for c, f in enumerate(basis):
        g_ = sp.expand(f.subs({X_: U[0, 0]*X_ + U[1, 0]*Y_, Y_: U[0, 1]*X_ + U[1, 1]*Y_}, simultaneous=True))
        P = sp.Poly(g_, X_, Y_)
        for r_ in range(twoj + 1):
            D[r_, c] = P.coeff_monomial(X_**(twoj - r_) * Y_**r_) * nrm[r_] / nrm[c]
    return D

for twoj in (1, 2, 3):
    A = (sp.Rational(1, 5), sp.Rational(2, 5), sp.Rational(2, 5), sp.Rational(4, 5))
    B = (sp.Rational(2, 3), sp.Rational(-1, 3), sp.Rational(2, 3), 0)
    lhs = Dj(Mq(ex(qmul(A, qconj(B)))), twoj)
    rhs = Dj(Mq(A), twoj) * Dj(Mq(B), twoj).H
    print(f"  D^{sp.Rational(twoj, 2)}(chi1 conj chi2) = D(chi1) D(chi2)^dagger (rational unit chronons):",
          sp.simplify(lhs - rhs) == sp.zeros(twoj + 1), "; unitary:",
          sp.simplify(Dj(Mq(A), twoj) * Dj(Mq(A), twoj).H - sp.eye(twoj + 1)) == sp.eye(twoj+1)*0)

# =====================================================================================================
hdr("PART 4: the D^j entries are the harmonics of degree 2j on R^4 = Fock's level n = 2j + 1")
Uxi = Mq(xi)
def span_rank(polys, vars_):
    mons = set()
    Ps = [sp.Poly(sp.expand(f), *vars_) for f in polys]
    for P in Ps:
        mons |= set(P.monoms())
    mons = sorted(mons)
    Mt = sp.Matrix([[P.coeff_monomial(m) for m in mons] for P in Ps])
    return Mt.rank(), mons, Mt
harm_basis = {}
for n in range(1, 6):
    twoj = n - 1
    D = Dj(Uxi, twoj) if twoj > 0 else sp.Matrix([[1]])
    entries = [sp.expand(D[a, b]) for a in range(twoj + 1) for b in range(twoj + 1)]
    allharm = all(lap4(e, xi) == 0 for e in entries)
    rk, mons, Mt = span_rank(entries, xi)
    dim_h = comb(twoj + 3, 3) - (comb(twoj + 1, 3) if twoj >= 2 else 0)
    print(f"  n = {n}: entries of D^{sp.Rational(twoj, 2)}(xi): {len(entries)}, all harmonic on R^4: {allharm}, "
          f"complex span = {rk}, harmonic degree-{twoj} space on R^4 = {dim_h}, n^2 = {n*n}")
    harm_basis[n] = entries

# =====================================================================================================
hdr("PART 5: hydrogen exactly. Fourier transforms of the textbook states, against Fock's harmonics")
r, p = sp.symbols('r p', positive=True)
R = {
    (1, 0): 2*sp.exp(-r),
    (2, 0): (1 - r/2)*sp.exp(-r/2)/sp.sqrt(2),
    (2, 1): r*sp.exp(-r/2)/(2*sp.sqrt(6)),
    (3, 0): 2*(1 - 2*r/3 + 2*r**2/27)*sp.exp(-r/3)/(3*sp.sqrt(3)),
    (3, 1): 8*r*(1 - r/6)*sp.exp(-r/3)/(27*sp.sqrt(6)),
    (3, 2): 4*r**2*sp.exp(-r/3)/(81*sp.sqrt(30)),
}
for key, f in R.items():
    nm = sp.simplify(sp.integrate(f**2*r**2, (r, 0, sp.oo)))
    assert nm == 1, (key, nm)
print("textbook radial functions R_nl (a.u., Z = 1; from memory): all normalised (checked)")

def laplace_int(expr):
    """int_0^oo of sum c r^k exp(-s r) (s complex with Re s > 0), term by term: k!/s^(k+1)."""
    expr = sp.expand(sp.powsimp(sp.expand(expr.rewrite(sp.exp))))
    tot = 0
    for t in sp.Add.make_args(expr):
        c, rest = t.as_independent(r)
        # rest = r^k * exp(-s r)
        k = 0
        sfac = 0
        for fac in sp.Mul.make_args(rest):
            if fac == r:
                k += 1
            elif fac.is_Pow and fac.base == r:
                k += int(fac.exp)
            elif isinstance(fac, sp.exp):
                sfac += -sp.expand(fac.args[0]/r)
            else:
                raise ValueError(fac)
        assert k >= 0, t
        tot += c*sp.factorial(k)/sfac**(k + 1)
    return sp.simplify(tot)

jl = {0: sp.sin(p*r)/(p*r),
      1: sp.sin(p*r)/(p*r)**2 - sp.cos(p*r)/(p*r),
      2: (3/(p*r)**3 - 1/(p*r))*sp.sin(p*r) - 3*sp.cos(p*r)/(p*r)**2}
F = {}
for (n, l), f in R.items():
    integrand = sp.expand(f*r**2*jl[l])
    F[(n, l)] = sp.simplify(sp.sqrt(2/sp.pi)*laplace_int(integrand))
    nm = sp.simplify(sp.integrate(F[(n, l)]**2*p**2, (p, 0, sp.oo)))
    print(f"  F_{n}{'spd'[l]}(p) = {sp.factor(F[(n, l)])};  int F^2 p^2 dp = {nm}")

# Fock: F_nl(p) = c_nl (p0^2 + p^2)^(-2) |xi_vec|^l G(xi_4), p0 = 1/n; test G is a polynomial of degree n-1-l
x4 = sp.symbols('x4', real=True)
print("Fock's form: F_nl(p) (p0^2 + p^2)^2 / |xi_vec|^l as a function of xi_4 (p0 = 1/n):")
G = {}
for (n, l), f in F.items():
    pp0 = sp.Rational(1, n)
    xv = 2*pp0*p/(pp0**2 + p**2)
    expr = sp.simplify(f*(pp0**2 + p**2)**2/xv**l)
    # p as a function of xi_4 = x4: p = p0 sqrt((1 - x4)/(1 + x4))
    gx = sp.simplify(expr.subs(p, pp0*sp.sqrt((1 - x4)/(1 + x4))))
    gx = sp.simplify(sp.factor(gx))
    G[(n, l)] = gx
    print(f"  {n}{'spd'[l]}: {sp.expand(gx)}   polynomial of degree {sp.degree(sp.expand(gx), x4)} "
          f"(predicted n-1-l = {n-1-l})")

# the 4D function: solid harmonic of degree l in (xi1, xi2, xi3) (m = 0: r^l P_l(cos)) times G made homogeneous
xv2 = xi[1]**2 + xi[2]**2 + xi[3]**2
rr2 = xv2 + xi[0]**2
solid = {0: sp.Integer(1), 1: xi[3], 2: (3*xi[3]**2 - xv2)/2}
print("Assembled Y_nl0(xi) = solid_l(xi_vec) * G(xi_4) made homogeneous of degree n - 1 with |xi|^2:")
Yfock = {}
for (n, l), gx in G.items():
    deg = n - 1 - l
    Pg = sp.Poly(sp.expand(gx), x4)
    hom = 0
    for (e,), c in Pg.terms():
        assert (deg - e) % 2 == 0, ((n, l), e)
        hom += c*xi[0]**e*rr2**((deg - e)//2)
    Y = sp.expand(solid[l]*hom)
    Yfock[(n, l)] = Y
    harm = lap4(Y, xi) == 0
    rk0, _, _ = span_rank(harm_basis[n], xi)
    rk1, _, _ = span_rank(harm_basis[n] + [Y], xi)
    print(f"  {n}{'spd'[l]}: Y = {sp.factor(Y)};  harmonic on R^4: {harm};  in the span of D^{sp.Rational(n-1, 2)}'s entries: {rk1 == rk0}")

# normalisation constant: phi = c (p0^2+p^2)^(-2) Y(xi) Y_l0(angles) with Y normalised on S^3; predicted c = 4 p0^(5/2)
chiF, vth = sp.symbols('chi vartheta', positive=True)
print("Normalisation: c with phi_nl0(p vec) = c (p0^2 + p^2)^(-2) Yhat(xi), Yhat unit on S^3 (volume 2 pi^2):")
for (n, l), Y in Yfock.items():
    sub = {xi[0]: sp.cos(chiF), xi[3]: sp.sin(chiF)*sp.cos(vth), xi[1]: sp.sin(chiF)*sp.sin(vth), xi[2]: 0}
    Ys = sp.simplify(Y.subs(sub))
    nrm = sp.integrate(sp.integrate(Ys**2*sp.sin(chiF)**2*sp.sin(vth), (vth, 0, sp.pi)), (chiF, 0, sp.pi))*2*sp.pi
    nrm = sp.simplify(nrm)
    # position-space amplitude with angles: F_nl(p) * Y_l0(p-hat); Y_l0 = sqrt((2l+1)/(4 pi)) P_l(cos)
    pp0 = sp.Rational(1, n)
    full = F[(n, l)]*sp.sqrt(sp.Rational(2*l + 1, 4)/sp.pi)     # times P_l(cos), which matches solid/|xi_vec|^l
    # Y(xi) on the sphere at p: = |xi_vec|^l P_l(cos) G(xi4) * (Y's own normalisation of solid: P_l)
    c = sp.simplify(full*(pp0**2 + p**2)**2/((2*pp0*p/(pp0**2 + p**2))**l*G[(n, l)].subs(
        x4, (pp0**2 - p**2)/(pp0**2 + p**2)))*sp.sqrt(nrm))
    print(f"  {n}{'spd'[l]}: |c| = {sp.simplify(sp.Abs(c))}, 4 p0^(5/2) = {sp.simplify(4*pp0**sp.Rational(5, 2))}")

# =====================================================================================================
hdr("PART 6: the same states as functions of the chronons")
print("C1: Y(eta^2/|eta|^2), homogeneous degree 2(n-1) in eta (KS's shell number); harmonic in eta?")
e_ = sp.symbols('e0:4', real=True)
E2 = ex(qmul(e_, e_))
for (n, l), Y in Yfock.items():
    Ye = sp.expand(Y.subs({xi[i]: E2[i] for i in range(4)}, simultaneous=True))
    deg = sp.Poly(Ye, *e_).total_degree() if Ye != 0 else 0
    print(f"  {n}{'spd'[l]}: degree in eta {deg} (2(n-1) = {2*(n-1)}), Laplacian_4 in eta = 0: {lap4(Ye, e_) == 0}")
print("C2: Y(chi1 conj chi2): bidegree (n-1, n-1), harmonic in chi1 and in chi2 separately?")
for (n, l), Y in list(Yfock.items()):
    Yc = sp.expand(Y.subs({xi[i]: X12[i] for i in range(4)}, simultaneous=True))
    print(f"  {n}{'spd'[l]}: Lap in chi1 = 0: {lap4(Yc, c1) == 0}; Lap in chi2 = 0: {lap4(Yc, c2) == 0}")

# =====================================================================================================
hdr("PART 7 (T3): the phase each chronon's square forgets moves Fock's point by a turn of Fock's SO(4)")
X1 = ex(qmul(qmul(c1, I_), qconj(c1)))
lhs = ex(qmul(qmul(c1, ephi), qconj(c2)))
lhs_phase_xi4 = lhs[0]
rot = (qnorm2(c1)*sp.cos(th), sp.sin(th)*X1[1], sp.sin(th)*X1[2], sp.sin(th)*X1[3])
rhs = ex(qmul(rot, X12))
print("chi1 -> chi1 e^{i phi}: xi -> (|chi1|^2 cos phi + sin phi X1) xi / |chi1|^2, X1 = chi1 i conj chi1 :",
      all(sp.expand(lhs[i]*qnorm2(c1) - rhs[i]) == 0 for i in range(4)))
X2 = ex(qmul(qmul(c2, I_), qconj(c2)))
lhs = ex(qmul(c1, qconj(qmul(c2, ephi))))
rot2 = (qnorm2(c2)*sp.cos(th), -sp.sin(th)*X2[1], -sp.sin(th)*X2[2], -sp.sin(th)*X2[3])
rhs = ex(qmul(X12, rot2))
print("chi2 -> chi2 e^{i phi}: xi -> xi (cos phi - sin phi X2), X2 = chi2 i conj chi2 :",
      all(sp.expand(lhs[i]*qnorm2(c2) - rhs[i]) == 0 for i in range(4)))
lhs = ex(qmul(qmul(c1, ephi), qconj(qmul(c2, ephi))))
print("both by the same phase: xi unchanged:", all(sp.simplify(lhs[i] - X12[i]) == 0 for i in range(4)))
# in Fock's frame with chi2 = conj(chi1) = conj(eta): left turn about X1 = eta i conj eta and right turn about conj(eta) i eta
# which mixes rotation (g = h) and the Lenz part (g = conj h): decompose the generator of chi1's phase on xi
d4 = sp.expand(sp.diff(lhs_phase_xi4, th).subs(th, 0))
print("d xi_4/d phi at phi = 0 under chi1's phase = Re(X1 xi)/|chi1|^2 = -X1 . xi_vec/|chi1|^2 :",
      sp.expand(d4*qnorm2(c1) - ex(qmul(X1, X12))[0]) == 0, "-> nonzero in general: the phase changes |p| (not a pure rotation)")
print("generator of chi1's phase on xi: left multiplication by X1; split into (left+right)/2 = rotation about X1 "
      "and (left-right)/2 = the Lenz-type turn (by hand: g xi = (g xi g^-1)(g) ...) -- see lab notes")

# =====================================================================================================
hdr("PART 8 (C3): the quaternionic Hopf map of a pair with the modem's shares")
w_, a_ = sp.symbols('omega alpha', positive=True)
q1 = tuple(sp.sqrt(w_)*t for t in c1)
q2 = tuple(sp.sqrt(a_)*t for t in c2)
x5 = sp.expand(qnorm2(q1) - qnorm2(q2))
xH = ex(tuple(2*t for t in qmul(q1, qconj(q2))))
unit = {qnorm2(c1): 1}
print("x5 = omega|chi1|^2 - alpha|chi2|^2 ->", x5, " = omega - alpha on unit chronons")
print("x_H = 2 q1 conj q2 = 2 sqrt(alpha omega) xi :",
      all(sp.simplify(xH[i] - 2*sp.sqrt(a_*w_)*X12[i]) == 0 for i in range(4)))
print("|x|^2 = (omega + alpha)^2 on unit chronons:",
      sp.simplify((x5**2 + qnorm2(xH)).subs({c1[0]: sp.sqrt(1 - c1[1]**2 - c1[2]**2 - c1[3]**2),
                                               c2[0]: sp.sqrt(1 - c2[1]**2 - c2[2]**2 - c2[3]**2)}) - (w_ + a_)**2) == 0)
yst = sp.simplify((2*sp.sqrt(a_*w_)/(1 - (w_ - a_))).subs(w_, 1 - a_))
print("stereographic from x5 = 1: y = x_H/(1 - x5) = sqrt(omega/alpha) xi (squares compared):",
      sp.simplify(yst**2 - (1 - a_)/a_) == 0, "; with u = tanh varphi, sqrt(omega/alpha) = e^varphi")
print("fibre: (q1 k, q2 k) for unit k leaves (x5, x_H) fixed (Part 3's common right turn). In C3 u is the pair's share,")
print("  a coordinate orthogonal to Fock's S^3 (Fock's S^3 = the S^3 of directions of x_H; the equator u = 0 is Fock's S^3).")

# =====================================================================================================
hdr("PART 9: across holons. k copies of the pair; symmetric in each side's spinors = trace-free")
# copies xi^(r) as 2x2 matrices with entries Z[r][a][b]; build polynomials symmetric in a's and in b's separately,
# evaluate with all copies equal (one Fock point) and check harmonic + count
for kcp in range(1, 5):
    polys = []
    seen = set()
    for avec in itertools.combinations_with_replacement([0, 1], kcp):
        for bvec in itertools.combinations_with_replacement([0, 1], kcp):
            tot = 0
            for perm in set(itertools.permutations(bvec)):
                term = 1
                for r_ in range(kcp):
                    term *= Uxi[avec[r_], perm[r_]]
                tot += term
            polys.append(sp.expand(tot))
    rk, _, _ = span_rank(polys, xi)
    harm = all(lap4(f, xi) == 0 for f in polys)
    full = [sp.expand(sp.prod([Uxi[a, b] for a, b in combo]))
            for combo in itertools.combinations_with_replacement([(0, 0), (0, 1), (1, 0), (1, 1)], kcp)]
    rkf, _, _ = span_rank(full, xi)
    print(f"  k = {kcp} copies (n = {kcp+1}): symmetric-in-a and symmetric-in-b polynomials: span {rk} "
          f"(n^2 = {(kcp+1)**2}), all harmonic: {harm};  all of Sym^k of the 4-vector: span {rkf} = C(k+3,3) = {comb(kcp+3, 3)}"
          f" = sum of (d+1)^2, d = k, k-2, ..: {sum((d+1)**2 for d in range(kcp, -1, -2))}")
print("  the trace: xi_11 xi_22 - xi_12 xi_21 = det M(xi) =", sp.factor(sp.expand(Uxi.det())), "(= |chi1|^2 |chi2|^2 = 1)")
print("  KS count: one copy of the pair = one spinor of chi1 and one of chi2 = 2 chronon spinors; level n = 2(n-1) = KS's N")
for n in range(1, 7):
    print(f"   n = {n}: copies {n-1}, spinors {2*(n-1)}, states (n-1+1)^2 = {n*n}, Peter-Weyl dim V_j (x) V_j = {(n)**2}")
print("\ndone")

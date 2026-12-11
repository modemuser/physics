"""Run 2198: electron shells as counts; Maxwell's fish-eye, Demkov-Ostrovsky, the chronon's square.
Exact: sympy and Fractions. See predictions.md (written first) and lab_notes.md.
"""
import sympy as sp
from fractions import Fraction
from math import ceil, comb

out = []
def P(*a):
    s = " ".join(str(x) for x in a)
    print(s, flush=True)
    out.append(s)

def check(name, ok):
    P(("  [OK]   " if ok else "  [FAIL] ") + name)
    return ok

# ---------------------------------------------------------------- Part 1: counts
P("=" * 78)
P("PART 1. The closures as counts of (n, l) orbitals, 2l+1 states each, times 2 for spin")
P("=" * 78)
NMAX = 9
orbs = [(n, l) for n in range(1, NMAX + 1) for l in range(n)]
LET = "spdfghik"

# Madelung order: by n + l, then by n
mad = sorted(orbs, key=lambda o: (o[0] + o[1], o[0]))
mad = [o for o in mad if o[0] + o[1] <= 9]
P("Madelung order (n + l, then n):", " ".join(f"{n}{LET[l]}" for n, l in mad))

# groups by k = n + l
P("\n(1a) groups k = n + l: orbitals, states 2*sum(2l+1), ceil(k/2)^2")
A = []
tot = 0
for k in range(1, 10):
    g = [o for o in orbs if o[0] + o[1] == k]
    st = 2 * sum(2 * l + 1 for _, l in g)
    tot += st
    A.append(tot)
    P(f"  k={k}: {' '.join(f'{n}{LET[l]}' for n, l in sorted(g, key=lambda o: o[0]))}  states {st}"
      f"  = 2*{ceil(k/2)}^2: {st == 2 * ceil(k/2)**2}   cumulative {tot}")
check("groups have 2*ceil(k/2)^2 states, k = 1..9",
      all(2 * sum(2 * l + 1 for n, l in orbs if n + l == k) == 2 * ceil(k / 2) ** 2 for k in range(1, 10)))
P("  whole-group closures A(K):", A[:8], " (He 2 and the alkaline earths Be 4, Mg 12, Ca 20, Sr 38, Ba 56, Ra 88; 120)")
check("A(2m) = 2 x hydrogen closure 2*sum_{j<=m} j^2",
      all(A[2 * m - 1] == 2 * 2 * sum(j * j for j in range(1, m + 1)) for m in range(1, 5)))
check("A(2m) = 2m(m+1)(2m+1)/3", all(A[2 * m - 1] == Fraction(2 * m * (m + 1) * (2 * m + 1), 3) for m in range(1, 5)))

# noble gases: closures after each p subshell in Madelung order (and after 1s)
P("\n(1b) noble gases: cumulative count in Madelung order, closed after 1s and after each np")
cum = 0
noble = []
for n, l in mad:
    cum += 2 * (2 * l + 1)
    if (n, l) == (1, 0) or l == 1:
        noble.append(cum)
P("  closures after 1s, 2p, 3p, ..., 7p:", noble[:7])
TARGET = [2, 10, 18, 36, 54, 86, 118]
check("equals the textbook list 2, 10, 18, 36, 54, 86, 118 (from memory)", noble[:7] == TARGET)
periods = [TARGET[0]] + [TARGET[i] - TARGET[i - 1] for i in range(1, 7)]
P("  periods:", periods)
check("period p = 2*ceil((p+1)/2)^2", all(periods[p - 1] == 2 * ceil((p + 1) / 2) ** 2 for p in range(1, 8)))
check("period p = s of group p + the l>=1 orbitals of group p+1",
      all(periods[p - 1] == 2 + 2 * sum(2 * l + 1 for n, l in orbs if n + l == p + 1 and l >= 1) for p in range(1, 8)))
check("Z_noble(P) = A(P+1) - 2", all(TARGET[p - 1] == A[p] - 2 for p in range(1, 8)))
def znoble(Pp):
    if Pp % 2 == 1:
        m = (Pp + 1) // 2
        return Fraction(2 * m * (m + 1) * (2 * m + 1), 3) - 2
    m = Pp // 2
    return Fraction(2 * m * (m + 1) * (2 * m + 1), 3) + 2 * (m + 1) ** 2 - 2
check("closed forms: P=2m-1: 2m(m+1)(2m+1)/3 - 2;  P=2m: 2m(m+1)(2m+1)/3 + 2(m+1)^2 - 2",
      [znoble(p) for p in range(1, 8)] == TARGET)
P("  as squares: noble periods = 2 x (1, 4, 4, 9, 9, 16, 16); whole groups = 2 x (1, 1, 4, 4, 9, 9, 16, 16)")
P("  each group's l-content: group k holds l = 0..ceil(k/2)-1 = the l-content of hydrogen's level n' = ceil(k/2)")
check("group k l-set == {0..ceil(k/2)-1}",
      all(sorted(l for n, l in orbs if n + l == k) == list(range(ceil(k / 2))) for k in range(1, 10)))

# three linear gradings g = a n_r + b l
P("\n(1c) one lattice (n_r, l), three gradings g = a*n_r + b*l, 2(2l+1) states per orbital")
def grading(a, b, G=8):
    per = []
    for g in range(G):
        per.append(sum(2 * (2 * l + 1) for nr in range(20) for l in range(20) if a * nr + b * l == g))
    cumg = [sum(per[:i + 1]) for i in range(G)]
    return per, cumg
for (a, b, name) in [(1, 1, "hydrogen, g = n-1"), (2, 1, "oscillator, g = N"), (1, 2, "Madelung, g = n+l-1")]:
    per, cumg = grading(a, b)
    P(f"  (a,b)=({a},{b}) {name}: per group {per}  cumulative {cumg}")
per, cumg = grading(1, 1)
check("(1,1): per group 2(g+1)^2 (every square once); cumulative 2,10,28,60,...",
      per == [2 * (g + 1) ** 2 for g in range(8)])
per, cumg = grading(2, 1)
check("(2,1): cumulative 2C(g+3,3) = 2[(g+1)^2 + (g-1)^2 + ...] (alternate squares)",
      cumg == [2 * comb(g + 3, 3) for g in range(8)]
      and all(cumg[g] == 2 * sum((g + 1 - 2 * i) ** 2 for i in range(g // 2 + 1)) for g in range(8)))
per, cumg = grading(1, 2)
check("(1,2): per group 2*ceil((g+1)/2)^2 (every square twice) = Madelung's groups",
      per == [2 * ceil((g + 1) / 2) ** 2 for g in range(8)] and cumg == A[:8])

# the three series against each other
H = [2 * sum(n * n for n in range(1, m + 1)) for m in range(1, 6)]
OSC = [2 * comb(N + 3, 3) for N in range(0, 10)]
check("oscillator odd closures = 2 x Madelung even closures = 4 x hydrogen: osc(2m-1) = 2 A(2m) = 4 H(m), m = 1..4",
      all(OSC[2 * m - 1] == 2 * A[2 * m - 1] == 4 * H[m - 1] for m in range(1, 5)))
P("  osc(1,3,5,7) =", [OSC[1], OSC[3], OSC[5], OSC[7]], " A(2,4,6,8) =", [A[1], A[3], A[5], A[7]], " H(1..4) =", H[:4])

# spin-orbit series needs j
P("\n(1d) the spin-orbit series needs j: stretched (n_r=0, j=l+1/2) at G=l, all else at G=2n_r+l+1")
per = []
for G in range(8):
    c = 0
    for nr in range(10):
        for l in range(12):
            for j2 in ([2 * l + 1, 2 * l - 1] if l > 0 else [1]):
                stretched = (nr == 0 and j2 == 2 * l + 1)
                gg = l if stretched else 2 * nr + l + 1
                if gg == G:
                    c += j2 + 1
    per.append(c)
cumso = [sum(per[:i + 1]) for i in range(8)]
P("  per shell", per, " cumulative", cumso)
check("cumulative = n(n^2+5)/3 = 2,6,14,28,50,82,126,184 (CRY-1868)",
      cumso == [n * (n * n + 5) // 3 for n in range(1, 9)])
check("shell size N(N+1)+2", per == [N * (N + 1) + 2 for N in range(8)])
check("spin-orbit closure (N>=1) = oscillator closure 2C(N+2,3) + 2(N+1) (top stretched j of shell N)",
      all(cumso[N] == 2 * comb(N + 2, 3) + 2 * (N + 1) for N in range(1, 8)))
check("oscillator - spin-orbit = n(n-1) (CRY-1883's movers)",
      all(2 * comb(n + 2, 3) - n * (n * n + 5) // 3 == n * (n - 1) for n in range(1, 9)))
P("  no linear grading a*n_r + b*l (a,b in 1..3) reproduces it (search below)")
found = []
for a in range(1, 4):
    for b in range(1, 4):
        per2, cum2 = grading(a, b, 12)
        if all(v in cum2 for v in [2, 6, 14, 28, 50, 82]):
            found.append((a, b))
P("  linear gradings whose cumulative contains 2,6,14,28,50,82:", found)

# ---------------------------------------------------------------- Part 2: the fish-eye
P("\n" + "=" * 78)
P("PART 2. Maxwell's fish-eye, its generalisation, Mercator's coordinate, the chronon's square")
P("=" * 78)
r, t, lam, mu = sp.symbols('r t lambda mu', positive=True)
Lsym = sp.symbols('l', nonnegative=True)

# 2a: radial equation in Mercator's coordinate
w = sp.Function('w')
P("(2a) -u'' + l(l+1)/r^2 u - lambda f(r) u = 0, f = 1/(r^2 ((r/R)^mu + (R/r)^mu)^2), R = 1; u = r^(1/2) w(ln r)")
u_expr = sp.sqrt(r) * w(sp.log(r))
f_mu = 1 / (r**2 * (r**mu + r**(-mu))**2)
radial = -sp.diff(u_expr, r, 2) + Lsym * (Lsym + 1) / r**2 * u_expr - lam * f_mu * u_expr
# substitute r = e^t
expr = sp.simplify((radial * r**sp.Rational(3, 2)).subs(r, sp.exp(t)))
W = sp.Function('W')
expr = expr.subs(w(t), W(t))
target = -(sp.diff(W(t), t, 2) + (lam / (4 * sp.cosh(mu * t)**2) - (Lsym + sp.Rational(1, 2))**2) * W(t))
d = sp.simplify((expr - target).rewrite(sp.exp))
check("r^(3/2) x radial = -(w'' + [lambda/(4 cosh^2(mu t)) - (l+1/2)^2] w), t = ln r (Poschl-Teller in Mercator's t)",
      d == 0)
uu = sp.symbols('u')
phi = sp.symbols('varphi', real=True)
check("sech^2(phi) = 1 - tanh^2 = 4 alpha omega with omega=(1+u)/2, alpha=(1-u)/2, u = tanh phi",
      sp.simplify(sp.sech(phi)**2 - 4 * ((1 + sp.tanh(phi)) / 2) * ((1 - sp.tanh(phi)) / 2)) == 0)
check("Maxwell (mu=1): r^2 n(r)^2 = sech^2(ln r) with n(r) = 2/(1+r^2), i.e. r n(r) = cos(theta) of the modem",
      sp.simplify((r**2 * (2 / (1 + r**2))**2 - sp.sech(sp.log(r))**2).rewrite(sp.exp)) == 0)

# 2b: explicit zero-energy solutions for mu = 1 and mu = 1/2
def zero_energy_u(m_mu, nr, l):
    kap = sp.Rational(2 * l + 1, 2) / m_mu
    tau = m_mu * sp.log(r)
    sech = 2 / (sp.exp(tau) + sp.exp(-tau))
    th = (sp.exp(tau) - sp.exp(-tau)) / (sp.exp(tau) + sp.exp(-tau))
    wv = sech**kap * sp.gegenbauer(nr, kap + sp.Rational(1, 2), th)
    s = nr + kap
    return sp.simplify(sp.sqrt(r) * wv), 4 * m_mu**2 * s * (s + 1), s

def check_radial(u, l, lamv, m_mu):
    f = 1 / (r**2 * (r**m_mu + r**(-m_mu))**2)
    res = -sp.diff(u, r, 2) + sp.Rational(l * (l + 1)) / r**2 * u - lamv * f * u
    return sp.simplify(res / u) == 0

P("\n(2b) zero-energy states w = sech^kappa(mu t) C^{kappa+1/2}_{n_r}(tanh mu t), kappa = (l+1/2)/mu, lambda = 4 mu^2 s(s+1)")
for m_mu, name in [(sp.Integer(1), "mu = 1 (Maxwell's fish-eye)"), (sp.Rational(1, 2), "mu = 1/2 (Demkov-Ostrovsky type)")]:
    ok = True
    rows = {}
    for nr in range(0, 4):
        for l in range(0, 4):
            u, lamv, s = zero_energy_u(m_mu, nr, l)
            ok &= check_radial(u, l, lamv, m_mu)
            rows.setdefault(lamv, []).append((nr, l))
    check(f"{name}: all 16 (n_r, l) with n_r, l <= 3 solve the E = 0 radial equation exactly", ok)
    for lamv in sorted(rows)[:6]:
        lst = rows[lamv]
        P(f"     lambda = {lamv}: (n_r,l) {lst}  -> hydrogen n = n_r+l+1: {sorted(set(a + b + 1 for a, b in lst))},"
          f" n+l: {sorted(set(a + 2 * b + 1 for a, b in lst))}")
P("  mu = 1/2 potential: U = -lambda/(r^2 (r^(1/2)+r^(-1/2))^2) = -lambda/(r (1+r)^2):",
  sp.simplify(1 / (r**2 * (sp.sqrt(r) + 1 / sp.sqrt(r))**2) - 1 / (r * (1 + r)**2)) == 0)
P("  mu = 1/2, s = n_r + 2l + 1 = n + l, lambda = (n+l)(n+l+1): degeneracy count (orbital states) by s:")
for s in range(1, 9):
    cnt = sum(2 * l + 1 for nr in range(10) for l in range(10) if nr + 2 * l + 1 == s)
    P(f"     s = n+l = {s}: lambda = {s*(s+1)}, states {cnt} = ceil(s/2)^2 = {ceil(s/2)**2}")
check("mu = 1/2 groups = ceil(k/2)^2", all(sum(2 * l + 1 for nr in range(10) for l in range(10) if nr + 2 * l + 1 == s)
                                          == ceil(s / 2) ** 2 for s in range(1, 9)))
check("mu = 1 groups = N^2 at lambda = 4N^2 - 1 (hydrogen's n, NOT n+l)",
      all(sum(2 * l + 1 for nr in range(10) for l in range(10) if nr + l + 1 == N) == N * N for N in range(1, 9)))

# 2c: conformal check, mu = 1 is the conformal Laplacian of S^3
P("\n(2c) mu = 1 is S^3 (stereographic), the same sphere as Fock's: Fock's momentum waves re-weighted solve it")
x1, x2, x3 = sp.symbols('x1 x2 x3', real=True)
X = [x1, x2, x3]
rr2 = x1**2 + x2**2 + x3**2
Om3 = 2 / (1 + rr2)
xi4 = (1 - rr2) / (1 + rr2)
xiv = [2 * xx / (1 + rr2) for xx in X]
xs1, xs2, xs3, xs4 = sp.symbols('s1 s2 s3 s4')
fock_Y = {  # 4D harmonic polynomials (run 2197), coordinates (s1,s2,s3 ; s4) = (xi_vec ; xi_4)
    (1, 0): sp.Integer(1), (2, 0): xs4, (2, 1): xs3,
    (3, 0): 3 * xs4**2 - (xs1**2 + xs2**2 + xs3**2) + 0 * xs4, (3, 1): xs4 * xs3,
    (3, 2): 2 * xs3**2 - xs1**2 - xs2**2,
    (4, 3): xs3 * (2 * xs3**2 - 3 * xs1**2 - 3 * xs2**2),
}
def lap4(F):
    return sum(sp.diff(F, v, 2) for v in (xs1, xs2, xs3, xs4))
check("these Y are harmonic on R^4", all(sp.expand(lap4(F)) == 0 for F in fock_Y.values()))
ok = True
for (n, l), Y in fock_Y.items():
    Yp = Y.subs({xs1: xiv[0], xs2: xiv[1], xs3: xiv[2], xs4: xi4})
    phiF = Om3**2 * Yp                     # Fock: (p0^2+p^2)^(-2) Y(xi), p0 = 1, up to a constant
    ufe = Om3**sp.Rational(-3, 2) * phiF    # = Omega^(1/2) Y
    res = sum(sp.diff(ufe, v, 2) for v in X) + (n**2 - sp.Rational(1, 4)) * Om3**2 * ufe
    ok &= sp.simplify(res / ufe) == 0
check("u = Omega^(-3/2) phi_Fock solves Lap u + (n^2 - 1/4) Omega^2 u = 0 (Maxwell, lambda = 4n^2 - 1) for "
      "1s 2s 2p 3s 3p 3d 4f", ok)

# 2d: KS pull-back: mu = 1/2 in 3D at E = 0 is the 4D Maxwell fish-eye
P("\n(2d) the chronon's KS square r = |q|^2 turns mu = 1/2 (3D, E = 0) into Maxwell's fish-eye in 4D")
q0, q1, q2, q3 = sp.symbols('q0 q1 q2 q3', real=True)
Q = [q0, q1, q2, q3]
z1 = q0 + sp.I * q1
z2 = q2 + sp.I * q3
# x = q i conj(q): x_i = |z1|^2 - |z2|^2, x_j + i x_k = -2 i z1 z2 (run 2196)
xi_ = sp.expand(q0**2 + q1**2 - q2**2 - q3**2)
xjk = sp.expand(-2 * sp.I * z1 * z2)
xj_ = sp.expand(sp.re(xjk))
xk_ = sp.expand(sp.im(xjk))
q2n = q0**2 + q1**2 + q2**2 + q3**2
check("|x(q)| = |q|^2", sp.expand(xi_**2 + xj_**2 + xk_**2 - q2n**2) == 0)
solid = {0: lambda a, b, c: sp.Integer(1), 1: lambda a, b, c: c, 2: lambda a, b, c: a * b,
         3: lambda a, b, c: a * b * c}
def lap_q(F):
    return sum(sp.diff(F, v, 2) for v in Q)
ok = True
oks4 = True
for nr in range(0, 3):
    for l in range(0, 4):
        u, lamv, s = zero_energy_u(sp.Rational(1, 2), nr, l)
        Rr = sp.simplify(u / r**(l + 1))            # radial part u/r divided by r^l: rational in r
        Psi = Rr.subs(r, q2n) * solid[l](xi_, xj_, xk_)
        res = lap_q(Psi) + 4 * lamv / (1 + q2n)**2 * Psi
        ok &= sp.simplify(res / Psi) == 0
        # S^4: F = Omega^(-1) Psi with Omega = 2/(1+|q|^2) satisfies Lap_{S^4} F = -K(K+3) F, K = n_r + 2l
        Om = 2 / (1 + q2n)
        F = Psi / Om
        K = nr + 2 * l
        lapS4 = Om**-4 * sum(sp.diff(Om**2 * sp.diff(F, v), v) for v in Q)
        oks4 &= sp.simplify(lapS4 / F + K * (K + 3)) == 0
        assert lamv == (K + 1) * (K + 2)
check("Psi(q) = psi(x(q)) solves Lap_4 Psi + 4 lambda/(1+|q|^2)^2 Psi = 0 (4D Maxwell fish-eye) for n_r<=2, l<=3", ok)
check("Omega^-1 Psi is an S^4 harmonic of degree K = n_r + 2l = n + l - 1, eigenvalue -K(K+3); lambda = (K+1)(K+2)",
      oks4)
P("  fibre-neutral S^4 harmonics of degree K: l = 0..floor(K/2), count (floor(K/2)+1)^2 = ceil((K+1)/2)^2:")
for K in range(0, 8):
    tot5 = (K + 1) * (K + 2) * (2 * K + 3) // 6
    neutral = sum(2 * l + 1 for l in range(K // 2 + 1))
    P(f"     K = {K}: all S^4 harmonics {tot5}, fibre-neutral {neutral}")
# fibre-neutral count via point SO(4): degree K on S^4 = sum_{L=0..K} (L/2,L/2); Q = m_R = 0 needs L even
ok = all(sum(L + 1 for L in range(0, K + 1, 2)) == (K // 2 + 1) ** 2 for K in range(12))
check("count from (L/2,L/2), L = 0..K, Q = 0 slice (m_R = 0, L even, spin L/2 under SU(2)_L)", ok)

# 2e: the sphere: DO's S^4 point vs run 2197's C3 (quaternionic Hopf of a pair)
P("\n(2e) the sphere of mu = 1/2: inverse stereographic of y = q (R = 1): X5 = (|q|^2-1)/(|q|^2+1)")
y = sp.symbols('y', positive=True)
check("X5 = tanh(ln |q|) = tanh((1/2) ln r): the modem's u at varphi = ln|q| = (1/2) ln(r/R)",
      sp.simplify((sp.tanh(sp.log(y)) - (y**2 - 1) / (y**2 + 1)).rewrite(sp.exp)) == 0)
check("mu = 1: Maxwell's u = tanh(ln r) = (r^2-1)/(r^2+1) = -xi_4 (Fock's form with r in place of p0/p)",
      sp.simplify((sp.tanh(sp.log(r)) - (r**2 - 1) / (r**2 + 1)).rewrite(sp.exp)) == 0)

# 2f: threshold slopes within a group (P8)
P("\n(2f) threshold slopes dE/dlambda = -<f> at lambda = k(k+1), mu = 1/2, R = 1, units hbar^2/2m = 1")
xx = sp.symbols('x', positive=True)    # x = r/(1+r)
slopes = {}
for k in range(2, 10):
    row = []
    for l in range(0, (k - 1) // 2 + 1):
        nr = k - 1 - 2 * l
        kap = 2 * l + 1
        Cg = sp.gegenbauer(nr, kap + sp.Rational(1, 2), 2 * xx - 1)
        if l == 0:
            row.append((nr, l, None))
            continue
        norm = sp.integrate(sp.expand(xx**(2 * l + 2) * (1 - xx)**(2 * l - 2) * Cg**2), (xx, 0, 1))
        fu = sp.integrate(sp.expand(xx**(2 * l + 1) * (1 - xx)**(2 * l + 1) * Cg**2), (xx, 0, 1))
        row.append((nr, l, sp.nsimplify(-fu / norm)))
    slopes[k] = row
    P(f"  k = {k}: " + ";  ".join(f"{nr + l + 1}{LET[l]}: " + ("0 (s: u -> const, not normalisable)" if v is None
                                     else f"{v} = {float(v):.5f}") for nr, l, v in row))
ok = True
for k, row in slopes.items():
    vals = [v for _, _, v in row if v is not None]
    ok &= all(vals[i] > vals[i + 1] for i in range(len(vals) - 1))  # more negative with larger l
check("within each group |dE/dlambda| grows with l (high l binds fastest, s last: 'then by n')", ok)
# sanity of the x-substitution on one case: direct integral in r
u, lamv, s = zero_energy_u(sp.Rational(1, 2), 1, 1)
nr_ = sp.integrate(sp.simplify(u**2), (r, 0, sp.oo))
fr_ = sp.integrate(sp.simplify(u**2 / (r * (1 + r)**2)), (r, 0, sp.oo))
check("substitution x = r/(1+r) reproduces the direct r-integral for (n_r,l) = (1,1)",
      sp.simplify(-fr_ / nr_ - slopes[4][1][2]) == 0 if slopes[4][1][1] == 1 else False)

# ---------------------------------------------------------------- Part 3: the chronon pair
P("\n" + "=" * 78)
P("PART 3. n + l on the pair: l from j x j with c = 2j - l contractions; n_r = c")
P("=" * 78)
a1, a2, b1, b2 = sp.symbols('a1 a2 b1 b2')
def Jp(F):  # diagonal raising operator on two spinors (a from chi1's side, b from chi2's side)
    return a1 * sp.diff(F, a2) + b1 * sp.diff(F, b2)
def Jz2(F):  # 2 J_z on monomials
    return sp.expand(a1 * sp.diff(F, a1) - a2 * sp.diff(F, a2) + b1 * sp.diff(F, b1) - b2 * sp.diff(F, b2))
ok = True
for twoj in range(0, 7):
    for l in range(0, twoj + 1):
        c = twoj - l
        hw = (a1 * b2 - a2 * b1)**c * a1**l * b1**l   # c contractions, 2l free indices
        ok &= sp.expand(Jp(hw)) == 0 and sp.simplify(Jz2(hw) / hw - 2 * l) == 0
        ok &= sp.Poly(hw, a1, a2).total_degree() == twoj and sp.Poly(hw, b1, b2).total_degree() == twoj
check("[a,b]^c a1^l b1^l (c = 2j - l) is the highest weight of spin l in V_j x V_j, 2j = 0..6", ok)
P("  so on level n (2j = n - 1): n_r = n - 1 - l = c, the number of contracted pairs between chi1 and chi2")
P("  gradings in (free indices F = 2l, contracted pairs c):")
P("     hydrogen   n - 1     = l + c   = F/2 + c")
P("     oscillator N         = l + 2c  = F/2 + 2c")
P("     Madelung   n + l - 1 = 2l + c  = F   + c   (= the S^4 degree K of Part 2d)")
# Fock harmonic for (n,l,m=0): C^{l+1}_{n-1-l}(xi4) |xi|^{..} * solid_l ; check harmonic and xi4-degree = c
s1, s2, s3, s4 = xs1, xs2, xs3, xs4
ok = True
for n in range(1, 6):
    for l in range(n):
        c = n - 1 - l
        # homogeneous Gegenbauer: |s|^c C^{l+1}_c(s4/|s|) times zonal solid harmonic of degree l in (s1,s2,s3)
        rho2 = s1**2 + s2**2 + s3**2 + s4**2
        tt = sp.symbols('tt')
        Cg = sp.Poly(sp.gegenbauer(c, l + 1, tt), tt)
        G = sum(coef * s4**e[0] * rho2**((c - e[0]) // 2) for e, coef in zip(Cg.monoms(), Cg.coeffs()))
        r3 = sp.sqrt(s1**2 + s2**2 + s3**2)
        zon = sp.expand(sp.simplify(r3**l * sp.legendre(l, s3 / r3))) if l > 0 else sp.Integer(1)
        H = sp.expand(G * zon)
        ok &= sp.expand(lap4(H)) == 0 and sp.Poly(H, s4).degree() == c
check("Fock's (n,l) harmonic C^{l+1}_{n-1-l}(xi4)*solid_l is harmonic on R^4 with xi_4-degree exactly c = n-1-l, n<=5",
      ok)

with open(__file__.replace("run.py", "out.txt"), "w") as fh:
    fh.write("\n".join(out) + "\n")

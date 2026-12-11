"""Run 2196: the chronon's square as the Kustaanheimo-Stiefel (Hopf) map; Coulomb as a 4D oscillator;
oscillator closures against Kepler shells; the conformal ladder so(4,2) = su(2,2) in E8 and at E12.
Exact algebra only (sympy, integers). Writes to stdout (redirect to out.txt)."""
import itertools
from math import comb
import sympy as sp

def hdr(s):
    print("\n" + "=" * 8, s)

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

a, b, c, d, phi = sp.symbols('a b c d phi', real=True)
q = (a, b, c, d)                     # q = z1 + z2 j, z1 = a + b i, z2 = c + d i  (z2 j = c j + d k)
z1, z2 = a + sp.I*b, c + sp.I*d
I_ = (0, 1, 0, 0)
N2 = a**2 + b**2 + c**2 + d**2

hdr("PART A: the square of a chronon, (|q|^2; q i conj q), against the Hopf / KS map")
X = [sp.expand(t) for t in qmul(qmul(q, I_), qconj(q))]
print("q i conj q =", X)
assert X[0] == 0
x1, x2, x3 = X[1], X[2], X[3]        # components along i, j, k
print("  i-part  =", x1, " = |z1|^2 - |z2|^2 :", sp.expand(x1 - (z1*sp.conjugate(z1) - z2*sp.conjugate(z2))) == 0)
w = sp.expand(x2 + sp.I*x3)
print("  j-part + i k-part =", w, "; equals -2 i z1 z2 :", sp.expand(w - (-2*sp.I*z1*z2)) == 0)
print("  null: |x|^2 - |q|^4 =", sp.expand(x1**2 + x2**2 + x3**2 - N2**2))
# phase: q -> q e^{i phi}
e = (sp.cos(phi), sp.sin(phi), 0, 0)
qp = qmul(q, e)
Xp = [sp.simplify(sp.expand(t)) for t in qmul(qmul(qp, I_), qconj(qp))]
print("  phase-blind: q e^{i phi} i conj(q e^{i phi}) - q i conj q =",
      [sp.simplify(sp.expand_trig(Xp[k] - X[k])) for k in range(4)])
# Hopf with spinor psi = (z1, conj z2): psi^dag sigma psi
p1, p2 = z1, sp.conjugate(z2)
hx = sp.expand(2*sp.re(sp.conjugate(p1)*p2))
hy = sp.expand(2*sp.im(sp.conjugate(p1)*p2))
hz = sp.expand(p1*sp.conjugate(p1) - p2*sp.conjugate(p2))
print("  Hopf(psi = (z1, conj z2)) = (sx, sy, sz) =", (hx, hy, hz))
# orientation: x (i,j,k) against (hz, ?, ?)
print("  x_i = sz :", sp.expand(x1 - hz) == 0,
      "; x_j = -sy :", sp.expand(x2 + hy) == 0, "; x_k = -sx :", sp.expand(x3 + hx) == 0)
# with psi = (z1, z2) (CRY-1349's outer-product table) the transverse part is z1 conj z2, which turns by e^{2 i phi}
p1b, p2b = z1*sp.exp(sp.I*phi), z2*sp.exp(-sp.I*phi)   # CRY-844: z1 -> z1 e^{i phi}, z2 -> z2 e^{-i phi}
print("  under the phase: z1 conj z2 ->", sp.simplify(p1b*sp.conjugate(p2b)/(z1*sp.conjugate(z2))),
      " ; z1 z2 ->", sp.simplify(p1b*p2b/(z1*z2)))
# Hinge and the modem's u
omega, alpha = z1*sp.conjugate(z1), z2*sp.conjugate(z2)
print("  omega = (t + x_i)/2 :", sp.expand(omega - (N2 + x1)/2) == 0,
      " alpha = (t - x_i)/2 :", sp.expand(alpha - (N2 - x1)/2) == 0)
print("  u = omega - alpha = x_i / t (unit q): sin(latitude) of the Hopf image;",
      " cos(latitude)^2 = (x_j^2 + x_k^2)/t^2 = 4 alpha omega :",
      sp.expand((x2**2 + x3**2) - 4*omega*alpha) == 0)
# left turnings rotate x, right i is the fibre, right j, k move x
for name, r in (("right j", (0, 0, 1, 0)), ("right k", (0, 0, 0, 1))):
    qr = qmul(q, (sp.cos(phi), 0, sp.sin(phi), 0) if name == "right j" else (sp.cos(phi), 0, 0, sp.sin(phi)))
    Xr = [sp.expand(t) for t in qmul(qmul(qr, I_), qconj(qr))]
    print(f"  {name} turn by phi changes x:", any(sp.simplify(Xr[k] - X[k]) != 0 for k in range(4)))
aa = sp.symbols('l0:4', real=True)
ql = qmul(aa, q)
Xl = [sp.expand(t) for t in qmul(qmul(ql, I_), qconj(ql))]
print("  left turn: |x'|^2 = |a|^4 |x|^2 :",
      sp.expand(sum(t**2 for t in Xl) - (sum(t**2 for t in aa))**2 * sum(t**2 for t in X)) == 0,
      "(a rotation of x times |a|^2)")

hdr("PART B1: the KS Laplacian identity")
Q4 = [a, b, c, d]
grads = [[sp.diff(xx, v) for v in Q4] for xx in (x1, x2, x3)]
G = sp.Matrix(3, 3, lambda i, j: sp.expand(sum(grads[i][k]*grads[j][k] for k in range(4))))
print("  grad x_i . grad x_j =", G.applyfunc(lambda t: sp.factor(t)).tolist())
print("  = 4 |q|^2 delta_ij :", sp.simplify(G - 4*N2*sp.eye(3)) == sp.zeros(3, 3))
print("  Lap_4 x_i =", [sp.expand(sum(sp.diff(xx, v, 2) for v in Q4)) for xx in (x1, x2, x3)])
print("  => Lap_4 f(x(q)) = 4 |q|^2 (Lap_3 f)(x(q)) for every f (chain rule; proven by hand from the two lines)")
# phase generator: d/dphi of q e^{i phi} at 0 is q i
gen = qmul(q, I_)
print("  fibre generator q i =", gen, "; annihilates every f(x(q)):",
      all(sp.expand(sum(gen[k]*sp.diff(xx, Q4[k]) for k in range(4))) == 0 for xx in (x1, x2, x3)))

hdr("PART B2/B6: hydrogen states as 4D oscillator states (m = k = hbar = 1, a_B = 1)")
R = N2
def lap4(F):
    return sum(sp.diff(F, v, 2) for v in Q4)
def lap3_check(fx, E):
    X1, X2, X3 = sp.symbols('X1 X2 X3', real=True)
    r = sp.sqrt(X1**2 + X2**2 + X3**2)
    f = fx(X1, X2, X3, r)
    res = -sp.Rational(1, 2)*sum(sp.diff(f, v, 2) for v in (X1, X2, X3)) - f/r - E*f
    return sp.simplify(res) == 0
tests = {
    "1s": (1, lambda X1, X2, X3, r: sp.exp(-r)),
    "2s": (2, lambda X1, X2, X3, r: (1 - r/2)*sp.exp(-r/2)),
    "2p_x": (2, lambda X1, X2, X3, r: X1*sp.exp(-r/2)),
    "3s": (3, lambda X1, X2, X3, r: (27 - 18*r + 2*r**2)*sp.exp(-r/3)),
    "3p_y": (3, lambda X1, X2, X3, r: X2*(6 - r)*sp.exp(-r/3)),
    "3d_xy": (3, lambda X1, X2, X3, r: X1*X2*sp.exp(-r/3)),
    "4f_xyz": (4, lambda X1, X2, X3, r: X1*X2*X3*sp.exp(-r/4)),
}
for name, (n, fx) in tests.items():
    E = -sp.Rational(1, 2*n*n)
    ok3 = lap3_check(fx, E)
    F = fx(x1, x2, x3, R)
    W2 = -8*E                       # (1/2) m W^2 = -4E
    W = sp.sqrt(W2)
    res = sp.simplify(-sp.Rational(1, 2)*lap4(F) + sp.Rational(1, 2)*W2*R*F - 4*F)
    Nq = sp.simplify(4/W - 2)       # W (N + 2) = 4k
    print(f"  {name}: hydrogen eq. (E = -1/{2*n*n}) {ok3}; 4D oscillator eq. with W^2 = -8E = {W2}, eigenvalue 4k: "
          f"{res == 0}; shell N = 4k/W - 2 = {Nq} (2(n-1) = {2*(n-1)})")
En, k_, m_, Nn = sp.symbols('E k m N', real=True)
Wsol = 4*k_/(Nn + 2)
Esol = sp.solve(sp.Eq(-8*En/m_, Wsol**2), En)[0]
print("  energy map: W (N+2) = 4k, W^2 = -8E/m  =>  E =", Esol, "; at N = 2(n-1):",
      sp.simplify(Esol.subs(Nn, 2*sp.Symbol('n') - 2)))

hdr("PART B3/B4/B5: counting the 4D shells")
print("  N | C(N+3,3) | Q=0 states (N_a = N_b) | n^2 | point-SO(4) content | m_R=0 slice as SU(2)_L spins")
for N in range(0, 11):
    tot = comb(N + 3, 3)
    q0 = sum(1 for na1 in range(N+1) for na2 in range(N+1-na1) for nb1 in range(N+1-na1-na2)
             if na1 + na2 == N - na1 - na2 and True for nb2 in [N - na1 - na2 - nb1])
    # Q=0 count: N_a = N_b = N/2: (N/2+1)^2
    q0 = (N//2 + 1)**2 if N % 2 == 0 else 0
    # character of Sym^N of (1/2,1/2): weights (+-1/2, +-1/2) as doubled integers
    wts = [(1, 1), (1, -1), (-1, 1), (-1, -1)]
    from collections import Counter
    ch = Counter()
    for comb_ in itertools.combinations_with_replacement(range(4), N):
        ch[(sum(wts[i][0] for i in comb_), sum(wts[i][1] for i in comb_))] += 1
    content = []
    chc = Counter(ch)
    while sum(chc.values()):
        top = max(k for k, v in chc.items() if v > 0)
        mult = chc[top]
        jl, jr = top
        content.append((sp.Rational(jl, 2), sp.Rational(jr, 2), mult))
        for ml in range(-jl, jl + 1, 2):
            for mr in range(-jr, jr + 1, 2):
                chc[(ml, mr)] -= mult
        chc = Counter({k: v for k, v in chc.items() if v})
    mR0 = [str(jl) for jl, jr, mlt in content if jr.q == 1 or (2*jr) % 2 == 0] if N % 2 == 0 else []
    slice0 = sum(v for (ml, mr), v in ch.items() if mr == 0)
    print(f"  {N:2d} | {tot:4d} | {slice0:3d} | {q0:3d} | {[(str(x), str(y), m) for x, y, m in content]} | "
          f"l = {[str(x) for x, y, m in content if (2*y) % 2 == 0] if N % 2 == 0 else '-'}")
    assert slice0 == q0
print("  CRY-1986's 248 under the four's so(4), m_R = 0 slice: (1,0): 3, (0,1): 1, 12 (1/2,1/2): 0, 32 (1/2,0): 64,"
      " 32 (0,1/2): 0, 66 (0,0): 66; of these only (j,j) are functions on R^4: 66 states, all N = 0 (n = 1).")

hdr("PART C: oscillator closures and Kepler shells")
osc = [(N + 1)*(N + 2) for N in range(10)]          # with spin
cum = list(itertools.accumulate(osc))
print("  3D oscillator shells (spin 2):", osc)
print("  cumulative:", cum)
print("  2 C(N+3,3):", [2*comb(N + 3, 3) for N in range(10)], " equal:", cum == [2*comb(N + 3, 3) for N in range(10)])
par = [2*sum((k + 1)**2 for k in range(N, -1, -2)) for N in range(10)]
print("  2 (n^2 + (n-2)^2 + ...), n = N+1:", par, " equal:", par == cum)
hyd = list(itertools.accumulate(2*n*n for n in range(1, 60)))
print("  hydrogen cumulative 2 sum n^2:", hyd[:8])
oscset = set(2*comb(N + 3, 3) for N in range(0, 60))
inter = sorted(oscset.intersection(h for h in hyd if h <= 10**4))
print("  common values of the two sequences up to 10^4:", inter)
print("  4D shell N=2(n-1) holds n^2 hydrogen states out of C(2n+1,3):",
      [(n, n*n, comb(2*n + 1, 3)) for n in range(1, 7)])
print("  nuclear (2, 8, 20, 28, 50, 82, 126) vs oscillator (2, 8, 20, 40, 70, 112, 168): the spin-orbit series"
      " departs from 28 on (textbook, from memory)")

hdr("PART D1: the 16 oscillator bilinears as sp(8,R); real form")
# modes 0,1 = a1,a2 ; 2,3 = b1,b2. Vector v = (c_0..c_3, c_0^dag..c_3^dag)
# [c_i, c_j^dag] = delta_ij. Omega_pr = [v_p, v_r].
Om = sp.zeros(8, 8)
for i in range(4):
    Om[i, 4 + i] = 1
    Om[4 + i, i] = -1
def ad_of(pairs):
    """pairs: list of (coef, p, r) meaning coef * v_p v_r. Returns 8x8 matrix A with [X, v_s] = sum_t A[t, s] v_t."""
    A = sp.zeros(8, 8)
    for coef, p, r in pairs:
        # [v_p v_r, v_s] = v_p [v_r, v_s] + [v_p, v_s] v_r
        for s in range(8):
            A[p, s] += coef*Om[r, s]
            A[r, s] += coef*Om[p, s]
    return A
A_, B_ = [0, 1], [2, 3]
dag = lambda i: 4 + i
herm = []   # Hermitian operators, as lists of (coef, p, r)
names = []
for i in range(2):
    for j in range(2):
        # a_i^dag a_j + h.c. and i(a_i^dag a_j - h.c.)
        for (X_, Y_, lab) in ((A_, A_, "aa"), (B_, B_, "bb")):
            pi, pj = X_[i], Y_[j]
            if i <= j:
                herm.append([(1, dag(pi), pj), (1, dag(pj), pi)]); names.append(f"{lab}{i}{j}+")
                if i < j:
                    herm.append([(sp.I, dag(pi), pj), (-sp.I, dag(pj), pi)]); names.append(f"{lab}{i}{j}-")
        pi, pj = A_[i], B_[j]
        herm.append([(1, dag(pi), dag(pj)), (1, pi, pj)]); names.append(f"ab{i}{j}+")
        herm.append([(sp.I, dag(pi), dag(pj)), (-sp.I, pi, pj)]); names.append(f"ab{i}{j}-")
gens = [sp.I*ad_of(h) for h in herm]          # real Lie algebra: i * Hermitian
print("  number of generators:", len(gens), names)
def vec(Mx):
    return sp.Matrix([Mx[i, j] for i in range(8) for j in range(8)])
basis = sp.Matrix.hstack(*[vec(g) for g in gens])
print("  rank of the 16 (over C):", basis.rank())
# closure
def coords(Mx):
    sol = sp.Matrix(basis).solve_least_squares(vec(Mx)) if False else None
    return None
Bm = basis
BtB = (Bm.H*Bm)
def in_span(Mx):
    v = vec(Mx)
    cc = BtB.LUsolve(Bm.H*v)
    return sp.simplify(Bm*cc - v) == sp.zeros(64, 1), cc
closed = True
for g1, g2 in itertools.combinations(gens, 2):
    ok, _ = in_span(g1*g2 - g2*g1)
    closed &= ok
print("  closes under commutators:", closed)
# Q = N_a - N_b as a generator
Qop = sp.I*ad_of([(1, dag(0), 0), (1, dag(1), 1), (-1, dag(2), 2), (-1, dag(3), 3)])
print("  Q central:", all(sp.simplify(Qop*g - g*Qop) == sp.zeros(8, 8) for g in gens))
# derived algebra
comms = [g1*g2 - g2*g1 for g1, g2 in itertools.combinations(gens, 2)]
Dm = sp.Matrix.hstack(*[vec(x) for x in comms])
print("  dimension of the derived algebra [g, g]:", Dm.rank())
# trace form on g, then restricted to [g,g]
nG = len(gens)
TF = sp.Matrix(nG, nG, lambda i, j: sp.simplify((gens[i]*gens[j]).trace()))
print("  trace form real:", all(sp.im(t) == 0 for t in TF))
ev = TF.eigenvals()
pos = sum(m for v, m in ev.items() if v > 0); neg = sum(m for v, m in ev.items() if v < 0)
zer = sum(m for v, m in ev.items() if v == 0)
print(f"  trace form on the 16: {pos} positive (noncompact), {neg} negative (compact), {zer} zero; eigenvalues {ev}")
print("  Q's direction is in the 16; removing the centre (one compact direction) leaves compact 7, noncompact 8"
      " if the line above reads 8 / 8 -> so(4,2) = su(2,2)")

hdr("PART D2: the ladder on Q = 0 Fock states")
for n in range(1, 6):
    Na = n - 1
    states = [(i, Na - i, j, Na - j) for i in range(Na + 1) for j in range(Na + 1)]
    # weights under SU(2)_a x SU(2)_b: m_a = (n_a1 - n_a2)/2, m_b = (n_b1 - n_b2)/2
    wa = sorted(set((s[0] - s[1]) for s in states))
    print(f"  n = {n}: {len(states)} states (n^2 = {n*n}), 2 m_a range {wa[0]}..{wa[-1]} -> (j, j) with j = {sp.Rational(n-1, 2)};"
          f" raisers a_i^dag b_j^dag reach all {len(states)} from the vacuum: monomials a^alpha b^beta, |alpha| = |beta| = {Na}")
print("  raisers a_i^dag b_j^dag: 2 m_a = +-1, 2 m_b = +-1 -> (1/2, 1/2) of hydrogen's SO(4); Q-charge 0; N -> N + 2")

hdr("PART D3/D4: so(4) + a conjugate pair of copies + H_b inside E8 (so(16) coordinates)")
from fractions import Fraction as Fr
roots = []
for i, j in itertools.combinations(range(8), 2):
    for si in (1, -1):
        for sj in (1, -1):
            r = [0]*8; r[i] = si; r[j] = sj; roots.append(tuple(Fr(x) for x in r))
for signs in itertools.product((1, -1), repeat=8):
    if signs.count(-1) % 2 == 0:
        roots.append(tuple(Fr(s, 2) for s in signs))
assert len(roots) == 240
rootset = set(roots)
ip = lambda x, y: sum(p*r for p, r in zip(x, y))
for bb in (2, 5):
    S = [r for r in roots if all(r[k] == 0 for k in range(8) if k not in (0, 1, bb))]
    so4 = [r for r in S if r[bb] == 0]
    Vp = [r for r in S if r[bb] == 1]
    Vm = [r for r in S if r[bb] == -1]
    clos = all((tuple(x + y for x, y in zip(r1, r2)) in set(S)) or (tuple(x + y for x, y in zip(r1, r2)) not in rootset)
               for r1 in S for r2 in S if any(x + y for x, y in zip(r1, r2)))
    # simple roots of D3 = A3 and their Cartan matrix
    simple = [tuple(Fr(x) for x in v) for v in ([1, -1] + [0]*6, [0]*8, [0]*8)]
    s1 = [0]*8; s1[0] = 1; s1[1] = -1
    s2 = [0]*8; s2[1] = 1; s2[bb] = -1
    s3 = [0]*8; s3[1] = 1; s3[bb] = 1
    simp = [tuple(Fr(x) for x in s) for s in (s1, s2, s3)]
    cart = [[int(2*ip(x, y)/ip(y, y)) for y in simp] for x in simp]
    print(f"  b = {bb}: roots in span(e0, e1, e{bb}): {len(S)} (so(4): {len(so4)}, V_(b,+): {len(Vp)}, V_(b,-): {len(Vm)});"
          f" closed in E8: {clos}; dim = {len(S)} + 3 Cartan = {len(S) + 3}; Cartan matrix {cart} (D3 = A3 = sl(4))")
    # involution theta = (-1)^<alpha, v>, v = e_b + e_c
    cc = 3 if bb != 3 else 4
    v = [Fr(0)]*8; v[bb] = Fr(1); v[cc] = Fr(1)
    even = [r for r in roots if ip(r, v) % 2 == 0]
    assert all(ip(r, v).denominator == 1 for r in roots)
    fixed = 8 + len(even)
    Seven = [r for r in S if ip(r, v) % 2 == 0]
    print(f"    theta = exp(i pi ad h_v), v = e{bb} + e{cc} (a root): fixed dim in E8 = {fixed} (e7 + su(2) = 136?),"
          f" on the D3: compact {3 + len(Seven)}, noncompact {len(S) - len(Seven)}"
          f" -> so(p,q) with p(p-1)/2 + q(q-1)/2 = {3 + len(Seven)}")
for p_ in range(0, 7):
    print(f"    so({6-p_},{p_}) compact dim {comb(6-p_, 2) + comb(p_, 2)}", end=";")
print()
print("  six such D3 (b = 2..7); the 12 copies of CRY-1986 are the 6 conjugate pairs; so(4,2) under so(4)+so(2):"
      " (1,0)+(0,1)+(0,0) + (1/2,1/2)_{+1} + (1/2,1/2)_{-1}: the two copies are the ladder (raise / lower).")

hdr("PART D5: the complement of E8 in E_n, n = 10..14")
def En_gram(n):
    # T(2,3,n-3): centre 0; arm1: node 1; arm2: nodes 2,3; long arm: nodes 4..n-1
    G_ = sp.zeros(n, n)
    for i in range(n):
        G_[i, i] = 2
    edges = [(0, 1), (0, 2), (2, 3), (0, 4)] + [(k, k + 1) for k in range(4, n - 1)]
    for i, j in edges:
        G_[i, j] = G_[j, i] = -1
    return G_
for n in range(10, 15):
    G_ = En_gram(n)
    e8 = list(range(8))
    G8 = G_.extract(e8, e8)
    assert G8.det() == 1
    Mb = []
    for k in range(8, n):
        ek = sp.zeros(n, 1); ek[k] = 1
        coef = G8.inv() * G_.extract(e8, [k])
        vk = ek.copy()
        for t, cf in zip(e8, coef):
            vk[t] -= cf
        assert all(x.q == 1 for x in vk)
        Mb.append(vk)
    M = sp.Matrix(len(Mb), len(Mb), lambda i, j: (Mb[i].T*G_*Mb[j])[0])
    evs = [complex(x).real for x in M.evalf().eigenvals(multiple=True)] if False else None
    npos = sum(1 for x in sp.Matrix(M).evalf().eigenvals(multiple=True) if sp.re(x) > 0)
    print(f"  E{n}: det(E_n) = {G_.det()}; complement M rank {len(Mb)}, Gram {M.tolist()}, det {M.det()},"
          f" signature ({npos},{len(Mb) - npos})")
    if n >= 11:
        # find U: a null vector x and y with x.y = 1 ; then the complement of U
        Mi = [[int(M[i, j]) for j in range(len(Mb))] for i in range(len(Mb))]
        def bil(u, v):
            return sum(u[i]*Mi[i][j]*v[j] for i in range(len(u)) for j in range(len(v)))
        rng = range(-2, 3)
        vecs = [v for v in itertools.product(rng, repeat=len(Mb)) if any(v)]
        nulls = [v for v in vecs if bil(v, v) == 0]
        found = None
        for xv in nulls:
            for yv in nulls:
                if bil(xv, yv) == 1:
                    found = (sp.Matrix(xv), sp.Matrix(yv)); break
            if found:
                break
        xm, ym = found
        Ubas = sp.Matrix.hstack(xm, ym)
        # orthogonal complement of U inside M (rational), then an integral basis by projection
        rest = []
        for k in range(len(Mb)):
            ek = sp.zeros(len(Mb), 1); ek[k] = 1
            GU = Ubas.T*M*Ubas
            pr = Ubas*GU.inv()*(Ubas.T*M*ek)
            rest.append(ek - pr)
        R_ = sp.Matrix.hstack(*rest)
        # pick independent columns
        cols = []
        for k in range(R_.shape[1]):
            trial = sp.Matrix.hstack(*(cols + [R_[:, k]]))
            if trial.rank() > len(cols):
                cols.append(R_[:, k])
        Gr = sp.Matrix(len(cols), len(cols), lambda i, j: (cols[i].T*M*cols[j])[0])
        print(f"    U found: x = {list(xm)}, y = {list(ym)}; complement of U: Gram {Gr.tolist()},"
              f" det {Gr.det()} (A_{n-10} has det {n-9})")
print("  signature of E_n's complement of E8 is (n-9, 1): one negative direction at every storey; (4,2) never.")

hdr("PART D6: the commutant of the D3 and an involution that keeps it compact")
S = [r for r in roots if all(r[k] == 0 for k in range(3, 8))]
D5 = [r for r in roots if all(r[k] == 0 for k in range(0, 3))]
mixed = [r for r in roots if r not in S and r not in D5 and all(x.denominator == 1 for x in r)]
spin = [r for r in roots if any(x.denominator == 2 for x in r)]
print(f"  roots: D3 {len(S)}, commutant D5 {len(D5)} (so(10), dim {len(D5)+5}), mixed integer {len(mixed)} (= (6,10) = 60),"
      f" spinor {len(spin)} (= (4,16) + (4bar,16bar) = 128); 15 + 45 + 60 + 128 = {15 + len(D5) + 5 + len(mixed) + len(spin)}")
for h in ([0, 0, 1, 1, 0, 0, 0, 0], [0, 0, 1, 1, 1, 1, 1, 1]):
    hv = [Fr(x) for x in h]
    assert all(ip(r, hv).denominator == 1 for r in roots)
    ev_ = [r for r in roots if ip(r, hv) % 2 == 0]
    cD3 = 3 + sum(1 for r in S if ip(r, hv) % 2 == 0)
    cD5 = 5 + sum(1 for r in D5 if ip(r, hv) % 2 == 0)
    fixed = 8 + len(ev_)
    form = {248: "compact E8", 136: "E8(-24): e7 + su(2)", 120: "E8(8): so(16)"}.get(fixed, "?")
    print(f"  h = {h}: fixed dim {fixed} -> {form}; D3 compact part {cD3} (7 -> so(4,2)); D5 compact part {cD5}"
          f" (45 -> so(10) compact, 29 -> so(8,2), 36 -> so(9,1))")

"""Run 2202: two states per orbital state as two chronons meeting (exact, sympy).

Chronon chi = a + b i + c j + d k  <->  U(chi) = [[z1, -conj z2], [z2, conj z1]], z1 = a + i b, z2 = c - i d (k = i j).
Spinor = first column (z1, z2). Left multiplication = spin frame turn; right = second factor.
Event of two: E(a, b) = ((a + b)/sqrt2, (a - b)/sqrt2).
"""
import itertools
import sympy as sp
from sympy import I, sqrt, Rational, simplify, expand, Matrix, symbols, conjugate, re, im

out = []


def say(*a):
    s = " ".join(str(x) for x in a)
    print(s)
    out.append(s)


def ok(name, cond):
    say(("PASS " if cond else "FAIL ") + name)
    return cond


# ---------- quaternions as SU(2)-type matrices (real parameters, so conj is safe) ----------
def Q(a, b, c, d):  # a + b i + c j + d k, with k = i j as matrices
    z1 = a + I * b
    z2 = c - I * d
    return Matrix([[z1, -conjugate(z2)], [z2, conjugate(z1)]])


def qparts(M):  # back to (a, b, c, d)
    z1 = M[0, 0]
    z2 = M[1, 0]
    return [sp.simplify(re(z1)), sp.simplify(im(z1)), sp.simplify(re(z2)), sp.simplify(-im(z2))]


def qconj(M):
    return M.H


def rdot(M, N):  # real 4-dim inner product <M, N> = Re tr(M N^dag)/2
    return sp.simplify(re(sp.expand((M * N.H).trace())) / 2)


one = sp.eye(2)
qi, qj, qk = Q(0, 1, 0, 0), Q(0, 0, 1, 0), Q(0, 0, 0, 1)

a1, b1, c1, d1, a2, b2, c2, d2 = symbols("a1 b1 c1 d1 a2 b2 c2 d2", real=True)
n1, n2, n3, t, phi = symbols("n1 n2 n3 t phi", real=True)
chi1 = Q(a1, b1, c1, d1)
chi2g = Q(a2, b2, c2, d2)
norm1 = a1**2 + b1**2 + c1**2 + d1**2
nrm = n1**2 + n2**2 + n3**2


def unit_sub(expr):
    """impose |chi1| = 1 and |n| = 1 by substituting a1^2 and n1^2 (polynomial identities)."""
    e = sp.expand(expr)
    e = e.subs(a1**2, 1 - b1**2 - c1**2 - d1**2).subs(n1**2, 1 - n2**2 - n3**2)
    return sp.simplify(sp.expand(e))


def mat_zero(M, sub=unit_sub):
    return all(sub(x) == 0 for x in M)


say("=" * 78)
say("Run 2202: two chronons in one orbital state; the event of two; the 2 pi sign")
say("=" * 78)

# ---------- checks of the quaternion encoding ----------
ok("i^2 = j^2 = k^2 = ijk = -1", qi * qi == -one and qj * qj == -one and qk * qk == -one and qi * qj * qk == -one)

# =====================================================================================
say("\n(1) SUM AND DIFFERENCE CHANNELS")
# =====================================================================================
# P1: event of two on a = psi (x) phi, b = SWAP a
p = symbols("p0:3")
q = symbols("q0:3")
psi = Matrix(p)
ph = Matrix(q)
A = psi * ph.T  # psi (x) phi as a 3x3 table
B = A.T         # SWAP
S = (A + B) / sqrt(2)
D = (A - B) / sqrt(2)
ok("P1 sum channel is symmetric, difference antisymmetric", sp.expand(S.T - S) == sp.zeros(3, 3) and sp.expand(D.T + D) == sp.zeros(3, 3))
# D = 0 iff parallel: the 2x2 minors of [psi phi] are exactly the entries of D (times sqrt2)
minors = [p[i] * q[j] - p[j] * q[i] for i in range(3) for j in range(3)]
ok("P1 entries of sqrt2 D are the 2x2 minors of [psi phi] (zero iff parallel)",
   all(sp.expand(sqrt(2) * D[i, j] - (p[i] * q[j] - p[j] * q[i])) == 0 for i in range(3) for j in range(3)))
Dgen = D.subs({p[0]: 1, p[1]: 2, p[2]: 3, q[0]: 0, q[1]: 1, q[2]: 5})
say("   rank of D for a non-parallel pair:", Dgen.rank(), " (antisymmetric: rank is 0 or 2)")
ok("P1 like states (phi = psi): difference channel empty", ((psi * psi.T - psi * psi.T) / sqrt(2)) == sp.zeros(3, 3))

# P2: one orbital o, two chronon spinors; the difference channel and the Hopf angle
z1, z2, w1, w2 = (a1 + I * b1), (c1 - I * d1), (a2 + I * b2), (c2 - I * d2)
s1 = Matrix([z1, z2])
s2 = Matrix([w1, w2])
detS = z1 * w2 - z2 * w1
inner = conjugate(z1) * w1 + conjugate(z2) * w2
lag = sp.expand(detS * conjugate(detS) + inner * conjugate(inner)
                - (z1 * conjugate(z1) + z2 * conjugate(z2)) * (w1 * conjugate(w1) + w2 * conjugate(w2)))
ok("P2 Lagrange: |det[s1 s2]|^2 + |<s1,s2>|^2 = |s1|^2 |s2|^2", sp.simplify(lag) == 0)


def hopf(M):  # h(chi) = chi i conj(chi), as a real 3-vector
    H = M * qi * M.H
    pr = qparts(H)
    return Matrix(pr[1:]), pr[0]


h1, h1re = hopf(chi1)
h2, h2re = hopf(chi2g)
ok("P2 Hopf image is pure", sp.simplify(h1re) == 0)
# |<s1,s2>|^2 = (|s1|^2|s2|^2 + h1.h2)/2  (for unit chronons: (1 + cos Theta)/2)
norm2 = a2**2 + b2**2 + c2**2 + d2**2
hopf_id = sp.expand(inner * conjugate(inner) - (norm1 * norm2 + h1.dot(h2)) / 2)
ok("P2 |<s1,s2>|^2 = (1 + h1.h2)/2, so |Diff|^2 = 1 - |<s1,s2>|^2 = sin^2(Theta/2)", sp.simplify(hopf_id) == 0)
# the two-chronon difference state in one orbital: sum over spin of det * singlet
e = [Matrix([1, 0]), Matrix([0, 1])]
kron = lambda u, v: Matrix([u[i] * v[j] for i in range(len(u)) for j in range(len(v))])
singlet = (kron(e[0], e[1]) - kron(e[1], e[0])) / sqrt(2)
Dspin = (kron(s1, s2) - kron(s2, s1)) / sqrt(2)
ok("P2 spin difference channel = det[s1 s2] * singlet", sp.expand(Dspin - detS * singlet) == sp.zeros(4, 1))
# same spin (s2 = e^{i phi} s1) and opposite spin (chi2 = chi1 j, spinor eps conj s1)
same = sp.expand((s1 * sp.exp(I * phi)))
ok("P2 same spin (same Hopf point, any phase): det = 0, difference channel empty",
   sp.simplify(s1[0] * same[1] - s1[1] * same[0]) == 0)
opp = (chi1 * qj)[:, 0]
det_opp = sp.expand(s1[0] * opp[1] - s1[1] * opp[0])
say("   opposite spin chi2 = chi1 j: spinor", list(opp), " det =", sp.factor(det_opp))
ok("P2 opposite spin: |det| = |chi1|^2 (full: 1 for unit chronons)", sp.simplify(det_opp * conjugate(det_opp) - norm1**2) == 0)
hj, _ = hopf(chi1 * qj)
ok("P2 h(chi1 j) = -h(chi1): right j flips the spin axis", sp.simplify(hj + h1) == sp.zeros(3, 1))

# P3: occupation of one orbital and counts per subshell / level
say("\n   P3 occupation: dim of the space antisymmetric under every transposition (every pair in its difference channel)")


def antisym_dim(d, k):
    """exact: decompose (C^d)^(x)k into permutation orbits of basis tuples; on each orbit
    solve (P_ij + 1) v = 0 for all transpositions exactly."""
    total = 0
    for ms in itertools.combinations_with_replacement(range(d), k):
        orbit = sorted(set(itertools.permutations(ms)))
        idx = {o: n for n, o in enumerate(orbit)}
        rows = []
        for i, j in itertools.combinations(range(k), 2):
            for o in orbit:
                r = [0] * len(orbit)
                o2 = list(o)
                o2[i], o2[j] = o2[j], o2[i]
                r[idx[o]] += 1
                r[idx[tuple(o2)]] += 1
                rows.append(r)
        if not rows:
            total += len(orbit)
            continue
        M = Matrix(rows)
        total += len(orbit) - M.rank()
    return total


for d in (2, 4, 6):
    dims = [antisym_dim(d, k) for k in range(0, min(d + 2, 5) if d > 2 else d + 2)]
    say(f"   d = {d}: k = 0.. -> {dims};  C(d,k) = {[sp.binomial(d, k) for k in range(len(dims))]}")
ok("P3 one orbital, spin two-valued (d = 2): occupations 0,1,2 allowed, 3 forbidden",
   [antisym_dim(2, k) for k in range(4)] == [1, 2, 1, 0])
l, n = symbols("l n", integer=True, nonnegative=True)
level = sp.summation(2 * (2 * l + 1), (l, 0, n - 1))
ok("P3 sum_{l<n} 2(2l+1) = 2 n^2", sp.simplify(level - 2 * n**2) == 0)
say("   subshells 2(2l+1):", [2 * (2 * k + 1) for k in range(5)], " levels 2n^2:", [2 * k * k for k in range(1, 6)])

# =====================================================================================
say("\n(2) THE SIGN OF EXCHANGE AND THE 2 PI TURN")
# =====================================================================================
# P5: D^j(-chi) = (-1)^(2j) D^j(chi); D^j(U^dag) = D^j(U)^dag
x, y = symbols("x y")


def Dj(U, twoj):
    """spin j = twoj/2 matrix on the orthonormal basis sqrt(binom(2j, m)) x^(2j-m) y^m."""
    basis = [x**(twoj - m) * y**m for m in range(twoj + 1)]
    nb = [sqrt(sp.binomial(twoj, m)) for m in range(twoj + 1)]
    X = U[0, 0] * x + U[1, 0] * y
    Y = U[0, 1] * x + U[1, 1] * y
    M = sp.zeros(twoj + 1, twoj + 1)
    for c in range(twoj + 1):
        pol = sp.Poly(sp.expand(X**(twoj - c) * Y**c * nb[c]), x, y)
        for r in range(twoj + 1):
            M[r, c] = pol.coeff_monomial(basis[r]) / nb[r]
    return M


Uex = Q(Rational(1, 2), Rational(1, 2), Rational(1, 2), Rational(1, 2))  # a rational unit chronon
Vex = Q(Rational(3, 5), 0, Rational(4, 5), 0)
for twoj in (1, 2, 3, 4):
    Dm = Dj(-Uex, twoj)
    Dp = Dj(Uex, twoj)
    c1_ = sp.simplify(Dm - (-1)**twoj * Dp) == sp.zeros(twoj + 1, twoj + 1)
    c2_ = sp.simplify(Dj(Uex.H, twoj) - Dp.H) == sp.zeros(twoj + 1, twoj + 1)
    c3_ = sp.simplify(Dj(Uex * Vex, twoj) - Dp * Dj(Vex, twoj)) == sp.zeros(twoj + 1, twoj + 1)
    c4_ = sp.simplify(Dp * Dp.H) == sp.eye(twoj + 1)
    ok(f"P5 j = {twoj}/2: D(-chi) = (-1)^(2j) D(chi); D(chi^dag) = D(chi)^dag; homomorphism; unitary", c1_ and c2_ and c3_ and c4_)
hm, _ = hopf(-chi1)
hp, _ = hopf(chi1 * Q(sp.cos(phi), sp.sin(phi), 0, 0))
ok("P5 Hopf square: h(-chi) = h(chi) and h(chi e^{i phi}) = h(chi) (spin 1 sees no 2 pi turn)",
   sp.simplify(hm - h1) == sp.zeros(3, 1) and sp.simplify(sp.expand(hp - h1)) == sp.zeros(3, 1))

# P6: half turn n (pure unit), chi2 = -n chi1, so xi = chi1 conj(chi2) = n; common turn exp(-n pi/2) = -n
nq = Q(0, n1, n2, n3)
chi2 = -nq * chi1
xi = chi1 * qconj(chi2)
ok("P6 xi = chi1 conj(chi2) = n |chi1|^2 for chi2 = -n chi1", mat_zero(xi - nq * norm1, sub=lambda e: sp.simplify(sp.expand(e))))
ok("P6 n^2 = -1 for a pure unit n (a half turn squared is the 2 pi turn)", mat_zero(nq * nq + one))
ok("P6 <chi1, chi2> = 0 (the relative turn is a half turn)", unit_sub(rdot(chi1, chi2)) == 0)
U_half = sp.cos(sp.pi / 2) * one - sp.sin(sp.pi / 2) * nq  # exp(-n pi/2)
img1 = U_half * chi1
img2 = U_half * chi2
ok("P6 rigid half turn about xi carries chi1 -> chi2", mat_zero(img1 - chi2))
ok("P6 ... and chi2 -> -chi1 (chi1 turned through 2 pi)", mat_zero(img2 + chi1))
# general: if a half turn m carries chi1 onto chi2 then m = chi2 conj chi1 must be pure: Re = <chi1, chi2>
m_needed = chi2g * qconj(chi1)
ok("P6 Re(chi2 conj chi1) = <chi1, chi2>: a half turn carrying one onto the other exists iff <chi1,chi2> = 0",
   sp.simplify(qparts(m_needed)[0] - rdot(chi1, chi2g)) == 0)

# P7: label-plane rotation
L1 = sp.cos(t) * chi1 + sp.sin(t) * chi2
L2 = -sp.sin(t) * chi1 + sp.cos(t) * chi2
Et = sp.cos(t) * one - sp.sin(t) * nq
ok("P7 on O: label rotation = common turn exp(-n t) of both chronons",
   mat_zero(L1 - Et * chi1) and mat_zero(L2 - Et * chi2))
Lg = sp.cos(t) * chi1 + sp.sin(t) * chi2g
nL = sp.expand(rdot(Lg, Lg) - (sp.cos(t)**2 * norm1 + sp.sin(t)**2 * norm2 + 2 * sp.sin(t) * sp.cos(t) * rdot(chi1, chi2g)))
ok("P7 |cos t chi1 + sin t chi2|^2 = 1 + sin 2t <chi1,chi2>: unit throughout iff <chi1,chi2> = 0", sp.simplify(nL) == 0)

# P8: the event of two keeps unit chronons iff orthogonal
Sp_ = (chi1 + chi2g) / sqrt(2)
Dm_ = (chi1 - chi2g) / sqrt(2)
ok("P8 |(chi1 +- chi2)/sqrt2|^2 = (|chi1|^2+|chi2|^2)/2 +- <chi1,chi2>",
   sp.simplify(rdot(Sp_, Sp_) - (norm1 + norm2) / 2 - rdot(chi1, chi2g)) == 0 and
   sp.simplify(rdot(Dm_, Dm_) - (norm1 + norm2) / 2 + rdot(chi1, chi2g)) == 0)
ok("P8 on O the event gives exp(-n pi/4) chi1 and exp(+n pi/4) chi1 (two opposite quarter turns of chi1)",
   mat_zero((chi1 + chi2) / sqrt(2) - (sp.cos(sp.pi / 4) * one - sp.sin(sp.pi / 4) * nq) * chi1) and
   mat_zero((chi1 - chi2) / sqrt(2) - (sp.cos(sp.pi / 4) * one + sp.sin(sp.pi / 4) * nq) * chi1))
ok("P8 like chronons (chi2 = chi1): difference channel empty", (chi1 - chi1) == sp.zeros(2, 2))
ok("P8 chi2 = -chi1 (the same chronon turned 2 pi): sum channel empty", (chi1 + (-chi1)) == sp.zeros(2, 2))
# which spin pairs lie on O
ok("P8 opposite spin (chi2 = chi1 j) lies on O", unit_sub(rdot(chi1, chi1 * qj)) == 0)
same_c = rdot(chi1, chi1 * Q(sp.cos(phi), sp.sin(phi), 0, 0))
say("   same spin chi2 = chi1 e^{i phi}: <chi1,chi2> =", sp.simplify(unit_sub(same_c)), " -> on O only at phi = +-pi/2")

# P9 / P10 / P12: exchange on relative turns; invariant amplitudes; parity by l
say("\n   P9: exchange sends xi -> conj(xi) (and eta = conj(chi1) chi2 -> conj(eta)); 2 pi turn of one sends xi -> -xi")
ok("P9 swap: chi2 conj(chi1) = conj(chi1 conj(chi2))", (chi2g * qconj(chi1) - qconj(chi1 * qconj(chi2g))).expand() == sp.zeros(2, 2))
ok("P9 on O conj(xi) = -xi", mat_zero(qconj(xi) + xi, sub=lambda e: sp.simplify(sp.expand(e))))
for twoj in (1, 2, 3):
    Dn = Dj(Q(0, Rational(2, 3), Rational(1, 3), Rational(2, 3)), twoj)  # a rational pure unit
    ok(f"P9 j = {twoj}/2: for a half turn n, D(n)^dag = D(conj n) = (-1)^(2j) D(n)",
       sp.simplify(Dn.H - (-1)**twoj * Dn) == sp.zeros(twoj + 1, twoj + 1))

# Rotation-invariant amplitudes of bidegree (2j, 2j) are the entries of D^j(eta), eta = conj(chi1) chi2,
# i.e. the harmonic polynomials of degree 2j in eta's four numbers. Swap: (e4, ev) -> (e4, -ev).
e4, ex, ey, ez = symbols("e4 ex ey ez", real=True)
eta = Q(e4, ex, ey, ez)
say("\n   P10/P12: harmonic polynomials of degree N = 2j in eta, split by the swap (e4, ev) -> (e4, -ev)")
for N in range(1, 5):
    DN = Dj(eta, N)
    entries = [sp.expand(z) for z in DN]
    # real and imaginary parts span the same complex space; take a basis
    monos = sorted(set().union(*[sp.Poly(z, e4, ex, ey, ez).monoms() for z in entries]))
    Mat = Matrix([[sp.Poly(z, e4, ex, ey, ez).coeff_monomial(mo) for mo in monos] for z in entries])
    rank = Mat.rank()
    sw = {ex: -ex, ey: -ey, ez: -ez}
    even = [sp.expand(z + z.subs(sw, simultaneous=True)) / 2 for z in entries]
    odd = [sp.expand(z - z.subs(sw, simultaneous=True)) / 2 for z in entries]

    def rk(lst):
        lst = [z for z in lst if z != 0]
        if not lst:
            return 0
        return Matrix([[sp.Poly(z, e4, ex, ey, ez).coeff_monomial(mo) for mo in monos] for z in lst]).rank()

    re_, ro_ = rk(even), rk(odd)
    good = odd if N % 2 == 1 else even    # sign (-1)^(2j) wanted
    wrong = even if N % 2 == 1 else odd
    vanish = all(sp.expand(z.subs(e4, 0)) == 0 for z in wrong)
    lap = all(sp.expand(sum(sp.diff(z, v, 2) for v in (e4, ex, ey, ez))) == 0 for z in entries)
    lpar = [(lv, 2 * lv + 1) for lv in range(N + 1)]
    pred_even = sum(d_ for lv, d_ in lpar if lv % 2 == 0)
    pred_odd = sum(d_ for lv, d_ in lpar if lv % 2 == 1)
    say(f"   N = {N} (j = {N}/2; hydrogen n = {N + 1}): span {rank} = (N+1)^2 = {(N + 1)**2}; harmonic: {lap}; "
        f"swap-even {re_} (sum over even l of 2l+1 = {pred_even}), swap-odd {ro_} ({pred_odd})")
    ok(f"P10 N = {N}: every amplitude of the wrong sign (-(-1)^(2j)) vanishes at Re eta = <chi1,chi2> = 0",
       vanish and rank == (N + 1)**2 and re_ == pred_even and ro_ == pred_odd)
# j = 1/2 explicitly: the swap-even invariant is the overlap
D1 = Dj(eta, 1)
say("   j = 1/2: D(eta) =", D1.tolist(), "; its trace/2 =", sp.simplify(D1.trace() / 2), "= <chi1, chi2> (swap-even, zero on O)")

# P11 is a reading; record the run-1760 comparison: SWAP (U (x) U) with U a half turn
say("\n   Run-1760 comparison: the common half turn on two spin-1/2 states is U (x) U; (U (x) U)^2 = (+1)")
Ui = Q(0, 1, 0, 0)
UU = sp.kronecker_product(Ui, Ui)
ok("   (U (x) U)^2 = +1: the two -1s cancel in the common turn (run 1760)", UU * UU == sp.eye(4))

# =====================================================================================
say("\n(3) A THIRD CHRONON")
# =====================================================================================
ok("P13 three chronons, one orbital, two-valued spin: common difference channel of (12),(23),(13) is {0}",
   antisym_dim(2, 3) == 0)
# by hand: a third spinor is a combination of the two present; computed: with s1, s2 symbolic and s3 = u s1 + v s2,
u_, v_ = symbols("u v")
s3 = u_ * s1 + v_ * s2


def k3(aa, bb, cc):
    return Matrix([aa[i] * bb[j] * cc[k] for i in range(2) for j in range(2) for k in range(2)])


alt = sp.zeros(8, 1)
for perm in itertools.permutations(range(3)):
    sgn = sp.combinatorics.Permutation(list(perm)).signature()
    vs = [s1, s2, s3]
    alt += sgn * k3(vs[perm[0]], vs[perm[1]], vs[perm[2]])
ok("P13 antisymmetrised s1 s2 (u s1 + v s2) = 0 identically", sp.expand(alt) == sp.zeros(8, 1))

# P14: the pair's difference channel is the singlet
sx = Matrix([[0, 1], [1, 0]]) / 2
sy = Matrix([[0, -I], [I, 0]]) / 2
sz = Matrix([[1, 0], [0, -1]]) / 2
Stot = [sp.kronecker_product(s_, sp.eye(2)) + sp.kronecker_product(sp.eye(2), s_) for s_ in (sx, sy, sz)]
S2 = sum((M_ * M_ for M_ in Stot), sp.zeros(4, 4))
ok("P14 S^2 singlet = 0 (spin zero)", sp.simplify(S2 * singlet) == sp.zeros(4, 1))
SW = sp.zeros(4, 4)
for i_ in range(2):
    for j_ in range(2):
        SW[2 * i_ + j_, 2 * j_ + i_] = 1
ok("P14 SWAP singlet = -singlet; antisymmetric subspace of C^2 (x) C^2 has dim 1",
   SW * singlet == -singlet and (SW + sp.eye(4)).nullspace().__len__() == 1)
Ea = [SW * sp.kronecker_product(U_, U_) for U_ in (qi, qj, qk)]
ok("P14 the three exchanges E_a = SWAP (U_a (x) U_a) all give -1 on the singlet (run 1760's (-,-,-))",
   all(sp.simplify(E_ * singlet + singlet) == sp.zeros(4, 1) for E_ in Ea))

say("\nDone.")
open(__file__.replace("run.py", "out.txt"), "w").write("\n".join(out) + "\n")

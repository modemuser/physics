"""Run 2224: measuring with P3's event of two.

H-129  the 4 pi period of a chronon turned in one arm of an interferometer
H-130  two light quanta on one event (Hong-Ou-Mandel)
H-131  two electrons on one event (antibunching)

Exact sympy unless a line says "digits". Small matrices only (largest 64 x 64 exact, 784 x 784 floats).
"""
import itertools
import numpy as np
import sympy as sp
from sympy import sqrt, Rational, cos, sin, pi, simplify, Matrix, eye, zeros, I, symbols

out = []
def say(*a):
    s = " ".join(str(x) for x in a)
    print(s); out.append(s)

phi = (1 + sqrt(5)) / 2

# ---------------------------------------------------------------- the tower's turns (ThirdsOnLinks.lean)
Lx = Matrix([[0,-1,0,0],[1,0,0,0],[0,0,0,-1],[0,0,1,0]])
Ly = Matrix([[0,0,-1,0],[0,0,0,1],[1,0,0,0],[0,-1,0,0]])
Lz = Matrix([[0,0,0,-1],[0,0,-1,0],[0,1,0,0],[1,0,0,0]])
Rx = Matrix([[0,-1,0,0],[1,0,0,0],[0,0,0,1],[0,0,-1,0]])
Ry = Matrix([[0,0,-1,0],[0,0,0,-1],[1,0,0,0],[0,1,0,0]])
Rz = Matrix([[0,0,0,-1],[0,0,1,0],[0,-1,0,0],[1,0,0,0]])
L = [Lx, Ly, Lz]; R = [Rx, Ry, Rz]
I4 = eye(4)
assert all(M*M == -I4 for M in L + R)
assert Lx*Ly == Lz and Rx*Ry == -Rz
assert all(l*r == r*l for l in L for r in R)

# ============================================================ PART 1: H-129, the 4 pi period
say("=" * 78); say("PART 1  H-129: one chronon, turned by theta on one line between two events"); say("=" * 78)
th = symbols('theta', real=True)
a = Matrix(symbols('a0:4', real=True))
n1, n2, n3 = symbols('n1 n2 n3', real=True)

def turn(axis_coeffs, angle):
    """the chronon's turn by angle about unit axis n: exp((angle/2) n.L) = cos(angle/2) + sin(angle/2) n.L"""
    nL = axis_coeffs[0]*Lx + axis_coeffs[1]*Ly + axis_coeffs[2]*Lz
    return cos(angle/2)*I4 + sin(angle/2)*nL

# (1a) Re<a, L_q a> = Re(q) |a|^2 for every chronon a (real and complex four numbers)
Q = turn((n1, n2, n3), th)
cross = sp.expand((a.T * Q * a)[0])
say("(1a) <a, q a> for q = cos(t/2) + sin(t/2) n.L, general real a, general axis n:")
say("     <a, q a> - cos(t/2)|a|^2 =", sp.simplify(cross - cos(th/2)*(a.T*a)[0]))
ac = Matrix([sp.Symbol(f'x{k}', real=True) + I*sp.Symbol(f'y{k}', real=True) for k in range(4)])
crossc = sp.expand((ac.H * Q * ac)[0])
say("     complex four numbers: Re<a, q a> - cos(t/2)|a|^2 =",
    sp.simplify(sp.re(crossc) - cos(th/2)*sp.expand((ac.H*ac)[0])))
say("     (n.L is real antisymmetric, so <a, n.L a> is imaginary for every a, whatever the axis)")

# (1b) the interferometer: event, turn on line 2, event
def two_event_weights(Qm, chi):
    s = chi / sqrt(2); d = chi / sqrt(2)                 # first event on (chi, 0)
    d = Qm * d                                           # turn on line 2
    e1 = (s + d) / sqrt(2); e2 = (s - d) / sqrt(2)       # second event
    w = lambda v: sp.simplify(sp.expand((v.H * v)[0]))
    return w(e1), w(e2)

Qx = turn((1, 0, 0), th)
w1, w2 = two_event_weights(Qx, ac)
nrm = sp.expand((ac.H*ac)[0])
say("(1b) exits after event - turn L_x by theta on line 2 - event, any complex chronon a:")
say("     w+ / |a|^2 =", sp.simplify(sp.trigsimp(w1 / nrm)), "   w- / |a|^2 =", sp.simplify(sp.trigsimp(w2 / nrm)))
say("     identity check w+ - |a|^2 (1 + cos(theta/2))/2 =", sp.simplify(w1 - nrm*(1 + cos(th/2))/2))
for ang, name in [(0, "0"), (pi, "pi"), (2*pi, "2 pi"), (3*pi, "3 pi"), (4*pi, "4 pi")]:
    Qa = sp.simplify(turn((0, 0, 1), ang))
    say(f"     theta = {name:5s}: q = {'+1' if Qa == I4 else ('-1' if Qa == -I4 else 'L_z' if Qa == Lz else ('-L_z' if Qa == -Lz else Qa))}, "
        f"w+ = {sp.simplify((1 + cos(ang/2))/2)}, w- = {sp.simplify((1 - cos(ang/2))/2)}")
say("     the half turn (theta = pi) is L_a itself (ThirdsOnLinks: R'_a = -L_a); the full turn L_a^2 = -1 swaps")
say("     the exits; L_a^4 = +1 restores them.")

# (1c) the observed angle: the Hopf vector h(a) = a i abar turns by theta when a -> q a
def qmul(p, q):
    p0, p1, p2, p3 = p; q0, q1, q2, q3 = q
    return (p0*q0 - p1*q1 - p2*q2 - p3*q3, p0*q1 + p1*q0 + p2*q3 - p3*q2,
            p0*q2 - p1*q3 + p2*q0 + p3*q1, p0*q3 + p1*q2 - p2*q1 + p3*q0)
conj = lambda p: (p[0], -p[1], -p[2], -p[3])
# check that Lx, Ly, Lz are left multiplication by i, j, k in this basis
basis = [tuple(int(k == m) for k in range(4)) for m in range(4)]
for M, u in zip(L, [(0,1,0,0), (0,0,1,0), (0,0,0,1)]):
    for m in range(4):
        assert tuple(M[:, m]) == qmul(u, basis[m]), "L_a is not left multiplication"
say("(1c) checked: L_x, L_y, L_z are left multiplication by i, j, k on the four numbers (a0, a1, a2, a3).")
av = tuple(a)
h = lambda v: qmul(qmul(v, (0, 1, 0, 0)), conj(v))
qz = (cos(th/2), 0, 0, sin(th/2))
h0 = h(av); h1 = h(qmul(qz, av))
rot1 = sp.simplify(sp.expand(h1[1] - (cos(th)*h0[1] - sin(th)*h0[2])))
rot2 = sp.simplify(sp.expand(h1[2] - (sin(th)*h0[1] + cos(th)*h0[2])))
rot3 = sp.simplify(sp.expand(h1[3] - h0[3]))
say("     Hopf vector h(a) = a i abar, a -> q a with q = cos(t/2) + sin(t/2) k:")
say("     h(qa) - R_z(theta) h(a) =", (sp.trigsimp(rot1), sp.trigsimp(rot2), rot3), "(exact, every a)")
say("     -> the observed spin direction turns by theta while the chronon's weight sees cos(theta/2).")

# (1d) the machine's angles
say("(1d) the weights at the machine's angles theta = 2 pi k / n (n = 2, 3, 5, 8, 20, 24), w+ = (1 + cos(pi k/n))/2:")
r2, r3, r5 = sqrt(2), sqrt(3), sqrt(5)
xx = sp.Symbol('x')
def in_field(val):
    """is val in Q(sqrt2, sqrt3, sqrt5)? : its minimal polynomial splits into linear factors there"""
    mp = sp.minimal_polynomial(val, xx)
    fac = sp.factor_list(mp, extension=[r2, r3, r5])[1]
    return all(sp.degree(f, xx) == 1 for f, _ in fac), sp.degree(mp, xx)
def nice(val):
    v = sp.nsimplify(sp.radsimp(sp.simplify(val)))
    v2 = sp.simplify(v.subs(sqrt(5), 2*sp.Symbol('varphi') - 1))
    return v, sp.expand(v2)
for n in [2, 3, 5, 8, 20, 24]:
    say(f"  n = {n}:")
    outside = []
    for k in range(1, 2*n + 1):
        g = sp.gcd(k, n)
        w = (1 + cos(pi*k/n)) / 2
        ok, deg = in_field(cos(pi*k/n))
        wv = sp.radsimp(sp.simplify(w))
        if ok:
            v, vphi = nice(w)
            txt = f"{vphi}" if '5' in str(v) else f"{v}"
        else:
            txt = f"(1 + cos({sp.Rational(180*k, n)} deg))/2, cos of degree {deg}: NOT in Q(sqrt2,sqrt3,sqrt5)"
        if ok or k <= 2:
            say(f"     k = {k:2d}  theta = {sp.Rational(360*k, n)} deg  w+ = {txt}   (= {float(w):.6f})")
        else:
            outside.append(k)
    if outside:
        say(f"     outside the field for k = {outside}")
say("  field rule: w+ at theta needs cos(theta/2); theta/2 = pi k/n has order 2n/gcd(k, 2n) as a turn.")
for m in [1, 2, 3, 4, 5, 6, 8, 10, 12, 16, 20, 24, 40, 48]:
    ok, deg = in_field(cos(2*pi/m))
    say(f"     cos(2 pi/{m:2d}) in Q(sqrt2,sqrt3,sqrt5): {ok}  (degree {deg})")

# ============================================================ PART 2: two particles on one event
say("=" * 78); say("PART 2  two particles, one in each input of one event (U x U)"); say("=" * 78)
U2 = Matrix([[1, 1], [1, -1]]) / sqrt(2)

def two_particle(u, v, eps):
    """first quantised: lines (1,2) x internal C^d; eps = +1 bosons, -1 fermions, 0 distinguishable.
    Returns P(2,0), P(0,2), P(1,1) after the event."""
    d = u.shape[0]
    e = lambda l: Matrix([1 if k == l else 0 for k in range(2)])
    one = sp.kronecker_product(e(0), u); two = sp.kronecker_product(e(1), v)
    psi = sp.kronecker_product(one, two)
    if eps != 0:
        psi = (psi + eps * sp.kronecker_product(two, one)) / sqrt(2)
    UU = sp.kronecker_product(sp.kronecker_product(U2, eye(d)), sp.kronecker_product(U2, eye(d)))
    phi_ = UU * psi
    P = {(2, 0): 0, (0, 2): 0, (1, 1): 0}
    for l1, i1, l2, i2 in itertools.product(range(2), range(d), range(2), range(d)):
        idx = ((l1*d + i1) * 2*d) + (l2*d + i2)
        amp = phi_[idx]
        p = sp.expand(amp * sp.conjugate(amp))
        key = (2, 0) if (l1, l2) == (0, 0) else ((0, 2) if (l1, l2) == (1, 1) else (1, 1))
        P[key] += p
    return {k: sp.factor(sp.simplify(sp.expand(vv).subs(s_**2, 1 - c**2))) for k, vv in P.items()}

c = sp.Symbol('c', positive=True)
s_ = sp.Symbol('s', positive=True)   # s = sqrt(1 - c^2)
ph = sp.Symbol('p', real=True)
for d, label in [(2, "internal dimension 2"), (4, "internal C^4 (one walker's four numbers)")]:
    u = Matrix([1] + [0]*(d-1)); v = Matrix([c*sp.exp(I*ph), s_] + [0]*(d-2))
    say(f"  {label}: u = e_1, v = c e^(ip) e_1 + sqrt(1 - c^2) e_2, |<u|v>|^2 = c^2")
    for eps, nm in [(1, "bosons    "), (-1, "fermions  "), (0, "distinguishable")]:
        P = two_particle(u, v, eps)
        say(f"     {nm}: P(2,0) = {P[(2,0)]},  P(0,2) = {P[(0,2)]},  P(1,1) = {P[(1,1)]}")
say("  visibility V = (P_c(dist) - P_c(identical, c = 1)) / P_c(dist): bosons +1, fermions -1.")

# ---- 2b: CRY-772's rule carried to two lines
say("-" * 78); say("2b  CRY-772's rule (one sign s under the three exchanges E_a = SWAP (L_a x L_a)) with a line label")
d1 = 8  # line(2) x C^4
def swap_op(dd):
    S = zeros(dd*dd, dd*dd)
    for i in range(dd):
        for j in range(dd):
            S[j*dd + i, i*dd + j] = 1
    return S
SW = swap_op(d1)
lift = lambda M: sp.kronecker_product(eye(2), M)
X = [SW * sp.kronecker_product(lift(M), lift(M)) for M in L]
assert X[0]*X[1]*X[2] == SW
# the one-per-line sector before the event
sector = []
for al in range(4):
    for be in range(4):
        sector.append((0*4 + al) * d1 + (4 + be))    # line 1 then line 2
        sector.append((4 + al) * d1 + (0*4 + be))    # line 2 then line 1
Psec = zeros(64, len(sector))
for col, idx in enumerate(sector):
    Psec[idx, col] = 1
UU8 = sp.kronecker_product(sp.kronecker_product(U2, I4), sp.kronecker_product(U2, I4))
Pi_c = zeros(64, 64)
for i in range(64):
    l1 = (i // d1) // 4; l2 = (i % d1) // 4
    if l1 != l2:
        Pi_c[i, i] = 1
Pc_op = UU8.T * Pi_c * UU8          # real event
RzRz = sp.kronecker_product(lift(Rz), lift(Rz))
for s in (1, -1):
    A = Matrix.vstack(*[(Xa - s*eye(64)) * Psec for Xa in X])
    ns = A.nullspace()
    say(f"  s = {s:+d}: common eigenspace in the one-per-line sector has dimension {len(ns)}")
    if not ns:
        continue
    B = Psec * Matrix.hstack(*ns)
    # spins in the singlet? (L_a x L_a) psi = psi for each a
    single = all(((sp.kronecker_product(lift(M), lift(M)) - eye(64)) * B).is_zero_matrix for M in L)
    say(f"         every state has (L_a x L_a) psi = psi for a = x, y, z (spins in the singlet): {single}")
    for f, fn in [(-1, "same second factor, (R_z x R_z) psi = -psi"), (1, "(R_z x R_z) psi = +psi")]:
        C = Matrix.vstack(*[(RzRz - f*eye(64)) * B])
        ns2 = C.nullspace()
        if not ns2:
            say(f"         {fn}: none"); continue
        B2 = B * Matrix.hstack(*ns2)
        G = (B2.H * B2); M_ = B2.H * Pc_op * B2
        ev = sorted(set(sp.nsimplify(x) for x in (G.inv() * M_).eigenvals().keys()))
        say(f"         {fn}: dimension {B2.shape[1]}, P_c takes the values {ev}")
# the measured input: same spin, same second factor, a product internal state, total antisymmetric
Mz = Lz.as_mutable();
ev_u = (Lz - I*I4).nullspace(); vec = None
for w_ in ev_u:
    cand = (Rz - I*I4) * w_
for w_ in [Matrix([1, 0, 0, 0]), Matrix([0, 1, 0, 0]), Matrix([0, 0, 1, 0]), Matrix([0, 0, 0, 1])]:
    pass
joint = Matrix.vstack(Lz - I*I4, Rz - I*I4).nullspace()
u0 = joint[0] / sqrt((joint[0].H * joint[0])[0])
say(f"  the measured kind of input: both walkers in the (L_z = i, R_z = i) line u = {list(u0.T)}")
e1 = Matrix([1, 0]); e2 = Matrix([0, 1])
one = sp.kronecker_product(e1, u0); two = sp.kronecker_product(e2, u0)
psi_m = (sp.kronecker_product(one, two) - sp.kronecker_product(two, one)) / sqrt(2)
for k, Xa in enumerate(X):
    r1 = sp.simplify(((Xa - eye(64)) * psi_m).norm()); r2_ = sp.simplify(((Xa + eye(64)) * psi_m).norm())
    say(f"     |(E_{'xyz'[k]} - 1) psi| = {r1},  |(E_{'xyz'[k]} + 1) psi| = {r2_}")
say(f"     P_c of this input (total swap -1, Pauli's sign carried to all states) = {sp.simplify((psi_m.H * Pc_op * psi_m)[0])}")

# ---- 2c: spin one, half turns square to +1
say("-" * 78); say("2c  spin one (the light band of CRY-820): half turns h_a = rotations by pi, h_a^2 = +1")
hx = sp.diag(1, -1, -1); hy = sp.diag(-1, 1, -1); hz = sp.diag(-1, -1, 1)
SW3 = swap_op(3); SW6 = swap_op(6)
Xs = [SW3 * sp.kronecker_product(hh, hh) for hh in (hx, hy, hz)]
for s in (1, -1):
    A = Matrix.vstack(*[Xa - s*eye(9) for Xa in Xs]); say(f"  internal only, s = {s:+d}: dimension {len(A.nullspace())}")
Xl = [SW6 * sp.kronecker_product(sp.kronecker_product(eye(2), hh), sp.kronecker_product(eye(2), hh)) for hh in (hx, hy, hz)]
for s in (1, -1):
    A = Matrix.vstack(*[Xa - s*eye(36) for Xa in Xl]); ns = A.nullspace()
    say(f"  with a line label, s = {s:+d}: dimension {len(ns)} (the rule pins the polarisation part only)")

# ============================================================ PART 3: light as a composite of two fermion chronons
say("=" * 78); say("PART 3  light as two fermion chronons (species a, b) bound, the event moving the pair whole (digits)"); say("=" * 78)

def comp_hom(lams, overlap_shift=False):
    """Fock space of fermions a_{l,k}, b_{l,k} (l = line 0/1, k = 0..d-1), sector n_a = n_b = 2.
    Photon in line l: A_l^dag = sum_k sqrt(lam_k) a^dag_{lk} b^dag_{lk}.
    The event: exp(theta K), K = A_1^dag A_0 - A_0^dag A_1 (the pair moved whole in its bound state), theta = pi/4.
    (A first try with K = sum_{k,k'} a^dag_{1k} b^dag_{1k'} b_{0k'} a_{0k} - h.c., every a-b pair moved, mixed the
    constituents of distinguishable photons and gave P(1,1) = 0.84 for them: not a beam splitter; dropped.)"""
    d = len(lams)
    modes = [('a', l, k) for l in range(2) for k in range(d)] + [('b', l, k) for l in range(2) for k in range(d)]
    mi = {m: i for i, m in enumerate(modes)}
    M = len(modes)
    states = [s for s in itertools.product([0, 1], repeat=M)
              if sum(s[:2*d]) == 2 and sum(s[2*d:]) == 2]
    si = {s: i for i, s in enumerate(states)}
    def apply(ops, st):   # ops: list of (dagger?, mode index), applied right to left
        st = list(st); sign = 1
        for dag, m in reversed(ops):
            occ = st[m]
            if dag and occ: return None, 0
            if not dag and not occ: return None, 0
            sign *= (-1) ** sum(st[:m])
            st[m] = 1 - occ
        return tuple(st), sign
    K = np.zeros((len(states), len(states)))
    # the event moves a pair in its own bound state: K = sum_photon-types (A_1^dag A_0 - h.c.),
    # A_l^dag = sum_k sqrt(lam_k) a^dag_{lk} b^dag_{lk}, A_l = sum_k sqrt(lam_k) b_{lk} a_{lk}
    types = [lams] if not overlap_shift else [lams, overlap_shift]
    for lam in types:
        for st in states:
            for k in range(d):
                for kp in range(d):
                    amp = np.sqrt(lam[k] * lam[kp])
                    if amp == 0: continue
                    ops = [(1, mi[('a', 1, k)]), (1, mi[('b', 1, k)]), (0, mi[('b', 0, kp)]), (0, mi[('a', 0, kp)])]
                    ns_, sg = apply(ops, st)
                    if ns_ is not None:
                        K[si[ns_], si[st]] += sg * amp
    K = K - K.T
    # input: A_0^dag A_1^dag |0>
    vec = np.zeros(len(states))
    lam2 = lams if not overlap_shift else None
    for k in range(d):
        for kp in range(d):
            st0 = tuple([0]*M)
            ops = [(1, mi[('a', 0, k)]), (1, mi[('b', 0, k)]), (1, mi[('a', 1, kp)]), (1, mi[('b', 1, kp)])]
            ns_, sg = apply(ops, st0)
            if ns_ is not None:
                amp = np.sqrt(lams[k]) * (np.sqrt(lams[kp]) if not overlap_shift else np.sqrt(overlap_shift[kp]))
                vec[si[ns_]] += sg * amp
    norm_in = vec @ vec
    # exp(theta K) for real antisymmetric K via eigh of iK
    from scipy.sparse import csr_matrix
    from scipy.sparse.linalg import expm_multiply
    outv = expm_multiply(csr_matrix(K) * (np.pi / 4), vec)   # exp(K pi/4) vec, K real antisymmetric
    assert abs(outv @ outv - vec @ vec) < 1e-10
    P = {(2, 0): 0.0, (0, 2): 0.0, (1, 1): 0.0, 'broken': 0.0}
    for st, i in si.items():
        na0 = sum(st[0:d]); nb0 = sum(st[2*d:3*d])
        p = abs(outv[i])**2
        if na0 != nb0: P['broken'] += p
        elif na0 == 2: P[(2, 0)] += p
        elif na0 == 0: P[(0, 2)] += p
        else: P[(1, 1)] += p
    return norm_in, P

# one photon alone: A_0^dag|0> -> (A_0^dag + A_1^dag)|0>/sqrt2 since K A_0^dag|0> = A_1^dag|0> (A_0 A_0^dag|0> = sum lam |0> = |0>)
say("  one photon alone: K A_0^dag|0> = A_1^dag|0> exactly (A_0 A_0^dag|0> = (sum lam)|0>), so one photon splits 1/2 : 1/2")
for lams in [[1.0], [0.5, 0.5], [0.7, 0.3], [0.9, 0.1], [1/3]*3, [0.5, 0.3, 0.2], [0.25]*4, [0.4, 0.3, 0.2, 0.1], [0.2]*5]:
    P_pur = sum(x*x for x in lams)
    nin, P = comp_hom(lams)
    say(f"  lambda = {[round(x, 4) for x in lams]}  purity P = {P_pur:.6f}  |in|^2 = {nin:.6f}  "
        f"P(2,0) = {P[(2,0)]:.6f}  P(0,2) = {P[(0,2)]:.6f}  P(1,1) = {P[(1,1)]:.6f}  broken = {P['broken']:.1e}"
        f"  V = 1 - 2 P(1,1) = {1 - 2*P[(1,1)]:.6f}   P/(2 - P) = {P_pur/(2 - P_pur):.6f}")
# distinguishable composites: photon 2 in modes disjoint from photon 1
nin, P = comp_hom([0.5, 0.5, 0, 0], overlap_shift=[0, 0, 0.5, 0.5])
say(f"  distinguishable (disjoint modes): P(2,0) = {P[(2,0)]:.6f} P(0,2) = {P[(0,2)]:.6f} P(1,1) = {P[(1,1)]:.6f}")

# per-chronon event (each chronon split on its own): one photon breaks with chance 1/2
say("  if the event acted on each chronon separately (U x U on a and b): one photon a^dag_0 b^dag_0 ->")
say("     (a0 + a1)(b0 + b1)/2: the pair leaves split with chance 1/2 exactly; a bound pair cannot pass that way.")


# ============================================================ PART 4: the lonely chronon with its partner at the source
say("=" * 78); say("PART 4  light as a pair far apart: a travelling chronon t (on the lines) and its partner at the source"); say("=" * 78)
def lonely_hom(lams, mus):
    """one species of fermion chronon; places: line0, line1, src0, src1; internal k = 0..d-1.
    photon i: sum_k sqrt(lam_k) t^dag_{line i, k} s^dag_{src i, k}; the event acts on the lines only (one-body)."""
    d = len(lams)
    places = ['l0', 'l1', 's0', 's1']
    modes = [(pl, k) for pl in places for k in range(d)]
    mi = {m: i for i, m in enumerate(modes)}; M = len(modes)
    states = [st for st in itertools.product([0, 1], repeat=M) if sum(st) == 4]
    si = {st: i for i, st in enumerate(states)}
    def apply(ops, st):
        st = list(st); sign = 1
        for dag, m in reversed(ops):
            occ = st[m]
            if dag == occ: return None, 0
            sign *= (-1) ** sum(st[:m]); st[m] = 1 - occ
        return tuple(st), sign
    K = np.zeros((len(states), len(states)))
    for st in states:
        for k in range(d):
            ns_, sg = apply([(1, mi[('l1', k)]), (0, mi[('l0', k)])], st)
            if ns_ is not None: K[si[ns_], si[st]] += sg
    K = K - K.T
    vec = np.zeros(len(states))
    for k in range(d):
        for kp in range(d):
            ops = [(1, mi[('l0', k)]), (1, mi[('s0', k)]), (1, mi[('l1', kp)]), (1, mi[('s1', kp)])]
            ns_, sg = apply(ops, tuple([0]*M))
            if ns_ is not None: vec[si[ns_]] += sg * np.sqrt(lams[k] * mus[kp])
    from scipy.sparse import csr_matrix
    from scipy.sparse.linalg import expm_multiply
    o = expm_multiply(csr_matrix(K) * (np.pi / 4), vec)
    P = {(2, 0): 0.0, (0, 2): 0.0, (1, 1): 0.0}
    for st, i in si.items():
        n0 = sum(st[0:d]); n1 = sum(st[d:2*d])
        P[(2, 0) if n0 == 2 else ((0, 2) if n1 == 2 else (1, 1))] += abs(o[i])**2
    return P
for lams, mus in [([1.0], [1.0]), ([1.0, 0.0], [0.0, 1.0]), ([0.5, 0.5], [0.5, 0.5]), ([0.7, 0.3], [0.7, 0.3]),
                  ([1/3]*3, [1/3]*3), ([0.6, 0.3, 0.1], [0.2, 0.3, 0.5])]:
    P = lonely_hom(lams, mus)
    tr = sum(x*y for x, y in zip(lams, mus))
    say(f"  lam = {[round(x,3) for x in lams]}, mu = {[round(x,3) for x in mus]}: P(2,0) = {P[(2,0)]:.6f} P(0,2) = {P[(0,2)]:.6f} "
        f"P(1,1) = {P[(1,1)]:.6f}   (1 + tr rho1 rho2)/2 = {(1 + tr)/2:.6f}")
say("  the partners at two different sources factor out; the travelling chronons interfere as fermions.")

# ============================================================ PART 5: the composite dip in closed form
say("=" * 78); say("PART 5  composite light, maximally entangled pair over d modes (P = 1/d): closed form"); say("=" * 78)
Pp = sp.Symbol('P', positive=True); tt = sp.Symbol('t', real=True)
r = sp.sqrt(2*(1 - Pp))
Kc = Matrix([[0, r, -r], [-r, 0, 0], [r, 0, 0]])   # basis |11>, |20>, |02> (normalised); K|11> = r(|02> - |20>)
Ue = sp.simplify((Kc * sp.pi/4).exp())
Pc_closed = sp.simplify(Ue[0, 0]**2)
say("  on span{A0'A1'|0>, A0'^2|0>/n, A1'^2|0>/n} (closed when the Schmidt numbers are equal):")
say("  P(1,1) =", Pc_closed, "  V = 1 - 2 P(1,1) =", sp.simplify(1 - 2*Pc_closed))
for dd in [1, 2, 3, 4, 5, 10, 100]:
    say(f"     d = {dd:3d}: P(1,1) = {float(Pc_closed.subs(Pp, sp.Rational(1, dd))):.6f}  V = {float((1 - 2*Pc_closed).subs(Pp, sp.Rational(1, dd))):.6f}")
Pc_form = sp.cos(sp.pi*sp.sqrt(1 - Pp)/2)**2
say("  check P(1,1) = cos^2(pi sqrt(1-P)/2):", [sp.N(Pc_closed.subs(Pp, x) - Pc_form.subs(Pp, x), 30) for x in [sp.Rational(1, 3), sp.Rational(1, 7), sp.Rational(9, 10)]])
eps_ = sp.Symbol('epsilon', positive=True)
say("  small P: V = -cos(pi sqrt(1-P)) =", sp.series(-sp.cos(sp.pi*sp.sqrt(1 - eps_)), eps_, 0, 4))
for Vt in [0.9, 0.99, 0.999]:
    Ps = sp.nsolve(-sp.cos(sp.pi*sp.sqrt(1 - Pp)) - Vt, Pp, 0.1)
    say(f"     V = {Vt}: needs P <= {float(Ps):.4f}, i.e. a pair entangled over at least {float(1/Ps):.1f} modes")
say("  the substitution reading (A0' -> (A0' + A1')/sqrt2 put into A0'A1'|0>): output (A0'^2 - A1'^2)|0>/2, P(1,1) = 0")
say("  exactly (fermion pairs in different lines commute), but its norm^2 is 1 - P: not a unitary event on composites.")

open(__file__.replace("run.py", "out.txt"), "w").write("\n".join(out) + "\n")

"""Run 2220: the full Bell chain, exact where possible.

P3's difference channel -> singlet -> Hopf square (the modem's projection) -> readings along E12's
directions -> E(a, b) = -a.b; no signalling; CHSH and Tsirelson; the machine's angles.
Sections A..N print to out.txt. Exact sympy unless a line says 'digits'.
"""
import itertools, sys, time
from fractions import Fraction as Fr
import numpy as np
import sympy as sp

T0 = time.time()
I = sp.I
s2 = sp.sqrt(2)
sx = sp.Matrix([[0, 1], [1, 0]])
sy = sp.Matrix([[0, -I], [I, 0]])
sz = sp.Matrix([[1, 0], [0, -1]])
SIG = [sx, sy, sz]
k0 = sp.Matrix([1, 0]); k1 = sp.Matrix([0, 1])
def kron(A, B): return sp.kronecker_product(A, B)
S = (kron(k0, k1) - kron(k1, k0)) / s2          # the singlet
def dag(M): return M.H
def ok(x): return "OK" if sp.simplify(x) == 0 else "FAIL: " + str(sp.simplify(x))
def hdr(t): print("\n" + "=" * 8, t, "=" * 8); sys.stdout.flush()

# ------------------------------------------------------------------ A
hdr("A. P3's difference channel on two chronons is det[chi1 chi2] times the singlet (CRY-2006)")
p1, p2, q1, q2 = sp.symbols("p1 p2 q1 q2")
psi = sp.Matrix([p1, p2]); phi = sp.Matrix([q1, q2])
D = (kron(psi, phi) - kron(phi, psi)) / s2
print("D - det*S =", ok((D - (p1 * q2 - p2 * q1) * S).norm()))
print("(U x U) S = det U * S for symbolic U:",
      ok((kron(sp.Matrix(2, 2, sp.symbols("u0:4")), sp.Matrix(2, 2, sp.symbols("u0:4"))) * S
          - sp.Matrix(2, 2, sp.symbols("u0:4")).det() * S).norm()))

# ------------------------------------------------------------------ B
hdr("B. The Hopf square turns overlaps into dot products: |<chi_a, chi>|^2 = (1 + a.h(chi))/2")
x1, y1, x2, y2, X1, Y1, X2, Y2 = sp.symbols("x1 y1 x2 y2 X1 Y1 X2 Y2", real=True)
chi = sp.Matrix([x1 + I * y1, x2 + I * y2]); chA = sp.Matrix([X1 + I * Y1, X2 + I * Y2])
def hopf(c):  # Bloch vector n_i = c^+ sigma_i c  (standard convention, z1 = '+')
    return [sp.expand((dag(c) * s * c)[0]) for s in SIG]
h, ha = hopf(chi), hopf(chA)
n2 = lambda c: sp.expand((dag(c) * c)[0])
print("|h|^2 = |chi|^4:", ok(sum(t ** 2 for t in h) - n2(chi) ** 2))
ov = sp.expand(sp.Abs((dag(chA) * chi)[0]) ** 2)
ov = sp.expand(((dag(chA) * chi)[0]) * sp.conjugate((dag(chA) * chi)[0]))
print("Fierz |<A,chi>|^2 = (|A|^2|chi|^2 + h(A).h(chi))/2:",
      ok(ov - (n2(chA) * n2(chi) + sum(a * b for a, b in zip(ha, h))) / 2))
print("chi chi^+ = (|chi|^2 + h.sigma)/2 (the modem's table, CRY-1317):",
      ok(((chi * dag(chi)) - (n2(chi) * sp.eye(2) + sum((t * s for t, s in zip(h, SIG)), sp.zeros(2))) / 2).norm()))
al, om, a_, b_ = sp.symbols("alpha omega a b", positive=True)
chis = sp.Matrix([sp.sqrt(om) * sp.exp(I * a_), sp.sqrt(al) * sp.exp(I * b_)])
hs = [sp.simplify(t) for t in hopf(chis)]
print("shares: chi = (sqrt(omega) e^ia, sqrt(alpha) e^ib): h =", hs,
      "; u = h_3 = omega - alpha, |h_1 + i h_2| = 2 sqrt(alpha omega) = cos theta")

# ------------------------------------------------------------------ C
hdr("C. Equivariance: h(U chi) = R(U) h(chi); a turn of the sphere by g is a turn of the chronon by g/2")
A_, B_, C_, D_ = sp.symbols("A B C D", real=True)   # U = [[al, -conj be],[be, conj al]]
alq, beq = A_ + I * B_, C_ + I * D_
U = sp.Matrix([[alq, -sp.conjugate(beq)], [beq, sp.conjugate(alq)]])
R = sp.Matrix(3, 3, lambda i, j: sp.expand((SIG[i] * U * SIG[j] * dag(U)).trace() / 2))
hU = hopf(U * chi)
res = [sp.expand(hU[i] - sum(R[i, j] * h[j] for j in range(3))) for i in range(3)]
print("h(U chi) - R h(chi) = 0 identically:", all(r == 0 for r in res))
nq = A_ ** 2 + B_ ** 2 + C_ ** 2 + D_ ** 2
print("R^T R = |U|^4 * 1:", ok((R.T * R - nq ** 2 * sp.eye(3)).norm()), "; det R = |U|^6:", ok(R.det() - nq ** 3))
print("R(-U) = R(U): two-to-one:", ok((R - R.subs({A_: -A_, B_: -B_, C_: -C_, D_: -D_})).norm()))
g = sp.symbols("g", real=True)
Uz = sp.Matrix([[sp.exp(-I * g / 2), 0], [0, sp.exp(I * g / 2)]])
Rz = sp.Matrix(3, 3, lambda i, j: sp.simplify((SIG[i] * Uz * SIG[j] * dag(Uz)).trace() / 2))
print("U = exp(-i g sigma_z/2) gives R =", Rz.tolist(), " (turn by g)")

# ------------------------------------------------------------------ D
hdr("D. Readings along a, b at the meeting: P(x,y|a,b) = (1 - x y a.b)/4, E = -a.b")
ta, fa, tb, fb = sp.symbols("theta_a phi_a theta_b phi_b", real=True)
def rstate(t, f, x):
    if x == 1: return sp.Matrix([sp.cos(t / 2), sp.exp(I * f) * sp.sin(t / 2)])
    return sp.Matrix([-sp.exp(-I * f) * sp.sin(t / 2), sp.cos(t / 2)])
def dirv(t, f): return [sp.sin(t) * sp.cos(f), sp.sin(t) * sp.sin(f), sp.cos(t)]
for x in (1, -1):
    hh = [sp.simplify(v) for v in hopf(rstate(ta, fa, x))]
    print("h(chi_a^%+d) = %s * a:" % (x, x), ok(sum((hh[i] - x * dirv(ta, fa)[i]) ** 2 for i in range(3))))
adb = sum(p * q for p, q in zip(dirv(ta, fa), dirv(tb, fb)))
# polynomial identity for any two (unnormalised) chronons: |<chi_A (x) chi_B, S>|^2 = (|A|^2|B|^2 - h(A).h(B))/4
amp = (dag(kron(chA, chi)) * S)[0]
lhs = sp.expand(amp * sp.conjugate(amp))
print("|<chi_A x chi_B, S>|^2 = (|A|^2|B|^2 - h(A).h(B))/4 identically:", ok(lhs - (n2(chA) * n2(chi) - sum(p * q for p, q in zip(ha, h))) / 4),
      "-> with h(chi_a^x) = x a, h(chi_b^y) = y b: P(x,y) = (1 - x y a.b)/4")
P = {}
for x in (1, -1):
    for y in (1, -1):
        amp = (dag(kron(rstate(ta, fa, x), rstate(tb, fb, y))) * S)[0]
        P[x, y] = sp.expand(amp * sp.conjugate(amp))
E = sp.simplify(sum(x * y * P[x, y] for x, y in P))
print("E(a,b) + a.b:", ok(sp.expand_trig(E + adb)))
# the same as turns at the far places then the fixed z1|z2 reading
Ua = sp.Matrix([[sp.cos(ta / 2), sp.exp(-I * fa) * sp.sin(ta / 2)], [-sp.exp(I * fa) * sp.sin(ta / 2), sp.cos(ta / 2)]])
print("turn-then-read: U_a chi_a^+ = |0>:", ok((Ua * rstate(ta, fa, 1) - k0).norm()),
      "; U_a chi_a^- = |1>:", ok((Ua * rstate(ta, fa, -1) - k1).norm()),
      "-> P(x,y) = |<x y|(U_a x U_b) S>|^2, the setting is a far turn (QUA-089), the reading the modem's split")

# ------------------------------------------------------------------ E
hdr("E. Mercator: the partner's shares after A's mark, and the CHSH point")
c = sp.symbols("c", real=True)  # c = a.b
om_b = (1 - c) / 2; al_b = (1 + c) / 2
u = om_b - al_b
print("after A reads + along a, B's chronon has h = -a; along b: omega_b =", om_b, ", u = omega - alpha =", sp.simplify(u),
      "= E(a,b); cos^2 theta = 4 alpha omega =", sp.factor(4 * al_b * om_b))
phi_opt = sp.atanh(1 / s2)
print("at a.b = -1/sqrt2: u = 1/sqrt2, theta = asin(1/sqrt2) =", sp.asin(1 / s2),
      "; phi = atanh(1/sqrt2) - log(1+sqrt2) =", "OK" if sp.expand((1 + 1 / s2) / (1 - 1 / s2) * (1 - 1 / s2) - (1 + s2) ** 2 * (1 - 1 / s2)) == 0 and sp.nsimplify((1 + 1 / s2) / (1 - 1 / s2)) == sp.expand((1 + s2) ** 2) else "FAIL",
      "; N = exp(-2 phi) =", sp.nsimplify(sp.simplify((1 - 1 / s2) / (1 + 1 / s2))),
      "; omega =", sp.nsimplify((1 + 1 / s2) / 2), "= cos^2(pi/8):", ok(sp.cos(sp.pi / 8) ** 2 - (1 + 1 / s2) / 2))
print("every marginal sits on the modem's equator: rho_A = 1/2, u = 0, theta = 0, phi = 0, stretch sec^2 theta = 1")

# ------------------------------------------------------------------ F
hdr("F. CRY-100's Rebit is the chronon on the x-z great circle: one chain read two ways")
m = sp.Matrix([[0, -1], [1, 0]])   # the half turn m of CRY-2007, J of the Rebit
Z = sz; JZ = m * Z
print("J = m: J^T = -J, J^2 = -1, ZJ = -JZ, JZ = sigma_x:", ok((m.T + m).norm() + (m * m + sp.eye(2)).norm()
      + (Z * m + m * Z).norm() + (JZ - sx).norm()))
aa, bb = sp.symbols("a b", real=True)
obs = lambda t: sp.cos(2 * t) * Z + sp.sin(2 * t) * JZ
print("obs(a) = n(a).sigma with n(a) = (sin 2a, 0, cos 2a):", ok((obs(aa) - (sp.sin(2 * aa) * sx + sp.cos(2 * aa) * sz)).norm()))
Phi = (kron(k0, k0) + kron(k1, k1)) / s2
for sgn in (1, -1):
    for side in ("B", "A"):
        Mx = kron(sp.eye(2), m) if side == "B" else kron(m, sp.eye(2))
        if (Mx * S - sgn * Phi).norm() == 0: print("Phi+ = %s(m on %s) S" % ("" if sgn == 1 else "-", side))
Ephi = sp.simplify((dag(Phi) * kron(obs(aa), obs(bb)) * Phi)[0])
ES = sp.simplify((dag(S) * kron(obs(aa), obs(bb)) * S)[0])
print("E_Phi+(a,b) =", sp.simplify(sp.trigsimp(Ephi)), " (CRY-100); E_S(n(a), n(b)) =", sp.simplify(sp.trigsimp(ES)),
      " = -n(a).n(b) with sphere angle Theta = 2(a - b)")
Ry = lambda t: sp.cos(t) * sp.eye(2) + sp.sin(t) * m
print("R(a) = cos a + sin a J = exp(-i (2a) sigma_y / 2): a chronon turn by a is a sphere turn by 2a:",
      ok((Ry(aa) - (sp.cos(aa) * sp.eye(2) - I * sp.sin(aa) * sy)).norm()))
print("Phi+ has <sigma_y x sigma_y> =", sp.simplify((dag(Phi) * kron(sy, sy) * Phi)[0]),
      "(not rotation invariant: -a.b only on the real great circle); S has", sp.simplify((dag(S) * kron(sy, sy) * S)[0]))
# helicity reading: a space turn by g about the beam acts on |+h>, |-h> by exp(-i h g), exp(+i h g)
for hel in (sp.Rational(1, 2), 1):
    Uh = sp.Matrix([[sp.exp(-I * hel * g), 0], [0, sp.exp(I * hel * g)]])
    Rh = sp.Matrix(3, 3, lambda i, j: sp.simplify((SIG[i] * Uh * SIG[j] * dag(Uh)).trace() / 2))
    print("helicity", hel, ": a space turn by g about the beam turns the sphere by", sp.simplify(sp.acos(Rh[0, 0]).rewrite(sp.cos)) if False else "%s*g" % (2 * hel),
          "(R_xx =", sp.simplify(Rh[0, 0]), ") -> E_S = -cos(%s (g_a - g_b))" % (2 * hel))
# Wigner D for j = 1, m = +-1: phases exp(-+ i g)
from sympy.physics.quantum.spin import Rotation
d11 = sp.simplify(Rotation.D(1, 1, 1, g, 0, 0).doit()); d1m = sp.simplify(Rotation.D(1, -1, -1, g, 0, 0).doit())
print("Wigner D^1_{11}(g,0,0) =", d11, ", D^1_{-1-1} =", d1m, "(light: relative phase 2g)")

# ------------------------------------------------------------------ G
hdr("G. QUA-094's one bit at the meeting (P3's event on the turned pair) against two marks")
def Uaxis(n, t):  # exp(-i t n.sigma/2)
    return sp.cos(t / 2) * sp.eye(2) - I * sp.sin(t / 2) * sum((ni * s for ni, s in zip(n, SIG)), sp.zeros(2))
gA, gB = sp.symbols("g_A g_B", real=True)
SW = sp.Matrix(4, 4, lambda r, cc: 1 if (r, cc) in [(0, 0), (1, 2), (2, 1), (3, 3)] else 0)
Pdiff = lambda st: sp.simplify(sp.expand(((dag(st) * (sp.eye(4) - SW) / 2 * st)[0])))
for name, ax in (("y (perp to the reading axis z)", [0, 1, 0]), ("x (perp)", [1, 0, 0]), ("z (the reading axis)", [0, 0, 1])):
    st = kron(Uaxis(ax, gA), Uaxis(ax, gB)) * S
    pd = sp.simplify(sp.trigsimp(Pdiff(st)))
    Ezz = sp.simplify(sp.trigsimp((dag(st) * kron(sz, sz) * st)[0]))
    print("turns about", name, ": P(difference channel) =", pd, "; parity law of two z-marks P(x != y) =", sp.simplify((1 - Ezz) / 2),
          "; equal:", sp.simplify(sp.trigsimp(pd - (1 - Ezz) / 2)) == 0)
print("in general P(difference) = |tr(U_a U_b^+)|^2/4 = cos^2(g/2), g the angle of the relative turn (by hand: (U_a x U_b)S = (U_a U_b^-1 x 1)S)")
print("two marks = parity bit + one fair bit: P(x, same) = (1+E)/4 for each x, so x is fair and independent of the parity (from D)")

# ------------------------------------------------------------------ H
hdr("H. Without the one i: two quaternion chronons on R^4 (x) R^4 (real, CRY-2029 B)")
Q = sp.Matrix
def qmul(p, q):
    a1, b1, c1, d1 = p; a2, b2, c2, d2 = q
    return [a1*a2 - b1*b2 - c1*c2 - d1*d2, a1*b2 + b1*a2 + c1*d2 - d1*c2, a1*c2 - b1*d2 + c1*a2 + d1*b2, a1*d2 + b1*c2 - c1*b2 + d1*a2]
E4 = [[1, 0, 0, 0], [0, 1, 0, 0], [0, 0, 1, 0], [0, 0, 0, 1]]
Lm = lambda p: Q(4, 4, lambda r, cc: qmul(p, E4[cc])[r]); Rm = lambda p: Q(4, 4, lambda r, cc: qmul(E4[cc], p)[r])
qi, qj, qk = [0, 1, 0, 0], [0, 0, 1, 0], [0, 0, 0, 1]
# chronon q = z1 + z2 j: complex scalars act on the LEFT (L_i), the Hopf square is conj(q) i q
Ic = Lm(qi)
def A_n(n):  # reading along n: -L_i R_n (symmetric involution)
    return -Ic * Rm([0] + list(n))
for n in ([1, 0, 0], [0, 1, 0], [0, 0, 1]):
    An = A_n(n); assert An.T == An and An * An == sp.eye(4)
w_, xq, yq, zq = sp.symbols("w xq yq zq", real=True)
qv = [w_, xq, yq, zq]
conjq = lambda p: [p[0], -p[1], -p[2], -p[3]]
hq = qmul(qmul(conjq(qv), qi), qv)[1:]
chk = [sp.expand((Q(qv).T * A_n(n) * Q(qv))[0] - sum(a * b for a, b in zip(hq, n))) for n in ([1, 0, 0], [0, 1, 0], [0, 0, 1])]
print("A_n = -L_i R_n is a symmetric involution and <q|A_n|q> = h(q).n with h(q) = conj(q) i q:", all(t == 0 for t in chk))
print("A_n commutes with the complex structure L_i:", all((A_n(n) * Ic - Ic * A_n(n)) == sp.zeros(4) for n in ([1,0,0],[0,1,0],[0,0,1])))
K = lambda A, B: sp.kronecker_product(A, B)
def Ecorr(Dv, a, b):
    return sp.nsimplify(((Dv.T * K(A_n(a), A_n(b)) * Dv)[0]) / ((Dv.T * Dv)[0]))
q1v, q2v = Q([1, 0, 0, 0]), Q([0, 0, 1, 0])   # chronons 1 and j: opposite spins
hq1 = [sp.expand(t.subs({w_: 1, xq: 0, yq: 0, zq: 0})) for t in hq]; hq2 = [sp.expand(t.subs({w_: 0, xq: 0, yq: 1, zq: 0})) for t in hq]
print("h(1) =", hq1, ", h(j) =", hq2)
Dr = K(q1v, q2v) - K(q2v, q1v)
axes = {"x": [1, 0, 0], "y": [0, 1, 0], "z": [0, 0, 1]}
print("P3 difference over R, E(a,b) table (rows a, cols b):")
for an, av in axes.items(): print("   ", an, [Ecorr(Dr, av, bv) for bv in axes.values()])
II = K(Ic, Ic)
Pone = (sp.eye(16) - II) / 2      # the one i: (I x 1) D = (1 x I) D  <=>  (I x I) D = -D
Dc = Pone * Dr; Dbar = (sp.eye(16) + II) / 2 * Dr
print("|D|^2 =", (Dr.T * Dr)[0], "= |C-linear part|^2", (Dc.T * Dc)[0], "+ |antilinear part|^2", (Dbar.T * Dbar)[0])
print("with the one i (the part where I x 1 = 1 x I), E(a,b):")
for an, av in axes.items(): print("   ", an, [Ecorr(Dc, av, bv) for bv in axes.values()])
print("the conjugate part (I x 1 = -(1 x I)), E(a,b):")
for an, av in axes.items(): print("   ", an, [Ecorr(Dbar, av, bv) for bv in axes.values()])
# general directions on the one-i part, symbolic
a3 = sp.symbols("a1:4", real=True); b3 = sp.symbols("b1:4", real=True)
Egen = sp.expand(((Dc.T * K(-Ic * Rm([0] + list(a3)), -Ic * Rm([0] + list(b3))) * Dc)[0]) / ((Dc.T * Dc)[0]))
print("one-i part, general a, b: E + a.b =", sp.simplify(Egen + sum(p * q for p, q in zip(a3, b3))))
Egen_r = sp.expand(((Dr.T * K(-Ic * Rm([0] + list(a3)), -Ic * Rm([0] + list(b3))) * Dr)[0]) / ((Dr.T * Dr)[0]))
print("no one i, general a, b: E =", sp.factor(Egen_r))
Egen_b = sp.expand(((Dbar.T * K(-Ic * Rm([0] + list(a3)), -Ic * Rm([0] + list(b3))) * Dbar)[0]) / ((Dbar.T * Dbar)[0]))
print("conjugate part, general a, b: E =", sp.factor(Egen_b))

# ------------------------------------------------------------------ I
hdr("I. CHSH: the bound by hand, the optimum, and Tsirelson's Lean lemma on the realified chain")
print("S = -[a.(b+b') + a'.(b-b')] <= |b+b'| + |b-b'| <= sqrt(2(|b+b'|^2+|b-b'|^2)) = 2 sqrt2; equality iff b perp b', a || b+b', a' || b-b'")
rng = np.random.default_rng(2220)
def unit(v): return v / np.linalg.norm(v)
best = 0
for _ in range(20000):
    b1, b2 = unit(rng.normal(size=3)), unit(rng.normal(size=3))
    a1, a2 = unit(b1 + b2), unit(b1 - b2)
    best = max(best, a1 @ (b1 + b2) + a2 @ (b1 - b2))
print("digits: best over 20,000 random (b, b') with optimal a, a':", best, " vs 2 sqrt2 =", 2 * np.sqrt(2))
# realification: C^4 -> R^8; Hermitian a.sigma x 1 -> symmetric involution, expectation kept
av = sp.symbols("v1:4", real=True)
H = kron(sum((vi * s for vi, s in zip(av, SIG)), sp.zeros(2)), sp.eye(2))
HR = sp.BlockMatrix([[sp.re(H), -sp.im(H)], [sp.im(H), sp.re(H)]]).as_explicit()
HR = HR.applyfunc(sp.expand)
psiR = sp.Matrix(list(sp.re(S)) + list(sp.im(S)))
nrm = sum(t ** 2 for t in av)
print("realified H: symmetric:", HR.T == HR, "; H_R^2 = |v|^2 * 1:", ok((HR * HR - nrm * sp.eye(8)).norm()),
      "; psi_R^T H_R psi_R = <S|H|S>:", ok((psiR.T * HR * psiR)[0] - (dag(S) * H * S)[0]))
print("-> Reached/CheapRebases.tsirelson_vec (no commutation, any real vector, any symmetric involutions on R^iota)"
      " applies to this chain with iota = Fin 8; tsirelson_corr applies to section H's R^4 (x) R^4 with n = Fin 4")

# ------------------------------------------------------------------ J
hdr("J. E12's directions from the four null vectors (CRY-1598/1692): axes, A3 roots, null directions")
G = sp.Matrix(4, 4, lambda i, j: 0 if i == j else -1)
def ip(u, v): return (sp.Matrix(u).T * G * sp.Matrix(v))[0]
w4 = [1, 1, 1, 1]; X = [1, 1, -1, -1]; Yv = [1, -1, 1, -1]; Zv = [1, -1, -1, 1]
print("<w,w> =", ip(w4, w4), "; <x,x>,<y,y>,<z,z> =", ip(X, X), ip(Yv, Yv), ip(Zv, Zv), "; all perpendicular:",
      all(ip(p, q) == 0 for p, q in itertools.combinations([w4, X, Yv, Zv], 2)))
def space(v): return tuple(sp.Rational(ip(v, e), 4) for e in (X, Yv, Zv))
def time_(v): return sp.Rational(ip(v, w4), -12)
dirs = {}
for i in range(4):
    e = [0] * 4; e[i] = 1
    for s in (1, -1):
        v = [s * t for t in e]; sv = space(v)
        dirs.setdefault(("null", sv), (sv, "null n_%d%s (time part %s)" % (i + 1, "" if s == 1 else "-", time_(v))))
for i, j in itertools.permutations(range(4), 2):
    v = [0] * 4; v[i] = 1; v[j] = -1
    assert time_(v) == 0
    dirs.setdefault(("A3", space(v)), (space(v), "A3 root n_%d - n_%d" % (i + 1, j + 1)))
for k, e in enumerate((X, Yv, Zv)):
    for s in (1, -1):
        v = [s * t for t in e]; dirs.setdefault(("axis", space(v)), (space(v), "axis %s%s" % ("+" if s == 1 else "-", "xyz"[k])))
D26 = []
for (kind, sv), (vec, lab) in dirs.items():
    nn = sp.sqrt(sum(t ** 2 for t in vec)); D26.append((kind, tuple(sp.nsimplify(t / nn) for t in vec), lab))
print("directions:", len(D26), {k: sum(1 for d in D26 if d[0] == k) for k in ("axis", "A3", "null")})
for kind in ("axis", "A3", "null"):
    print("  ", kind, [d[1] for d in D26 if d[0] == kind][:4], "...")
def dot(p, q): return sp.nsimplify(sum(a * b for a, b in zip(p, q)))
def in_Zs2_half(v):
    """v in Z[sqrt2, 1/2]? write v = r + s sqrt2 with r, s rational, check dyadic denominators."""
    v = sp.nsimplify(v); r = sp.nsimplify(v.subs(sp.sqrt(2), 0)) if v.has(sp.sqrt(2)) else v
    sc = sp.nsimplify((v - r) / s2)
    if not (r.is_rational and sc.is_rational): return False
    dy = lambda q: (sp.Rational(q).q & (sp.Rational(q).q - 1)) == 0
    return dy(r) and dy(sc)
vals = {}
for (k1_, d1, _), (k2_, d2, _) in itertools.product(D26, D26):
    key = tuple(sorted((k1_, k2_))); vals.setdefault(key, set()).add(-dot(d1, d2))
for key, vs in sorted(vals.items()):
    print("  E between %-14s values %s ; all in Z[sqrt2,1/2]: %s" % ("/".join(key), sorted(vs, key=float), all(in_Zs2_half(v) for v in vs)))
nulls = [d for d in D26 if d[0] == "null"]
print("E between two different null directions n_i, n_j (i != j, same sign):",
      sorted({-dot(p[1], q[1]) for p, q in itertools.combinations([d for d in nulls if "-" not in d[2].split()[1]], 2)}),
      " -> P(x,y) = (1 + x y/3)/4 = 1/3, 1/6: non-dyadic")

# ------------------------------------------------------------------ K
hdr("K. CHSH over all quadruples of the 26 directions (exact)")
fl = np.array([[float(t) for t in d[1]] for d in D26]); kinds = [d[0] for d in D26]
M = fl @ fl.T
def chsh_max(idx):
    idx = np.array(idx); sub = M[np.ix_(idx, idx)]; n = len(idx)
    best, arg, cnt = -9, None, 0
    for ia, ia2 in itertools.product(range(n), repeat=2):
        # S = -(ab + ab' + a'b - a'b') ; vectorise over b, b'
        val = -(sub[ia][:, None] + sub[ia][None, :] + sub[ia2][:, None] - sub[ia2][None, :])
        mx = val.max()
        if mx > best + 1e-12: best, cnt = mx, int((val > mx - 1e-12).sum()); arg = (ia, ia2, np.unravel_index(val.argmax(), val.shape))
        elif abs(mx - best) <= 1e-12: cnt += int((val > mx - 1e-12).sum())
    return best, cnt, (idx[arg[0]], idx[arg[1]], idx[arg[2][0]], idx[arg[2][1]])
sets = {"axes": [i for i, k in enumerate(kinds) if k == "axis"], "A3 roots (face diagonals)": [i for i, k in enumerate(kinds) if k == "A3"],
        "null directions": [i for i, k in enumerate(kinds) if k == "null"], "axes + A3": [i for i, k in enumerate(kinds) if k != "null"],
        "all 26": list(range(26))}
for nm, idx in sets.items():
    b_, cnt, arg = chsh_max(idx)
    ex = -(dot(D26[arg[0]][1], D26[arg[2]][1]) + dot(D26[arg[0]][1], D26[arg[3]][1]) + dot(D26[arg[1]][1], D26[arg[2]][1]) - dot(D26[arg[1]][1], D26[arg[3]][1]))
    print("  %-28s max |S| = %s = %.10f, optimal quadruples: %d, e.g. a=%s a'=%s b=%s b'=%s" %
          (nm, sp.nsimplify(ex), b_, cnt, D26[arg[0]][2], D26[arg[1]][2], D26[arg[2]][2], D26[arg[3]][2]))

# ------------------------------------------------------------------ L
hdr("L. Which reading chronons the machine's turns reach: H, S, T on the sphere (exact in Q(sqrt2))")
class Q2:  # r + s sqrt2, r, s Fractions
    __slots__ = ("r", "s")
    def __init__(s_, r, s=0): s_.r, s_.s = Fr(r), Fr(s)
    def __add__(a, b): return Q2(a.r + b.r, a.s + b.s)
    def __neg__(a): return Q2(-a.r, -a.s)
    def __sub__(a, b): return a + (-b)
    def __mul__(a, b): return Q2(a.r * b.r + 2 * a.s * b.s, a.r * b.s + a.s * b.r)
    def key(a): return (a.r, a.s)
    def __repr__(a): return "%s%+s*sqrt2" % (a.r, a.s) if a.s else str(a.r)
h_ = Q2(0, Fr(1, 2))  # 1/sqrt2
Z0, O1 = Q2(0), Q2(1)
def mat(rows): return [[x if isinstance(x, Q2) else Q2(x) for x in r] for r in rows]
RH = mat([[0, 0, 1], [0, -1, 0], [1, 0, 0]])
RS = mat([[0, -1, 0], [1, 0, 0], [0, 0, 1]])
RT = [[h_, -h_, Z0], [h_, h_, Z0], [Z0, Z0, O1]]
def app(Mx, v): return tuple(sum((Mx[i][j] * v[j] for j in range(3)), Q2(0)) for i in range(3))
start = (Q2(0), Q2(0), Q2(1)); seen = {tuple(t.key() for t in start): ""}
front = [(start, "")]
for depth in range(10):
    nf = []
    for v, wd in front:
        for gname, Gm in (("H", RH), ("S", RS), ("T", RT)):
            nv = app(Gm, v); kk = tuple(t.key() for t in nv)
            if kk not in seen: seen[kk] = gname + wd; nf.append((nv, gname + wd))
    front = nf
print("directions reached from z by words in H, S, T up to depth 10:", len(seen))
def as_key(d):
    out = []
    for t in d:
        t = sp.nsimplify(t); r = t.subs(sp.sqrt(2), 0) if t.has(sp.sqrt(2)) else t; sc = sp.nsimplify((t - r) / s2)
        if not (r.is_rational and sc.is_rational): return None
        out.append((Fr(int(r.p), int(r.q)), Fr(int(sc.p), int(sc.q))))
    return tuple(out)
for kind in ("axis", "A3", "null"):
    ks = [as_key(d[1]) for d in D26 if d[0] == kind]
    hit = [k for k in ks if k is not None and k in seen]
    print("  %-5s %d of %d reached%s" % (kind, len(hit), len(ks), "" if kind != "null" else " (1/sqrt3 is not in Q(sqrt2): never, at any depth, nor over Q(zeta8, 1/p))"))
# exact chronon states and amplitudes at one optimal quadruple, all in Z[zeta8, 1/2]
z8 = sp.exp(I * sp.pi / 4)
Hm = sp.Matrix([[1, 1], [1, -1]]) / s2; Sm = sp.diag(1, I); Tm = sp.diag(1, z8)
GM = {"H": Hm, "S": Sm, "T": Tm}
def chron(word):
    v = k0
    for ch in reversed(word): v = GM[ch] * v
    return sp.simplify(v)
def perp(c): return sp.Matrix([-sp.conjugate(c[1]), sp.conjugate(c[0])])
quad = [((1, 0, 0), "x"), ((0, 1, 0), "y"), ((s2 / 2, s2 / 2, 0), "(x+y)/sqrt2"), ((s2 / 2, -s2 / 2, 0), "(x-y)/sqrt2")]
cs = {}
for d, nm in quad:
    kk = as_key(d); wd = seen[kk]; cc = chron(wd); hh = [sp.nsimplify(sp.expand_complex(t)) for t in hopf(cc)]
    cs[nm] = cc
    print("  reading %-12s word %-6s chi = %s, h(chi) = %s" % (nm, wd, [sp.simplify(t) for t in cc], hh))
Etab = {}
for an, bn in itertools.product(["x", "y"], ["(x+y)/sqrt2", "(x-y)/sqrt2"]):
    tot = 0; amps = []
    for x, y in itertools.product((1, -1), repeat=2):
        ca = cs[an] if x == 1 else perp(cs[an]); cb = cs[bn] if y == 1 else perp(cs[bn])
        amp = sp.simplify((dag(kron(ca, cb)) * S)[0]); amps.append(sp.nsimplify(sp.simplify(amp * sp.conjugate(amp))))
        tot += x * y * amps[-1]
    Etab[an, bn] = sp.nsimplify(sp.simplify(tot)); print("  E(%s, %s) = %s ; P(++,+-,-+,--) = %s" % (an, bn, Etab[an, bn], amps))
Sval = sp.nsimplify(Etab["x", "(x+y)/sqrt2"] + Etab["x", "(x-y)/sqrt2"] + Etab["y", "(x+y)/sqrt2"] - Etab["y", "(x-y)/sqrt2"])
print("  CHSH at x, y, (x+y)/sqrt2, (x-y)/sqrt2:", Sval, "; |S| = 2 sqrt2:", sp.simplify(sp.Abs(Sval) - 2 * s2) == 0)

# ------------------------------------------------------------------ M
hdr("M. CRY-097's optimum (0, pi/4, pi/8, -pi/8) in chronon angle: the eighth turn, up to a phase")
Rp8 = sp.cos(sp.pi / 8) * sp.eye(2) + sp.sin(sp.pi / 8) * m
mp = sp.minimal_polynomial(sp.cos(sp.pi / 8), sp.Symbol("t"))
print("cos(pi/8) minimal polynomial", mp, "(degree 4, real; Q(zeta8) cap R = Q(sqrt2) has degree 2): R(pi/8) is not over Q(zeta8)")
z16 = sp.exp(I * sp.pi / 8)
V = sp.simplify(z16 * Rp8)
Vt = sp.Matrix([[(1 + z8) / 2, -(z8 - 1) / (2 * I)], [(z8 - 1) / (2 * I), (1 + z8) / 2]])
print("zeta16 * R(pi/8) = [[(1+z8)/2, -(z8-1)/2i], [(z8-1)/2i, (1+z8)/2]] in M2(Z[zeta8,1/2]):", ok(sp.simplify((V - Vt).applyfunc(lambda t: sp.expand_complex(t))).norm()))
# is V a word in H, S, T (times a power of zeta8)?  BFS on unitaries over Q(zeta8) numerically, exact check after
def cn(Mx): return np.array(Mx.evalf(30).tolist(), dtype=complex)
Gn = {k: cn(v) for k, v in GM.items()}
target = cn(Vt)
def canon(Mx):
    # strip global phase: make first nonzero entry real positive, round
    flat = Mx.flatten(); k = np.argmax(np.abs(flat) > 1e-9); ph = flat[k] / abs(flat[k])
    return tuple(np.round((Mx / ph).flatten(), 9).view(float))
found = None; seenU = {canon(np.eye(2)): ""}; frontU = [(np.eye(2, dtype=complex), "")]
for depth in range(12):
    nf = []
    for Mx, wd in frontU:
        for gname, Gm in Gn.items():
            NM = Gm @ Mx; kk = canon(NM)
            if kk not in seenU:
                seenU[kk] = gname + wd; nf.append((NM, gname + wd))
                if kk == canon(target): found = gname + wd
    frontU = nf
    if found: break
print("V = zeta8^k * word in H, S, T, word =", found)
if found:
    Wm = sp.eye(2)
    for ch in found: Wm = Wm * GM[ch] if False else Wm
    Wm = sp.eye(2)
    for ch in reversed(found): Wm = GM[ch] * Wm
    rat = sp.simplify(Vt[0, 0] / Wm[0, 0]) if sp.simplify(Wm[0, 0]) != 0 else sp.simplify(Vt[0, 1] / Wm[0, 1])
    print("   exact: V = (%s) * word:" % sp.nsimplify(sp.expand_complex(rat)), ok(sp.simplify((Vt - rat * Wm).applyfunc(sp.expand_complex)).norm()))
print("A(pi/8) = (Z + JZ)/sqrt2 itself has entries 1/sqrt2 in Z[zeta8,1/2]: the reading is exact, only the real turn needs zeta16")

# ------------------------------------------------------------------ N
hdr("N. No signalling with local meetings (detector chronons) and a far turn; exact at rational unit quaternions")
# A: chronon A turned by U_a, then a meeting with detector E_A that copies the z1|z2 label (controlled flip);
# B: turn U_b, then B's meeting with E_B; E_B kept unread. Qubit order (A, B, E_A, E_B).
def quatU(q):
    a, b, c, d = [sp.Rational(t) for t in q]
    return sp.Matrix([[a + I * b, -(c - I * d)], [c + I * d, a - I * b]])
def readdir(Um):  # reading after U in the z1|z2 split is along R(U)^T z: components of U^+ sigma_z U
    return [sp.nsimplify(sp.expand((SIG[j] * Um.H * sz * Um).trace() / 2)) for j in range(3)]
CN = sp.Matrix([[1, 0, 0, 0], [0, 1, 0, 0], [0, 0, 0, 1], [0, 0, 1, 0]])
def perm_op(perm, n=4):
    dim = 2 ** n; P_ = sp.zeros(dim)
    for idx in range(dim):
        bits = [(idx >> (n - 1 - k)) & 1 for k in range(n)]
        nb = [bits[perm[k]] for k in range(n)]
        P_[int("".join(map(str, nb)), 2), idx] = 1
    return P_
Pm = perm_op([0, 2, 1, 3])
CNA = Pm.T * kron(CN, sp.eye(4)) * Pm; CNB = Pm.T * kron(sp.eye(4), CN) * Pm
init = kron(S, kron(k0, k0))
rq = [(1, 0, 0, 0), (0, 1, 0, 0), (sp.Rational(3, 5), sp.Rational(4, 5), 0, 0), (sp.Rational(1, 5), sp.Rational(2, 5), sp.Rational(2, 5), sp.Rational(4, 5)),
      (sp.Rational(2, 7), sp.Rational(3, 7), sp.Rational(6, 7), 0), (sp.Rational(1, 3), sp.Rational(2, 3), 0, sp.Rational(2, 3)),
      (sp.Rational(5, 13), 0, sp.Rational(12, 13), 0), (sp.Rational(1, 9), sp.Rational(4, 9), sp.Rational(-8, 9), 0)]
allok = True; rhos = set(); nchk = 0
for qa in rq:
    Uam = quatU(qa); aV = readdir(Uam)
    for qb in rq:
        Ubm = quatU(qb); bV = readdir(Ubm)
        st = (CNB * kron(sp.eye(2), kron(Ubm, sp.eye(4))) * CNA * kron(Uam, sp.eye(8)) * init).applyfunc(sp.expand)
        rho = sp.zeros(2)
        for r in range(2):
            for c_ in range(2):
                rho[r, c_] = sp.nsimplify(sp.expand(sum(st[(ab << 3) | (bb_ << 2) | (r << 1) | eb] * sp.conjugate(st[(ab << 3) | (bb_ << 2) | (c_ << 1) | eb])
                                                      for ab, bb_, eb in itertools.product((0, 1), repeat=3))))
        rhos.add(tuple(rho))
        adb_ = sum(p * q for p, q in zip(aV, bV))
        for xa, xb in itertools.product((0, 1), repeat=2):
            pr = sp.nsimplify(sp.expand(sum(st[(ab << 3) | (bb_ << 2) | (xa << 1) | xb] * sp.conjugate(st[(ab << 3) | (bb_ << 2) | (xa << 1) | xb])
                                            for ab, bb_ in itertools.product((0, 1), repeat=2))))
            x, y = 1 - 2 * xa, 1 - 2 * xb
            allok &= sp.simplify(pr - (1 - x * y * adb_) / 4) == 0; nchk += 1
print("settings: %d x %d rational unit quaternions; reduced states of E_A met: %s" % (len(rq), len(rq), [list(r) for r in rhos]))
print("detectors' joint law = (1 - x y a.b)/4 with a, b = R(U)^T z, %d exact checks:" % nchk, allok)
print("by hand for every U_a, U_b: tr_B of (1 x V) rho (1 x V)^+ = tr_B rho for unitary V (CRY-2029 A); the meeting at B acts on B, E_B only")

print("\nelapsed %.1f s" % (time.time() - T0))

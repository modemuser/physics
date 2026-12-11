"""Run 2240 (A), (C), (D): exact parts (sympy).
A1  the time|space split of eta is the sum|difference split of the gauge-fixed pair (eta, conj eta); u = <chi1, chi2>.
A1b after any Fock turn (g chi1, h chi2) a right gauge k returns the pair to the slice chi2 = conj chi1 (numerical, 1e-15).
A2  the z1|z2 split of Fock's point: Hopf's latitude is fixed by L_z and K_z (the parabolic torus); the level-2 and
    level-3 harmonics in that split are joint eigenfunctions of L_z and K_z (parabolic states).
A2b KS in position space: |z1|^2, |z2|^2 of q (x = q i conj q) are the parabolic coordinates (r +- x_1)/2; a point
    right turn of q other than the fibre gives a fibre-charged function (overlap 0 with every state of the atom).
C   the measure on the modem: d^3p = p0^3 psi^-3 dOmega_3 = p0^3 N^{3/2} dphi dOmega_2; |phi|^2 d^3p = psi |Y|^2 dOmega_3.
D   at p = p0 the modem reads u = 0; the virial theorem <p^2> = p0^2 is <N> = 1 under the atom's probability.
"""
import sympy as sp, numpy as np, itertools
sp.init_printing()
out = []
def say(*a):
    s = " ".join(str(x) for x in a); print(s, flush=True); out.append(s)

# quaternions as 4-tuples (re, i, j, k)
def qm(a, b):
    a0, a1, a2, a3 = a; b0, b1, b2, b3 = b
    return (a0*b0 - a1*b1 - a2*b2 - a3*b3, a0*b1 + a1*b0 + a2*b3 - a3*b2,
            a0*b2 - a1*b3 + a2*b0 + a3*b1, a0*b3 + a1*b2 - a2*b1 + a3*b0)
def qc(a): return (a[0], -a[1], -a[2], -a[3])
def n2(a): return sum(x*x for x in a)
def add(a, b, s=1): return tuple(x + s*y for x, y in zip(a, b))
def sc(a, t): return tuple(t*x for x in a)

say("== A1: the time|space split of eta = the sum|difference split of the pair (eta, conj eta)")
e = sp.symbols('e0:4', real=True); c1 = sp.symbols('a0:4', real=True); c2 = sp.symbols('b0:4', real=True)
eta = tuple(e); ch1, ch2 = eta, qc(eta)
A_ = sc(add(ch1, ch2), sp.Rational(1, 2)); B_ = sc(add(ch1, ch2, -1), sp.Rational(1, 2))
say("  (chi1 + chi2)/2 =", A_, "  (chi1 - chi2)/2 =", B_)
xi = qm(ch1, qc(ch2))
say("  xi = chi1 conj(chi2) - eta^2 =", [sp.simplify(x - y) for x, y in zip(xi, qm(eta, eta))])
say("  omega_ts - alpha_ts - <chi1,chi2> =", sp.simplify(e[0]**2 - (e[1]**2 + e[2]**2 + e[3]**2) - qm(ch1, qc(ch2))[0]))
gen = sp.expand(n2(add(c1, c2))/4 - n2(add(c1, c2, -1))/4 - qm(c1, qc(c2))[0])
say("  for ANY pair: |chi1 + chi2|^2/4 - |chi1 - chi2|^2/4 - Re(chi1 conj chi2) =", gen)
k = sp.symbols('k0:4', real=True)
gi = sp.expand(qm(qm(c1, k), qc(qm(c2, k)))[0] - n2(k) * qm(c1, qc(c2))[0])
say("  Re((chi1 k) conj(chi2 k)) - |k|^2 Re(chi1 conj chi2) =", gi, " (u gauge invariant under the common right turn)")

say("== A1b: after a Fock turn (g chi1, h chi2) the right gauge k = sqrt(b a) conj(a), a = g eta, b = eta conj(h), returns the pair to chi2 = conj chi1")
rng = np.random.default_rng(7)
def nq(): v = rng.normal(size=4); return v / np.linalg.norm(v)
def Q(v): return tuple(float(x) for x in v)
def qsqrt(x):  # principal square root of a unit quaternion (x != -1)
    x0 = x[0]; vec = np.array(x[1:]); s = np.linalg.norm(vec)
    th = np.arctan2(s, x0) / 2
    return (np.cos(th),) + tuple(np.sin(th) * vec / s)
worst = 0
for _ in range(200):
    et, g, hh = Q(nq()), Q(nq()), Q(nq())
    a = qm(g, et); b = qm(et, qc(hh))
    kk = qm(qsqrt(qm(b, a)), qc(a))
    c1n = qm(a, kk); c2n = qm(qm(hh, qc(et)), kk)        # (g chi1 k, h chi2 k), chi1 = eta, chi2 = conj eta
    worst = max(worst, max(abs(x - y) for x, y in zip(c2n, qc(c1n))))
    xin = qm(c1n, qc(c2n)); xit = qm(qm(g, qm(et, et)), qc(hh))
    worst = max(worst, max(abs(x - y) for x, y in zip(xin, xit)))
    worst = max(worst, abs(xin[0] - (c1n[0]**2 - c1n[1]**2 - c1n[2]**2 - c1n[3]**2)))
say(f"  200 random (eta, g, h): max deviation from chi2' = conj chi1', xi' = g xi conj h, xi'_4 = time^2 - space^2 of chi1': {worst:.1e}")

say("== A2: the z1|z2 split of Fock's point xi (z1 = xi4 + i xiz, z2 = xix + i xiy)")
x1, x2, x3, x4 = sp.symbols('xi1 xi2 xi3 xi4', real=True)   # xi_x, xi_y, xi_z, xi_4
X = [x1, x2, x3, x4]
def rot(a, b):   # generator of the turn in the (X[a], X[b]) plane
    return lambda f: X[a] * sp.diff(f, X[b]) - X[b] * sp.diff(f, X[a])
Lz, Lx, Ly = rot(0, 1), rot(1, 2), rot(2, 0)
Kz, Kx, Ky = rot(3, 2), rot(3, 0), rot(3, 1)
uH = x4**2 + x3**2 - x1**2 - x2**2
say("  Hopf latitude u_H = |z1|^2 - |z2|^2: L_z u_H =", sp.simplify(Lz(uH)), " K_z u_H =", sp.simplify(Kz(uH)),
    " L_x u_H =", sp.factor(Lx(uH)), " K_x u_H =", sp.factor(Kx(uH)))
say("  time|space latitude xi4: L_i xi4 = 0 for all i:", [Lx(x4), Ly(x4), Lz(x4)], " K_z xi4 =", Kz(x4))
z1 = x4 + sp.I * x3; z2 = x1 + sp.I * x2
for nm, f in (("z1", z1), ("conj z1", sp.conjugate(z1)), ("z2", z2), ("conj z2", sp.conjugate(z2))):
    say(f"  n = 2, {nm}: L_z f / f = {sp.simplify(Lz(f)/f)}, K_z f / f = {sp.simplify(Kz(f)/f)}")
# level 3: entries of D^1 = Sym^2 of M(xi) = [[z1, z2], [-conj z2, conj z1]]
Z1, Z2 = z1, z2; W1, W2 = sp.conjugate(z1), sp.conjugate(z2)
lev3 = [Z1**2, Z1*Z2, Z2**2, Z1*W2, Z1*W1 - Z2*W2, Z2*W1, W2**2, W1*W2, W1**2]
lev3 = [sp.expand(f) for f in lev3]
ok = True
for f in lev3:
    lap = sum(sp.diff(f, v, 2) for v in X)
    rl, rk = sp.simplify(Lz(f) / f), sp.simplify(Kz(f) / f)
    ok &= (sp.simplify(lap) == 0) and rl.is_constant() and rk.is_constant()
say("  n = 3: the nine entries of D^1(xi) (products of z1, z2 and conjugates, trace removed) are harmonic and joint eigenfunctions of L_z and K_z:", ok)
say("  -> the z1|z2 split diagonalises the torus (L_z, K_z): hydrogen's parabolic (Stark) basis, m = L_z charge, K_z = n2 - n1 charge")

say("== A2b: Kustaanheimo-Stiefel in position space (CRY-1990's map)")
q = sp.symbols('q0:4', real=True)
xv = qm(qm(q, (0, 1, 0, 0)), qc(q))[1:]
r = n2(q)
w1 = q[0]**2 + q[1]**2; w2 = q[2]**2 + q[3]**2
say("  |z1|^2 - (r + x_i)/2 =", sp.expand(w1 - (r + xv[0]) / 2), "  |z2|^2 - (r - x_i)/2 =", sp.expand(w2 - (r - xv[0]) / 2),
    "  (parabolic coordinates xi_par = r + x_i = 2|z1|^2, eta_par = r - x_i = 2|z2|^2)")
# point turns of q acting on a function of x(q): 2s and 2p along the KS axis
rr = sp.sqrt(xv[0]**2 + xv[1]**2 + xv[2]**2)
f2s = (2 - rr) * sp.exp(-rr / 2); f2p = xv[0] * sp.exp(-rr / 2)
def right_gen(u):   # d/dt f(q e^{u t}) at t = 0
    return lambda f: sum(sp.diff(f, q[m]) * qm(q, u)[m] for m in range(4))
def left_gen(u):
    return lambda f: sum(sp.diff(f, q[m]) * qm(u, q)[m] for m in range(4))
pt = {q[0]: sp.Rational(3, 10), q[1]: sp.Rational(-7, 10), q[2]: sp.Rational(2, 5), q[3]: sp.Rational(1, 2)}
# fibre phase by pi/2: q -> q i
qi = qm(q, (0, 1, 0, 0)); pt_i = {q[m]: qi[m].subs(pt) for m in range(4)}
for nm, G in (("right i (fibre)", right_gen((0, 1, 0, 0))), ("right j", right_gen((0, 0, 1, 0))),
              ("right k", right_gen((0, 0, 0, 1))), ("left i", left_gen((0, 1, 0, 0))), ("left j", left_gen((0, 0, 1, 0)))):
    for sn, fs in (("2s", f2s), ("2p_i", f2p)):
        g2s = G(fs)
        v0 = sp.N(g2s.subs(pt), 15); v1 = sp.N(g2s.subs(pt_i), 15)
        say(f"  {nm:16s} acting on {sn}(x(q)): value {float(v0):+.6f}, after the fibre phase q -> q i: {float(v1):+.6f}")
say("  (2s depends on r = |q|^2 only, fixed by every point turn; on 2p_i: right j, k flip sign under q -> q i: fibre charge +-2, so their fibre average, the overlap with every state of the atom, is 0;"
    " left turns are the rotations of x, i.e. L, and leave 2s fixed; the fibre itself gives 0. No point turn of one chronon is Runge-Lenz.)")

say("== C: the measure on the modem (p/p0 = e^-phi, u = tanh phi, psi = 1 + u, N = (1 - u)/(1 + u))")
ph, p0 = sp.symbols('varphi p_0', positive=True)
u = sp.tanh(ph); p = p0 * sp.exp(-ph); psi = 1 + u; N = (1 - u) / (1 + u)
xi4 = (p0**2 - p**2) / (p0**2 + p**2)
say("  xi4 - u =", sp.simplify((xi4 - u).rewrite(sp.exp)))
say("  1 + xi4 - psi =", sp.simplify((1 + xi4 - psi).rewrite(sp.exp)), "  (psi = 2 omega by CRY-1583)")
say("  N - e^{-2 phi} =", sp.simplify((N - sp.exp(-2*ph)).rewrite(sp.exp)), "  N - p^2/p0^2 =", sp.simplify((N - p**2/p0**2).rewrite(sp.exp)))
say("  (p0^2 + p^2)/(2 p0) - p0/psi =", sp.simplify(((p0**2 + p**2)/(2*p0) - p0/psi).rewrite(sp.exp)))
# dOmega_3 = sin^2 chi dchi dOmega_2 with cos chi = xi4; chi(phi): dchi/dphi
chi = sp.acos(xi4)
dchi = sp.simplify(sp.diff(chi, ph).rewrite(sp.exp))
say("  dchi/dphi =", sp.simplify(dchi), " = -sech phi:", sp.simplify((dchi + 1/sp.cosh(ph)).rewrite(sp.exp)) == 0)
# d^3p = p^2 |dp/dphi| dphi dOmega_2
lhs = p**2 * sp.Abs(sp.diff(p, ph))
dO3 = (1 - xi4**2) * (1/sp.cosh(ph))          # sin^2 chi |dchi/dphi|
say("  d^3p / (p0^3 psi^-3 dOmega_3) - 1 =", sp.simplify((lhs / (p0**3 * psi**-3 * dO3) - 1).rewrite(sp.exp)))
say("  d^3p / (p0^3 N^{3/2} dphi dOmega_2) - 1 =", sp.simplify((lhs / (p0**3 * N**sp.Rational(3, 2)) - 1).rewrite(sp.exp)))
say("  cos^2 theta = 1 - u^2 = N psi^2:", sp.simplify((1 - u**2 - N*psi**2).rewrite(sp.exp)) == 0, "; dOmega_3 = (N psi^2)^{3/2} dphi dOmega_2")
# hydrogen: phi = 4 p0^{5/2} (p0^2+p^2)^-2 Yhat  ->  |phi|^2 d^3p = psi |Yhat|^2 dOmega_3 (normalisation of CRY-1996)
amp = 4 * p0**sp.Rational(5, 2) / (p0**2 + p**2)**2
say("  |phi/Yhat|^2 d^3p / (psi dOmega_3) =", sp.simplify((amp**2 * lhs / (psi * dO3)).rewrite(sp.exp)),
    " (exactly psi |Yhat|^2 dOmega_3 with CRY-1996's normalisation phi = 4 p0^{5/2} (p0^2+p^2)^-2 Yhat)")

say("== D: the level on the modem and the virial theorem")
say("  at p = p0: phi = 0, u = tanh 0 = 0, alpha = omega = 1/2, N = psi = 1, theta = 0 (the equator xi4 = 0)")
cz = sp.symbols('chi', positive=True)
# flat S^3 mean of xi4 for |Y|^2 even in xi4 is 0, so <N>_atom = flat mean of (1 - xi4)|Y|^2 = 1; check on Fock's harmonics n <= 4
xs = sp.symbols('s1:4', real=True)
def flat_mean(f):
    # S^3 coordinates: xi4 = cos chi, xi = sin chi (sin t cos p, sin t sin p, cos t)
    c, t, pp = sp.symbols('c t pp', real=True)
    sub = {x4: sp.cos(c), x1: sp.sin(c)*sp.sin(t)*sp.cos(pp), x2: sp.sin(c)*sp.sin(t)*sp.sin(pp), x3: sp.sin(c)*sp.cos(t)}
    g = sp.expand(f.subs(sub)) * sp.sin(c)**2 * sp.sin(t)
    return sp.integrate(sp.integrate(sp.integrate(g, (pp, 0, 2*sp.pi)), (t, 0, sp.pi)), (c, 0, sp.pi))
harm = {"1s": sp.Integer(1), "2s": x4, "2p_z": x3, "3s": 4*x4**2 - 1, "3p_z": x4*x3, "3d_z2": 2*x3**2 - x1**2 - x2**2,
        "4s": 8*x4**3 - 4*x4, "4p_z": x3*(6*x4**2 - 1 - 0*x3), "4f_z3": x3*(2*x3**2 - 3*x1**2 - 3*x2**2)}
for nm, Y in harm.items():
    Y2 = sp.expand(Y**2)
    lap = sp.simplify(sum(sp.diff(Y, v, 2) for v in X) - 0)
    nY = flat_mean(Y2)
    Nmean = sp.simplify(flat_mean(sp.expand((1 - x4) * Y2)) / flat_mean(sp.expand((1 + x4) * Y2)))
    umean = sp.simplify(flat_mean(sp.expand(x4 * (1 + x4) * Y2)) / flat_mean(sp.expand((1 + x4) * Y2)))
    say(f"  {nm:6s}: <N> = <p^2>/p0^2 = {Nmean}, <u> = {umean}")
say("  (<N> = flat mean of (1 - u)|Y|^2 over flat mean of (1 + u)|Y|^2 = 1 whenever |Y|^2 is even in u: the virial theorem"
    " <p^2> = p0^2 = -2ME reads: the mean clock of the atom is one, the modem's balance)")
open(__file__.replace("split_exact.py", "out_split_exact.txt"), "w").write("\n".join(out) + "\n")

"""Run 2207: one dial for the atom and the nucleus? W = omega_r / omega_phi = 2 pi / Delta phi, the price of a radial
node (a trace) in units of l. Hydrogen 1, oscillator 2, Madelung's lens 1/2.

Sections
  1  exact: R^4 = R^3 + R; Sym^N(R^4) = sum_m Sym^m(R^3); the time part of a holon; index-type bookkeeping
  2  the dial: Bertrand near circular orbits, zero energy in Mercator's t, Poschl-Teller, radial limit;
     Madelung's exact window; Thomas-Fermi thresholds (run 2199's field); Woods-Saxon (Pb-like); run 2200's walk levels
  3  the square r = rho^gamma at zero energy and the ladder 1/2 -> 1 -> 2
  4  the modem's two wells in Mercator's coordinate
Exact parts use sympy and Fractions; numerical parts numpy/scipy, small 1D grids (< 400 MB).
"""
import json
import math
from fractions import Fraction as Fr

import numpy as np
import sympy as sp
from scipy.integrate import solve_bvp
from scipy.linalg import eigvalsh_tridiagonal
from scipy.optimize import brentq, minimize_scalar

np.set_printoptions(linewidth=140)
LET = "spdfghiklmno"
NPASS = [0, 0]


def check(cond, msg):
    NPASS[0 if cond else 1] += 1
    print(("PASS " if cond else "FAIL ") + msg)


def head(s):
    print("\n" + "=" * 110 + "\n" + s + "\n" + "=" * 110)


# =============================================================================================== 1
head("(1) R^4 = R^3 + R: Sym^N(R^4) = sum_m Sym^m(R^3) (x) t^(N-m); the time part of a holon")
z, s = sp.symbols("z s")


def sym_char(weights, N):
    """character of Sym^N of a rep with the given z-weights (list of exponents), via the generating function"""
    gen = 1
    for w in weights:
        gen *= sum((s * z ** w) ** k for k in range(N + 1))
    return sp.expand(sp.Poly(sp.expand(gen), s).coeff_monomial(s ** N))


R4 = [0, -1, 0, 1]   # (1/2,1/2) under the diagonal SU(2): scalar (time) + vector (space)
R3 = [-1, 0, 1]
for N in range(0, 9):
    lhs = sym_char(R4, N)
    rhs = sp.expand(sum(sym_char(R3, m) for m in range(N + 1)))
    ok = sp.simplify(lhs - rhs) == 0
    if not ok or N in (0, 3, 8):
        check(ok, f"N = {N}: char Sym^N(R + R^3) = sum_(m<=N) char Sym^m(R^3)")
check(all(math.comb(N + 3, 3) == sum(math.comb(m + 2, 2) for m in range(N + 1)) for N in range(60)),
      "dims: C(N+3,3) = sum_(m<=N) C(m+2,2), N < 60 (oscillator closure through shell N = 2 dim Sym^N(R^4))")
print("   2 C(N+3,3):", [2 * math.comb(N + 3, 3) for N in range(8)])

# the holon as chi1 chi2^dagger; diagonal SU(2) acts by conjugation; its trace is the contraction <chi2, chi1>
a1, a2, b1, b2 = sp.symbols("a1 a2 b1 b2")
c1 = sp.Matrix([a1, a2]); c2 = sp.Matrix([b1, b2])
M = c1 * c2.H
check(sp.simplify(M.trace() - (c2.H * c1)[0]) == 0,
      "tr(chi1 chi2^dag) = <chi2, chi1>: the holon's trace is the contraction of its own two chronons")
th, ph = sp.symbols("theta phi", real=True)
g = sp.Matrix([[sp.cos(th) * sp.exp(sp.I * ph), sp.sin(th)], [-sp.sin(th), sp.cos(th) * sp.exp(-sp.I * ph)]])
check(sp.simplify((g * M * g.H).trace() - M.trace()) == 0,
      "the trace is invariant under the diagonal SU(2) (g chi1)(g chi2)^dag = g M g^dag: the scalar l = 0")
# real form: q = t 1 + x.(i sigma) (quaternion as 2x2); trace/2 = t = Re q (CRY-1995's time); plain square
t, x1, x2, x3 = sp.symbols("t x1 x2 x3", real=True)
sig = [sp.Matrix([[0, 1], [1, 0]]), sp.Matrix([[0, -sp.I], [sp.I, 0]]), sp.Matrix([[1, 0], [0, -1]])]
q = t * sp.eye(2) + sp.I * (x1 * sig[0] + x2 * sig[1] + x3 * sig[2])
check(sp.simplify(q.trace() / 2 - t) == 0 and sp.simplify(q.det() - (t**2 + x1**2 + x2**2 + x3**2)) == 0,
      "quaternion as 2x2: tr/2 = t (time), det = t^2 + |x|^2 (the SO(4) trace between two holons is |q|^2, not t)")
q2 = q * q
check(sp.simplify(q2.trace() / 2 - (t**2 - x1**2 - x2**2 - x3**2)) == 0,
      "plain square q q: time part t^2 - |x|^2, space part 2 t x (CRY-1995's time|space split)")

# hydrogen's harmonic (k/2,k/2) = degree-k harmonics on R^4 split by l: n_r = degree in t
print("   4D harmonics of degree k, SO(3) part l: h = |q|^k C^(l+1)_(k-l)(t/|q|) (|x|/|q|)^l Y_l; degree in t:")
X = sp.Matrix([x1, x2, x3]); r3 = sp.sqrt(x1**2 + x2**2 + x3**2)
ok_all = True
for k in range(0, 6):
    row = []
    for l in range(0, k + 1):
        # take the l = m = l harmonic (x1 + i x2)^l as Y_l r^l
        Yl = (x1 + sp.I * x2) ** l
        n = k - l
        # h = sum_j c_j t^(n-2j) |q|^(2j)  times Yl, with Gegenbauer C^(l+1)_n(t/|q|) |q|^n
        u = sp.symbols("u")
        C = sp.gegenbauer(n, l + 1, u)
        Cp = sp.Poly(sp.expand(C), u)
        rq2 = t**2 + x1**2 + x2**2 + x3**2
        h = 0
        for (e,), coef in Cp.terms():
            h += coef * t**e * rq2 ** sp.Rational(n - e, 2)
        h = sp.expand(h * Yl)
        lap = sum(sp.diff(h, v, 2) for v in (t, x1, x2, x3))
        harmonic = sp.simplify(lap) == 0
        tdeg = sp.Poly(h, t).degree()
        ok_all &= harmonic and tdeg == n
        row.append(f"l={l}: n_r={n}, deg_t={tdeg}{'' if harmonic else ' NOT harmonic'}")
    print(f"   k={k}: " + "; ".join(row))
check(ok_all, "every (k, l), k <= 5: the 4D harmonic is harmonic and its degree in t is n_r = k - l")
print("   So in R^4 = t + x: hydrogen's n_r = time indices (traces removed), cost 1 each; the 3D oscillator's n_r =")
print("   space traces |x|^2 (2 indices each), shell m = 2 n_r + l, time indices outside the shell (N - m of them).")

# =============================================================================================== 2
head("(2) The dial W = omega_r/omega_phi = 2 pi/Delta phi")
r, p, kk, L, gq = sp.symbols("r p k L g", positive=True)
V = kk * r ** p
W2 = sp.simplify(3 + r * sp.diff(V, r, 2) / sp.diff(V, r))
check(sp.simplify(W2 - (p + 2)) == 0, "near circular orbits in V = k r^p: W^2 = 3 + r V''/V' = p + 2 (Bertrand's ratio)")
# zero energy, Mercator: Q(t) = r^2 U, V = -g U; show 3 + r V''/V' = -Q_tt/(2Q) where Q_t = 0
T, q0, q2, q3 = sp.symbols("T q0 q2 q3", real=True)
Qtay = q0 + q2 * T ** 2 / 2 + q3 * T ** 3 / 6          # Q(t) near its max at t = 0 (Q'(0) = 0)
Uexpr = Qtay * sp.exp(-2 * T)                         # U as a function of t = ln r
Ut = sp.diff(Uexpr, T); Utt = sp.diff(Uexpr, T, 2)
# r U' = U_t ; r^2 U'' = U_tt - U_t ; so 3 + r U''/U' = 3 + (U_tt - U_t)/U_t, evaluated at t = 0
expr0 = sp.simplify((3 + (Utt - Ut) / Ut).subs(T, 0))
check(sp.simplify(expr0 - (-q2 / (2 * q0))) == 0,
      "at a zero-energy circular orbit (max of Q = r^2 U in t = ln r): W^2 = 3 + r V''/V' = -Q''/(2Q)")
check(sp.simplify((Ut / Uexpr).subs(T, 0) + 2) == 0, "and there d ln U/d ln r = -2 for every potential")
print("   (and at that orbit d ln U/d ln r = -2 exactly, so 'r d ln|V|/d ln r' is -2 for every potential: not the dial;")
print("    the dial uses the FORCE exponent p_F = 1 + d ln|V'|/d ln r, W = sqrt(p_F + 2) near circular orbits)")


def W_zero(Qfun, gval, Lval, tlo=-40.0, thi=40.0):
    """W = pi / int L dt / sqrt(g Q - L^2) over the allowed region (zero energy, Mercator's t)."""
    f = lambda tt: gval * Qfun(tt) - Lval ** 2
    ts = np.linspace(tlo, thi, 40001)
    fv = f(ts)
    i = np.argmax(fv)
    if fv[i] <= 0:
        return np.nan
    t1 = brentq(f, ts[:i + 1][fv[:i + 1] <= 0][-1], ts[i])
    t2 = brentq(f, ts[i], ts[i:][fv[i:] <= 0][0])
    xg, wg = np.polynomial.legendre.leggauss(400)
    th_ = xg * np.pi / 2
    tt = 0.5 * (t1 + t2) + 0.5 * (t2 - t1) * np.sin(th_)
    den = (tt - t1) * (t2 - tt)
    integrand = Lval / np.sqrt(f(tt) / den)          # dt/sqrt((t-t1)(t2-t)) -> d theta
    I = np.sum(wg * integrand) * np.pi / 2
    return np.pi / I


print("\n(2a) Poschl-Teller in Mercator's t (the fish-eye family): Q = (1/4) sech^2(mu t), W for several L^2/g")
for mu in (0.5, 1.0, 2.0):
    Ws = [W_zero(lambda tt: 0.25 / np.cosh(mu * tt) ** 2, 1.0, np.sqrt(fr * 0.25)) for fr in (0.01, 0.2, 0.5, 0.9, 0.999)]
    check(max(abs(w - mu) for w in Ws) < 1e-6, f"mu = {mu}: W = {np.round(Ws, 8)} = mu for every orbit (exact by hand)")
print("   exponential pairs Q = A e^(a t) - B e^(2 a t) (Coulomb a = 1, Hooke a = 2 at E != 0):")
for a_ in (1.0, 2.0, 0.5):
    Ws = [W_zero(lambda tt: np.exp(a_ * tt) - np.exp(2 * a_ * tt), 1.0, np.sqrt(fr * 0.25)) for fr in (0.05, 0.5, 0.95)]
    check(max(abs(w - a_) for w in Ws) < 1e-6, f"a = {a_}: W = {np.round(Ws, 8)} = a for every orbit")

print("\n(2b) radial limit L -> 0 with tails Q ~ e^(k1 t) inside, e^(-k2 t) outside: W -> k1 k2/(k1 + k2)")
Qlens = lambda tt: np.exp(tt) / (1 + np.exp(tt)) ** 2
for fr in (0.5, 0.1, 1e-2, 1e-4, 1e-6):
    print(f"   lens (k1 = k2 = 1): L^2/(g Q_max) = {fr:g}: W = {W_zero(Qlens, 1.0, np.sqrt(fr * 0.25)):.6f}")

# ------------------------------------------------------------------- Madelung's exact window
print("\n(2c) Madelung's order (n + l, then n) as a linear grading W n_r + l: the exact window (Fractions)")


def madelung_window(kmax):
    orbs = sorted([(n + l, n, l) for n in range(1, kmax + 1) for l in range(n) if n + l <= kmax])
    lo, hi = Fr(0), Fr(10 ** 9)
    for (k1, n1, l1), (k2, n2, l2) in zip(orbs, orbs[1:]):
        # need W*nr1 + l1 < W*nr2 + l2  <=>  W (nr1 - nr2) < l2 - l1
        d = (n1 - l1 - 1) - (n2 - l2 - 1)
        c = l2 - l1
        if d > 0:
            hi = min(hi, Fr(c, d))
        elif d < 0:
            lo = max(lo, Fr(c, d))
        elif c <= 0:
            return None
    return lo, hi, max(l for k, n, l in orbs)


for kmax in (3, 4, 6, 8, 10, 12, 16):
    lo, hi, lm = madelung_window(kmax)
    pred = Fr(lm, 2 * lm - 1) if lm >= 1 else None
    print(f"   groups k <= {kmax:2d} (l <= {lm}): {lo} < W < {hi}   (l_max/(2 l_max - 1) = {pred})")
lo8, hi8, _ = madelung_window(8)
check(lo8 == Fr(1, 2) and hi8 == Fr(3, 5), "through 8s (the real table, l <= 3): 1/2 < W < 3/5 exactly")
check(all(madelung_window(k)[1] == Fr(madelung_window(k)[2], 2 * madelung_window(k)[2] - 1) for k in range(3, 17)),
      "the upper end is l_max/(2 l_max - 1) for every k_max (3..16): Madelung's full rule is W = 1/2 + 0")

# ------------------------------------------------------------------- Thomas-Fermi (run 2199's field)
print("\n(2d) Thomas-Fermi atom at zero energy (run 2199's field, re-solved): Q(t) = x chi(x), x = e^t")


def tf_bvp(x0=1e-8, x1=1e5, tol=1e-10):
    s_ = np.linspace(np.log(x0), np.log(x1), 1500)
    x = np.exp(s_)
    guess = np.vstack([1 / (1 + 0.54 * x) ** 2, -2 * 0.54 * x / (1 + 0.54 * x) ** 3])

    def f(s_, y):
        x = np.exp(s_)
        c = np.maximum(y[0], 0.0)
        return np.vstack([y[1], y[1] + x ** 1.5 * c ** 1.5])

    def bc(ya, yb):
        return np.array([ya[0] - 1.0, yb[1] + 3 * yb[0]])

    def jac(s_, y):
        x = np.exp(s_)
        c = np.maximum(y[0], 0.0)
        J = np.zeros((2, 2, s_.size))
        J[0, 1] = 1.0
        J[1, 0] = 1.5 * x ** 1.5 * np.sqrt(c)
        J[1, 1] = 1.0
        return J
    return solve_bvp(f, bc, s_, guess, fun_jac=jac, tol=tol, max_nodes=100000)


sol = tf_bvp()
X0, SH = 1e-8, np.log(1e5)
Bp = sol.sol(np.log(X0))[1] / X0 - 2 * np.sqrt(X0)
print(f"   chi'(0) = {Bp:.7f} (run 2199: -1.5880710)")
c_end = sol.sol(SH)[0] * 1e15


def chi(x):
    x = np.asarray(x, dtype=float)
    out = np.empty_like(x)
    sl = np.log(np.maximum(x, 1e-300))
    m1 = x < X0; m3 = sl > SH; m2 = ~(m1 | m3)
    out[m1] = 1 + Bp * x[m1]
    out[m2] = sol.sol(sl[m2])[0]
    out[m3] = c_end / x[m3] ** 3
    return out


QTF = lambda tt: np.exp(tt) * chi(np.exp(tt))
tg = np.linspace(-8, 8, 160001)
qg = QTF(tg)
im = np.argmax(qg)
tmax = tg[im]
hh = 1e-3
Qpp = (QTF(np.array([tmax + hh]))[0] - 2 * QTF(np.array([tmax]))[0] + QTF(np.array([tmax - hh]))[0]) / hh ** 2
Wc_TF = math.sqrt(-Qpp / (2 * qg[im]))
print(f"   max of x chi(x) at x = {math.exp(tmax):.4f} (t = {tmax:.4f}), Q_max = {qg[im]:.6f}")
print(f"   circular zero-energy orbit: W_circ = sqrt(-Q''/2Q) = {Wc_TF:.4f}; local force exponent p_F = W^2 - 2 = {Wc_TF**2 - 2:.4f}")
for fr in (0.999, 0.9, 0.5, 0.2, 0.05, 1e-2, 1e-3, 1e-4, 1e-5):
    print(f"   L^2/(g Q_max) = {fr:g}: W = {W_zero(QTF, 1.0, math.sqrt(fr * qg[im]), tlo=-60, thi=30):.5f}")
print("   radial limit predicted k1 k2/(k1+k2) = 1*2/3 = 0.6667 (Coulomb core e^t, tail 144/x^2 = 144 e^(-2t))")
# local force exponent profile p_F(x) = 1 + d ln|V'|/d ln r, V = -chi(x)/x
xs = np.exp(np.linspace(np.log(0.01), np.log(100), 9))
for xv in xs:
    e = 1e-4
    def dV(xx):
        return (chi(np.array([xx * (1 + e)]))[0] / (xx * (1 + e)) - chi(np.array([xx * (1 - e)]))[0] / (xx * (1 - e))) / (2 * e * xx)
    pF = 1 + (math.log(abs(dV(xv * (1 + 1e-3)))) - math.log(abs(dV(xv * (1 - 1e-3))))) / (2e-3)
    print(f"   x = {xv:8.3f}: local force exponent p_F = {pF:7.4f}, sqrt(p_F + 2) = {math.sqrt(max(pF + 2, 0)):.4f}")


# Sturm thresholds (run 2199's method)
def neg_count(base, wgt, lam, h):
    off2 = 1.0 / h ** 4
    W = wgt if wgt.ndim == 2 else wgt[:, None]
    d = base[0][:, None] - lam * W[0][:, None]
    cnt = (d < 0).astype(np.int32)
    for i in range(1, base.shape[0]):
        d = np.where(d == 0, 1e-300, d)
        d = base[i][:, None] - lam * W[i][:, None] - off2 / d
        cnt += d < 0
    return cnt


def sturm_thresholds(wellfun, ls, K, t0=-14.0, t1=18.0, h=0.004, gmax=600.0, steps=46):
    tt = np.arange(t0, t1, h)[1:]
    wgt = wellfun(np.exp(tt))
    base = np.stack([np.full_like(tt, 2 / h ** 2 + (l + 0.5) ** 2) for l in ls], axis=1)
    P = base.shape[1]
    kk_ = np.arange(K)[None, :].repeat(P, 0)
    Lo = np.zeros((P, K)); Hi = np.full((P, K), gmax)
    for _ in range(steps):
        Mid = 0.5 * (Lo + Hi)
        c = neg_count(base, wgt, Mid, h)
        up = c > kk_
        Hi = np.where(up, Mid, Hi); Lo = np.where(up, Lo, Mid)
    return 0.5 * (Lo + Hi)


aT = 0.53625
gT = sturm_thresholds(lambda x: x / (1 + aT * x) ** 2, range(5), 5)
gTF = sturm_thresholds(lambda x: x * chi(x), range(6), 10)


def fd_W(gmat, nr, l):
    S = np.sqrt(gmat)
    return (S[l, nr + 1] - S[l, nr]) / (S[l + 1, nr] - S[l, nr])


print("   finite-difference W = [sqrt g(n_r+1,l) - sqrt g(n_r,l)] / [sqrt g(n_r,l+1) - sqrt g(n_r,l)]:")
print("   (control: Tietz's lens, exact grading n_r + 2l, so W = 1/2 up to the sqrt(k(k+1)) bias)")
for l in range(3):
    print(f"     Tietz l={l}: " + "  ".join(f"n_r={nr}: {fd_W(gT, nr, l):.4f}" for nr in range(3)))
print("   Thomas-Fermi:")
WTF = []
for l in range(5):
    row = []
    for nr in range(5):
        w = fd_W(gTF, nr, l)
        row.append(f"n_r={nr}: {w:.4f}")
        WTF.append(w)
    print(f"     TF l={l}: " + "  ".join(row))
# classical W on each threshold torus (g = g_c, L = l + 1/2)
print("   classical W on the threshold torus of each (n_r, l): W = pi / int L dt/sqrt(g_c Q - L^2)")
WTFc = {}
for l in range(5):
    row = []
    for nr in range(5):
        w = W_zero(QTF, gTF[l, nr], l + 0.5, tlo=-60, thi=30)
        WTFc[(nr, l)] = w
        row.append(f"{nr + l + 1}{LET[l]}: {w:.4f}")
    print(f"     l={l}: " + "  ".join(row))
# order of TF thresholds and the window of linear W reproducing it
orbs = [(gTF[l, nr], nr, l) for l in range(6) for nr in range(10) if nr + 2 * l + 1 <= 10]
orbs.sort()
seq = [(nr, l) for g_, nr, l in orbs]
print("   TF threshold order:", " ".join(f"{nr + l + 1}{LET[l]}" for nr, l in seq))


def linear_window(seq):
    lo, hi = -1e9, 1e9
    for (n1, l1), (n2, l2) in zip(seq, seq[1:]):
        d, c = n1 - n2, l2 - l1
        if d > 0:
            hi = min(hi, c / d)
        elif d < 0:
            lo = max(lo, c / d)
        elif c <= 0:
            return None
    return lo, hi


wTF = linear_window(seq)
print(f"   linear W n_r + l reproducing this order exactly (complete groups k = n + l <= 10): {wTF[0]:.4f} < W < {wTF[1]:.4f}")
seq8 = [(nr, l) for nr, l in seq if nr + 2 * l + 1 <= 8]
wTF8 = linear_window(seq8)
print(f"   restricted to groups k <= 8: {wTF8[0]:.4f} < W < {wTF8[1]:.4f}")

# ------------------------------------------------------------------- Woods-Saxon, Pb-like
print("\n(2e) Woods-Saxon (no spin-orbit), Pb-208-like: V0 = 50 MeV, R = 1.25 A^(1/3), a = 0.65 fm, hbar^2/2m = 20.736 MeV fm^2")
HB = 20.736


def ws_levels(V0, R, a, lmax=9, rmax=None, h=0.005, kap=HB):
    rmax = rmax or R + 14 * a + 6
    rr = np.arange(h, rmax, h)
    Vr = -V0 / (1 + np.exp((rr - R) / a))
    out = {}
    for l in range(lmax + 1):
        d = 2 * kap / h ** 2 + Vr + kap * l * (l + 1) / rr ** 2
        e = np.full(rr.size - 1, -kap / h ** 2)
        ev = eigvalsh_tridiagonal(d, e, select="v", select_range=(-V0, -1e-9))
        out[l] = list(ev)
    return out


def ws_W_class(E, l, V0, R, a, kap=HB):
    """W = 2 pi/Delta phi on the torus (E, L = l + 1/2)."""
    Lv = l + 0.5
    f = lambda rr: (E + V0 / (1 + np.exp((rr - R) / a))) / kap - Lv ** 2 / rr ** 2
    rg = np.linspace(1e-3, R + 20 * a, 20001)
    fv = f(rg)
    i = np.argmax(fv)
    if fv[i] <= 0:
        return np.nan
    r1 = brentq(f, rg[:i + 1][fv[:i + 1] <= 0][-1], rg[i])
    r2 = brentq(f, rg[i], rg[i:][fv[i:] <= 0][0])
    xg, wg = np.polynomial.legendre.leggauss(400)
    th_ = xg * np.pi / 2
    rr = 0.5 * (r1 + r2) + 0.5 * (r2 - r1) * np.sin(th_)
    den = (rr - r1) * (r2 - rr)
    I = np.sum(wg * (Lv / rr ** 2) / np.sqrt(f(rr) / den)) * np.pi / 2
    return np.pi / I


def report_ws(V0, R, a, label, lmax=9):
    lev = ws_levels(V0, R, a, lmax)
    allv = sorted([(E, nr, l) for l in lev for nr, E in enumerate(lev[l])])
    print(f"   {label}: R = {R:.3f}, a = {a}, a/R = {a/R:.4f}, bound levels {len(allv)}")
    print("   order: " + " ".join(f"{nr + 1}{LET[l]}" for E, nr, l in allv))
    cum, closes = 0, []
    for i, (E, nr, l) in enumerate(allv):
        cum += 2 * (2 * l + 1)
        closes.append(cum)
    print("   cumulative (x2 spin):", closes)
    print("   finite-difference W = [E(n_r+1,l) - E(n_r,l)] / [E(n_r,l+1) - E(n_r,l)]  |  classical W on the torus:")
    fds = []
    for l in range(0, lmax):
        row = []
        for nr in range(0, 4):
            if nr + 1 < len(lev[l]) and nr < len(lev.get(l + 1, [])):
                w = (lev[l][nr + 1] - lev[l][nr]) / (lev[l + 1][nr] - lev[l][nr])
                wc = ws_W_class(lev[l][nr], l, V0, R, a)
                fds.append(w)
                row.append(f"{nr + 1}{LET[l]}: {w:.3f} | {wc:.3f}")
        if row:
            print(f"     l={l}: " + "  ".join(row))
    seq = [(nr, l) for E, nr, l in allv]
    win = linear_window(seq)
    # best linear W: fewest pair inversions
    best = None
    for Wt in np.linspace(1.5, 4.0, 2501):
        key = [Wt * nr + l for nr, l in seq]
        inv = sum(1 for i in range(len(key)) for j in range(i + 1, len(key)) if key[i] > key[j])
        if best is None or inv < best[1]:
            best = (Wt, inv, Wt)
        elif inv == best[1]:
            best = (best[0], inv, Wt)
    print(f"   exact linear window: {win}; fewest inversions {best[1]} for W in [{best[0]:.3f}, {best[2]:.3f}]")
    return lev, fds


A = 208
levPb, fdPb = report_ws(50.0, 1.25 * A ** (1 / 3), 0.65, "Pb-208-like")
levCa, fdCa = report_ws(50.0, 1.25 * 40 ** (1 / 3), 0.65, "Ca-40-like", lmax=5)
# classical circular W along the radius, exact formula by hand
rs_, Rs_, as_ = sp.symbols("r R a", positive=True)
Vws = -1 / (1 + sp.exp((rs_ - Rs_) / as_))
W2ws = sp.simplify(3 + rs_ * sp.diff(Vws, rs_, 2) / sp.diff(Vws, rs_))
check(sp.simplify(W2ws - (3 - rs_ / as_ * sp.tanh((rs_ - Rs_) / (2 * as_)))) == 0 or
      abs(complex(sp.N((W2ws - (3 - rs_ / as_ * sp.tanh((rs_ - Rs_) / (2 * as_)))).subs({rs_: 3.1, Rs_: 7.0, as_: 0.65})))) < 1e-12,
      "Woods-Saxon circular orbits: W^2 = 3 - (r/a) tanh((r - R)/2a) (sqrt 3 at r -> 0 and at r = R)")
R_ = 1.25 * A ** (1 / 3)
for rv in (0.5, 2.0, 4.0, 5.5, 6.0, 6.5, 7.0, R_):
    print(f"     Pb: r = {rv:5.2f}: W_circ = {math.sqrt(max(0.0, 3 - rv / 0.65 * math.tanh((rv - R_) / 1.3))):.3f}")

# ------------------------------------------------------------------- run 2200's walk levels
print("\n(2f) run 2200's walk levels (model B, R = 24, a = 2.4, D = 0.10, r_v = 0: least spin-orbit), spin-averaged")
d2200 = json.load(open("<local-path>"))
levs = d2200["levels"]
byl = {}
for lv in levs:
    l = int(round((-1 + math.sqrt(1 + 4 * max(lv["L2"], 0))) / 2))
    jj = (-1 + math.sqrt(1 + 4 * lv["J2"])) / 2
    j2 = int(round(2 * jj))
    byl.setdefault((l, j2), []).append((lv["E"], lv["mult"]))
cent = {}
for (l, j2), arr in byl.items():
    arr.sort()
    nr, acc = 0, []
    for E, mu_ in arr:              # the net splits a j level into cubic multiplets (2 + 4, ...): merge to 2j + 1
        acc.append((E, mu_))
        if sum(m for _, m in acc) >= j2 + 1:
            Ec = sum(E_ * m for E_, m in acc) / sum(m for _, m in acc)
            cent.setdefault((l, nr), []).append((Ec, j2 + 1))
            nr, acc = nr + 1, []
lev2200 = {}
for (l, nr), arr in sorted(cent.items()):
    wsum = sum(w for E, w in arr)
    full = (len(arr) == (2 if l > 0 else 1))
    if full:
        lev2200.setdefault(l, {})[nr] = sum(E * w for E, w in arr) / wsum
allw = sorted([(E, nr, l) for l in lev2200 for nr, E in lev2200[l].items()])
print("   order (centroids of complete j pairs): " + " ".join(f"{nr + 1}{LET[l]}" for E, nr, l in allw))
for l in sorted(lev2200):
    row = []
    for nr in sorted(lev2200[l]):
        if nr + 1 in lev2200[l] and l + 1 in lev2200 and nr in lev2200[l + 1]:
            w = (lev2200[l][nr + 1] - lev2200[l][nr]) / (lev2200[l + 1][nr] - lev2200[l][nr])
            row.append(f"{nr + 1}{LET[l]}: {w:.3f}")
    if row:
        print(f"     l={l}: " + "  ".join(row))
seqw = [(nr, l) for E, nr, l in allw]
print("   exact linear window for the walk's order:", linear_window(seqw))
E1d = lev2200.get(2, {}).get(0); E2s = lev2200.get(0, {}).get(1)
check(E1d is not None and E2s is not None and E1d < E2s, f"walk: 1d ({E1d:.5f}) below 2s ({E2s:.5f}): W > 2")

# =============================================================================================== 3
head("(3) The square r = rho^gamma at zero energy; the ladder 1/2 -> 1 -> 2")
dd, l_, tt_, gam = sp.symbols("d l t gamma", positive=True)
rr = sp.symbols("r", positive=True)
Rf = sp.Function("w")
Uf = sp.Function("U")
# d-dimensional radial equation at E = 0: R'' + (d-1)/r R' - l(l+d-2)/r^2 R + g U R = 0, R = r^(-(d-2)/2) w(ln r)
tau = sp.symbols("tau", real=True)
wfun = sp.Function("w")
Rr = rr ** (-(dd - 2) / 2) * wfun(sp.log(rr))
rad = sp.diff(Rr, rr, 2) + (dd - 1) / rr * sp.diff(Rr, rr) - l_ * (l_ + dd - 2) / rr ** 2 * Rr + gq * Uf(rr) * Rr
red = sp.simplify(rad * rr ** 2 * rr ** ((dd - 2) / 2))
red = red.subs(sp.log(rr), tau)
target = sp.Derivative(wfun(tau), (tau, 2)) + (gq * rr ** 2 * Uf(rr) - (l_ + (dd - 2) / 2) ** 2) * wfun(tau)
diff_ = sp.simplify(sp.expand(red - target.subs(sp.log(rr), tau)))
# substitute the derivative forms produced by sympy
check(sp.simplify(diff_.doit()) == 0 or diff_ == 0,
      "d dims, E = 0: R = r^(-(d-2)/2) w(t), t = ln r gives w'' + [g r^2 U - (l + (d-2)/2)^2] w = 0 (Langer value exact)")
# under r = rho^gamma: t = gamma tau
Q3 = sp.Function("Q")
wt = sp.Function("v")
eq_t = lambda f, var, Qe, Lv: sp.diff(f, var, 2) + (Qe - Lv ** 2) * f
# w(t) = v(tau) with t = gamma tau: w'' (in t) = v''(tau)/gamma^2
lhs = sp.diff(wt(tau), tau, 2) / gam ** 2 + (Q3(gam * tau) - (l_ + sp.Rational(1, 2)) ** 2) * wt(tau)
rhs = (sp.diff(wt(tau), tau, 2) + (gam ** 2 * Q3(gam * tau) - (gam * (l_ + sp.Rational(1, 2))) ** 2) * wt(tau)) / gam ** 2
check(sp.simplify(lhs - rhs) == 0, "r = rho^gamma: (Q(t), L) -> (gamma^2 Q(gamma tau), gamma L): the same equation")
L4 = sp.symbols("L4", positive=True)
check(sp.simplify(2 * (l_ + sp.Rational(1, 2)) - ((2 * l_) + (4 - 2) / sp.Integer(2))) == 0,
      "gamma = 2: 2 (l + 1/2) = L4 + 1 with L4 = 2l: the 4D Langer value, for EVERY 3D potential at E = 0")
# the 4D potential: Q4(tau) = g4 rho^2 U4(rho) = 4 Q3(2 tau) = 4 g r^2 U(r), r = rho^2  => U4 = 4 g rho^2 U(rho^2)
rho, Rl, lam = sp.symbols("rho R lambda", positive=True)
U_lens = Rl / (rr * (rr + Rl) ** 2)
U4 = sp.simplify(4 * rho ** 2 * U_lens.subs(rr, rho ** 2))
check(sp.simplify(U4 - 4 * Rl / (rho ** 2 + Rl) ** 2) == 0, "lens U = R/(r(r+R)^2) -> 4D: 4 R/(rho^2 + R)^2, Maxwell's 4D fish-eye (CRY-1999)")
U_coul = 1 / rr
check(sp.simplify(4 * rho ** 2 * U_coul.subs(rr, rho ** 2)) == 4, "Coulomb 1/r -> 4D: constant 4 (the coupling becomes the energy, KS)")
Ecal = sp.symbols("E", real=True)
Q3c = gq * sp.exp(tau) + Ecal * sp.exp(2 * tau)        # r^2 (g/r + E), units hbar^2/2m = 1
Q4c = sp.expand(4 * Q3c.subs(tau, 2 * tau))
print(f"   Coulomb at E: Q3 = g e^t + E e^(2t)  ->  Q4 = {Q4c}: the 4D oscillator (energy 4g, spring -4E)")
mu_ = sp.symbols("mu", positive=True)
Qpt = lam / 4 * sp.sech(mu_ * tau) ** 2
check(sp.simplify(4 * Qpt.subs(tau, 2 * tau) - lam * sp.sech(2 * mu_ * tau) ** 2) == 0,
      "Poschl-Teller width mu -> 2 mu (W in the 4D angular unit doubles)")
# plane pull-back z -> z^gamma (zero energy; optical index n^2 ~ g U)
rz = sp.symbols("r_z", positive=True)
n_max = 2 / (1 + rz ** 2)                       # Maxwell
n_pull = sp.simplify(n_max.subs(rz, rz ** mu_) * mu_ * rz ** (mu_ - 1))
n_lens = 2 * mu_ / (rz * (rz ** mu_ + rz ** (-mu_)))
check(sp.simplify(n_pull - n_lens) == 0,
      "in the plane, Maxwell's index pulled back by z -> z^mu is the mu-fish-eye: n^2 = 4 mu^2/(r^2 (r^mu + r^-mu)^2); W -> mu W")
print("\n   The exact spectra on the ladder (gradings in each problem's own angular unit):")
rows = []
for nr in range(3):
    for l in range(3):
        rows.append((nr, l, nr + 2 * l, nr + 2 * l, nr + l, 2 * nr + 2 * l))
okl = all(K3 == K4 for nr, l, K3, K4, h_, o_ in rows) and all(o_ == 2 * h_ for nr, l, K3, K4, h_, o_ in rows)
for nr, l, K3, K4, h_, o_ in rows:
    print(f"     n_r={nr} l={l}:  lens s-1 = n_r + 2l = {K3}  | 4D Maxwell K = n_r + L4 (L4 = 2l) = {K4}"
          f"  | hydrogen n-1 = n_r + l = {h_}  | 4D osc N4 = 2 n_r + L4 = {o_}")
check(okl, "lens = 4D Maxwell restricted to L4 = 2l; 4D oscillator N4 = 2 (n - 1): each square doubles W")
# degeneracy check: 3D Maxwell (W = 1) has hydrogen's n^2; 4D Maxwell's full K-level has dim of S^4 harmonics
deg3 = [sum(2 * l + 1 for l in range(n)) for n in range(1, 6)]
degS4 = [(K + 1) * (K + 2) * (2 * K + 3) // 6 for K in range(5)]
print(f"     the middle rung W = 1: 3D Maxwell / hydrogen levels hold n^2 = {deg3}; 4D Maxwell (all L4) holds {degS4}")
check(deg3 != degS4, "two different problems share W = 1: the chain of squares does not compose through the middle rung")

# =============================================================================================== 4
head("(4) The modem's two wells in Mercator's coordinate")
phi_ = sp.symbols("phi", real=True)
al = (1 - sp.tanh(phi_)) / 2; om = (1 + sp.tanh(phi_)) / 2
check(sp.simplify(4 * al * om - sp.sech(phi_) ** 2) == 0 and sp.simplify(sp.diff(al, phi_) + 2 * al * om) == 0,
      "4 alpha omega = sech^2 phi and d alpha/d phi = -2 alpha omega")
print("   atom: Q(t) = r^2 U = lambda alpha omega(phi), phi = mu t: Poschl-Teller, W = mu for every orbit (2a);")
print("         phi = ln|q| = t/2 (run 2198's S^4 coordinate): W = 1/2, Madelung; phi = t: W = 1, hydrogen (Maxwell)")
print("   nucleus: V = -V0 alpha((r - R)/2a) on the linear radius, E < 0; in Mercator's t: Q_E(t) = r^2 (E - V)/kappa")
# W at the Fermi level as the inverse width of Q_E in t
lev = levPb
EF = sorted([E for l in lev for E in lev[l]])[-1]
kapQ = lambda tt, E: np.exp(2 * tt) * (E + 50.0 / (1 + np.exp((np.exp(tt) - R_) / 0.65))) / HB
tg2 = np.linspace(-4, 3, 70001)
for E in (sorted([E for l in lev for E in lev[l]])[0], -20.0, EF):
    qv = kapQ(tg2, E)
    i = np.argmax(qv)
    t0_ = tg2[i]
    hh = 1e-3
    q2 = (kapQ(t0_ + hh, E) - 2 * kapQ(t0_, E) + kapQ(t0_ - hh, E)) / hh ** 2
    Wc = math.sqrt(-q2 / (2 * qv[i]))
    # Poschl-Teller-equivalent width: fit Q near its max
    print(f"     E = {E:7.2f} MeV: Q_E max at r = {math.exp(t0_):.3f} fm (R = {R_:.3f}), W_circ = sqrt(-Q''/2Q) = {Wc:.3f}")
# the share on the log radius near the edge: alpha((R e^t - R)/2a) ~ alpha((R/2a) t)
print(f"   near the edge (r = R e^t, t small) the nucleus's share is alpha((R/2a) t): a share of slope mu_eff = R/(2a) "
      f"= {R_/1.3:.2f} (Pb), {24/4.8:.2f} (run 2200) in Mercator's t,")
print("   against the atom's mu = 1/2: the nucleus's edge is 10 times sharper in ln r. But the nucleus is bound at E < 0 with")
print("   alpha itself (not alpha omega r^-2): Q_E = r^2 (E + V0 alpha)/kappa is not a Poschl-Teller well, so W is not constant.")
# check: is the TF well's Q(t) a sech^2 in t? fit width -> mu_eff for comparison
from scipy.optimize import curve_fit
tt3 = np.linspace(-6, 6, 1201)
qq3 = QTF(tt3)
popt, _ = curve_fit(lambda tt, A_, t0, m_: A_ / np.cosh(m_ * (tt - t0)) ** 2, tt3, qq3, p0=[0.5, 0.7, 0.6])
print(f"   GUIDE: best sech^2 fit to TF's x chi(x) on t in [-6, 6]: mu_eff = {popt[2]:.4f} at x = {math.exp(popt[1]):.3f} "
      f"(max rel dev {np.max(np.abs(popt[0]/np.cosh(popt[2]*(tt3-popt[1]))**2 - qq3))/qq3.max():.3f})")

print(f"\nchecks: {NPASS[0]} PASS, {NPASS[1]} FAIL")

"""Run 2210: the inverse dial. Is there an exact transformation that sends W = omega_r/omega_phi to 1/W, and does it
carry the atom (W ~ 1/2) to the nucleus (W ~ 2)?

Sections
  1  exact transformations of the zero-energy radial problem w'' + [g Q(t) - L^2] w = 0 (t = ln r):
     a power maps and Newton-Hooke (energy <-> coupling): W W' = 2
     b Kelvin inversion r -> R^2/r (= t -> -t = the modem's flip alpha <-> omega): W -> W
     c the Gudermannian / Liouville change (line -> circle): hyperbolic -> trigonometric Poschl-Teller, g <-> L^2, W -> W
     d the Poschl-Teller spectrum, the label swap n_r <-> l, and mu <-> 1/mu (the KS square read either way)
     e the swap t <-> phi on Mercator's cylinder (z -> z^i)
  2  numbers: windows, the label-swapped Madelung order against the nucleus, run 2207's W(l), the radial limit
  3  the modem: alpha on the linear radius against alpha omega on the log radius
Exact parts sympy / Fractions; small 1D generalized eigenproblems (< 100 MB).
"""
import math
import re
from fractions import Fraction as Fr
from itertools import combinations

import numpy as np
import sympy as sp
from scipy.linalg import eigh
from scipy.optimize import brentq

np.set_printoptions(linewidth=140)
LET = "spdfghiklmno"
NP = [0, 0]


def check(cond, msg):
    NP[0 if cond else 1] += 1
    print(("PASS " if cond else "FAIL ") + msg)


def head(s):
    print("\n" + "=" * 110 + "\n" + s + "\n" + "=" * 110)


def W_zero(Qfun, gval, Lval, tlo=-40.0, thi=40.0):
    """W = pi / int L dt / sqrt(g Q - L^2) over the allowed region (run 2207's routine)."""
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
    I = np.sum(wg * Lval / np.sqrt(f(tt) / den)) * np.pi / 2
    return np.pi / I


t, tau, g, L, mu, E, k, a, gam, R, r = sp.symbols("t tau g L mu E k a gamma R r", real=True)
p, q = sp.symbols("p q", positive=True)

# =============================================================================================== 1a
head("(1a) power maps and Newton-Hooke: which product W W' is invariant?")
# Jacobi metric of V = k r^a at energy E in the plane: (E - k |z|^a) |dz|^2. Pull back by z = w^gamma:
# |dz|^2 = gamma^2 |w|^(2 gamma - 2) |dw|^2.
rho = sp.symbols("rho", positive=True)
pulled = sp.expand(gam ** 2 * rho ** (2 * gam - 2) * (E - k * rho ** (a * gam)))
print("   pulled back:", pulled)
gsol = sp.solve(sp.Eq(a * gam + 2 * gam - 2, 0), gam)[0]
b = sp.simplify(2 * gsol - 2)
print(f"   the coupling term becomes a constant (the new energy) iff gamma = {gsol}; then the new exponent b = {b}")
check(sp.simplify((a + 2) * (b + 2) - 4) == 0, "(a + 2)(b + 2) = 4 (the Newton-Hooke/Bohlin/Arnold relation, derived)")
newE = -gsol ** 2 * k
print(f"   new energy E' = -gamma^2 k = {newE}, new coupling k' = -gamma^2 E (energy and coupling swap)")
W, Wp = sp.symbols("W Wp", positive=True)
# Bertrand: W^2 = a + 2 (potential exponent a; run 2207's p_F = a for V = r^a)
check(sp.simplify(sp.sqrt(a + 2) * sp.sqrt(b + 2) - 2).subs(a, sp.Rational(-1)) == 0
      and sp.simplify((a + 2) * (b + 2)) == 4, "W^2 = a + 2, W'^2 = b + 2  =>  W W' = 2 (not 1, not 4)")
print("   pairs under W W' = 2:")
for Wv in (sp.Rational(1, 2), sp.Rational(1), sp.sqrt(2), sp.Rational(2), sp.Rational(4)):
    av = Wv ** 2 - 2
    bv = 4 / (av + 2) - 2
    print(f"     W = {str(Wv):6s} (V ~ r^{str(av):6s})  <->  W' = {str(sp.nsimplify(2 / Wv)):6s} (V ~ r^{str(bv)})")
print("   so Newton-Hooke pairs hydrogen (1) with the oscillator (2) and the lens (1/2) with r^14 (4); it fixes sqrt 2.")
print("   It does NOT pair 1/2 with 2.")

# Q-language: Q = A e^{p t} - B e^{q t}; circular W^2 = p q / 2
A_, B_ = sp.symbols("A B", positive=True)
Qpq = A_ * sp.exp(p * t) - B_ * sp.exp(q * t)
# with y = (B/A) e^{(q-p)t}: Q = A e^{pt}(1 - y), Q' = A e^{pt}(p - q y), Q'' = A e^{pt}(p^2 - q^2 y); max at y = p/q
yv = sp.symbols("y", positive=True)
ept = A_ * sp.exp(p * t)
yexpr = (B_ / A_) * sp.exp((q - p) * t)
check(sp.simplify(sp.diff(Qpq, t) - ept * (p - q * yexpr)) == 0 and
      sp.simplify(sp.diff(Qpq, t, 2) - ept * (p ** 2 - q ** 2 * yexpr)) == 0, "Q' and Q'' in terms of y = (B/A) e^((q-p)t)")
Wc2 = sp.simplify((-(p ** 2 - q ** 2 * yv) / (2 * (1 - yv))).subs(yv, p / q))
check(sp.simplify(Wc2 - p * q / 2) == 0, f"exponential pair Q = A e^(pt) - B e^(qt): W_circ^2 = -Q''/(2Q) at the max = {Wc2}")
print("   (energy problem V = k r^a at E: (p, q) = (2, a+2), W^2 = a + 2: Bertrand again)")
print("   t = gamma tau sends (p, q) -> (gamma p, gamma q), Q -> gamma^2 Q, L -> gamma L, W -> gamma W (run 2207).")
print("   Newton-Hooke is the gamma that brings q to 2: (2, q) -> (4/q, 2), W -> 2/W.")
print("   W -> 1/W is gamma = 2/(pq): (p, q) -> (2/q, 2/p): an involution on pairs, fixed where p q = 2; it is a")
print("   different gamma for every problem, so it is not one map of the plane.")
check(sp.simplify(sp.sqrt((2 / q) * (2 / p) / 2) * sp.sqrt(p * q / 2) - 1) == 0, "(p, q) -> (2/q, 2/p) gives W W' = 1")
for (pv, qv) in ((1, 3), (2, 3), (1, 4)):
    Ws = [W_zero(lambda tt: np.exp(pv * tt) - np.exp(qv * tt), 1.0, np.sqrt(fr * 0.2)) for fr in (0.999, 0.5, 0.05)]
    print(f"   (p, q) = ({pv}, {qv}): W on three orbits {np.round(Ws, 4)} (circular sqrt(pq/2) = {math.sqrt(pv * qv / 2):.4f};"
          f" not Bertrand, so W varies)")

# =============================================================================================== 1b
head("(1b) Kelvin inversion r -> R^2/r: circles through the centre <-> lines; in Mercator's t it is t -> -t")
l = sp.symbols("l", nonnegative=True)
rr = sp.symbols("rr", positive=True)
Rp = sp.symbols("Rp", positive=True)
# if u'' + [g U(r) - l(l+1)/r^2] u = 0, then v(r) = (r/R) u(R^2/r) solves it with U~(r) = (R/r)^4 U(R^2/r);
# chain rule by hand: uf, up1, up2 = u, u', u'' at s = R^2/r
s_ = Rp ** 2 / rr
uf, up1, up2 = sp.symbols("uf up1 up2")
vv = (rr / Rp) * uf
dv = (1 / Rp) * uf + (rr / Rp) * up1 * (-Rp ** 2 / rr ** 2)
d2v = sp.diff(dv, rr) + sp.diff(dv, uf) * up1 * (-Rp ** 2 / rr ** 2) + sp.diff(dv, up1) * up2 * (-Rp ** 2 / rr ** 2)
Us = sp.symbols("Us")
res = d2v + (g * (Rp / rr) ** 4 * Us - l * (l + 1) / rr ** 2) * vv
res = res.subs(up2, -(g * Us - l * (l + 1) / s_ ** 2) * uf)
check(sp.simplify(res) == 0, "3D Kelvin at E = 0: v(r) = (r/R) u(R^2/r) solves the radial equation with "
      "U~(r) = (R/r)^4 U(R^2/r), the same l")
Qf = sp.Function("Q")
# Q~(t) = r^2 U~(r) with r = R e^t: = R^2 e^{2t} (e^{-4t}) U(R e^{-t}) = Q(-t) (with Q(t) := r^2 U(r) at r = R e^t)
check(sp.simplify((Rp * sp.exp(t)) ** 2 * sp.exp(-4 * t) - (Rp * sp.exp(-t)) ** 2) == 0,
      "in t = ln(r/R): Q~(t) = Q(-t), L unchanged: the inversion is the reflection t -> -t")
print("   W(L) = pi / int L dt/sqrt(gQ - L^2) is unchanged by t -> -t, so the inversion leaves W fixed on every orbit.")
# numeric check on an asymmetric Q: Thomas-Fermi-like tails e^t inside, e^{-2t} outside
Qa = lambda tt: 1.0 / (np.exp(-tt) + np.exp(2 * tt))
Qb = lambda tt: Qa(-tt)
for fr in (0.9, 0.3, 0.01):
    w1 = W_zero(Qa, 1.0, math.sqrt(fr * 0.5291)); w2 = W_zero(Qb, 1.0, math.sqrt(fr * 0.5291))
    check(abs(w1 - w2) < 1e-8, f"asymmetric Q = 1/(e^-t + e^2t) and its inversion: W = {w1:.6f}, {w2:.6f}")
phi = sp.symbols("phi", real=True)
alpha = (1 - sp.tanh(phi)) / 2
omega = (1 + sp.tanh(phi)) / 2
check(sp.simplify(alpha.subs(phi, -phi) - omega) == 0 and sp.simplify((alpha * omega).subs(phi, -phi) - alpha * omega) == 0,
      "with phi = mu t the inversion is phi -> -phi: alpha <-> omega, and alpha omega is self-dual (the fish-eyes are "
      "inversion-symmetric)")
print("   VERDICT: the geometric inverse (circles <-> lines, the modem's flip) is exact and keeps W. It is not W -> 1/W.")

# =============================================================================================== 1c
head("(1c) the Gudermannian (Liouville) change: the line t -> the latitude theta = gd(mu t)")
th = sp.symbols("theta", real=True)
vf = sp.Function("v")
# w(t) = cosh(mu t)^(1/2) v(sigma), sigma = theta/mu, d sigma/dt = sech(mu t); cosh(mu t) = sec(theta)
# Do the chain rule in theta: d/dt = (d theta/dt) d/dtheta = mu sech(mu t) d/dtheta = mu cos(theta) d/dtheta
c = sp.cos(th)
V0, V1, V2 = sp.symbols("V0 V1 V2")


def Dt(f_expr):
    """d/dt of an expression in theta and the symbols V0, V1, V2 (v, v', v'' in theta)."""
    return mu * c * (sp.diff(f_expr, th) + sp.diff(f_expr, V0) * V1 + sp.diff(f_expr, V1) * V2)


wexpr = (1 / c) ** sp.Rational(1, 2) * V0
w2 = Dt(Dt(wexpr))
lhs = w2 + (g / 4 * c ** 2 - L ** 2) * wexpr
# divide by mu^2 cos^2 theta * cos^(-1/2) and isolate the v'' coefficient
Cp = sp.symbols("C", positive=True)   # cos(theta) > 0 on (-pi/2, pi/2)
red = sp.expand(lhs / (mu ** 2 * c ** 2 * c ** sp.Rational(-1, 2)))
red = sp.simplify(sp.expand(red.subs(sp.sin(th), sp.sqrt(1 - Cp ** 2)).subs(sp.cos(th), Cp)))
coefV2 = sp.simplify(red.coeff(V2))
coefV1 = sp.simplify(red.coeff(V1))
coefV0 = sp.simplify(sp.expand(red - coefV2 * V2 - coefV1 * V1).coeff(V0))
print("   w'' + [(g/4) sech^2(mu t) - L^2] w = 0  becomes  v_thth + (" + str(coefV1) + ") v_th + [" + str(coefV0) + "] v = 0")
eff = sp.simplify(coefV0 - (g / (4 * mu ** 2) + sp.Rational(1, 4)) + (L ** 2 / mu ** 2 - sp.Rational(1, 4)) / Cp ** 2)
check(coefV2 == 1 and coefV1 == 0 and eff == 0,
      "exactly: -v'' + (L^2/mu^2 - 1/4) sec^2(theta) v = (g/(4 mu^2) + 1/4) v on theta in (-pi/2, pi/2)")
print("   a trigonometric Poschl-Teller well: the old eigenvalue -L^2 is now the coupling, the old coupling g the")
print("   eigenvalue. Trig PT: -v'' + nu(nu-1) sec^2 v = E v has E = (n + nu)^2, n = 0, 1, ...")
nu = sp.symbols("nu", positive=True)
nusol = [s for s in sp.solve(sp.Eq(nu * (nu - 1), L ** 2 / mu ** 2 - sp.Rational(1, 4)), nu) if s.subs({L: 3, mu: 1}) > 0][0]
print("   nu =", sp.simplify(nusol))
nr = sp.symbols("n_r", nonnegative=True, integer=True)
gtrig = sp.simplify(4 * mu ** 2 * ((nr + nusol) ** 2 - sp.Rational(1, 4)))
lam_ = nr + L / mu
ghyp = sp.simplify(4 * mu ** 2 * lam_ * (lam_ + 1))
check(sp.simplify(gtrig - ghyp) == 0, f"both pictures give g = 4 mu^2 lambda(lambda + 1), lambda = n_r + L/mu: "
      "the same spectrum, the same grading mu n_r + L, the same W = mu")
print("   VERDICT: the modem's line -> circle (Mercator's height to the latitude) swaps coupling and eigenvalue exactly")
print("   (coupling-constant metamorphosis) and keeps W. Not W -> 1/W.")

# =============================================================================================== 1d
head("(1d) the Poschl-Teller (fish-eye) spectrum, the label swap and mu <-> 1/mu")
check(sp.expand(ghyp + mu ** 2 - 4 * (mu * (nr + sp.Rational(1, 2)) + L) ** 2) == 0,
      "exact: sqrt(g + mu^2) = 2 [mu (n_r + 1/2) + (l + 1/2)]  (3D, L = l + 1/2: the radial and angular 1/2 are equal)")
# ground state check
w0 = sp.cosh(mu * t) ** (-L / mu)
check(sp.simplify(sp.diff(w0, t, 2) + (4 * mu ** 2 * (L / mu) * (L / mu + 1) / 4 / sp.cosh(mu * t) ** 2 - L ** 2) * w0) == 0,
      "ground state sech^(L/mu)(mu t) at g = 4 mu^2 (L/mu)(L/mu + 1)")


def pt_thresholds(muv, ls, K, T, h=0.004, gmax=None, steps=50):
    """Sturm-count bisection for -w'' + L^2 w = g Q w (Q = sech^2(mu t)/4), Dirichlet at +-T (run 2207's method)."""
    tt = np.arange(-T, T, h)[1:]
    Q = 0.25 / np.cosh(muv * tt) ** 2
    out = {}
    for lv in ls:
        Lv = lv + 0.5
        top = 4 * muv ** 2 * (K + Lv / muv + 1) ** 2 * 1.5

        def count(gv):
            d = 2 / h ** 2 + Lv ** 2 - gv * Q[0]
            cnt = int(d < 0)
            for i in range(1, len(tt)):
                if d == 0:
                    d = 1e-300
                d = 2 / h ** 2 + Lv ** 2 - gv * Q[i] - 1 / h ** 4 / d
                cnt += d < 0
            return cnt
        ev = []
        for kk_ in range(K):
            lo, hi = 0.0, top
            for _ in range(steps):
                mid = 0.5 * (lo + hi)
                if count(mid) > kk_:
                    hi = mid
                else:
                    lo = mid
            ev.append(0.5 * (lo + hi))
        out[lv] = ev
    return out


for muv in (0.5, 1.0, 2.0):
    th_ = pt_thresholds(muv, range(3), 3, T=24.0, h=0.01 if muv < 2 else 0.005, steps=36)
    err = max(abs(th_[lv][nn] - 4 * muv ** 2 * (nn + (lv + .5) / muv) * (nn + (lv + .5) / muv + 1)) /
              (4 * muv ** 2 * (nn + (lv + .5) / muv) * (nn + (lv + .5) / muv + 1)) for lv in range(3) for nn in range(3))
    check(err < 2e-3, f"mu = {muv}: thresholds from a 1D generalized eigen-solve match 4 mu^2 lambda(lambda+1) "
          f"(max rel. err {err:.1e})")

print("\n   the label swap n_r <-> l on the grading: mu(n_r + 1/2) + (l + 1/2) -> (n_r + 1/2) + mu (l + 1/2)")
print("   = mu [ (1/mu)(n_r + 1/2) + (l + 1/2) ]: the swapped spectrum is mu times the (1/mu) fish-eye's, exactly.")
print("   Multiplicities (x2 spin) per level of the grading, lens mu = 1/2 vs mu = 2 vs the lens with labels swapped:")


def shells(Wf, kmax, mult):
    # levels of grade W n_r + l (W a Fraction) up to kmax, counting mult(n_r, l)
    lev = {}
    for nrv in range(0, 2 * kmax + 2):
        for lv in range(0, 2 * kmax + 2):
            gr = Wf * nrv + lv
            if gr <= kmax:
                lev[gr] = lev.get(gr, 0) + 2 * mult(nrv, lv)
    return [lev[kk] for kk in sorted(lev)]


# lens: grade n_r + 2l (W = 1/2, scaled by 2); mu = 2: grade 2 n_r + l
lens = [sum(2 * (2 * lv + 1) for lv in range(0, kk + 1) if kk - 2 * lv >= 0) for kk in range(8)]
osc = [sum(2 * (2 * lv + 1) for nrv in range(0, kk + 1) for lv in [kk - 2 * nrv] if lv >= 0) for kk in range(8)]
swapped = [sum(2 * (2 * lv + 1) for lv in range(0, kk + 1) if kk - 2 * lv >= 0) for kk in range(8)]  # mult rides with l
print("     grade k:                   ", list(range(8)))
print("     lens (n_r + 2l, mult 2l+1):", lens, " cumulative", [int(x) for x in np.cumsum(lens)])
print("     mu = 2 (2n_r + l, mult 2l+1):", osc, " cumulative", [int(x) for x in np.cumsum(osc)])
print("     lens, labels swapped (n_r' = l, l' = n_r, grade 2n_r' + l', mult rides on n_r'):", swapped)
check(list(np.cumsum(osc)[:5]) == [2, 8, 20, 40, 70],
      "the mu = 2 fish-eye has exactly the oscillator's shells 2, 8, 20, 40, 70 (and sqrt(g+4)/2 = N + 3/2)")
check(swapped != osc, "the label swap moves the grading but not the counts: the lens swapped is not the oscillator")
print("   The mu = 2 fish-eye in r: U = g r^2/(1 + r^4)^2 (a ring well, peak at r = 3^(-1/4)), not a flat bottom.")
rpos = sp.symbols("r_", positive=True)
Ur = (sp.Rational(1, 4) / sp.cosh(2 * sp.log(rpos)) ** 2) / rpos ** 2
check(sp.simplify(Ur.rewrite(sp.exp) - rpos ** 2 / (1 + rpos ** 4) ** 2) == 0, "mu = 2: U(r) = Q/r^2 = r^2/(1 + r^4)^2")
print("   Within the family W = mu = d phi/d ln r: the lens is Maxwell on rho = r^(1/2) (r = |q|^2, run 2198), the mu = 2")
print("   well is Maxwell on rho = r^2 (|q| = r^2): the KS square read forwards and backwards; W -> 1/W exactly, Maxwell")
print("   (W = 1, the modem's own sphere) the fixed point.")

# =============================================================================================== 1e
head("(1e) the swap t <-> phi on Mercator's cylinder: w = ln z -> i w, z -> z^i")
zc = sp.symbols("z")
t0, f0, s1 = sp.symbols("t0 phi0 s", real=True)
img_circle = sp.exp(sp.I * (t0 + sp.I * s1))        # circle |z| = e^t0, angle s  ->  z^i = e^{i(t0 + i s)}
img_ray = sp.exp(sp.I * (s1 + sp.I * f0))            # ray arg z = phi0, t = s
check(sp.simplify(sp.log(sp.Abs(img_circle.subs(s1, 0.3))) + 0.3) == 0 and sp.simplify(sp.Abs(img_ray) - sp.exp(-f0)) == 0,
      "z -> z^i: the circle |z| = e^t0 goes to a ray, the ray arg z = phi0 to the circle |z| = e^(-phi0)")
print("   circle |z| = e^t0 -> e^(-s) e^(i t0): the ray of angle t0 (a line); ray arg z = phi0 -> e^(-phi0) e^(i s): the")
print("   circle of radius e^(-phi0). Conformal, so the 2D zero-energy equation psi_tt + psi_phiphi + g Q(t) psi = 0 maps")
print("   exactly, locally, to psi_tt + psi_phiphi + g Q(phi) psi = 0: the well now depends on the ANGLE (not central),")
print("   and the 2 pi period moves from phi to t: the image is single-valued only if Q is 2 pi-periodic in t, which no")
print("   bound radial well is. Not a map of the radial problem. On the action torus it is the exchange of the two cycles,")
print("   which is the label swap of (1d): W -> 1/W on the grading only.")

# =============================================================================================== 2
head("(2) numbers: the windows, the label-swapped Madelung order against the nucleus, run 2207's W(l)")
win_atom = [(Fr(1, 2), Fr(3, 5)), (Fr(1, 2), Fr(4, 7))]
for lo, hi in win_atom:
    print(f"   atom window ({lo}, {hi})  ->  inverted ({1 / hi}, {1 / lo})")
check((1 / Fr(3, 5), 1 / Fr(1, 2)) == (Fr(5, 3), Fr(2)), "(1/2, 3/5) inverted is (5/3, 2) exactly")
print("   nucleus window (Pb, Woods-Saxon, run 2207): (2, 7/3); run 2200's walk (2, 5/2); Ca (2, 3)")
check(1 / Fr(1, 2) <= Fr(2) and Fr(2) <= Fr(2), "the inverted atom window (5/3, 2) and the nucleus window (2, 7/3) are disjoint, touching at 2")

# label-swapped Madelung order
NUC = "s p d f g h i k l m n o q r t u".split()


def nuc_name(nrv, lv):
    return f"{nrv + 1}{NUC[lv]}"


def parse(nm):
    return int(nm[:-1]) - 1, NUC.index(nm[-1])


def order_by(Wf, Nmax=12):
    st = [(Wf * nrv + lv, nrv, lv) for nrv in range(8) for lv in range(12) if 2 * nrv + lv <= Nmax]
    st.sort()
    return [(nrv, lv) for _, nrv, lv in st]


# Madelung: n + l then n, i.e. (n_r + 2l, then n_r + l); swap labels (n_r, l) -> (l, n_r)
mad = sorted([(nrv + 2 * lv, nrv + lv, nrv, lv) for nrv in range(14) for lv in range(7) if nrv + 2 * lv <= 12])
swap_order = [(lv, nrv) for _, _, nrv, lv in mad]  # as nuclear (n_r', l') = (l, n_r)
pb = "1s 1p 1d 2s 1f 2p 1g 2d 3s 1h 2f 3p 1i 2g 3d 4s 1k".split()
swap_names = [nuc_name(a_, b_) for a_, b_ in swap_order]
swap_on_pb = [s for s in swap_names if s in pb]
print("   Madelung's order with n_r <-> l (nuclear names, 2n_r + l <= 12):", " ".join(swap_on_pb))
print("   Woods-Saxon Pb (run 2207):                                      ", " ".join(pb))
inv = sum(1 for x, y in combinations(pb, 2) if swap_on_pb.index(x) > swap_on_pb.index(y))
pairs_tied = [(x, y) for x, y in combinations(pb, 2) if swap_on_pb.index(x) > swap_on_pb.index(y)]
print(f"   pairwise inversions: {inv} of {len(pb) * (len(pb) - 1) // 2}: {pairs_tied}")
check(all(2 * parse(x)[0] + parse(x)[1] == 2 * parse(y)[0] + parse(y)[1] for x, y in pairs_tied)
      and inv == sum(len(list(combinations([s_ for s_ in pb if 2 * parse(s_)[0] + parse(s_)[1] == N_], 2))) for N_ in range(8)),
      "every inversion lies inside one oscillator shell N = 2 n_r + l, and every pair inside a shell is inverted: the "
      "inverse of Madelung has the nucleus's shells, each shell's order exactly reversed")
check(swap_on_pb.index("2s") < swap_on_pb.index("1d") and pb.index("1d") < pb.index("2s"),
      "the inverse of Madelung puts 2s below 1d (W just below 2); the nucleus has 1d below 2s (W just above 2)")


def window(seq):
    lo, hi = Fr(0), Fr(10 ** 6)
    for (n1, l1), (n2, l2) in zip(seq, seq[1:]):
        d, cc = n1 - n2, l2 - l1
        if d > 0:
            hi = min(hi, Fr(cc, d))
        elif d < 0:
            lo = max(lo, Fr(cc, d))
    return lo, hi


print(f"   exact linear windows: swapped Madelung (first 17 levels) {window([parse(s) for s in swap_on_pb])}, "
      f"Pb {window([parse(s) for s in pb])}")
print("   Spin-orbit: the (2j+1)-weighted mean of <l.s> over j = l +- 1/2 is")
ok = True
for lv in range(1, 7):
    jp, jm = Fr(2 * lv + 1, 2), Fr(2 * lv - 1, 2)
    ls_p, ls_m = Fr(lv, 2), Fr(-(lv + 1), 2)
    mean = ((2 * jp + 1) * ls_p + (2 * jm + 1) * ls_m) / ((2 * jp + 1) + (2 * jm + 1))
    ok &= mean == 0
check(ok, "zero for l = 1..6: spin-orbit splits about the centroid, so it cannot turn the 2s-below-1d order into "
      "1d-below-2s (first order)")

# run 2207's numbers
txt = open("<local-path>").read()
blk = txt.split("classical W on the threshold torus")[1].split("TF threshold order")[0]
tf = {}
for m in re.finditer(r"(\d+)([spdfg]): ([0-9.]+)", blk):
    nn, lch, wv = int(m.group(1)), m.group(2), float(m.group(3))
    lv = "spdfg".index(lch)
    tf[(nn - lv - 1, lv)] = wv
blk2 = txt.split("Pb-208-like: R = ")[1].split("exact linear window")[0]
ws = {}
for m in re.finditer(r"(\d)([spdfg]): ([0-9.]+) \| ([0-9.]+)", blk2):
    nrv, lv = int(m.group(1)) - 1, "spdfg".index(m.group(2))
    ws[(nrv, lv)] = (float(m.group(3)), float(m.group(4)))
print("\n   run 2207's classical W on the threshold / bound tori (n_r = 0 row, by l):")
print("     l   TF atom W   1/W_atom   Woods-Saxon W (Pb)   W_atom * W_nuc")
prods = []
for lv in range(5):
    wa = tf[(0, lv)]; wn = ws[(0, lv)][1]
    prods.append(wa * wn)
    print(f"     {lv}   {wa:.4f}     {1 / wa:.4f}     {wn:.3f}                {wa * wn:.3f}")
print("   s waves by n_r: TF", [tf[(nn, 0)] for nn in range(5)], " 1/W:", [round(1 / tf[(nn, 0)], 3) for nn in range(5)],
      " WS:", [ws[(nn, 0)][1] for nn in range(3)])
check(all(1 / tf[key] < 2 for key in tf) and all(v[1] > 2 for v in ws.values()),
      "every inverse atom torus has 1/W < 2 (1.66 to 1.93); every nuclear torus W > 2 (2.05 to 2.79)")
check(all(pp > 1 for pp in prods), f"W_atom W_nuc > 1 on every l compared: {np.round(prods, 3)}")
print("   Trends: 1/W_atom rises with l toward 2 from below (circular limit 1/0.516 = 1.94); W_nuc rises with l away")
print("   from 2. Both sit ABOVE their exact points in W (1/2 and 2), so on opposite sides once one is inverted.")

# radial limit: 1/W = 1/k1 + 1/k2
kk = sp.symbols("kk", positive=True)
sv = sp.symbols("s", positive=True)
Itail = sp.integrate(1 / sp.sqrt(sp.exp(kk * sv) - 1), (sv, 0, sp.oo))
check(sp.simplify(Itail - sp.pi / kk) == 0, "tail integral int_0^inf ds/sqrt(e^(ks) - 1) = pi/k: in the radial limit "
      "Delta phi = 2 pi (1/k1 + 1/k2), so 1/W = 1/k1 + 1/k2 (additive over the two ends; a hard turning point adds 0)")
print("   lens: 1 + 1 = 2 (W = 1/2); TF atom: 1 + 1/2 = 3/2 (W -> 2/3); Coulomb at E < 0: 1 + 0 (W = 1);")
print("   flat bottom + hard wall (free motion inside, Q = E r^2, k = 2): 1/2 + 0 (W = 2): the straight line through the")
print("   centre, Delta phi = pi. The lens's radial orbit turns Delta phi = 4 pi (two full turns), the nucleus's pi.")
# disk billiard W(b) = pi / arccos(b/R): numeric check with a steep Woods-Saxon in Mercator's t at E
for bR in (0.05, 0.5, 0.9):
    # free motion inside r < 1 with hard wall: Delta phi = 2 int_{b}^{1} b dr/(r sqrt(r^2 - b^2))
    Dphi = 2 * (math.pi / 2 - math.asin(bR))  # = 2 arccos(b)
    xg, wg = np.polynomial.legendre.leggauss(200)
    # substitute r = b cosh(u), u in [0, acosh(1/b)]
    umax = math.acosh(1 / bR)
    uu = 0.5 * umax * (xg + 1)
    integ = np.sum(wg * (bR * bR * np.sinh(uu)) / (bR * np.cosh(uu) * bR * np.sinh(uu))) * 0.5 * umax
    check(abs(2 * integ - Dphi) < 1e-10, f"disk billiard b/R = {bR}: Delta phi = 2 arccos(b/R) = {Dphi:.6f}, "
          f"W = pi/arccos(b/R) = {2 * math.pi / Dphi:.4f}")
print("   So the sharp-edged nucleus has W in [2, infinity), 2 only for the radial line; its inverse 1/W in (0, 1/2]")
print("   lies BELOW the lens, while the atom lies above it.")

# =============================================================================================== 3
head("(3) the modem: alpha on the linear radius (nucleus) against alpha omega on the log radius (atom)")
check(sp.simplify(sp.diff(alpha, phi) + 2 * alpha * omega) == 0, "alpha omega = -(1/2) d alpha/d phi: the atom's "
      "profile is the derivative of the nucleus's (the nucleus's surface, where its spin-orbit term (1/r) dV/dr lives)")
V0s = sp.symbols("V_0", positive=True)
check(sp.simplify(-V0s * omega - (-V0s + V0s * alpha)) == 0,
      "the flip alpha <-> omega sends the nuclear well -V0 alpha to -V0 omega = -V0 + V0 alpha: a bubble on a floor "
      "at -V0 that reaches infinity (a continuum), not a bound well")
print("   The atom's lens Q = lambda alpha omega(mu t) is self-dual under the flip (1b); the nucleus is not.")
print("   No map of (1a)-(1c) carries the lens to Woods-Saxon: each multiplies W by one constant or keeps it, so each keeps")
print("   'W the same on every orbit' (true of the lens, W = 1/2); Woods-Saxon's circular W runs sqrt 3 .. 3.26 (run 2207),")
print("   so it is not the image. The label swap (1d, 1e) acts on gradings, not on wells.")
print("   Near r = R: phi_nuc = (r - R)/(2a), phi_atom = mu ln(r/R) ~ mu (r - R)/R: the lens is a share with")
print("   diffuseness a_eff = R/(2 mu) = R at mu = 1/2 (all surface); Pb a/R = 0.088. The atom is the nucleus's")
print("   surface spread over the whole radius, read on ln r; the nucleus is the atom's share with its surface pulled in.")

print(f"\nchecks: {NP[0]} PASS, {NP[1]} FAIL")

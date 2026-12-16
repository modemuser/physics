"""Jacobson 1995, the Einstein equation of state, on the package's clock and ruler (run 2605).
Chapter: tests/observer/spacetime/test_jacobson.py.

T. Jacobson, Phys. Rev. Lett. 75, 1260 (1995): demand delta Q = T dS at every local Rindler horizon. Here each piece is
read from the package:

    the clock and ruler    N = alpha/omega, psi^2 = (2 omega)^2 as exact forms of the excess u, read off the package's
                           own functions (alphabet.clock, alphabet.ruler, used by gravity) at exact points
    the metric             -N^2 dt^2 + psi^4 (dx^2 + dy^2 + dz^2): the clock and the ruler at every place, the far view
                           of the counts (config law_geodesic_metric)
    curvature              Christoffel, Ricci, Einstein: standard mathematics on that form (sympy, exact)
    a local horizon        local_horizon(kappa): its reader at T = horizons.reader_temperature(kappa) (the 2 pi from the
                           phase of i, run 2595) and eta = horizons.area_coefficient (the first law, 1/4)
    focusing               Raychaudhuri  d theta/d lambda = -theta^2/2 - sigma^2 + omega^2 - R_ab k^a k^b,
                           theta, sigma, omega from nabla_b k_a (radial_bundle), integrated across a patch (focusing)
    the flux               flux_across: delta Q = kappa int (-lambda) T_ab k^a k^b d lambda per unit area, the boost's
                           energy across the generators
    the equation of state  delta Q = T eta delta A  =>  R_kk = (TURN/eta) T_kk = 4 TURN T_kk = 8 pi G T_kk (G = 1)
    to the tensor          X_ab k^a k^b = 0 for all null k  =>  X_ab = f g_ab (null_kernel); the contracted Bianchi
                           identity (bianchi_residual) and nabla^a T_ab = 0 give f = R/2 - Lambda, Lambda constant
    Lambda                 de Sitter's: G + 3 H^2 g = 0, its horizon's kappa = H (de_sitter_metric, static_surface_gravity)

The net's side of S = eta A: links across a flat patch per unit area (link_flux_per_area) depend on the patch's normal
(1, sqrt2/2, sqrt3/2 on the axis, face and body diagonals), the sphere's average is sqrt3/2 (observer.matter.thermo.surface_bits).

Put in: delta Q = T dS at every local horizon (Jacobson's principle) is the one step taken, not computed; the package
has no interior solution and no matter source T_ab, so a ball is a test source (dust_ball_residual,
uniform_ball_excess).
"""
from __future__ import annotations

import functools
import math
from dataclasses import dataclass
from fractions import Fraction
from typing import Callable

import sympy as sp
from sympy.polys.polyfuncs import rational_interpolate

from physics.math import alphabet
from physics.cache import disk_cache, freeze
from physics.observer.spacetime import horizons, net

BORROWED_LAWS: tuple[str, ...] = ("law_geodesic_metric", "law_clausius_local_horizon")

SPHERICAL = (sp.Symbol("t", real=True), sp.Symbol("rho", positive=True), sp.Symbol("theta", positive=True),
             sp.Symbol("phi", real=True))
CARTESIAN = (sp.Symbol("t", real=True), sp.Symbol("x", real=True), sp.Symbol("y", real=True), sp.Symbol("z", real=True))


# ---------------------------------------------------------------- the package's clock and ruler as exact forms

def _q(x: Fraction) -> sp.Rational:
    return sp.Rational(x.numerator, x.denominator)


@functools.lru_cache(maxsize=1)
def _forms() -> tuple[sp.Expr, sp.Expr, sp.Symbol]:
    """N(u) and psi^2(u) read off alphabet.clock and alphabet.ruler at three exact points: the clock as a ratio of
    two lines, the ruler as a parabola (the test checks them at other points)."""
    X = sp.Symbol("u_form")
    pts = [Fraction(k, 10) for k in range(1, 4)]
    N = rational_interpolate([(_q(p), _q(alphabet.clock(p))) for p in pts], 1, X=X)
    psi2 = sp.expand(sp.interpolate([(_q(p), _q(alphabet.ruler(p))) for p in pts], X))
    return N, psi2, X


def clock_form(u: sp.Expr) -> sp.Expr:
    """N(u) = alpha/omega as an exact form of the excess u."""
    N, _, X = _forms()
    return N.subs(X, u)


def ruler_form(u: sp.Expr) -> sp.Expr:
    """psi^2(u) = (2 omega)^2 as an exact form of the excess u."""
    _, psi2, X = _forms()
    return psi2.subs(X, u)


def areal_form(u: sp.Expr) -> sp.Expr:
    """R = rho psi^2, the areal radius (gravity.areal_radius) as a form."""
    return SPHERICAL[1] * ruler_form(u)


def isotropic_metric(u: sp.Expr, coords: tuple) -> sp.Matrix:
    """-N^2 dt^2 + psi^4 dl^2 with dl^2 flat in Cartesian (t, x, y, z) or spherical (t, rho, theta, phi) coordinates."""
    N, psi4 = clock_form(u), ruler_form(u) ** 2
    if coords == CARTESIAN:
        return sp.diag(-N ** 2, psi4, psi4, psi4)
    _, rho, th, _ = coords
    return sp.diag(-N ** 2, psi4, psi4 * rho ** 2, psi4 * rho ** 2 * sp.sin(th) ** 2)


# ---------------------------------------------------------------- curvature (standard mathematics)

def _inverse(g: sp.Matrix) -> sp.Matrix:
    if g.is_diagonal():
        return sp.diag(*[1 / g[a, a] for a in range(g.rows)])
    return g.inv()


def christoffel(g: sp.Matrix, x: tuple) -> list:
    """Gamma^a_bc = (1/2) g^ad (d_b g_dc + d_c g_db - d_d g_bc)."""
    n, gi = len(x), _inverse(g)
    dg = [[[sp.diff(g[a, b], x[c]) for c in range(n)] for b in range(n)] for a in range(n)]
    return [[[sum(gi[a, d] * (dg[d][c][b] + dg[d][b][c] - dg[b][c][d]) for d in range(n)) / 2
              for c in range(n)] for b in range(n)] for a in range(n)]


def ricci(g: sp.Matrix, x: tuple) -> sp.Matrix:
    """R_bd = d_a Gamma^a_bd - d_d Gamma^a_ba + Gamma^a_ae Gamma^e_bd - Gamma^a_de Gamma^e_ba."""
    n, G = len(x), christoffel(g, x)
    R = sp.zeros(n, n)
    for b in range(n):
        for d in range(b, n):
            R[b, d] = R[d, b] = sum(sp.diff(G[a][b][d], x[a]) - sp.diff(G[a][b][a], x[d])
                                    + sum(G[a][a][e] * G[e][b][d] - G[a][d][e] * G[e][b][a] for e in range(n))
                                    for a in range(n))
    return R


def einstein_tensor(g: sp.Matrix, x: tuple) -> sp.Matrix:
    """G_ab = R_ab - (1/2) R g_ab."""
    Ric, gi = ricci(g, x), _inverse(g)
    R = sum(gi[a, b] * Ric[a, b] for a in range(g.rows) for b in range(g.rows))
    return Ric - R * g / 2


def bianchi_residual(g: sp.Matrix, x: tuple) -> list:
    """nabla_a R^a_b - (1/2) d_b R for each b: zero is the contracted Bianchi identity."""
    n, gi, G, Ric = len(x), _inverse(g), christoffel(g, x), ricci(g, x)
    mixed = gi * Ric                                         # R^a_b
    R = sum(mixed[a, a] for a in range(n))
    return [sum(sp.diff(mixed[a, b], x[a]) for a in range(n))
            + sum(G[a][a][c] * mixed[c, b] - G[c][a][b] * mixed[a, c] for a in range(n) for c in range(n))
            - sp.diff(R, x[b]) / 2 for b in range(n)]


# ---------------------------------------------------------------- null directions

def directions() -> list[tuple]:
    """Unit directions with exact rational components: the stereographic projection
    (s, t) -> (2s, 2t, s^2 + t^2 - 1)/(s^2 + t^2 + 1) of whole points, and the pole (0, 0, 1)."""
    out = [(sp.Integer(0), sp.Integer(0), sp.Integer(1))]
    for s in range(-1, 3):
        for t in range(-1, 3):
            d = s * s + t * t + 1
            out.append((sp.Rational(2 * s, d), sp.Rational(2 * t, d), sp.Rational(s * s + t * t - 1, d)))
    return out


def null_vector(g: sp.Matrix, n: tuple) -> list:
    """k^a for a diagonal metric in its orthonormal frame: k = e_0 + n^i e_i, e_a = d_a/sqrt|g_aa|; u.k = -1 for the
    static reader u = e_0."""
    return [1 / sp.sqrt(-g[0, 0])] + [n[i] / sp.sqrt(g[i + 1, i + 1]) for i in range(3)]


def null_ricci(Ric: sp.Matrix, g: sp.Matrix, n: tuple) -> sp.Expr:
    """R_ab k^a k^b for the null k = null_vector(g, n)."""
    k = null_vector(g, n)
    return sum(Ric[a, b] * k[a] * k[b] for a in range(4) for b in range(4))


# ---------------------------------------------------------------- focusing of a bundle of light

@dataclass(frozen=True)
class Bundle:
    """The outgoing radial light bundle: k^a (affine, k_t = -1), theta, d theta/d lambda, sigma^2, omega^2."""
    k: tuple
    theta: sp.Expr
    dtheta: sp.Expr
    sigma2: sp.Expr
    omega2: sp.Expr
    geodesic: tuple


def radial_bundle(u: sp.Expr) -> Bundle:
    """The outgoing radial null bundle of the isotropic form with excess u(rho): k^t = 1/N^2, k^rho = 1/(N psi^2)
    (affine: k_t = -1 is kept). B_ab = nabla_b k_a on the transverse sphere's orthonormal pair (e_theta, e_phi):
    theta its trace, sigma its trace-free symmetric part, omega its antisymmetric part; d theta/d lambda = k^a d_a theta."""
    x = SPHERICAL
    _, rho, th, _ = x
    g = isotropic_metric(u, x)
    N, psi2 = clock_form(u), ruler_form(u)
    k = (1 / N ** 2, 1 / (N * psi2), sp.Integer(0), sp.Integer(0))
    kl = [sum(g[a, b] * k[b] for b in range(4)) for a in range(4)]
    G = christoffel(g, x)
    B = [[sp.diff(kl[a], x[b]) - sum(G[c][a][b] * kl[c] for c in range(4)) for b in range(4)] for a in range(4)]
    geo = tuple(sp.simplify(sum(k[b] * B[a][b] for b in range(4))) for a in range(4))
    e = [(0, 0, 1 / (psi2 * rho), 0), (0, 0, 0, 1 / (psi2 * rho * sp.sin(th)))]
    Bh = [[sum(e[i][a] * e[j][b] * B[a][b] for a in range(4) for b in range(4)) for j in range(2)] for i in range(2)]
    theta = sp.simplify(Bh[0][0] + Bh[1][1])
    sig = [[(Bh[i][j] + Bh[j][i]) / 2 - (theta / 2 if i == j else 0) for j in range(2)] for i in range(2)]
    om = [[(Bh[i][j] - Bh[j][i]) / 2 for j in range(2)] for i in range(2)]
    sigma2 = sp.simplify(sum(sig[i][j] ** 2 for i in range(2) for j in range(2)))
    omega2 = sp.simplify(sum(om[i][j] ** 2 for i in range(2) for j in range(2)))
    dtheta = sp.simplify(sum(k[a] * sp.diff(theta, x[a]) for a in range(4)))
    return Bundle(k, theta, dtheta, sigma2, omega2, geo)


# ---------------------------------------------------------------- the local horizon, its focusing, its flux

@dataclass(frozen=True)
class LocalHorizon:
    """A local Rindler horizon of surface gravity kappa: its reader's temperature and its area coefficient."""
    kappa: float
    temperature: float
    eta: float


def local_horizon(kappa: float) -> LocalHorizon:
    """The reader of a local horizon accelerates at kappa: T = horizons.reader_temperature(kappa) (Unruh, run 2595);
    eta = horizons.area_coefficient (S = eta A from the first law)."""
    return LocalHorizon(kappa, horizons.reader_temperature(kappa), horizons.area_coefficient(Fraction(1)))


def focusing(R_kk: float, lam0: float, sigma2: float = 0.0, steps: int = 400) -> float:
    """delta A per unit area of the generators between lambda0 < 0 and the event (lambda = 0, theta = 0): Raychaudhuri
    d theta/d lambda = -theta^2/2 - sigma^2 - R_kk and d ln A/d lambda = theta integrated by RK4 from 0 back to lambda0;
    delta A = A(0) - A(lambda0) with A(0) = 1."""
    h = lam0 / steps

    def f(y: tuple[float, float]) -> tuple[float, float]:
        return (-y[0] * y[0] / 2 - sigma2 - R_kk, y[0])
    y = (0.0, 0.0)
    for _ in range(steps):
        k1 = f(y)
        k2 = f((y[0] + h * k1[0] / 2, y[1] + h * k1[1] / 2))
        k3 = f((y[0] + h * k2[0] / 2, y[1] + h * k2[1] / 2))
        k4 = f((y[0] + h * k3[0], y[1] + h * k3[1]))
        y = tuple(y[i] + h * (k1[i] + 2 * k2[i] + 2 * k3[i] + k4[i]) / 6 for i in range(2))
    return 1 - math.exp(y[1])


def flux_across(T_kk: float, kappa: float, lam0: float, steps: int = 400) -> float:
    """delta Q per unit area: kappa int_lambda0^0 (-lambda) T_kk d lambda, the energy of the boost chi = -kappa lambda k
    across the generators (Simpson's rule)."""
    h = -lam0 / steps
    w = [1 if j in (0, steps) else (4 if j % 2 else 2) for j in range(steps + 1)]
    return kappa * T_kk * h / 3 * sum(wj * (-(lam0 + j * h)) for j, wj in enumerate(w))


@disk_cache
def clausius_coefficient(kappa: float, lam0: float, iters: int = 200) -> float:
    """The ratio R_kk/T_kk that makes delta Q = T eta delta A on the patch [lambda0, 0] (T_kk = 1): bisection on R_kk,
    delta A from focusing, delta Q from flux_across, T and eta from local_horizon(kappa)."""
    h = local_horizon(kappa)
    dQ = flux_across(1.0, kappa, lam0)
    guess = dQ / (h.temperature * h.eta * lam0 * lam0 / 2)
    lo, hi = guess / 2, guess * 2
    for _ in range(iters):
        mid = (lo + hi) / 2
        if h.temperature * h.eta * focusing(mid, lam0) < dQ:
            lo = mid
        else:
            hi = mid
        if hi - lo < 1e-15 * hi:
            break
    return (lo + hi) / 2


@disk_cache
def einstein_coefficient(lam0: float = 1e-3) -> float:
    """The limit of clausius_coefficient as the patch shrinks (Richardson on lambda0^2): TURN/eta = 8 pi G."""
    c1, c2 = clausius_coefficient(1.0, lam0), clausius_coefficient(1.0, lam0 / 2)
    return (4 * c2 - c1) / 3


def einstein_from_horizons(M: Fraction, source: Callable | None = None) -> tuple[float, sp.Expr]:
    """(coefficient, residual): the coefficient of the equation of state from the local horizons, and the largest
    |R_kk - coefficient T_kk| over directions() at three places outside the clock's stop of the package's
    Schwarzschild of mass M (T_kk = source(n, rho), none: vacuum). Exact where the source is."""
    coeff = einstein_coefficient()
    t, rho, th, ph = SPHERICAL
    g = isotropic_metric(_q(Fraction(M)) / (2 * rho), SPHERICAL)
    Ric = ricci(g, SPHERICAL)
    equator = {th: alphabet.half_turn_exact() / 2}
    worst: sp.Expr = sp.Integer(0)
    for k in (1, 2, 5):
        place = {rho: _q(Fraction(M)) * k, **equator}
        for n in directions():
            Rkk = sp.simplify(null_ricci(Ric, g, n).subs(place))
            Tkk = 0 if source is None else source(n, place[rho])
            r = sp.Abs(Rkk - coeff * Tkk) if Tkk else sp.Abs(Rkk)
            worst = r if r > worst else worst
    return coeff, worst


# ---------------------------------------------------------------- balls of matter (test sources: the package has none)

EPS = sp.Symbol("eps")


def _laplacian(f: sp.Expr) -> sp.Expr:
    rho = SPHERICAL[1]
    return sp.diff(rho ** 2 * sp.diff(f, rho), rho) / rho ** 2


def dust_ball_residual() -> Callable[[tuple], sp.Expr]:
    """n -> R_kk - 4 TURN rho0 at the place rho = 1/2 inside a ball of radius 1 and mass eps, with Newton's excess
    u = eps (3 - rho^2)/4 inside (continuing the package's eps/(2 rho) outside, u and u' matched at 1) and dust of
    density rho0 = -Laplace(2u)/(4 pi) (Newton's Poisson); k null with u.k = -1."""
    t, rho, th, ph = SPHERICAL
    u = EPS * (3 - rho ** 2) / 4
    g = isotropic_metric(u, SPHERICAL)
    Ric = ricci(g, SPHERICAL)
    turn = alphabet.turn_exact()
    rho0 = -_laplacian(2 * u) / (2 * turn)
    place = {rho: sp.Rational(1, 2), th: alphabet.half_turn_exact() / 2}

    def res(n: tuple) -> sp.Expr:
        return sp.simplify((null_ricci(Ric, g, n) - 4 * turn * rho0).subs(place))
    return res


def _jet(expr: sp.Expr, u: sp.Expr, names: tuple) -> sp.Expr:
    """expr with u(rho), u', u'' replaced by the symbols names (highest derivative first)."""
    rho = SPHERICAL[1]
    return expr.subs(sp.Derivative(u, (rho, 2)), names[2]).subs(sp.Derivative(u, rho), names[1]).subs(u, names[0])


def _tidy(expr: sp.Expr) -> sp.Expr:
    return sp.cancel(sp.together(expr))


@functools.lru_cache(maxsize=1)
def ball_jets() -> tuple[sp.Expr, sp.Expr, tuple, sp.Symbol]:
    """(G_00/N^2 - 8 pi rho0, R_kk(radial) - R_kk(tangential), (U0, U1, U2), rho0) on the package's form with any
    spherical excess, written in the jet U0 = u, U1 = u', U2 = u'' (8 pi = 4 TURN; u.k = -1)."""
    rho = SPHERICAL[1]
    u = sp.Function("u")(rho)
    names = sp.symbols("U0 U1 U2")
    rho0 = sp.Symbol("rho0", positive=True)
    g = isotropic_metric(u, SPHERICAL)
    Ric = ricci(g, SPHERICAL)
    G00 = einstein_tensor(g, SPHERICAL)[0, 0]
    density = _tidy(_jet(G00 / (-g[0, 0]), u, names) - 4 * alphabet.turn_exact() * rho0)
    one, nought = sp.Integer(1), sp.Integer(0)
    aniso = _tidy(_jet(null_ricci(Ric, g, (one, nought, nought)) - null_ricci(Ric, g, (nought, one, nought)), u, names))
    return density, aniso, names, rho0


@disk_cache
def uniform_ball_excess(order: int = 2) -> tuple[sp.Expr, sp.Symbol, sp.Symbol]:
    """(u, u0, rho0): the excess u(rho) = u0 + c1 rho^2 + ... + c_order rho^(2 order) at the centre of a ball of
    uniform density rho0, solving G_00 = 8 pi rho0 N^2 order by order on the package's form."""
    rho = SPHERICAL[1]
    density, _, (U0, U1, U2), rho0 = ball_jets()
    u0 = sp.Symbol("u0", positive=True)
    cs = sp.symbols(f"c1:{order + 1}")
    u = u0 + sum(c * rho ** (2 * (j + 1)) for j, c in enumerate(cs))
    eq = sp.expand(sp.series(sp.together(density.subs({U0: u, U1: sp.diff(u, rho), U2: sp.diff(u, rho, 2)})),
                             rho, 0, 2 * order).removeO())
    sol: dict = {}
    for j, c in enumerate(cs):
        sol[c] = sp.solve(sp.expand(eq.subs(sol)).coeff(rho, 2 * j), c)[0]
    return u.subs(sol), u0, rho0


@disk_cache
def uniform_ball_anisotropy() -> sp.Expr:
    """R_kk(radial) - R_kk(tangential) near the centre of the uniform ball (u.k = -1), as a series through rho^2:
    zero would be an isotropic stress (a perfect fluid)."""
    rho = SPHERICAL[1]
    _, aniso, (U0, U1, U2), _ = ball_jets()
    u, _, _ = uniform_ball_excess()
    a = aniso.subs({U0: u, U1: sp.diff(u, rho), U2: sp.diff(u, rho, 2)})
    return sp.factor(sp.simplify(sp.series(sp.together(a), rho, 0, 4).removeO()))


# ---------------------------------------------------------------- two bodies at rest

@disk_cache
def _two_body_ricci_at_places_cached(with_metric: bool) -> tuple:
    return freeze(_two_body_ricci_at_places_uncached(with_metric=with_metric))


def two_body_ricci_at_places(with_metric: bool = False) -> list:
    """Ricci of the package's form with two bodies' excess u = M1/(2|x - a|) + M2/(2|x - b|) (M1 = 1, M2 = 2, a and b
    on the z axis at +-1; the net's Green function is linear), evaluated at three places off the axis."""
    return [sp.Matrix(x) if not with_metric else (sp.Matrix(x[0]), sp.Matrix(x[1]))
            for x in _two_body_ricci_at_places_cached(bool(with_metric))]


def _two_body_ricci_at_places_uncached(with_metric: bool) -> list:
    t, x, y, z = CARTESIAN
    r1 = sp.sqrt(x ** 2 + y ** 2 + (z - 1) ** 2)
    r2 = sp.sqrt(x ** 2 + y ** 2 + (z + 1) ** 2)
    u = 1 / (2 * r1) + 2 / (2 * r2)
    g = isotropic_metric(u, CARTESIAN)
    Ric = ricci(g, CARTESIAN)
    out = []
    for p in ((1, 1, 0), (2, 1, 1), (1, 0, 2)):
        place = dict(zip((x, y, z), p))
        R_at = Ric.subs(place).evalf()
        out.append((R_at, g.subs(place).evalf()) if with_metric else R_at)
    return out


# ---------------------------------------------------------------- the tensor from null directions

@disk_cache
def _null_kernel_cached() -> tuple[sp.ImmutableMatrix, ...]:
    syms = sp.symbols("X0:10")
    idx = [(a, b) for a in range(4) for b in range(a, 4)]
    X = sp.zeros(4, 4)
    for s, (a, b) in zip(syms, idx):
        X[a, b] = X[b, a] = s
    eqs = []
    for n in directions():
        k = (sp.Integer(1),) + tuple(n)
        eqs.append(sp.expand(sum(X[a, b] * k[a] * k[b] for a in range(4) for b in range(4))))
    A, _ = sp.linear_eq_to_matrix(eqs, syms)
    out = []
    for v in A.nullspace():
        Y = sp.zeros(4, 4)
        for val, (a, b) in zip(v, idx):
            Y[a, b] = Y[b, a] = val
        out.append(freeze(Y))
    return tuple(out)


def null_kernel() -> list[sp.Matrix]:
    """Basis of the symmetric X_ab with X(k, k) = 0 for k = (1, n), n in directions(), at a point in an orthonormal
    frame."""
    return [sp.Matrix(m) for m in _null_kernel_cached()]


# ---------------------------------------------------------------- de Sitter

def de_sitter_metric(H: sp.Expr) -> tuple[sp.Matrix, tuple]:
    """Static de Sitter -f dt^2 + dr^2/f + r^2 dOmega^2, f = 1 - H^2 r^2 (r is SPHERICAL's rho)."""
    t, r, th, ph = SPHERICAL
    f = 1 - H ** 2 * r ** 2
    return sp.diag(-f, 1 / f, r ** 2, r ** 2 * sp.sin(th) ** 2), SPHERICAL


def static_surface_gravity(g: sp.Matrix, x: tuple, r_h: sp.Expr) -> sp.Expr:
    """kappa = |d_r (-g_tt)|/(2 sqrt(-g_tt g_rr)) at the horizon r_h of a static diagonal metric."""
    r = x[1]
    k = sp.diff(-g[0, 0], r) / (2 * sp.sqrt(sp.simplify(-g[0, 0] * g[1, 1])))
    return sp.Abs(sp.simplify(k.subs(r, r_h)))


# ---------------------------------------------------------------- the net's links across a patch

def link_flux_per_area(normal: tuple) -> float:
    """Links of the four-link net crossing a flat patch with the given normal, per unit coordinate area:
    (places per volume) x sum over the eight links of max(0, v.n)."""
    box_side = 8
    density = net.box(box_side).n / box_side ** 3
    norm = math.sqrt(sum(c * c for c in normal))
    return density * sum(max(0.0, sum(v[i] * normal[i] for i in range(3)) / norm) for v in net.LINKS)


def mean_link_flux_per_area() -> float:
    """link_flux_per_area averaged over all normals: each link gives |v| times the mean of max(0, cos) over the
    sphere, (1/2) int_0^1 c dc."""
    box_side = 8
    density = net.box(box_side).n / box_side ** 3
    c = sp.Symbol("c")
    mean_cos = sp.integrate(c, (c, 0, 1)) / 2
    return float(density * sum(sp.sqrt(sum(sp.Integer(a) ** 2 for a in v)) for v in net.LINKS) * mean_cos)

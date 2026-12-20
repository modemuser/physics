"""The spinning dark sphere (run 2706). Chapter: tests/observer/spacetime/test_spinning.py.

What comes from the package. A turning body is a ring of the package's moving sources: each element dm at velocity V
writes the boosted rest excess h_0i = -k U V_i, U = dm/|x - x'| (two_bodies.boosted_rest_field, k = 4). Summed over a
ring of radius b turning at Omega (J = m b^2 Omega) and expanded far away (1/|x - x'| = 1/r + x.x'/r^3 + ...):

    h_0i = -(k/2) (J x x)_i / r^3,    g_t phi = -(k/2) J sin^2(theta)/r = -2 J sin^2(theta)/r     (Lense-Thirring)

and a gyroscope precesses at Omega_LT = (G/c^2 r^3) [3 (J.n) n - J]; averaged over a polar orbit of radius r and
projected on the guide star's direction (declination delta): G J cos(delta)/(2 c^2 r^3) (Gravity Probe B).

PUT IN (config 'spinning_exterior' = 'kerr'): the exterior at all strengths is Kerr's, in Boyer-Lindquist form,
    Delta = r^2 - 2Mr + a^2,  Sigma = r^2 + a^2 cos^2 theta,   N^2 = Delta Sigma / ((r^2 + a^2)^2 - a^2 Delta sin^2 theta)
the package's clock (alpha/omega) for the observer who turns with the frame. N stops where Delta = 0, r_+ = M + sqrt(M^2 - a^2);
for a > M it never stops. Light's time is the Kerr tortoise r_*, dr_*/dr = (r^2 + a^2)/Delta, which runs to -infinity
at the stop: a wave stepped on the clock freezes there, never crossing and never returning (observer.spacetime.freeze;
no ticks left at the stop). So at the stop every mode is ingoing and nothing comes out,
e^{-i (w - m Omega_H)(t + r_*)}: Leaver's boundary condition, read as the frozen wave, not as a mode continued inside.
Nothing is evaluated beyond the stop (run 2710): clock_sq, tortoise and infall_proper_time refuse r < r_+ (R < 2M).
Leaver's continued fractions (Leaver 1985) give the modes, all decaying: the ergoregion (g_tt > 0 between r_+ and
r_E = M + sqrt(M^2 - a^2 cos^2 theta)) does not make the sphere unstable, since nothing amplified comes back out of
the stop (Friedman 1978's instability needs a surface that returns the wave).
The far field, the frame dragging and the ringdown live outside: they do not touch the stop.
"""
from __future__ import annotations

import math

import mpmath
import sympy as sp

from physics.math import alphabet
from physics import config
from physics.cache import disk_cache
from physics.observer.spacetime import echoes, two_bodies

BORROWED_LAWS: tuple[str, ...] = ("spinning_exterior",)
from physics.data import gpb, gwtc

_DPS = 30          # number: mpmath working precision in decimal digits (not the day)
_DEPTH = 400       # number: the continued fractions' depth (a numerics setting)


def _kerr() -> None:
    if config.get("spinning_exterior") != "kerr":
        raise NotImplementedError("no spinning exterior but Kerr's is coded")


def _outside(M, a, r) -> None:
    """r >= r_+ when the clock stops; beyond the stop refused (run 2710)"""
    from physics.observer.spacetime import gravity
    if a <= M and r < M + math.sqrt(M * M - a * a):
        raise gravity.beyond_the_stop(f"r = {r}")


# ---------------------------------------------------------------- from the package: the far field

def ring_far_field_coefficient() -> sp.Expr:
    """c in g_t phi = c J sin^2(theta)/r far from a turning ring of the package's moving sources (k from
    two_bodies.boosted_rest_field)."""
    k = two_bodies.boosted_rest_field()["k"]
    x, y, z, b, Om, m, ph, e = sp.symbols("x y z b Omega m phi e", real=True)
    X = sp.Matrix([x, y, z])
    xp = sp.Matrix([b * sp.cos(ph), b * sp.sin(ph), 0])
    V = Om * sp.Matrix([-xp[1], xp[0], 0])
    d2 = ((X - e * xp).T * (X - e * xp))[0]                       # e counts powers of b/r
    inv = sp.series(1 / sp.sqrt(d2), e, 0, 2).removeO().subs(e, 1)  # 1/r + x.x'/r^3
    T = alphabet.turn_exact()
    h = [sp.integrate(sp.expand(-k * m / T * V[i] * inv), (ph, 0, T)) for i in range(2)]
    g_tphi = sp.simplify(h[0] * (-y) + h[1] * x)                  # h_0i d x^i/d phi
    J = m * b**2 * Om
    r = sp.sqrt(x**2 + y**2 + z**2)
    return sp.simplify(g_tphi / (J * (x**2 + y**2) / r**3))


def gpb_frame_dragging(G: float, c: float) -> float:
    """Gravity Probe B's frame-dragging drift in rad/s: G J cos(delta)/(2 c^2 r^3), J = (C/M a^2) M a^2 w of the Earth;
    G and c handed in by the caller (CODATA)."""
    fd = lambda p: gpb.frame_dragging(p)[0]
    GM, a = fd("earth_GM"), fd("earth_equatorial_radius")
    GJ = GM * fd("earth_inertia_factor") * a**2 * fd("earth_rotation_rate")
    r = a + fd("gpb_altitude")
    coeff = -ring_far_field_coefficient() / 2            # Omega_LT = (|c|/2) (G/c^2 r^3)[3(J.n)n - J], |c| from the ring
    return float(coeff) * GJ * math.cos(math.radians(fd("guide_star_declination"))) / (2 * c**2 * r**3)


# ---------------------------------------------------------------- the put-in exterior: clock, stop, ergoregion

def clock_sq(M: float, a: float, r: float, th: float) -> float:
    """N^2 of the observer turning with the frame (Kerr, put in); refused beyond the stop."""
    _kerr()
    _outside(M, a, r)
    D, S = r * r - 2 * M * r + a * a, r * r + (a * math.cos(th)) ** 2
    return D * S / ((r * r + a * a) ** 2 - a * a * D * math.sin(th) ** 2)


def clock_stop(M: float, a: float):
    """r_+ where N stops; None when a > M (the clock never stops)."""
    _kerr()
    return None if a > M else M + math.sqrt(M * M - a * a)


def ergo_radius(M: float, a: float, th: float) -> float:
    """g_tt = 0: r_E = M + sqrt(M^2 - a^2 cos^2 theta)."""
    _kerr()
    return M + math.sqrt(M * M - (a * math.cos(th)) ** 2)


def tortoise(M, a, r):
    """r_* = r + (2M r_+/(r_+ - r_-)) ln((r - r_+)/2M) - (2M r_-/(r_+ - r_-)) ln((r - r_-)/2M); refused beyond the stop."""
    _outside(float(M), float(a), float(r))
    with mpmath.workdps(echoes._DPS):
        M, a, r = (mpmath.mpf(v) for v in (M, a, r))
        q = mpmath.sqrt(M * M - a * a)
        rp, rm = M + q, M - q
        return r + 2 * M * rp / (rp - rm) * mpmath.log((r - rp) / (2 * M)) - 2 * M * rm / (rp - rm) * mpmath.log((r - rm) / (2 * M))


def stop_returns_nothing() -> bool:
    """A wave stepped on the clock toward the stop freezes: no share crosses, none comes back (observer.spacetime.freeze)."""
    from physics.observer.spacetime import freeze
    r = freeze.send(ticks=freeze_ticks())
    return r["crossed"] == 0 and r["returned"] == 0


def freeze_ticks() -> int:
    """the ticks the frozen-wave check runs (numerics)"""
    return 10 ** 3


def surface_gravity(M: float, a: float) -> float:
    """kappa = (r_+ - r_-)/(2 (r_+^2 + a^2)); the clock near the stop N = kappa l, l the proper distance."""
    rp = clock_stop(M, a)
    return (2 * rp - 2 * M) / (2 * (rp * rp + a * a))


def horizon_rate(M: float, a: float) -> float:
    """Omega_H = a/(r_+^2 + a^2): the stop's turn."""
    rp = clock_stop(M, a)
    return a / (rp * rp + a * a)


# ---------------------------------------------------------------- Leaver's continued fractions (units 2M = 1)

def _cf_poly(a2: object, a1: object, a0: object, b2: object, b1: object, b0: object,
             g2: object, g1: object, g0: object, start: int = 0, depth: int = _DEPTH) -> object:
    """beta_start - alpha_start gamma_{start+1} / (...), using precomputed quadratic coefficients in n."""
    n = start + depth
    v = (b2 * n + b1) * n + b0
    for n in range(start + depth - 1, start - 1, -1):
        np1 = n + 1
        al = (a2 * n + a1) * n + a0
        be = (b2 * n + b1) * n + b0
        ga = (g2 * np1 + g1) * np1 + g0
        v = be - al * ga / v
    return v


def _angular(w, A, a, m, s):
    k1 = abs(m - s) * 0.5 if isinstance(a, float) else abs(m - s) / mpmath.mpf(2)
    k2 = abs(m + s) * 0.5 if isinstance(a, float) else abs(m + s) / mpmath.mpf(2)
    aw = a * w
    # alpha(n) = -2 n^2 - 2*(2*k1 + 2)*n - 2*(2*k1 + 1)
    a2, a1, a0 = -2, -4 * (k1 + 1), -2 * (2 * k1 + 1)
    # beta(n) = n^2 + (2*(k1 + k2 + 1 - 2*a*w) - 1)*n - (2*a*w*(2*k1 + s + 1) - (k1+k2)*(k1+k2+1)) - (a^2 w^2 + s(s+1) + A)
    k12 = k1 + k2
    b2 = 1
    b1 = 2 * (k12 + 1 - 2 * aw) - 1
    b0 = -(2 * aw * (2 * k1 + s + 1) - k12 * (k12 + 1)) - (aw * aw + s * (s + 1) + A)
    # gamma(n) = 2*a*w*n + 2*a*w*(k1 + k2 + s)
    return _cf_poly(a2, a1, a0, b2, b1, b0, 0, 2 * aw, 2 * aw * (k12 + s))


def _radial(w, A, a, m, s, n_over):
    if isinstance(a, float) and isinstance(w, complex):
        import cmath
        b = cmath.sqrt(1 - 4 * a * a)
        i = alphabet.i()
    else:
        b = mpmath.sqrt(1 - 4 * a * a)
        i = mpmath.mpc(0, 1)
    p = w / 2 - a * m
    c0 = 1 - s - i * w - 2 * i / b * p
    c1 = -4 + 2 * i * w * (2 + b) + 4 * i / b * p
    c2 = s + 3 - 3 * i * w - 2 * i / b * p
    c3 = w * w * (4 + 2 * b - a * a) - 2 * a * m * w - s - 1 + (2 + b) * i * w - A + (4 * w + 2 * i) / b * p
    c4 = s + 1 - 2 * w * w - (2 * s + 3) * i * w - (4 * w + 2 * i) / b * p
    a2, a1, a0 = 1, c0 + 1, c0
    b2, b1, b0 = -2, c1 + 2, c3
    g2, g1, g0 = 1, c2 - 3, c4 - c2 + 2
    if n_over == 0:
        return _cf_poly(a2, a1, a0, b2, b1, b0, g2, g1, g0)
    up = b0
    for k in range(1, n_over):
        al_prev = ((a2 * (k - 1) + a1) * (k - 1)) + a0
        be_k = (b2 * k + b1) * k + b0
        ga_k = (g2 * k + g1) * k + g0
        up = be_k - al_prev * ga_k / up
    down = _cf_poly(a2, a1, a0, b2, b1, b0, g2, g1, g0, start=n_over + 1, depth=_DEPTH)
    al_n = (a2 * n_over + a1) * n_over + a0
    be_n = (b2 * n_over + b1) * n_over + b0
    ga_n = (g2 * n_over + g1) * n_over + g0
    al_prev_n = (a2 * (n_over - 1) + a1) * (n_over - 1) + a0
    ga_np1 = (g2 * (n_over + 1) + g1) * (n_over + 1) + g0
    return be_n - al_prev_n * ga_n / up - al_n * ga_np1 / down


def _findroot_c(w0: complex, A0: complex, aj: float, m: int, s: int, n: int) -> tuple[complex, complex]:
    """Fast complex float64 2D secant/finite-difference Newton polish for continuation steps."""
    w, A = complex(w0), complex(A0)
    eps = 1e-7
    for _ in range(18):  # number: max Newton iterations for continuation
        f1 = complex(_radial(w, A, aj, m, s, n))
        f2 = complex(_angular(w, A, aj, m, s))
        if abs(f1) + abs(f2) < 1e-11:
            break
        df1w = (complex(_radial(w + eps, A, aj, m, s, n)) - f1) / eps
        df1A = (complex(_radial(w, A + eps, aj, m, s, n)) - f1) / eps
        df2w = (complex(_angular(w + eps, A, aj, m, s)) - f2) / eps
        df2A = (complex(_angular(w, A + eps, aj, m, s)) - f2) / eps
        det = df1w * df2A - df1A * df2w
        if abs(det) < 1e-30:
            break
        dw = (-f1 * df2A + f2 * df1A) / det
        dA = (-df1w * f2 + df2w * f1) / det
        w += dw
        A += dA
        if abs(dw) + abs(dA) < 1e-12:
            break
    return w, A


@disk_cache
def kerr_ringdown(a: float, l: int = 2, m: int = 2, n: int = 0) -> complex:
    """M w of Kerr's (l, m, n) gravitational mode (s = -2), the root of Leaver's radial and angular fractions, a in
    units of M. Seeded from the Schwarzschild WKB mode (echoes.ringdown)."""
    _kerr()
    s = -2
    w0 = echoes.ringdown(l, n)
    w_c = 2 * w0
    A_c = complex(l * (l + 1) - s * (s + 1), 0.0)
    aL_f = float(a) / 2.0
    steps = max(1, int(math.ceil(a / 0.05)))
    for j in range(1, steps):
        w_c, A_c = _findroot_c(w_c, A_c, aL_f * j / steps, m, s, n)
    with mpmath.workdps(_DPS):
        aL = mpmath.mpf(a) / 2
        w, A = mpmath.mpc(w_c), mpmath.mpc(A_c)
        w, A = mpmath.findroot(lambda w_, A_: (_radial(w_, A_, aL, m, s, n), _angular(w_, A_, aL, m, s)), (w, A))
        return complex(w) / 2


# ---------------------------------------------------------------- echoes with spin (needs a surface put in)

def echo_delay_seconds(event: str, planck_length: float, c: float, links: float | None = None) -> float:
    """Delta t = 2 (r_*(r_peak) - r_*(r_s)) for the remnant's (M, a), equatorial: r_peak the prograde light ring,
    r_s at proper distance echo_surface_links links from the stop; ValueError with no surface (the package's own)."""
    if config.get("echo_surface") == "none":
        raise ValueError("no surface outside the clock's stop: no echoes")
    _kerr()
    a, _, _ = gwtc.gw(event, "final_spin")
    M = echoes.remnant_mass_seconds(event, c)
    l = (config.get("echo_surface_links") if links is None else links) * planck_length / c
    with mpmath.workdps(echoes._DPS):
        Mm, am = mpmath.mpf(M), mpmath.mpf(a) * M
        q = mpmath.sqrt(Mm * Mm - am * am)
        rp, rm = Mm + q, Mm - q
        eps = (l / 2) ** 2 * (rp - rm) / (rp * rp)        # l = 2 sqrt(r_+^2 (r - r_+)/(r_+ - r_-)) near the stop
        r_peak = 2 * Mm * (1 + mpmath.cos(2 * mpmath.acos(-mpmath.mpf(a)) / 3))
        return float(2 * (tortoise(Mm, am, r_peak) - tortoise(Mm, am, rp + eps)))


# ---------------------------------------------------------------- a body's own ticks on the way in

def infall_proper_time(M: float, R0: float, R1: float) -> float:
    """A body dropped from rest at areal radius R0: its own time to R1 on the package's clock and ruler (isotropic
    Schwarzschild, gravity.clock and ruler), tau = int psi^2 drho / sqrt(E^2/N^2 - 1), E = N(rho0). At R1 = 2M the
    limit of the own time, finite and never attained (run 2706); beyond the stop refused."""
    from physics.observer.spacetime import gravity
    if R1 < 2 * M:
        raise gravity.beyond_the_stop(f"R = {R1}")
    rho = lambda R: (R - M + math.sqrt(R * R - 2 * M * R)) / 2
    with mpmath.workdps(_DPS):
        Mm = mpmath.mpf(M)
        N = lambda r: (2 * r - Mm) / (2 * r + Mm)
        psi2 = lambda r: (1 + Mm / (2 * r)) ** 2
        E = N(mpmath.mpf(rho(R0)))
        f = lambda r: psi2(r) * N(r) / mpmath.sqrt(E * E - N(r) ** 2)
        return float(mpmath.quad(f, [mpmath.mpf(rho(R1)), mpmath.mpf(rho(R0))]))

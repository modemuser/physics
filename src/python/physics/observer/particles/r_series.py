"""The R ratio's QCD series and the strong coupling's running at more loops (run 2717): two borrowed laws, in their
established forms, set beside the package's labels and alpha_s.

    R = sigma(e+e- -> hadrons)/sigma(e+e- -> mu+mu-), massless quarks, photon exchange, a = alpha_s(sqrt s)/pi:

        R = N_c sum Q^2 [1 + c_1 a + c_2 a^2 + c_3 a^3] + (sum Q)^2 c_3^SI a^3

        c_1 = 1
        c_2 = 365/24 - 11 zeta_3 + n_f (-11/12 + 2/3 zeta_3)                                    = 1.9857 - 0.1153 n_f
        c_3 = 87029/288 - 121/48 pi^2 - 1103/4 zeta_3 + 275/6 zeta_5
              + n_f (-7847/216 + 11/36 pi^2 + 262/9 zeta_3 - 25/9 zeta_5)
              + n_f^2 (151/162 - 1/108 pi^2 - 19/27 zeta_3)                    = -6.63694 - 1.20013 n_f - 0.00518 n_f^2
        c_3^SI = 55/72 - 5/3 zeta_3                                                                         = -1.2395

    the exact forms of Baikov, Chetyrkin, Kuhn and Rittinger, Phys. Lett. B 714 (2012) 62, arXiv:1206.1288, eq. (13);
    the a^3 term is Gorishny, Kataev and Larin, Phys. Lett. B 259 (1991) 144, and Surguladze and Samuel, Phys. Rev.
    Lett. 66 (1991) 560; the PDG's QCD review (RPP 2024) prints them as eq. (9.9). The pi^2 terms of c_3 are the
    continuation from the space-like Adler function to the time-like R, -(pi^2/3) (b_0 pi)^2 a^3 with b_0 pi =
    (11 - 2 n_f/3)/4.

    The running, the PDG's eq. (9.3): mu^2 d alpha_s/d mu^2 = -(b_0 alpha_s^2 + b_1 alpha_s^3 + b_2 alpha_s^4), with
        b_0 = (11 C_A - 4 n_f T_R)/(12 pi)                                  = (33 - 2 n_f)/(12 pi)
        b_1 = (17 C_A^2 - n_f T_R (10 C_A + 6 C_F))/(24 pi^2)                = (153 - 19 n_f)/(24 pi^2)
        b_2 = (2857 - 5033 n_f/9 + 325 n_f^2/27)/(128 pi^3)                   (SU(3))
    b_0 is the package's, counted on the gluon roots (quark_angle.strong_b0 / 4 pi); C_A the colours, C_F
    quark_angle.casimir_fundamental, T_R = 1/2. alpha_s is integrated in ln mu^2 (fourth-order Runge-Kutta), n_f
    stepping at the package's thresholds (quark_colour.thresholds) with alpha_s continuous there (the MS-bar matching at
    mu = m_h is continuous at one loop; its two-loop step, c_20 alpha_s^3 with c_20 = -11/(72 pi^2), is left out). At
    one loop this is the package's own running (quark_angle.inverse_alpha_s).

    ORDER                         the published order of the series used here, 3 (a^3; a^4 is known, PDG (9.9c), not used)
    coefficient_in_n_f(n)         c_n as (the constant, the n_f term, the n_f^2 term)
    coefficients(n_f)             (c_1, c_2, c_3) at n_f, non-singlet
    singlet_coefficient()         c_3^SI
    total_coefficients(flavours)  (c_1, c_2, c_3 + c_3^SI (sum Q)^2/(N_c sum Q^2)): R/(N_c sum Q^2) - 1 by powers of a
    r_ratio(flavours, a, order)   R to the order, the package's charges and colours (hadrons.r_ratio, hadrons.quark)
    beta(n_f)                     (b_0, b_1, b_2)
    alpha_s(mu, anchor, thresholds, loops)   alpha_s at mu (MeV) from anchor = (mu_0 MeV, alpha_s(mu_0))

Borrowed (in config: law_r_ratio_series, law_multi_loop_running): the R series to a^3 and the running at two and three loops.
The numbers below are the published forms, each line marked; nothing here is fitted.
"""
from __future__ import annotations

from fractions import Fraction

from physics.math import alphabet
from physics.modem.kind import COLOUR
from physics.observer.particles import hadrons as H
from physics.observer.particles import quark_angle as K

BORROWED_LAWS: tuple[str, ...] = ("law_r_ratio_series", "law_multi_loop_running")

ORDER = 3                                                        # the series is used to a^3


def _zeta(k: int) -> float:
    from scipy.special import zeta
    return float(zeta(k))


def coefficient_in_n_f(n: int) -> tuple[float, float, float]:
    """c_n of R/(N_c sum Q^2) as (constant, n_f term, n_f^2 term), non-singlet (Baikov et al. 2012, eq. (13))"""
    z3, z5, pi2 = _zeta(3), _zeta(5), alphabet.half_turn() ** 2
    if n == 1:
        return (1.0, 0.0, 0.0)
    if n == 2:
        return (365 / 24 - 11 * z3,                                                    # number: GKL 1991, c_2 constant (Baikov 2012 eq. 13)
                -11 / 12 + 2 / 3 * z3,                                                 # number: GKL 1991, c_2 n_f term
                0.0)
    if n == 3:
        return (87029 / 288 - 121 / 48 * pi2 - 1103 / 4 * z3 + 275 / 6 * z5,          # number: GKL 1991 / SS 1991, c_3 constant (Baikov 2012 eq. 13)
                -7847 / 216 + 11 / 36 * pi2 + 262 / 9 * z3 - 25 / 9 * z5,             # number: GKL 1991 / SS 1991, c_3 n_f term
                151 / 162 - pi2 / 108 - 19 / 27 * z3)                                  # number: GKL 1991 / SS 1991, c_3 n_f^2 term
    raise ValueError(f"the series is used to a^{ORDER}")


def coefficients(n_f: int) -> tuple[float, ...]:
    """(c_1, ..., c_ORDER) at n_f, non-singlet"""
    return tuple(c0 + c1 * n_f + c2 * n_f * n_f for c0, c1, c2 in (coefficient_in_n_f(n) for n in range(1, ORDER + 1)))


def singlet_coefficient() -> float:
    """c_3^SI = 55/72 - 5/3 zeta_3: the a^3 term of R that goes with (sum Q)^2 (light-by-light, three gluons)"""
    return 55 / 72 - 5 / 3 * _zeta(3)                                                  # number: GKL 1991 / SS 1991, the singlet a^3 term


def _sum_charge(flavours) -> Fraction:
    """sum Q over the flavours, one colour (the package's quark roots)"""
    return sum((H.quark(k, 0, pl).charge for k, pl in flavours), Fraction(0))


def total_coefficients(flavours) -> tuple[float, ...]:
    """R/(N_c sum Q^2) - 1 by powers of a: the non-singlet c_n, with the singlet added to the a^3 term"""
    cs = list(coefficients(len(flavours)))
    eta = float(_sum_charge(flavours) ** 2 / H.r_ratio(*flavours))
    cs[2] += singlet_coefficient() * eta
    return tuple(cs)


def r_ratio(flavours, a: float, order: int = ORDER) -> float:
    """R = N_c sum Q^2 [1 + sum_{n <= order} c_n a^n] + (sum Q)^2 c_3^SI a^3 (the singlet from order 3)"""
    r0 = float(H.r_ratio(*flavours))
    cs = coefficients(len(flavours))[:order]
    ns = r0 * (1 + sum(c * a ** (k + 1) for k, c in enumerate(cs)))
    si = float(_sum_charge(flavours) ** 2) * singlet_coefficient() * a ** 3 if order >= ORDER else 0.0
    return ns + si


def beta(n_f: int) -> tuple[float, float, float]:
    """(b_0, b_1, b_2) of mu^2 d alpha/d mu^2 = -(b_0 alpha^2 + b_1 alpha^3 + b_2 alpha^4) (PDG eq. (9.3)); b_0 the
    package's (counted on the gluon roots)"""
    pi = alphabet.half_turn()
    ca, cf, tr = len(COLOUR), float(K.casimir_fundamental()), 1 / 2
    b0 = float(K.strong_b0(n_f)) / (4 * pi)
    b1 = (17 * ca * ca - n_f * tr * (10 * ca + 6 * cf)) / (24 * pi ** 2)                 # number: two-loop beta (Caswell 1974, Jones 1974)
    b2 = (2857 - 5033 / 9 * n_f + 325 / 27 * n_f ** 2) / (128 * pi ** 3)                # number: three-loop beta (Tarasov, Vladimirov, Zharkov 1980)
    return b0, b1, b2


def _flavours_at(lo: float, marks) -> int:
    return K.LIGHT_FLAVOURS + sum(1 for m in marks if m <= lo)


def decoupling_factor(alpha_s_nf: float, n_light: int, loops: int = 1, scheme: str = "msbar") -> float:
    """zeta_g^2 in alpha_s^(n_light)(m_h) = zeta_g^2 alpha_s^(n_light+1)(m_h) at threshold m_h (Chetyrkin, Kniehl,
    Steinhauser 1997, PRL 79, 2184, eq. (6); PDG RPP 2024 eqs. (9.4), (9.7)): 1 at one loop; 1 + (11/72)(alpha_s/pi)^2
    at two loops in MS-bar at m_h(m_h) (1 - (7/24)(alpha_s/pi)^2 at the pole mass); three-loop CKS term in MS-bar."""
    if loops <= 1:
        return 1.0
    api = alpha_s_nf / alphabet.half_turn()
    if scheme == "pole":
        if loops > 2:
            raise ValueError("three-loop decoupling is implemented in the MS-bar mass scheme only")
        return 1.0 - 7 / 24 * api ** 2                                                  # number: CKS 1997, 2-loop pole-mass decoupling
    if scheme != "msbar":
        raise ValueError(f"unknown decoupling scheme: {scheme}")
    val = 1.0 + 11 / 72 * api ** 2                                                      # number: CKS 1997 / PDG eq. (9.4), 2-loop MS-bar decoupling
    if loops >= 3:
        c3 = (564731 / 124416 - 82043 / 27648 * _zeta(3) - 2633 / 31104 * n_light)      # number: CKS 1997 eq. (6), 3-loop MS-bar decoupling
        val += c3 * api ** 3
    return val


def alpha_s(mu: float, anchor: tuple[float, float], thresholds, loops: int = 1, n_steps: int = 200,
            matching_loops: int = 1, scheme: str = "msbar") -> float:
    """alpha_s at mu (MeV) from anchor (mu_0 MeV, alpha_s(mu_0)), `loops` of the running (1 to 3), n_f stepping at the
    thresholds with `matching_loops` decoupling matching (1 = continuous; 2, 3 = MS-bar or 2-loop pole matching);
    fourth-order Runge-Kutta in ln mu^2"""
    import math
    mu0, alpha = anchor
    if mu == mu0:
        return alpha
    marks = sorted(set(thresholds))
    lo, hi = sorted((mu0, mu))
    pts = [lo] + [m for m in marks if lo < m < hi] + [hi]
    segs = list(zip(pts, pts[1:]))
    if mu < mu0:
        segs = [(b, a) for a, b in reversed(segs)]
    for a_, b_ in segs:
        if matching_loops >= 2 and a_ in marks:
            if b_ > a_ and a_ > mu0:
                n_light = _flavours_at(a_, marks) - 1
                a_nf = alpha
                for _ in range(8):
                    a_nf = alpha / decoupling_factor(a_nf, n_light, matching_loops, scheme)
                alpha = a_nf
            elif b_ < a_ and a_ < mu0:
                n_light = _flavours_at(a_, marks) - 1
                alpha = alpha * decoupling_factor(alpha, n_light, matching_loops, scheme)
        bs = beta(_flavours_at(min(a_, b_), marks))[:loops]
        f = lambda x: -x * x * sum(b * x ** i for i, b in enumerate(bs))
        h = (2 * math.log(b_ / a_)) / n_steps
        for _ in range(n_steps):
            k1 = f(alpha)
            k2 = f(alpha + h * k1 / 2)
            k3 = f(alpha + h * k2 / 2)
            k4 = f(alpha + h * k3)
            alpha += h * (k1 + 2 * k2 + 2 * k3 + k4) / 6
    return alpha


def scale_for_alpha_s(target_alpha: float, anchor: tuple[float, float], thresholds, loops: int = 1,
                      lo: float = 1e3, hi: float = 1e9, matching_loops: int = 1, scheme: str = "msbar",
                      n_steps: int = 200, iters: int = 80) -> float:
    """the scale mu (MeV) in [lo, hi] where alpha_s(mu) = target_alpha from anchor, by bisection on ln mu"""
    import math
    g = lambda m: alpha_s(m, anchor, thresholds, loops, n_steps, matching_loops, scheme) - target_alpha
    a, b = math.log(lo), math.log(hi)
    assert g(lo) > 0 > g(hi), (lo, g(lo), hi, g(hi))
    for _ in range(iters):
        mid = (a + b) / 2
        if g(math.exp(mid)) > 0:
            a = mid
        else:
            b = mid
    return math.exp((a + b) / 2)

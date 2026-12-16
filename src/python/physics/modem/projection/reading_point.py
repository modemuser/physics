"""The reading point: where on the projection the modem reads the couplings (run 2753).

The couplings the package reads (modem.modulation.tick_laws) are read at one point of the projection, u = omega - alpha:

    u_read = 2 omega_read - 1,   omega_read = sin^2 theta_W at full symmetry = 3/8,   so u_read = -1/4,
    (alpha, omega) = (5/8, 3/8);   there  1/alpha_em = ℶ/(1 - u^2) = 128,  sin^2 theta_W = alpha omega = 15/64,
    alpha_G = alpha_em 2^-120 = 2^-127;   alpha_W = 1/30 and alpha_s = 1/10 do not depend on u.

DERIVED: the angle. sin^2 theta_W at full symmetry is |T3|^2/(|T3|^2 + |Y|^2) in E8's own form, the W root's half
against the hypercharge direction's 5/6, (1/2)/(1/2 + 5/6) = 3/8 (charge_length_squared; CRY-010's squared length
5/6; light.mixing_angle reads the same from the W root and the five chronons). The same 3/8 is the trace form
Tr T3^2/Tr Q^2 over the 240 roots (as dictionary.weinberg_angle) and k/(1 + k) with k = Tr T3^2/Tr Y^2 = 3/5
(modem.translation.unification): unified_weak_angle_three_ways. The modem reads the machine's labels only (physics.sides).
PUT IN (config "reading_share", a switch): that the modem reads the couplings where the bit share omega equals that
angle. Nothing in E8, E9 or the tick says yet why a share of the projection should equal an angle of the algebra; a
lead is run 2742's light: W3 = sin theta_W A + cos theta_W Z has shares 3/8 photon, 5/8 Z, the same pair (omega, alpha).
A Fraction in its place reads at that omega instead (the take-a-put-in-out probe).

The slide (CRY-NEW-158's open, what moves u with the energy scale): read at M_Z, carried down by the package's one-loop
screening (modem.translation.screening, the modem's way), and read back, u(mu) = -sqrt(1 - ℶ alpha(mu)). It is QED's running
re-read; steady_slide is the probe of a slide with a law of its own (phi = atanh u straight in ln mu).
"""
from __future__ import annotations

import functools
import math
from dataclasses import dataclass
from collections.abc import Callable, Mapping, Sequence
from fractions import Fraction
from types import MappingProxyType
from typing import Any

from physics import config
from physics.math.alphabet import u_from_shares
from physics.modem.modulation import tick_laws


def _cartan_direction(charge: Callable[[Any], Fraction | int]) -> tuple[Fraction, ...]:
    """Cartan direction h in simple-root coordinates with <h, a> = charge(a) on all 240 roots: h = C^-1 q."""
    from physics.math import e8, kind as particles                                  # read when called: the import stays light
    q = [Fraction(charge(particles.particle(e8.Root(row)))) for row in e8.I8.tolist()]
    off = [r for r in e8.ROOTS if Fraction(charge(particles.particle(r))) != sum(x * c for x, c in zip(q, r))]
    if off:
        raise ValueError(f"the charge is not linear on the roots ({len(off)} off)")
    inv = e8.exact_inverse(e8.CARTAN.tolist())
    return tuple(sum((inv[i][j] * q[j] for j in range(len(q))), Fraction(0)) for i in range(len(q)))


def _cartan_form(u: Sequence[Fraction], v: Sequence[Fraction]) -> Fraction:
    """E8's Cartan form <u, v> = u^T C v on vectors in simple-root coordinates (exact)."""
    from physics.math import e8
    C = e8.CARTAN
    return sum((u[i] * int(C[i][j]) * v[j] for i in range(len(u)) for j in range(len(v))), Fraction(0))


def charge_length_squared(charge: Callable[[Any], Fraction | int]) -> Fraction:
    """|h|^2 in E8's form of the Cartan direction h of a charge linear on the roots, <h, a> = charge(a): with q the
    charge on the simple roots, h = C^-1 q and |h|^2 = q C^-1 q (C the Cartan matrix); linearity checked on all 240"""
    h = _cartan_direction(charge)
    return _cartan_form(h, h)


@functools.lru_cache(maxsize=1)
def w3_photon_z_shares() -> tuple[Fraction, Fraction]:
    """Squared projection shares of W3 (h_T3) on the orthogonal pair (A = h_Q, Z = h_T3 - omega h_Q) in E8's form:
    (3/8, 5/8) at omega = sin^2 theta_W at full symmetry."""
    h_t3 = _cartan_direction(lambda p: p.T3)
    h_y = _cartan_direction(lambda p: p.Y)
    assert _cartan_form(h_t3, h_y) == 0
    h_q = tuple(a + b for a, b in zip(h_t3, h_y))
    omega = unified_weak_angle()
    h_z = tuple(a - omega * b for a, b in zip(h_t3, h_q))
    assert _cartan_form(h_q, h_z) == 0
    t3_2 = _cartan_form(h_t3, h_t3)
    share_a = _cartan_form(h_t3, h_q) ** 2 / (t3_2 * _cartan_form(h_q, h_q))
    share_z = _cartan_form(h_t3, h_z) ** 2 / (t3_2 * _cartan_form(h_z, h_z))
    return share_a, share_z


@functools.lru_cache(maxsize=1)
def root_charge_trace_shares() -> Mapping[str, Fraction]:
    """Trace ratios Tr G^2 / Tr Q^2 over all 240 roots for G in (T3, Y, Z = T3 - omega Q)."""
    from physics.math import kind as particles
    ps = particles.all_particles()
    omega = unified_weak_angle()
    tr_q = sum((p.charge ** 2 for p in ps), Fraction(0))
    tr_t3 = sum((p.T3 ** 2 for p in ps), Fraction(0))
    tr_y = sum((p.Y ** 2 for p in ps), Fraction(0))
    tr_z = sum(((p.T3 - omega * p.charge) ** 2 for p in ps), Fraction(0))
    assert sum(((p.T3 - omega * p.charge) * p.charge for p in ps), Fraction(0)) == 0
    return MappingProxyType({"T3/Q": tr_t3 / tr_q, "Y/Q": tr_y / tr_q, "Z/Q": tr_z / tr_q})


def reading_point_counts() -> dict[str, Any]:
    """Exact E8, family, and tick counts at the reading point u = 2 omega - 1."""
    from physics.math import counts, e8
    from physics.modem.demodulation import two_pairs
    from physics.modem.translation import unification
    u = reading_point()
    alpha, omega = reading_shares()
    inv_em = 1 / tick_laws.fine_structure(u)
    return {
        "interval": 1 - u * u,
        "family_weyl_roots": len(unification.family(1)),
        "inverse_alpha_em": int(inv_em) if inv_em.denominator == 1 else inv_em,
        "alpha_w_alpha_omega": tick_laws.weak_coupling() * alpha * omega,
        "year_shares": (int(counts.YEAR * alpha), int(counts.YEAR * omega)),
        "root_shares": (int(counts.ROOT_COUNT * alpha), int(counts.ROOT_COUNT * omega)),
        "day_omega": counts.DAY * omega,
        "roots_with_tick_omega": sum(1 for r in e8.ROOTS if two_pairs.tick_shares(r)[1] == omega),
        "roots_with_side_omega": sum(1 for r in e8.ROOTS if two_pairs.side_shares(r)[1] == omega),
        "roots_with_side_alpha": sum(1 for r in e8.ROOTS if two_pairs.side_shares(r)[0] == alpha),
    }


def rational_power_of_two_points() -> list[tuple[int, Fraction]]:
    """All (k, u) with u rational in (-1, 0] and 1/alpha_em(u) = YEAR/(1 - u^2) = 2^k.
    Factoring YEAR = 2^a * odd_y makes 1 - u^2 = odd_y / 2^(k - a), so k - a = 2 j must be even and
    (2^j)^2 - y^2 = odd_y: every solution comes from a factorisation odd_y = d1 * d2."""
    year = tick_laws.year()
    a, odd_y = 0, year
    while odd_y % 2 == 0:
        a += 1
        odd_y //= 2
    out: list[tuple[int, Fraction]] = []
    for d1 in range(1, math.isqrt(odd_y) + 1):
        if odd_y % d1:
            continue
        d2 = odd_y // d1
        if (d1 + d2) % 2:
            continue
        x, y = (d1 + d2) // 2, (d2 - d1) // 2
        if x > 0 and (x & (x - 1)) == 0:
            j = x.bit_length() - 1
            out.append((a + 2 * j, Fraction(-y, x)))
    return sorted(out)


@functools.lru_cache(maxsize=1)
def unified_weak_angle_three_ways() -> tuple[Fraction, Fraction, Fraction]:
    """sin^2 theta_W at full symmetry, on E8's roots: (|h_T3|^2/(|h_T3|^2 + |h_Y|^2) in E8's form, 1/2 against 5/6;
    the trace form Tr T3^2/Tr Q^2 over the 240 roots; k/(1 + k) with k = Tr T3^2/Tr Y^2 the hypercharge
    normalisation)"""
    from physics.math import kind as particles
    from physics.modem.translation import unification
    t3, y = charge_length_squared(lambda p: p.T3), charge_length_squared(lambda p: p.Y)   # p: a particles.Particle
    ps = particles.all_particles()
    trace = sum((p.T3 ** 2 for p in ps), Fraction(0)) / sum((p.charge ** 2 for p in ps), Fraction(0))
    k = unification.hypercharge_normalisation()
    return t3 / (t3 + y), trace, k / (1 + k)


def unified_weak_angle() -> Fraction:
    """3/8: sin^2 theta_W at full symmetry, the three readings of unified_weak_angle_three_ways (they must agree)"""
    a = unified_weak_angle_three_ways()
    if len(set(a)) != 1:
        raise ValueError(f"the three readings of the full-symmetry angle disagree: {a}")
    return a[0]


def reading_share() -> Fraction:
    """omega at the reading point: the full-symmetry weak angle (config "reading_share"), or the Fraction
    the setting is turned to.
    ansatz: reading_share"""
    s = config.get("reading_share")
    if s == "unified weak angle":
        return unified_weak_angle()
    return Fraction(s)


def reading_shares() -> tuple[Fraction, Fraction]:
    """(alpha, omega) at the reading point: (5/8, 3/8)"""
    omega = reading_share()
    return 1 - omega, omega


def reading_point() -> Fraction:
    """u = omega - alpha = 2 omega - 1 at the reading point: -1/4.
    ansatz: reading_share"""
    return u_from_shares(*reading_shares())


def __getattr__(name: str) -> Fraction:
    """READING_U: the reading point as a name, read when asked (config can turn it)"""
    if name == "READING_U":
        return reading_point()
    raise AttributeError(name)


# ---------------------------------------------------------------- what the couplings are at a point

def inverse_alpha_em(u: Fraction | float) -> float:
    """1/alpha_em = ℶ/(1 - u^2) at the point u (modem.modulation.tick_laws.fine_structure)"""
    return float(1 / tick_laws.fine_structure(Fraction(u)))


def point_of_inverse_alpha(inverse_coupling: float) -> float:
    """back through the modem: u = -sqrt(1 - ℶ alpha_em), on the side with more empty ticks than bits (u <= 0)"""
    return -math.sqrt(1 - tick_laws.year() / inverse_coupling)


def inverse_alpha_of_point(u: float) -> float:
    """ℶ/(1 - u^2), for a float u"""
    return tick_laws.year() / (1 - u * u)


@functools.lru_cache(maxsize=1)
def _slopes() -> tuple[Fraction, Fraction, Fraction, Fraction]:
    from physics.modem.translation import unification
    return (unification.hypercharge_normalisation(), *unification.coefficients())


@dataclass(frozen=True)
class Couplings:
    u: Fraction
    inverse_alpha_em: Fraction
    weak_mixing: Fraction           # sin^2 theta_W = alpha omega
    alpha_w: Fraction
    alpha_s: Fraction
    alpha_g: Fraction
    meeting_turns: Fraction         # where alpha_1, alpha_2, alpha_3 meet when run from u's alpha_em and alpha_s (2742)
    meeting_weak_mixing: Fraction   # sin^2 theta_W at M_Z that meeting asks for (3/8 at the meeting)


def couplings(u: Fraction | None = None) -> Couplings:
    """every coupling the package reads, at the point u (the reading point when None); the three-way meeting is
    modem.translation.unification.weak_angle_from_three_meeting's formula with u's alpha_em"""
    u = reading_point() if u is None else Fraction(u)
    em = tick_laws.fine_structure(u)
    k, b1, b2, b3 = _slopes()
    inv_s = 1 / tick_laws.strong_coupling()
    t = (k / em - (1 + k) * inv_s) / (b1 + k * b2 - (1 + k) * b3)
    from physics.modem import projection
    return Couplings(u, 1 / em, projection.weak_mixing(u), tick_laws.weak_coupling(),
                     tick_laws.strong_coupling(), tick_laws.gravitational_coupling(u), t, (inv_s + (b2 - b3) * t) * em)


# ---------------------------------------------------------------- the slide

Pairs = Sequence[tuple[float, float]]     # (mass, N_c Q^2) of each charged pair, the caller's (modem.translation.screening)


def _pairs_with_the_w(pairs: Pairs, w_mass: float) -> list[tuple[float, float]]:
    from physics.modem.translation import screening
    return list(pairs) + [(w_mass, float(screening.w_weight()))]


def inverse_alpha_down(mu: float, inverse_coupling: float, at: float, pairs: Pairs, w_mass: float) -> float:
    """1/alpha(mu) for mu <= at, when 1/inverse_coupling is the coupling read at the scale `at` (>= w_mass): the modem's
    screening, every pair lighter than the scale counted, the W's matching constant above its mass"""
    from physics.math import alphabet
    from physics.modem.translation import screening
    inv0 = screening.inverse_alpha_at_zero_read_by_the_modem(inverse_coupling, at, pairs, w_mass)
    matching = float(screening.w_matching()) / alphabet.half_turn() if mu >= w_mass else 0.0
    return inv0 - screening.modem_screening(mu, _pairs_with_the_w(pairs, w_mass)) + matching


def slide(mu: float, u: Fraction | float, at: float, pairs: Pairs, w_mass: float) -> float:
    """u(mu): the point u read at the scale `at`, carried to mu by the screening and read back through the modem"""
    return point_of_inverse_alpha(inverse_alpha_down(mu, inverse_alpha_em(u), at, pairs, w_mass))


def slide_derivative(inverse_coupling: float) -> float:
    """du/d(1/alpha) at a point: u = -sqrt(1 - ℶ/x), du/dx = -ℶ/(2 x^2 sqrt(1 - ℶ/x)) in size"""
    y = tick_laws.year()
    return y / (2 * inverse_coupling ** 2 * math.sqrt(1 - y / inverse_coupling))


def scale_of_point(target: Fraction | float, u: Fraction | float, at: float, pairs: Pairs, w_mass: float,
                   lo: float = 1e-4) -> float:
    """the scale mu in [lo, at] where the slide from u at `at` passes the point `target` (bisection on ln mu)"""
    g = lambda mu: slide(mu, u, at, pairs, w_mass) - float(target)
    a, b = math.log(lo), math.log(at)
    if g(math.exp(a)) * g(math.exp(b)) > 0:
        raise ValueError("the slide does not pass the point between lo and at")
    for _ in range(200):                                              # number: bisection steps, past float precision
        c = (a + b) / 2
        a, b = (c, b) if g(math.exp(a)) * g(math.exp(c)) > 0 else (a, c)
    return math.exp((a + b) / 2)


def steady_slide(mu: float, lo: float, hi: float, u_lo: float, u_hi: float) -> float:
    """the probe: u at mu when phi = atanh u runs straight in ln mu through (lo, u_lo) and (hi, u_hi)"""
    s = math.log(mu / lo) / math.log(hi / lo)
    return math.tanh(math.atanh(u_lo) + s * (math.atanh(u_hi) - math.atanh(u_lo)))

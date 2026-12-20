"""The cold start as a temperature (run 2791; chapter tests/modem/test_cold_start.py).

The owner, 17 Dec: "When creation happened in temperature terms, we kind of know. It was at 0 degrees. We have a cold
start. If you have nothing, you can't have temperature. And we can calculate temperature."

THE TEMPERATURE is the package's one, modem.translation.inverse_temperature: the crowd of a place's ticks, alpha the
share of empty ticks, omega of ticks with a bit,

    1/T = ln(alpha/omega),        omega = 1/(e^(1/T) + 1)                      [L CRY-870, CRY-1382; C CRY-1396]

(not omega/alpha, the ratio of ways per tick; that is the clock N's inverse, 1/T = ln N).

FROM DENSITY TO SHARES (the ansatz density_to_shares; the package forces no map). Run 2790 counts lambda chronons a
place a tick, placed by Poisson's law (borrowed, law_poisson_coincidence). A soup chronon carries a bit on a share
w = 19/40 of its ticks (the mean of Q/30 over the 240 roots, in every frame; soup_bit_share). 'a bit at a place': a
place's tick carries a bit when a chronon there carries one; the bits at a place are then Poisson of mean w lambda, so

    alpha = e^(-w lambda),   alpha/omega = 1/(e^(w lambda) - 1),   1/T = -ln(e^(w lambda) - 1).

'ratio': omega/alpha = lambda, 1/T = -ln lambda. Either way:

    lambda = 0      alpha = 1, omega = 0, 1/T = +infinity: T = 0, the cold start;
    lambda rising   the hotness -1/T rises strictly; T > 0 and rising up to the equator alpha = omega,
                    lambda* = ln 2 / w = 40 ln 2 / 19 (or 1), where T passes through infinity;
    beyond          T < 0: more ticks with a bit than empty, an inverted population, hotter than any positive T.

THE HISTORY. Run 2790's meetings (ansatz meeting_adds_place) only lower lambda: lambda' = -(p_2/2) lambda^3 e^-lambda,
which vanishes as lambda^3 at the cold start. Read through the shares, that history runs from hot to cold, ending at
T -> +0 as lambda -> 0; a history that STARTS cold (lambda = 0) stays there and makes nothing. A filling that raises
lambda from nought is not in the package, so the density at which creation begins stays free.
"""
from __future__ import annotations

import math
from fractions import Fraction

from physics.cache import tick_cache
from physics import config
from physics.math import e8
from physics.math.counts import DAY
from physics.math.e8 import Root
from physics.modem import coincidence as C
from physics.modem import readout
from physics.modem import translation

READINGS = ("a bit at a place", "ratio")        # density_to_shares: how lambda chronons a place set its tick shares


def _reading(reading: str | None) -> str:
    r = config.get("density_to_shares") if reading is None else reading
    if r not in READINGS:
        raise ValueError(f"density_to_shares must be one of {READINGS}, got {r!r}")
    return r


@tick_cache()
def soup_bit_share() -> Fraction:
    """w: the share of ticks with a bit, the mean of Q/DAY over the 240 roots (a root's day is the same in every frame,
    so the 240 x 4 soup has the same share)."""
    q = sum(readout.counts(Root(a))[1] for a in e8.ROOTS)
    return Fraction(q, len(e8.ROOTS) * DAY)


def start_shares() -> tuple[Fraction, Fraction]:
    """(alpha, omega) at the start: no chronon at any place, every tick of the day empty."""
    from physics.modem import projection
    h = projection.from_counts(DAY, 0)
    return h.alpha, h.omega


def shares(lam: float, reading: str | None = None) -> tuple[float, float]:
    """ansatz: density_to_shares. (alpha, omega) of a place's ticks at lambda chronons a place a tick."""
    r = _reading(reading)
    if r == "ratio":
        return 1 / (1 + lam), lam / (1 + lam)
    x = float(soup_bit_share()) * lam
    return math.exp(-x), -math.expm1(-x)


def inverse_temperature(lam: float, reading: str | None = None) -> float:
    """ansatz: density_to_shares. 1/T = ln(alpha/omega) at lambda (translation.inverse_temperature); +infinity at the
    cold start (no bit), -infinity where no tick is empty."""
    a, w = shares(lam, reading)
    if w == 0:
        return math.inf
    if a == 0:
        return -math.inf
    return translation.inverse_temperature(Fraction(a), Fraction(w))


def inverse_temperature_of_log_density(ln_lam: float, reading: str | None = None) -> float:
    """ansatz: density_to_shares. 1/T at lambda = e^(ln_lam), kept exact in floats where lambda itself is too small to
    hold: 'a bit at a place' gives -ln(e^x - 1) with x = w lambda, -ln(expm1(x)); 'ratio' gives -ln lambda."""
    r = _reading(reading)
    if r == "ratio":
        return -ln_lam
    ln_x = ln_lam + math.log(soup_bit_share())
    x = math.exp(ln_x)
    if x == 0:
        return -ln_x                                                     # ln(expm1(x)) = ln x as x -> 0
    return -math.log(math.expm1(x))


def inverse_temperature_drop(ln_lam: float, d: float, reading: str | None = None) -> float:
    """ansatz: density_to_shares. 1/T(lambda) - 1/T(lambda e^d), free of cancellation where 1/T itself is huge: 'ratio'
    gives d; 'a bit at a place' gives d + h(ln x + d) - h(ln x), x = w lambda, h(ln x) = ln(expm1(x)/x), which is x/2
    as x goes to nought."""
    if _reading(reading) == "ratio":
        return d
    ln_x = ln_lam + math.log(soup_bit_share())

    def h(u: float) -> float:
        x, tol = math.exp(u), 1e-12
        return x / 2 if x < tol else math.log(math.expm1(x)) - u

    return d + h(ln_x + d) - h(ln_x)


def log_density_of_inverse_temperature(inv_t: float, reading: str | None = None) -> float:
    """ansatz: density_to_shares. ln lambda at a positive temperature 1/T = inv_t > 0 (the inverse of the map below the
    equator): 'a bit at a place' x = ln(1 + e^(-1/T)), lambda = x/w; 'ratio' lambda = e^(-1/T)."""
    if inv_t <= 0:
        raise ValueError("a positive temperature is below the equator: 1/T > 0")
    if _reading(reading) == "ratio":
        return -inv_t
    y, tol = math.exp(-inv_t), 1e-12
    ln_x = -inv_t - y / 2 if y < tol else math.log(math.log1p(y))       # ln ln(1 + y) = ln y - y/2 + O(y^2)
    return ln_x - math.log(soup_bit_share())


def temperature(lam: float, reading: str | None = None) -> float:
    """T = 1/(1/T): 0 at the cold start, +-infinity at the equator."""
    b = inverse_temperature(lam, reading)
    if b == math.inf:
        return 0.0
    return math.inf if b == 0 else 1 / b


def equator_density(reading: str | None = None) -> float:
    """ansatz: density_to_shares. lambda* where alpha = omega (1/T = 0): ln 2 / w for 'a bit at a place', 1 for
    'ratio'."""
    if _reading(reading) == "ratio":
        return 1.0
    return math.log(2) / float(soup_bit_share())


def window_inverse_temperatures(reading: str | None = None) -> dict[str, float]:
    """1/T at run 2790's window: its start (the high-density edge, the density falling in time), peak and end (the
    low-density edge)."""
    lo, peak, hi = C.creation_window()
    return {"start": inverse_temperature(hi, reading), "peak": inverse_temperature(peak, reading),
            "end": inverse_temperature(lo, reading), "end density": lo, "peak density": peak, "start density": hi}


def start_rate_order() -> int:
    """The order n of lambda' ~ lambda^n at the cold start under run 2790's meetings, read off the rate at two small
    densities (an integer: the slope of ln|lambda'| against ln lambda, rounded)."""
    a, b = 1e-4, 1e-3                                                    # number: two small densities, a decade apart
    ra, rb = abs(C.density_rate(a)), abs(C.density_rate(b))
    return round(math.log(rb / ra) / math.log(b / a))


def bodies_from_the_cold_start() -> float:
    """Bodies per chronon made from the cold start, lambda_0 = 0: run 2790's closed form at nought (a fixed point), nought."""
    return C.bodies_per_chronon_closed(0.0)


def start_density_for_eta(eta: float) -> float:
    """lambda_0 whose relic is eta bodies per light (run 2790): what the cold start would have to supply."""
    return C.start_density_for(eta)


def density_after(ticks: float, lam0: float = math.inf) -> float:
    """ansatz: meeting_adds_place. lambda after `ticks` ticks of run 2790's meetings at small density, lambda^-2 =
    lambda_0^-2 + p_2 t (the e^-lambda of the rate is one there); with lambda_0 far above (p_2 t)^(-1/2) the start is
    forgotten."""
    if config.get("meeting_adds_place") != "one place":
        return lam0
    p2 = float(C.all_meeting_chance(2))
    return (lam0 ** -2 + p2 * ticks) ** -0.5

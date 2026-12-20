"""Why the leptons' power is three times their split: the side sum as charges, colour and the norm
(tests/modem/modulation/test_lepton_power.py).

A fused Yukawa pair v = a + b has the sides (E_e, E_o) (modem.demodulation.two_pairs). modem.modulation.why_sides reads them on the carriers
d = 1, 2, 3, 5: the split is the steady-two beat, the power the day's power carrier by carrier,

    E_e - E_o = 2 DAY c_1 c_2 = -12 Y T3,        B = E_e + E_o = DAY sum_d w_d b_d(v),   w_d = b_d(theta)/rank_d,

with w = (1/DAY, 1/2, 1/3, 1/5). The carriers are the labels (particles): the steady carrier is hypercharge,
b_1 = DAY c_1^2 = 6Y^2/5; the carrier of two weak isospin, b_2 = c_2^2/b_2(theta) = 2 T3^2; the carrier of three the
colour slots of the force weight, b_3 = its traceless norm; the carrier of five the ring of five, b_5 = the ring
weight's traceless norm. They are complete, sum_d b_d = |v|^2, so the ring is the norm's remainder and drops out:

    B = DAY [w_5 |v|^2 + (w_1 - w_5) b_1 + (w_2 - w_5) b_2 + (w_3 - w_5) b_3] = 6|v|^2 - 6Y^2 + 18 T3^2 + 4 b_3.

Every joined pair is a Yukawa vertex, b - a = h a root (the standing Higgs), so |a + b|^2 = 2|a|^2 + 2|b|^2 - |h|^2
= 6 and the families' phase is a charge reading,

    u_s = -12 Y T3 / (36 - 6Y^2 + 18 T3^2 + 4 b_3);

with one charge q on both roots, Y = 2q - T3. On a colourless pair with Y = 3 T3 (the charged leptons: Y_L = T3 on
the doublet's lower root, Y_e = 2 Y_L) the split is -36 T3^2 and the power 36(1 - T3^2): u_s = -T3^2/(1 - T3^2) = -1/3.
The five enters B only through its weight w_5, which sets the scale 36 = DAY w_5 |v|^2; its own brightness is fixed.

Side: the modem (reads e8, machine, particles' labels, the modem).
"""
from __future__ import annotations

from dataclasses import dataclass
from fractions import Fraction
from typing import Iterable, Sequence

from physics.modem import kind as P
from physics.math.e8 import ROOTS, Root, inner
from physics.machine import tick
from physics.modem import modulation as M
from physics.modem.demodulation import two_pairs as TP
from physics.modem.modulation import why_sides as WS
from physics.observer.dictionary import names as dictionary  # the names only (sides.DEBTS)
from physics.cache import tick_cache


def _vec(v: Sequence[int]) -> tuple[int, ...]:
    return tuple(int(x) for x in v)


# ---- theta's weights --------------------------------------------------------------------------------------------------

def weight(d: int) -> Fraction:
    """w_d = b_d(theta)/rank_d: what one unit of the carrier d's brightness adds to the power a tick."""
    return WS.brightness(WS.THETA, d) / M.rank(d)


def power_terms(v: Sequence[int]) -> tuple[Fraction, ...]:
    """DAY w_d b_d(v), carrier by carrier (1, 2, 3, 5): they add to B = E_e + E_o."""
    v = _vec(v)
    return tuple(tick.DAY * weight(d) * WS.brightness(v, d) for d in M.CARRIERS)


# ---- the carriers in the labels ---------------------------------------------------------------------------------------

@tick_cache()
def _charge_scales() -> tuple[Fraction, Fraction]:
    """(c_1/Y, c_2/T3), one ratio each on all the roots with the charge non-zero."""
    out = []
    for d, k in ((WS.STEADY, 0), (WS.TWO, 1)):
        ratios = {WS.amplitude(r, d) / WS.charges(r)[k] for r in (Root(x) for x in ROOTS) if WS.charges(r)[k]}
        assert len(ratios) == 1
        out.append(ratios.pop())
    return out[0], out[1]


def steady_brightness(Y: Fraction) -> Fraction:
    """b_1 from hypercharge: (c_1)^2/b_1(theta), c_1 = Y times the steady scale."""
    return (_charge_scales()[0] * Y) ** 2 / WS.brightness(WS.THETA, WS.STEADY)


def two_brightness(T3: Fraction) -> Fraction:
    """b_2 from weak isospin: (c_2)^2/b_2(theta), c_2 = T3 times the scale of two."""
    return (_charge_scales()[1] * T3) ** 2 / WS.brightness(WS.THETA, WS.TWO)


def _readings(v: Sequence[int], frame: tuple[tuple[int, ...], ...]) -> list[Fraction]:
    return [Fraction(inner(_vec(v), c), len(frame)) for c in frame]


def _traceless_norm(x: Sequence[Fraction]) -> Fraction:
    m = sum(x, Fraction(0)) / len(x)
    return sum(((y - m) ** 2 for y in x), Fraction(0))


def colour_brightness(v: Sequence[int]) -> Fraction:
    """b_3 from the labels: the traceless norm of the force weight's colour slots (Particle.colour), linear readings."""
    y = _readings(v, P.frames()[0])
    return _traceless_norm([y[i] for i in P.COLOUR])


def ring_brightness(v: Sequence[int]) -> Fraction:
    """b_5 from the labels: the traceless norm of the ring weight (Particle.ring)."""
    return _traceless_norm(_readings(v, P.frames()[1]))


# ---- the power without the five ---------------------------------------------------------------------------------------

def split_from_charges(Y: Fraction, T3: Fraction) -> Fraction:
    """E_e - E_o = 2 DAY c_1 c_2 with c_1, c_2 from the charges."""
    k1, k2 = _charge_scales()
    return 2 * tick.DAY * (k1 * Y) * (k2 * T3)


def power_from_charges(Y: Fraction, T3: Fraction, b3: Fraction, norm: int | Fraction) -> Fraction:
    """B = DAY [w_5 |v|^2 + (w_1 - w_5) b_1 + (w_2 - w_5) b_2 + (w_3 - w_5) b_3]: the ring's brightness replaced by the
    norm's remainder |v|^2 - b_1 - b_2 - b_3."""
    w1, w2, w3, w5 = (weight(d) for d in M.CARRIERS)
    return tick.DAY * (w5 * norm + (w1 - w5) * steady_brightness(Y) + (w2 - w5) * two_brightness(T3) + (w3 - w5) * b3)


def _root_norm() -> int:
    r = ROOTS[0]
    return inner(r, r)


def vertex_meeting() -> int:
    """<a, b> at a Yukawa vertex a + h = b, a, b, h roots: (|a|^2 + |b|^2 - |h|^2)/2."""
    n = _root_norm()
    return (n + n - n) // 2


def vertex_norm() -> int:
    """|a + b|^2 = 2|a|^2 + 2|b|^2 - |h|^2 at a Yukawa vertex."""
    n = _root_norm()
    return 2 * n + 2 * n - n


def side_u_from_charges(Y: Fraction, T3: Fraction, b3: Fraction | int, norm: int | None = None) -> Fraction:
    """u_s = split/B from the charges, the colour brightness and the norm (a Yukawa vertex's by default)."""
    n = vertex_norm() if norm is None else norm
    return split_from_charges(Y, T3) / power_from_charges(Y, T3, Fraction(b3), n)


def fused_charges(q: Fraction, T3: Fraction) -> tuple[Fraction, Fraction]:
    """(Y, T3) of a fused pair whose two roots carry one electric charge q: Q = T3 + Y = 2q."""
    return 2 * q - T3, T3


# ---- the table --------------------------------------------------------------------------------------------------------

@dataclass(frozen=True)
class Row:
    doublet: str
    singlet: str
    split: int
    power: int
    u: Fraction
    terms: tuple[Fraction, ...]
    brightness: tuple[Fraction, ...]
    Y: Fraction
    T3: Fraction
    charge: Fraction


def row(a: Sequence[int], b: Sequence[int]) -> Row:
    """One joined pair fused: its names, sides, u_s, power terms, brightness and charges."""
    v = TP.fused(a, b)
    ev, od = TP.sides(v)
    Y, T3 = WS.charges(v)
    pa, pb = P.particle(Root(_vec(a))), P.particle(Root(_vec(b)))
    return Row(dictionary.name(pa, order=tick.order_in_use()), dictionary.name(pb, order=tick.order_in_use()), ev - od, ev + od, TP.side_u(v), power_terms(v), WS.brightnesses(v), Y, T3, pa.charge)


def table(pairs: Iterable[tuple[Sequence[int], Sequence[int]]]) -> set[Row]:
    """The distinct rows of a set of joined pairs."""
    return {row(a, b) for a, b in pairs}

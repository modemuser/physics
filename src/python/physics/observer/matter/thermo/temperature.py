"""Temperature across the holon, the waves, the screen and the lens (runs 2460, 2465)."""
from __future__ import annotations

import math
from fractions import Fraction
from typing import Sequence

from physics import observer
from physics.math.e8 import Root
from physics.modem.screen import reflect as F
from physics.machine import tick
from physics.math import counts
from physics.modem import day_sums
from physics.modem import readout
from physics.modem.stack import links as L
from physics.modem import modulation as M
from physics.modem.screen.places import Places


def seesaw_temp_ratio(root: Sequence[int]) -> Fraction:
    """Boltzmann/stream ratio sigma_o/sigma_e = E_o / E_e from the tick's two sides (the side shares, not alpha/omega;
    tick_count_ratio is alpha/omega)."""
    ev, od = F.sides(Root(root))
    return Fraction(od, ev)


def seesaw_inv_temperature(root: Sequence[int]) -> float:
    """1/T = ln(E_o / E_e) on the tick's two sides."""
    return math.log(float(seesaw_temp_ratio(root)))


def tick_count_ratio(root: Sequence[int]) -> Fraction:
    """Ratio E_0 / Q = alpha/omega of empty ticks to bit-carrying ticks in a 30-tick day."""
    e0, q = readout.counts(Root(root))
    return Fraction(e0, q)


def wave_temp_ratio(root: Sequence[int]) -> Fraction:
    """Ratio (15 E - f s2) / (15 E + f s2) from the clocks' brightness and steady x two cross term."""
    r = Root(root)
    b = M.brightness(r)
    energy = b[1] + 15 * b[2] + 10 * b[3] + 6 * b[5]
    cross = day_sums.day_sum(r) * day_sums.alternating_sum(r)
    return Fraction(15 * energy - cross, 15 * energy + cross)


def wave_inv_temperature(root: Sequence[int]) -> float:
    """1/T = ln((15 E - f s2)/(15 E + f s2)) from the modem's waves."""
    return math.log(float(wave_temp_ratio(root)))


def screen_temp_ratio(root: Sequence[int], order: str = L.DEFAULT, ticks: int = counts.YEAR) -> Fraction:
    """Ratio (c_0 + c_2) / (c_1 + c_3) of energy moves on even-indexed vs odd-indexed null links."""
    m = Places(links=order)
    m.add([Root(root)])
    m.step(ticks)
    c = m.places[0].energy
    return Fraction(c[0] + c[2], c[1] + c[3])


def screen_inv_temperature(root: Sequence[int], order: str = L.DEFAULT, ticks: int = counts.YEAR) -> float:
    """1/T = ln((c_0 + c_2) / (c_1 + c_3)) on the four links of E12."""
    return math.log(float(screen_temp_ratio(root, order=order, ticks=ticks)))


def lens_temperature(y: float, t_inf: float = 1.0) -> tuple[float, float]:
    """At observer depth y: (1/T = ln(alpha/omega) = -2 y, Tolman T_loc = T_inf e^{2y})."""
    obs = observer.Observer(y)
    n_rate = obs.alpha / obs.omega
    return math.log(n_rate), float(t_inf) / n_rate


def weak_inv_temperature(u: float) -> float:
    """Slow/weak-field inverse temperature 1/T = -2u + O(u^3)."""
    return -2.0 * float(u)


def weak_tolman(t_inf: float, M: float, rho: float) -> float:
    """Weak-field Tolman temperature T = T_inf (1 + M/rho) + O(M^2)."""
    return float(t_inf) * (1.0 + float(M) / float(rho))


def pair_temp_ratio(a: Sequence[int], b: Sequence[int]) -> Fraction:
    """Two holons keep one pair of sides, the sums: the ratio (E_o^a + E_o^b)/(E_e^a + E_e^b), the mediant of theirs."""
    (ea, oa), (eb, ob) = F.sides(Root(a)), F.sides(Root(b))
    return Fraction(oa + ob, ea + eb)


def pair_inv_temperature(a: Sequence[int], b: Sequence[int]) -> float:
    """1/T = ln((E_o^a + E_o^b)/(E_e^a + E_e^b)) of two holons."""
    return math.log(float(pair_temp_ratio(a, b)))

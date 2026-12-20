"""Entropy in the waves and at the lens (runs 2461, 2465)."""
from __future__ import annotations

import math
from fractions import Fraction
from typing import Sequence

from physics import observer
from physics.math.e8 import Root
from physics.modem.screen import reflect as F
from physics.machine import tick
from physics.modem import readout
from physics.modem import day_sums
from physics.modem import modulation as M
from physics.observer.matter.thermo import information


def clock_shares(root: Sequence[int]) -> dict[int, Fraction]:
    """Brightness shares q_d = |P_d a|^2 / 2 over the four clocks d = 1, 2, 3, 5 (sum to 1)."""
    b = M.brightness(Root(root))
    return {d: b[d] / 2 for d in M.CARRIERS}


def clock_entropy(root: Sequence[int]) -> float:
    """Shannon entropy H_clk = -sum_d (b_d/2) log2(b_d/2) in bits across the four clocks."""
    shares = [float(v) for v in clock_shares(root).values()]
    return information.shannon_entropy(shares)


def seesaw_wave_entropy(root: Sequence[int]) -> float:
    """Binary entropy h((1 + u)/2) in nats from u = f s2 / (15 E)."""
    r = Root(root)
    b = M.brightness(r)
    energy = b[1] + 15 * b[2] + 10 * b[3] + 6 * b[5]
    u = Fraction(day_sums.day_sum(r) * day_sums.alternating_sum(r), 15 * energy)
    omega = (1 + u) / 2
    return float(information.binary_entropy(float(omega), unit="nat"))


def lens_entropy(y: float) -> float:
    """Binary entropy h(y) = ln(2 cosh y) - y tanh y at observer depth y."""
    obs = observer.Observer(y)
    return float(information.binary_entropy(obs.omega, unit="nat"))


def lens_entropy_slope(y: float) -> float:
    """dh/dy = -y sech^2 y = -y * w_2(y) at observer depth y."""
    return -float(y) / (math.cosh(y) ** 2)


def weak_binary_entropy(u: float) -> float:
    """Weak-field binary entropy h((1 + u)/2) = ln 2 - u^2 / 2 + O(u^4) in nats."""
    return math.log(2.0) - 0.5 * (float(u) ** 2)


def pair_side_entropy(a: Sequence[int], b: Sequence[int]) -> float:
    """The seesaw entropy of two holons on their summed sides: E h(E_e/E) with E = E_a + E_b, in nats."""
    (ea, oa), (eb, ob) = F.sides(Root(a)), F.sides(Root(b))
    e = ea + oa + eb + ob
    return e * float(information.binary_entropy((ea + eb) / e, "nat"))


def pair_mixing_entropy(a: Sequence[int], b: Sequence[int]) -> float:
    """What joining two holons gains over keeping them apart: S(a+b sides) - S(a) - S(b); zero at one temperature."""
    return pair_side_entropy(a, b) - pair_side_entropy(a, a) / 2 - pair_side_entropy(b, b) / 2


def pair_ways(a: Sequence[int], b: Sequence[int]) -> int:
    """The ways two independent days can place their bits: C(30, Q_a) C(30, Q_b)."""
    return math.comb(tick.DAY, readout.counts(Root(a))[1]) * math.comb(tick.DAY, readout.counts(Root(b))[1])

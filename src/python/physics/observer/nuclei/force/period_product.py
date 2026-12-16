"""The force between two nucleons in the observer's durations: the product of their periods (run 2423).

observer.nuclei.force.day_product is the product of two days, sum over t < 30 of g_t(a) g_t(b): a machine duration. Split by
the day's frequencies (Parseval), with E and O the sums of a root's bits on even and odd ticks:

    day_product = (E + O)(E' + O')/30      steady part, k0 (f = E + O = -6Y)
                + (E - O)(E' - O')/30      the clock of two, k15 (E - O = 30 T3): 30 t3 t3' for nucleons
                + the clocks of three and five (the hour): for nucleons 6 shared - 24/5, all the slots' part

The observer counts in periods (modem.demodulation.durations): over a period a root moves c_j = 15 (f/30 - (sigma/2)(-1)^j) on the
four links, and the clocks of three and five add to nothing there. The product of two periods in E12's link form
(<n_i, n_j> = -1, i != j; 0, i = j):

    period_product(a, b) = sum_j c_j c'_j - (sum c)(sum c') = 30 (k15 - 3 k0)
                         = -27 + 900 t3 t3'       for nucleons, whatever slots they share

The slots drop out; the steady part enters as time, weight -3; the clock of two stays. With the w() seesaw completing
t3 t3' to t . t', as in day_product, and spin through the event of two:

    pair energy = 2 (-27 + 900 t . t) x (spin exchange);  channels (S, T): (1, 0) 1404, (0, 1) 396, mean 900 = 30^2

On A nucleons it is Wigner's SU(4) with an isospin term: per pair, by the mean 900, the deuteron 39/25 (spin 1), the
pp or nn pair 11/25 (spin 0), the three and four nucleons exactly 1 (spins 1/2, 0).

Put in: nothing here (the spin split's share s and the scale are observer.nuclei.spin_isospin's and observer.nuclei.few_body's).

Order (cleanup of 14 Dec, run 2445): all of the above is in the link order 't mod 4', period 60, in which it was found.
Under the default order (forward then mirror, period the year) every root moves c_j = f on every link, the clock of two
adds to nothing, and the product is -12 f f': the isospin term is gone. ORDER keeps 't mod 4' here; which order the
nuclear force is read in is open.
"""
from __future__ import annotations

import math
from fractions import Fraction

import numpy as np

from physics.math.alphabet import DALETH
from physics.cache import disk_cache
from physics.math.counts import LINKS
from physics.modem.demodulation import durations as D
from physics.observer.nuclei import day_split
from physics.observer.nuclei.force import day_product as DP
from physics.observer.nuclei.seesaws import Root

ORDER = "t mod 4"   # the order this force was found in (run 2423); see the docstring
PERIOD = math.lcm(DALETH, LINKS)   # lcm(30, 4): its period, the day and the order of four links
MEAN = DALETH * DALETH             # the SU(4) mean of the period product, 30^2 (the day product's is 30)


def frequency_parts(a: Root, b: Root) -> tuple[Fraction, Fraction, Fraction]:
    """(k0, k15, hour) of the day product: steady part, clock of two, clocks of three and five."""
    Ea, Oa = day_split.eo(a)
    Eb, Ob = day_split.eo(b)
    k0, k15 = Fraction((Ea + Oa) * (Eb + Ob), DALETH), Fraction((Ea - Oa) * (Eb - Ob), DALETH)
    return k0, k15, DP.day_product(a, b) - k0 - k15


def period_product(a: Root, b: Root) -> Fraction:
    """The E12 link form of the two roots' moves over one period of ORDER ('t mod 4' unless the module's ORDER is set)."""
    ca, cb = D.per_link(a, PERIOD, order=ORDER), D.per_link(b, PERIOD, order=ORDER)
    return sum((x * y for x, y in zip(ca, cb)), Fraction(0)) - sum(ca) * sum(cb)


def period_product_in_slots(a: Root, b: Root) -> Fraction:
    return -27 + 900 * DP.t3(a) * DP.t3(b)


def hamiltonian(A: int, Z: int):
    """H = sum over pairs of 2 (-27 E + 900 t.t E) on the spin-isospin states (observer.nuclei.spin_isospin), no slots."""
    from physics.observer.nuclei import spin_isospin
    st = spin_isospin.states(A, Z)
    return sum(2 * (-27 * E + DALETH * Dij) for E, Dij in st.operators)      # Dij = 30 t.t E


@disk_cache
def ground_pull(A: int, Z: int) -> tuple[float, float]:
    """(pull per pair by the mean 900, S(S+1)) of the most-bound spin-isospin state."""
    from physics.observer.nuclei import spin_isospin
    st = spin_isospin.states(A, Z)
    w, v = np.linalg.eigh(hamiltonian(A, Z).toarray())
    s2 = float((v[:, 0].conj() @ st.spin_squared.toarray() @ v[:, 0]).real)
    return float(-w[0] / len(st.pairs) / MEAN), s2


def pull_per_pair(A: int, Z: int, s: float | None = None) -> float:
    """By the mean: (1 - s) + s ground_pull, s the spin split's share (config 'nucleon_spin_split' unless given)."""
    from physics import config
    s = config.get("nucleon_spin_split") if s is None else s
    return (1 - s) + s * ground_pull(A, Z)[0]


def bindings(ground: dict, divisor: int, s: float, rest_energy: float, deuteron: float, alpha: float,
             R2: tuple[int, int, int] = (400, 50, 8)) -> dict[str, float]:
    """Triton, helium-3 and helium-4 bindings (energy units of rest_energy) with the deuteron pinned at `deuteron`:
    the walk's scale kappa = rest_energy / divisor (observer.nuclei.few_body.walk_scale), pulls per pair by the mean
    (1 - s) + s ground[(A, Z)] for (2, 1), (3, 1), (4, 2). Measured values are arguments only."""
    from scipy.optimize import brentq
    from physics.observer.nuclei import few_body as F
    kappa = rest_energy / divisor
    xd = brentq(lambda x: F.gain(2, x, R2[0]) * kappa - deuteron, 0.71, 3.0)
    pull = lambda k: (1 - s) + s * ground[k]
    x3, x4 = (xd * pull(k) / pull((2, 1)) for k in ((3, 1), (4, 2)))
    bt = F.gain(3, x3, R2[1]) * kappa
    light = F.light_per_unit(alpha, rest_energy / kappa) * F.mean_inverse_distance(3, x3, R2[1]) * kappa
    return {"triton": bt, "helium-3": bt - light, "helium-4": F.gain(4, x4, R2[2]) * kappa}


def grounds(side: str) -> dict:
    """The ground pulls by the mean for (2, 1), (3, 1), (4, 2): 'observer' (the period product) or 'machine' (the day)."""
    from physics.observer.nuclei import spin_isospin
    ks = ((2, 1), (3, 1), (4, 2))
    if side == "observer":
        return {k: ground_pull(*k)[0] for k in ks}
    return {k: spin_isospin.ground_pull(*k)[0] / DALETH for k in ks}

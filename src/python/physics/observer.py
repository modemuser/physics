"""The observer, in one place: depth, shares, counts, angle per tick, and the light mass it sees (runs 2299-2302).

An observer is fixed by its two counts E (empty ticks) and Q (ticks with a bit), or equally by
    alpha = E/B, omega = Q/B, u = omega - alpha = tanh y   (y the depth on the lens, the Mercator row),
    interval 1 - u^2 = 4 alpha omega = N psi^2,   angle per tick alpha omega (BOT-126),
    light mass  m = c (1 - u^2) for a state the two-carrier lifts at first order (c given; c^2 = 242/5 was the old labels').
What fixes the counts is open. Candidates carried here (run 2302): the thirds (u = 1/3, BOT-119); the E12 tilt
(u = 0.14837, run 1766, a cited number, not recomputed here); and the Coxeter boost of E_n (run 1763, CRY-781): each
turn above E9 stretches one light-like direction by lambda_n and shrinks the other, so counts read along the two
after k turns stand as E : Q = 1 : lambda_n^(2k), i.e. y = k ln lambda_n (a reading: that the observer's counts are
those two is not derived).
"""
from __future__ import annotations
from physics.machine.tick import DAY  # a 30 is the day: thirty ticks

import math
from typing import Any
from dataclasses import dataclass
from fractions import Fraction

from physics.e8.series import spectral

THIRDS_U = Fraction(1, 3)          # BOT-119, BOT-126: shares 1/3, 2/3


@dataclass(frozen=True)
class Observer:
    """An observer at depth y (u = tanh y). All else follows."""
    y: float

    @property
    def u(self) -> float:
        return math.tanh(self.y)

    @property
    def alpha(self) -> float:
        return 1 / (1 + math.exp(2 * self.y))          # (1 - u)/2

    @property
    def omega(self) -> float:
        return 1 / (1 + math.exp(-2 * self.y))         # (1 + u)/2

    @property
    def interval(self) -> float:
        return 1 / math.cosh(self.y) ** 2             # 1 - u^2 = 4 alpha omega

    @property
    def angle_per_tick(self) -> float:
        return self.interval / 4                       # alpha omega

    @property
    def count_ratio(self) -> float:
        return math.exp(2 * self.y)                    # Q / E = omega / alpha

    def light_mass(self, c2: Fraction) -> float:
        return math.sqrt(c2) * self.interval


    # ---- eyes: an observer sees only the modem's screen (physics.universe, runs 2413, 2414)
    def lens(self) -> "Any":
        """The observer's lens on the screen: the boost of rapidity y in the plane where E_12's turn stretches, seen on
        the screen (the projections of the boost plane's v+ and v- onto the four links, both time-like there). At
        y = 0 it is the identity."""
        import numpy as np
        return screen_boost(self.y)

    def look(self, modem: "Any", t0: int, n: int) -> dict:
        """A glimpse of the window [t0, t0 + n) on the modem's screen through this observer's lens: every step, place
        and meeting place and the screen's turn are boosted by the lens (the turn conjugated). Each tick's step lies
        on one null link, so alone it reads only as 'light' or 'nothing'; the observer adds the steps of each four
        ticks that run over all four links (ticks 4m .. 4m + 3 in the window) and reads those by the form as well
        ('body', 'light', 'space', 'nothing'): 'seen' per tick, 'seen_over_four' per four. The observer never sees
        the universe, the machine or the modem's inside; it prepares nothing (the user does).

        A reading is where two meet (QUA-096): to read a meeting is to take part in it, so a look that reaches a
        meeting writes a mark back through the modem (`modem.mark`), one per meeting, with this observer's depth.
        Choosing a depth or a window writes nothing; only meetings read are marked (run 2417)."""
        import numpy as np
        from physics import spacetime
        seen = modem.read(t0, n)
        B = self.lens()
        Binv = np.linalg.inv(B)
        boost = lambda v: tuple(float(x) for x in B @ np.asarray(v)) if len(v) else ()
        seen["turn"] = tuple(tuple(float(x) for x in row) for row in B @ np.asarray(seen["turn"]) @ Binv)
        first = (-t0) % 4
        for b in seen["bodies"].values():
            b["points"] = tuple(boost(v) for v in b["points"])
            b["place"] = boost(b["place"])
            b["seen"] = tuple(spacetime.point_reading(v)[0] for v in b["points"])
            fours = [np.sum(b["points"][k:k + 4], axis=0) for k in range(first, n - 3, 4)]
            b["seen_over_four"] = tuple(spacetime.point_reading(tuple(float(x) for x in v))[0] for v in fours)
        seen["meetings"] = tuple((k, a, c, boost(v), lab) for k, a, c, v, lab in seen["meetings"])
        for m in seen["meetings"]:
            modem.mark(m[4], self.y)
        return seen


def from_u(u: float | Fraction) -> Observer:
    return Observer(math.atanh(float(u)))


def from_counts(E: int, Q: int) -> Observer:
    """E empty ticks, Q ticks with a bit (both > 0)."""
    return Observer(0.5 * math.log(Q / E))


def stretch(n: int) -> float:
    """lambda_n, the Coxeter element's stretch of E_n (n >= 10); tends to the plastic number 1.3247..."""
    return spectral(n)[0]


def after_turns(k: float, n: int = 12) -> Observer:
    """Counts along the Coxeter boost's two light-like directions after k turns: E : Q = 1 : lambda_n^(2k)."""
    return Observer(k * math.log(stretch(n)))


# ---------------------------------------------------------------------------------------------------------------
# The counts from the structure (run 2303). E_n's Coxeter element T is a boost on a (1,1) plane spanned by null v+
# (T v+ = lambda v+) and v- (T v- = v-/lambda), <v+, v-> = -1 (run 1763). Any vector x has light-cone counts
#     Q(x) = -<x, v->,  E(x) = -<x, v+>,   x_plane = Q v+ + E v-,  <x_plane, x_plane> = -2 Q E,
# and since T keeps the form, Q(T^k x) = lambda^k Q(x), E(T^k x) = lambda^-k E(x). The observer's time is
# w = sum of the null links (spacetime.observer_time): its two counts fix the starting depth y0 = (1/2) ln(Q/E).

def _coxeter(n: int, order: tuple[int, ...] | None = None):
    import numpy as np
    from physics.spacetime import cartan
    G = np.array(cartan(n), dtype=float)
    T = np.eye(n)
    for i in (order if order is not None else tuple(range(n))):
        S = np.eye(n); S[i, :] -= G[i, :]          # s_i x = x - <x, a_i> a_i  (column vectors in root coordinates)
        T = T @ S
    return G, T


def boost_plane(n: int = 12, order: tuple[int, ...] | None = None):
    """(lambda, v+, v-, G) with v+- null, <v+, v-> = -1, oriented so that the observer's time has positive counts."""
    import numpy as np
    from physics.spacetime import observer_time
    G, T = _coxeter(n, order)
    ev, V = np.linalg.eig(T)
    i_up, i_dn = int(np.argmax(abs(ev))), int(np.argmin(abs(ev)))
    lam = float(ev[i_up].real)
    vp, vm = V[:, i_up].real.copy(), V[:, i_dn].real.copy()
    w = np.array(observer_time(n)[0], dtype=float)
    if w @ G @ vp > 0: vp = -vp
    if w @ G @ vm > 0: vm = -vm
    s = -(vp @ G @ vm)                                # > 0 once both face w's way
    vp, vm = vp / np.sqrt(s), vm / np.sqrt(s)
    return lam, vp, vm, G


def counts_of(x, n: int = 12, order: tuple[int, ...] | None = None) -> tuple[float, float]:
    """(Q, E) = (-<x, v->, -<x, v+>), the light-cone counts of x in the boost plane."""
    import numpy as np
    lam, vp, vm, G = boost_plane(n, order)
    x = np.asarray(x, dtype=float)
    return float(-(x @ G @ vm)), float(-(x @ G @ vp))


def structural_observer(n: int = 12, k: float = 0, order: tuple[int, ...] | None = None) -> Observer:
    """The observer whose counts are its own time's light-cone counts, after k turns: y = y0 + k ln lambda_n."""
    from physics.spacetime import observer_time
    lam = boost_plane(n, order)[0]
    Q, E = counts_of(observer_time(n)[0], n, order)
    return Observer(0.5 * math.log(Q / E) + k * math.log(lam))


# ---------------------------------------------------------------------------------------------------------------
# Frames and the now (run 2304). One frame is one null link n_i (light-like, one chi); four frames are the observer's
# time w = n_1 + ... + n_4 (time-like, a body). The now is a window of turns around the present: sum_k a_k T^k x,
# the default (-1, 0, +1) with weights 1. Counts are linear, so a window multiplies Q by sum a_k lambda^k and E by
# sum a_k lambda^-k: the depth moves by (1/2) ln(sum a_k lambda^k / sum a_k lambda^-k), zero for a symmetric window.

def depth_of(x, n: int = 12, order: tuple[int, ...] | None = None) -> float:
    """(1/2) ln(Q/E) of x (both counts positive), the depth of x in the boost plane."""
    Q, E = counts_of(x, n, order)
    return 0.5 * math.log(Q / E)


def frames(n: int = 12):
    """The null links n_1 .. n_(n-8) (one frame each) as float vectors."""
    import numpy as np
    from physics.spacetime import null_links
    return [np.array(v, dtype=float) for v in null_links(n)]


def now(x, n: int = 12, window: dict[int, float] | None = None, order: tuple[int, ...] | None = None):
    """sum_k a_k T^k x over the window {k: a_k}; default the now {-1: 1, 0: 1, 1: 1}."""
    import numpy as np
    _, T = _coxeter(n, order)
    Ti = np.linalg.inv(T)
    out = np.zeros(n)
    for k, a in (window or {-1: 1.0, 0: 1.0, 1: 1.0}).items():
        out += a * (np.linalg.matrix_power(T, k) if k >= 0 else np.linalg.matrix_power(Ti, -k)) @ np.asarray(x, float)
    return out


def window_shift(window: dict[int, float], n: int = 12) -> float:
    """The depth a window adds: (1/2) ln(sum a_k lambda^k / sum a_k lambda^-k)."""
    lam = stretch(n)
    return 0.5 * math.log(sum(a * lam ** k for k, a in window.items()) / sum(a * lam ** -k for k, a in window.items()))


# ---------------------------------------------------------------------------------------------------------------
# The arrow (run 2305). A root's day gives three counts: n0 = E empty ticks, n+ and n- (Q = n+ + n-). Two tilts:
#   u = (Q - E)/30        alpha against omega (the modem's angle, hinge.from_counts), and
#   f = n+ - n- (+2s)     the day sum: the root's level falls f a day, f frames down E9's stack (CRY-056, CRY-1653).
# f = 0 (28 roots): the level stays in {-1, 0, +1} for ever: the now, no arrow. f != 0: the level marches one way.
# Reversing the order of the nine reflections reverses every march (and the observer's starting depth at E_n):
# the arrow is the order of the reflections.

@dataclass(frozen=True)
class RootReading:
    E: int
    Q: int
    n_plus: int
    n_minus: int
    f: int
    u: Fraction
    in_the_now: bool
    drift_per_day: int


def read_root(root, order: tuple[int, ...] | None = None) -> RootReading:
    from physics.machine import tick as TK
    o = tuple(order) if order is not None else tuple(TK.STANDARD_ORDER)
    g = TK.bits(root, o)
    E = sum(1 for x in g if x == 0); Q = DAY - E
    f = sum(g)
    return RootReading(E, Q, sum(1 for x in g if x > 0), sum(1 for x in g if x < 0), f, Fraction(Q - E, DAY), f == 0,
                       TK.stack_level_after(root, DAY, o))


def tick_order_in_En(n: int = 12, extra_first: bool = False) -> tuple[int, ...]:
    """The tick's order of the nine reflections (tick.STANDARD_ORDER, node 0 = the affine node, a_9 here) in E_n's
    0-based indices, with the nodes 10..n appended (or put first)."""
    from physics.machine.tick import STANDARD_ORDER
    nine = tuple(8 if k == 0 else k - 1 for k in STANDARD_ORDER)
    extra = tuple(range(9, n))
    return extra + nine if extra_first else nine + extra


# ---------------------------------------------------------------------------------------------------------------
# A body of many constituents (run 2306: add them all up into one fraction). The modem's counts add:
#     alpha = sum E_i / sum B_i,   omega = sum Q_i / sum B_i   (the mediant of the constituents' fractions),
# so u_body = (sum Q_i - sum E_i) / sum B_i, the mean of the constituents' u when every B_i = 30; the drifts add too,
# F = sum f_i frames a day. r and -r have the same counts and opposite drift.

@dataclass(frozen=True)
class Body:
    E: int
    Q: int
    F: int
    size: int

    @property
    def alpha(self) -> Fraction:
        return Fraction(self.E, self.E + self.Q)

    @property
    def omega(self) -> Fraction:
        return Fraction(self.Q, self.E + self.Q)

    @property
    def u(self) -> Fraction:
        return self.omega - self.alpha

    @property
    def in_the_now(self) -> bool:
        return self.F == 0

    def observer(self) -> Observer:
        return from_counts(self.E, self.Q)


def body_of(roots, order: tuple[int, ...] | None = None) -> Body:
    rs = [read_root(r, order) for r in roots]
    return Body(sum(x.E for x in rs), sum(x.Q for x in rs), sum(x.f for x in rs), len(rs))


# ---------------------------------------------------------------------------------------------------------------
# The march in the boost plane (run 2307). A body x_0 = w + sum of its roots (carried by its four frames). Its day:
#   (A) E9's march carried up: x_D = x_0 - F D delta, delta = a_9 + theta (CRY-056: (alpha, n) -> (alpha, n - f));
#   (B) E_n's own day: x_D = T_n^(30 D) x_0.

def embed(root, n: int = 12):
    """An E8 root (simple-root coordinates) as a vector of E_n."""
    import numpy as np
    return np.array(list(root) + [0] * (n - 8), dtype=float)


def body_vector(roots, n: int = 12):
    """x_0 = w + sum of the roots: a body carried by its four frames."""
    import numpy as np
    from physics.spacetime import observer_time
    return np.array(observer_time(n)[0], dtype=float) + sum((embed(r, n) for r in roots), np.zeros(n))


def march(x0, F: int, days: float, n: int = 12):
    """(A): x_0 - F D delta."""
    import numpy as np
    from physics.spacetime import delta
    return np.asarray(x0, float) - F * days * np.array(delta(n), dtype=float)


def day_turns(x0, days: int, n: int = 12, order: tuple[int, ...] | None = None):
    """(B): T_n^(30 D) x_0."""
    import numpy as np
    _, T = _coxeter(n, order)
    return np.linalg.matrix_power(T, DAY * days) @ np.asarray(x0, float)


# ---------------------------------------------------------------------------------------------------------------
# Drift by family (run 2308) was read in the old labels, where the drift mixes colour and copies; retired 12 Dec with the
# old labels (particles.py is the one label set; there the drift is -6 Y and does not see the ring place).
# A body read in a state drawn afresh each day walks with drift -mean f and variance var(f) a day: Brownian.

def copy_walk_variance(drifts: list[int], days: int = 200, walkers: int = 2000, seed: int = 1) -> tuple[float, float]:
    """(mean drift a day, variance a day) of a walker that marches -f frames a day, f drawn each day from drifts."""
    import random
    rng = random.Random(seed); ends = []
    for _ in range(walkers):
        ends.append(-sum(drifts[rng.randrange(len(drifts))] for _ in range(days)))
    m = sum(ends) / walkers
    return m / days, sum((x - m) ** 2 for x in ends) / walkers / days



# ---------------------------------------------------------------------------------------------------------------
# The drift is a conserved charge (run 2309): f(r) = <r, b> is linear, so it adds at every meeting of three roots
# (all 2240 vertices). In the one label set (particles, the tick's frame) it is hypercharge exactly: f = -6 Y on all 240
# roots; the now (f = 0) is Y = 0. In the old labels b = -3 h_T3 - 3 h_Y - 2 h_c1 - 2 h_c2 + b_rest, <b_rest, b_rest> = 10
# of <b, b> = 30: there the drift reaches into colour and into the copies (one frame a day per copy).

def drift_as_hypercharge(root) -> Fraction:
    """-f/6: the hypercharge the day's drift reads, equal to particles.particle(root).Y (tested)."""
    from physics.machine.tick import day_sum
    return Fraction(-day_sum(root), 6)


def screen_boost(y: float):
    """The Lorentz boost of rapidity y on the screen R^(3,1), in the plane spanned by the projections of E_12's boost
    plane (boost_plane(12): v+, v-) onto the four null links (modem.modem.SCREEN_LINKS). The plane holds a time-like
    vector, so it is a (1,1) plane with two null directions e1, e2 (<e1, e2> = -1): x = a e1 + b e2 + x_perp goes to
    e^y a e1 + e^-y b e2 + x_perp (run 2414)."""
    import numpy as np
    from physics.modem.modem import SCREEN_LINKS
    from physics.spacetime import cartan, null_links
    eta = np.diag([-1.0, 1, 1, 1])
    lam, vp, vm, G = boost_plane(12)
    links = np.array(null_links(12), dtype=float)
    C = np.array(cartan(12), dtype=float)
    gram = links @ C @ links.T
    p, q = (SCREEN_LINKS @ np.linalg.solve(gram, links @ C @ v) for v in (vp, vm))
    A, Bc, D = p @ eta @ p, p @ eta @ q, q @ eta @ q            # null l = p + c q: A + 2 Bc c + D c^2 = 0
    disc = Bc * Bc - A * D
    assert disc > 0, "the boost plane is not a (1,1) plane on the screen"
    e1, e2 = (p + ((-Bc + sgn * math.sqrt(disc)) / D) * q for sgn in (1, -1))
    e2 = e2 / -(e1 @ eta @ e2)
    if e1[0] < 0:
        e1, e2 = -e1, -e2
    return (np.eye(4) + (math.exp(y) - 1) * np.outer(e1, -(e2 @ eta)) + (math.exp(-y) - 1) * np.outer(e2, -(e1 @ eta)))

"""The binding of a nucleus from helium-4 units on the raster: the formula of table.html, section 5, written out directly.

    B(Z, N) = u B(He-4)  +  PAIR (P(u) - 1)  -  UNIT [ push + 1/4 (layers + inner) + odd ]  -  BIT x kind,        u = A / 4
    BIT = 20 ln 2 x B(deuteron) = 30.84 MeV for a bit of kind

Run the tests against the measured table (IAEA ground states):   .venv/bin/python src/python/physics/tests/observer/nuclei/test_chart.py

What goes in
  measured   B(He-4) = 28.296 MeV, the binding of one unit; B(deuteron) = 2.224 MeV.
  fitted     PAIR = 5.280 MeV for a touching pair of units, UNIT = 1.031 MeV for a count
             (least squares on the 2457 measured nuclides of 16 nucleons and more, 9 Dec).
  put in     the ratios: push 1, layers 1/4 (twice that inside nickel-56: inner), odd 1; that exactly one pair is left out; the closures;
             the visit of twenty positions in the worth of a bit (see BIT below). All in config since run 2558: chart_push,
             chart_layer, chart_inner, chart_inner_range, chart_odd, chart_left_out, chart_closures, chart_bit_positions
             (observer.nuclei.chart_shake takes each out in turn).
  a rule     no nucleon is held at a loss (see binding); nothing is put in for it.
  counted    the pairs of a pile P(u) and the spread S(k) of counts over the raster with twelve neighbours.

Every cost is taken less helium-4's own for each unit, so helium-4 itself comes out exactly.
"""
from __future__ import annotations

import itertools
import math
from typing import Callable

import numpy as np
from numpy.typing import NDArray

from physics.math import alphabet
from physics.observer.light import exchange
from physics.observer.nuclei import day_split as DS

BORROWED_LAWS: tuple[str, ...] = ("law_nuclear_cluster_formula",)

def _chart(name: str) -> float:
    """the cluster chart's four numbers live in config (shake 2, 13 Dec): helium4_binding and deuteron_binding (measured),
    chart_pair and chart_count (fitted on 2457 nuclides)"""
    from physics import config
    return float(config.get(name))


# A bit of kind, in MeV. The changer (the root c = proton root - neutron root of the same slot, the same for all ten slots)
# has product -1 with every proton root and +1 with every neutron root, so a nucleus's summed root has the part
# ((Z - N)/2) c along it, of squared length (N - Z)^2 / 2. Shared over visits of twenty positions (the two rings of ten),
# A / 20 of them, at the deuteron's worth a unit, that is the first term of the bits of kind when a bit is 20 ln 2 deuterons.
# Until 8 Dec this was 30 counts a bit, put in (30.99 MeV).
def bit() -> float:
    return _chart("chart_bit_positions") * math.log(2) * _chart("deuteron_binding")


# The counts for a layer seat are config's chart_layer, read by cost() and terms() when called: importing the chart reads
# no setting (until 18 Dec a constant LAYER held the value as config had it at import).
# A kind closes a layer at the numbers of config's chart_closures: 2 (T_(k-1) + k) = 2, 6, 14, 28, 50, 82, 126, 184, 258,
# and the full tetrahedra 8 and 20.

# Every number of the chart in config: the measured, the fitted and the put in.
CHART_SETTINGS: tuple[str, ...] = ("helium4_binding", "deuteron_binding", "chart_pair", "chart_count", "chart_push",
                                   "chart_layer", "chart_inner", "chart_inner_range", "chart_odd", "chart_left_out",
                                   "chart_closures", "chart_bit_positions")


# ---------------------------------------------------------------- the raster: how counts spread over pixels with twelve neighbours

@alphabet.turn_cache(maxsize=2)
def green(L: int = 144, watson: float | None = None) -> NDArray[np.float64]:
    """g, the raster's own spread of counts: the lattice Green function of the raster with twelve neighbours
    (face-centred cubic) on a periodic box of side L, indexed by the difference of two pixels mod L; g(0) is Watson's
    number."""
    watson = DS.watson_fcc() if watson is None else watson
    kk = alphabet.turn() * np.arange(L) / L
    c = np.cos(kk)
    cx, cy, cz = c[:, None, None], c[None, :, None], c[None, None, :]
    lam = (cx * cy + cy * cz + cz * cx) / 3
    d = 1 - lam
    sing = d < 1e-12
    inv = np.zeros_like(d, dtype=np.float64)
    mask = ~sing
    inv[mask] = 1.0 / d[mask]
    f_arr: NDArray[np.float64] = np.fft.ifftn(inv).real
    res = watson - (float(f_arr[0, 0, 0]) - f_arr)
    res.setflags(write=False)
    return res


@alphabet.turn_cache(maxsize=2)
def _spread_table(kmax: int = 520, L: int = 144, watson: float | None = None) -> tuple[float, ...]:
    """S(k): the mean of g(x - y) / g(0) over all pairs of the k pixels nearest a centre, g the raster's own spread of
    counts (green). The centre is tried on a pixel, on a link, and in the two kinds of hole; the smallest S is kept.
    """
    g = green(L, watson)
    pts: list[tuple[int, int, int]] = [
        (q0, q1, q2) for q0, q1, q2 in itertools.product(range(-9, 10), repeat=3) if (q0 + q1 + q2) % 2 == 0
    ]
    best: NDArray[np.float64] | None = None
    for cen in ((0.0, 0.0, 0.0), (0.5, 0.5, 0.0), (0.5, 0.5, 0.5), (0.25, 0.25, 0.25)):
        o = np.array(sorted(pts, key=lambda q: (sum((q[i] - cen[i]) ** 2 for i in range(3)), q))[:kmax], dtype=np.int64)
        dif = np.abs(o[:, None, :] - o[None, :, :])
        sub: NDArray[np.float64] = g[dif[..., 0], dif[..., 1], dif[..., 2]] / float(g[0, 0, 0])
        cs = sub.cumsum(axis=0).cumsum(axis=1)
        s_arr = np.array([float(cs[k - 1, k - 1]) / (k ** 2) for k in range(1, kmax + 1)], dtype=np.float64)
        best = s_arr if best is None else np.minimum(best, s_arr)
    assert best is not None
    return tuple(round(float(x), 6) for x in best)


def spread(k: float) -> float:
    """S at k pixels, read linearly between whole numbers. A pixel holds at most a deuteron, so A nucleons span k = A/2 pixels."""
    if k <= 1:
        return 1.0
    i = int(k)
    f = k - i
    S = _spread_table()                                  # the raster's spread, cached on the turn (not read at import)
    return S[i - 1] * (1 - f) + S[min(i, len(S) - 1)] * f


# ---------------------------------------------------------------- the pile of helium-4 units

# Touching pairs of the pile with the most pairs, counted on the raster, for 0 to 10 units.
_PAIRS_COUNTED = [0, 0, 1, 3, 6, 8, 12, 15, 18, 21, 24]
# From 11 units on, the smooth average of the counted piles of 10 to 80 units: six pairs a unit, less the rim and the edges.
_PAIRS_SMOOTH = (-7.087354207427946, -3.3379585828094855, 5.052407561170478)


def _pairs_whole(u: int) -> float:
    if u <= 10:
        return float(_PAIRS_COUNTED[u])
    a, b, c = _PAIRS_SMOOTH
    return 6 * u + a * u ** (2 / 3) + b * u ** (1 / 3) + c


def _between(f: Callable[[int], float], u: float) -> float:
    """f at a whole number of units, read linearly between whole numbers."""
    lo = int(u)
    fr = u - lo
    return f(lo) * (1 - fr) + f(lo + 1) * fr


def pairs(u: float) -> float:
    """Touching pairs in a pile of u units."""
    return _between(_pairs_whole, u)


def joining(u: float) -> float:
    """What the pile adds to its units: every touching pair but the first, PAIR each."""
    if u <= 1:
        return 0.0
    def _join_whole(n: int) -> float:
        return _chart("chart_pair") * max(_pairs_whole(n) - _chart("chart_left_out"), 0.0)
    return _between(_join_whole, u)


def rim(A: int) -> float:
    """The share of a unit's twelve neighbours that are missing, on average over the pile: 1 - P / 6u."""
    u = A / 4
    return 1 - pairs(u) / (6 * u)


# ---------------------------------------------------------------- the four costs, in counts

def push(Z: int, N: int) -> float:
    """The protons pushing apart: Z^2 S - Z, S the spread over the A/2 pixels the nucleus spans. The sign is light's at
    rank 1 between like charges (observer.light.exchange.sign: they repel; run 2329 reads every pair of nucleon roots)."""
    return float(exchange.sign(1)) * (Z * Z * spread((Z + N) / 2) - Z)


def _log2_choose(n: float, k: float) -> float:
    return (math.lgamma(n + 1) - math.lgamma(k + 1) - math.lgamma(n - k + 1)) / math.log(2)


def kind_bits(Z: int, N: int) -> float:
    """Bits short of the most it could take to say which nucleons are protons: log2 C(A, A/2) - log2 C(A, Z)."""
    A = Z + N
    return _log2_choose(A, A / 2) - _log2_choose(A, Z)


def _seats(n: int) -> tuple[int, int]:
    """(seats in the open layer, seats filled) for n of a kind; (1, 0) at a closure."""
    from physics import config
    closures = config.get("chart_closures")
    for lo, hi in zip(closures, closures[1:]):
        if lo < n < hi:
            return hi - lo, n - lo
    return 1, 0


def layers(Z: int, N: int) -> float:
    """Open layers. A layer of s seats with f filled is impure by x = 4 f (s - f) / s^2 (0 when empty or full, 1 when half full).

    Cost in seats: s_Z x_Z + s_N x_N - (s_Z + s_N)/2 x_Z x_N: the two kinds close together.
    """
    (sz, fz), (sn, fn) = _seats(Z), _seats(N)
    xz = 4 * fz * (sz - fz) / sz ** 2
    xn = 4 * fn * (sn - fn) / sn ** 2
    return sz * xz + sn * xn - (sz + sn) / 2 * xz * xn


def inner(Z: int, N: int) -> float:
    """Open seats inside nickel-56: a kind between 8 and 28 pays for its open layer once more (s x again).

    Up to 28 of each kind the nucleus is the first day's pile, three holders to a root (nickel-56 is its limit); behind it
    the count a seat is the plain 1/4. Read off as a free count it comes out 0.234 against 1/4 (9 Dec); the reason is a reading.
    """
    from physics import config
    lo, hi = config.get("chart_inner_range")
    t = 0.0
    for n in (Z, N):
        if lo < n < hi:
            s, f = _seats(n)
            t += 4 * f * (s - f) / s
    return t


def odd(Z: int, N: int) -> float:
    """An odd nucleon of a kind costs one count for each open light link of the average unit: three light links, open by the rim."""
    return 3 * rim(Z + N) * ((Z % 2) + (N % 2))


def cost(Z: int, N: int) -> float:
    """The three costs that are counted in UNIT: push, open layers, odd nucleons. The bits of kind are charged in MeV (BIT)."""
    return (_chart("chart_push") * push(Z, N) + _chart("chart_layer") * (layers(Z, N) + _chart("chart_inner") * inner(Z, N))
            + _chart("chart_odd") * odd(Z, N))


# ---------------------------------------------------------------- the formula

def payout_less_cost(Z: int, N: int) -> float:
    """What the units and their pairs pay out, less what the nucleus costs, in MeV: the formula before the rule below."""
    u = (Z + N) / 4
    he4, unit = _chart("helium4_binding"), _chart("chart_count")
    return u * he4 + joining(u) - unit * (cost(Z, N) - u * cost(2, 2)) - bit() * kind_bits(Z, N)


_held: dict = {}


def binding(Z: int, N: int) -> float:
    """Binding energy of the nucleus with Z protons and N neutrons, in MeV.

    No nucleon is held at a loss: where the last proton or neutron would cost more than it pays, it is not held, and the
    binding is that of the nucleus without it. So binding(Z, N) is the most of payout_less_cost over all smaller nuclei
    that can be reached by taking nucleons off, down to helium-4. Nothing is put in for this.
    """
    from physics import config
    key = tuple(config.get(n) for n in CHART_SETTINGS)
    if _held.get("key") != key:                   # the chart's numbers changed (config.override): start again
        _held.clear()
        _held["key"] = key
    todo: list[tuple[int, int]] = [(Z, N)]
    while todo:                                   # filled without recursion, so large nuclei are no trouble
        z, n = todo[-1]
        if (z, n) in _held:
            todo.pop()
            continue
        below = [k for k in ((z - 1, n), (z, n - 1)) if k[0] >= 2 and k[1] >= 2]
        missing = [k for k in below if k not in _held]
        if missing:
            todo.extend(missing)
            continue
        _held[(z, n)] = max([payout_less_cost(z, n)] + [_held[k] for k in below])
        todo.pop()
    return _held[(Z, N)]


def terms(Z: int, N: int) -> dict[str, float]:
    """The same, term by term in MeV, for looking at one nucleus."""
    u = (Z + N) / 4
    he4, unit = _chart("helium4_binding"), _chart("chart_count")
    own = unit * u * cost(2, 2)
    return {
        'units': u * he4, 'pairs': joining(u), 'push': -unit * _chart("chart_push") * push(Z, N), 'kind': -bit() * kind_bits(Z, N),
        'layers': -unit * _chart("chart_layer") * (layers(Z, N) + _chart("chart_inner") * inner(Z, N)),
        'odd': -unit * _chart("chart_odd") * odd(Z, N), "helium-4's own cost put back": own,
        'payout less cost': payout_less_cost(Z, N), 'binding': binding(Z, N),
    }


if __name__ == '__main__':
    for name, Z, N in (('helium-4', 2, 2), ('oxygen-16', 8, 8), ('calcium-40', 20, 20), ('iron-56', 26, 30), ('lead-208', 82, 126),  # number: iron-56's 30 neutrons
                       ('uranium-238', 92, 146)):
        print(f'{name:12s} {binding(Z, N):9.2f} MeV')

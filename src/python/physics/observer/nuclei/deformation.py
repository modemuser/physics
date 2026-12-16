"""A deformation from the package's own pieces, and the first 2+ energy of every even-even nuclide (run 2577).

The pieces (all in the package before this run): the chart's closures (config chart_closures) and the open layer's
impurity x = 4 f (s - f)/s^2 of each kind (observer.nuclei.chart._seats, rotor.layer_impurity); the pile, A/2 pixels of the
raster with twelve neighbours nearest a centre, two nucleons a pixel (rotor._pixels_by_distance); its rigid moment
I_pile and E_rig(A) = 3 hbar^2/I_pile, u = 3 sqrt5 hbar/(m c) (rotor.pile_moment, rotor.rigid_two_plus); the rotor's
R42 = 10/3 and the vibrator's 2 (rotor.law_ratio).

    open_layer(n)          (lo, hi): the closures round n; at a closure c, (c, the next)
    lifted_impurity(n)     x~(n): x(n) in an open layer; at a closure c, x(c + 2), the next layer with one pair in it
                           (the cheapest change of a closed kind lifts a pair across its closure)
    impurity(Z, N)         X = x(Z) x(N), nought when a kind is at a closure;   lifted(Z, N)  X~ = x~(Z) x~(N)
    shape(Z, N, half)      the re-packed pile: the core is the (Z_c + N_c)/2 pixels nearest the centre (Z_c, N_c the
                           closures at or below Z and N), the open shell the next (s_Z + s_N)/2 pixels, and the valence
                           pixels go into that shell nearest an axis, poles first (half=True: the shell half filled).
                           Its second moments about its centre give
                               D = <z^2> - <x^2> (its quadrupole beyond the compact pile's own, a pixel),
                               S = <r^2>,  delta = (a^2 - b^2)/(a^2 + b^2) = 3 D/(2 S + D),
                               beta = (2 sqrt(5 pi)/5) D/S  (a uniform ellipsoid: Q0 = 3/sqrt(5 pi) A R0^2 beta,
                               R0^2 = 5/3 <r^2>),
                           and the rigid moment about an axis across the symmetry axis.
    r42_interpolated(X)    2 + (10/3 - 2) X: the vibrator at X = 0, the rotor at X = 1
    two_plus(Z, N, cand)   E(2+) in MeV by one of CANDIDATES:
        a_rigid            the re-packed pile as a rigid rotor, 3 hbar^2/I_perp
        a_irrotational     the re-packed pile's flow without a curl: I = delta^2 I_perp (a uniform ellipsoid's
                           irrotational moment over its rigid one is ((a^2 - b^2)/(a^2 + b^2))^2)
        b                  delta_b = X~ delta_1 (delta_1 the re-packed pile's delta with its shell half filled: the
                           constant from the raster), I = I_irr + X~ (I_rig - I_irr), I_irr = delta_b^2 I_rig,
                           I_rig = I_pile: the impure share rotates rigidly, the rest as a fluid
        c                  E_rig(A)/X~: the impure share of the pile carries the rotation
    r42(Z, N, cand)        a and b: the rotor's 10/3; c: r42_interpolated(X)
    table(cand), score(rows, factors)   against the measured first 2+ and 4+ (data.iaea, the IAEA levels)

Nothing is taken from the data and nothing is put in here. The irrotational moment of a uniform ellipsoid (a_irrotational,
b) is the textbook's flow without a curl, a borrowed law: used here, the structure does not give it yet.
"""
from __future__ import annotations

import math
import statistics
from collections.abc import Mapping
from fractions import Fraction
from typing import Iterable, NamedTuple

from physics.math import alphabet
from physics import config
from physics.cache import freeze
from physics.data import iaea
from physics.observer.nuclei import rotor as R

EVEN = 2
CANDIDATES = ("a_rigid", "a_irrotational", "b", "c")


# ---------------------------------------------------------------- the open layers

def open_layer(n: int) -> tuple[int, int]:
    """(lo, hi): the closures with lo <= n < hi."""
    closures = config.get("chart_closures")
    for lo, hi in zip(closures, closures[1:]):
        if lo <= n < hi:
            return lo, hi
    raise ValueError(n)


def lifted_impurity(n: int) -> float:
    """x~(n): the open layer's impurity, or at a closure the next layer's with one pair in it."""
    x = R.layer_impurity(n)
    return x if x else R.layer_impurity(n + EVEN)


def impurity(Z: int, N: int) -> float:
    return R.layer_impurity(Z) * R.layer_impurity(N)


def lifted(Z: int, N: int) -> float:
    return lifted_impurity(Z) * lifted_impurity(N)


def r42_interpolated(X) -> Fraction:
    vib, rot = R.law_ratio("vibrator"), R.law_ratio("rotor")
    return vib + (rot - vib) * Fraction(X)


# ---------------------------------------------------------------- the re-packed pile

def _moments(pts) -> tuple[float, float, float]:
    """(Mxx, Myy, Mzz): sums over the pixels of the squared offsets from their centre."""
    k = len(pts)
    c = [sum(p[i] for p in pts) / k for i in range(3)]
    return tuple(sum((p[i] - c[i]) ** 2 for p in pts) for i in range(3))


@alphabet.turn_cache(maxsize=None)
def shape(Z: int, N: int, half: bool = False) -> Mapping:
    """The re-packed pile of (Z, N): valence, shell, D, S, delta, beta, I_perp (nucleon sum, u^2)."""
    (lz, hz), (ln, hn) = open_layer(Z), open_layer(N)
    k = (Z + N) // EVEN
    core = (lz + ln) // EVEN
    shell = (hz - lz + hn - ln) // EVEN
    valence = shell // EVEN if half else k - core
    pts = R._pixels_by_distance()
    def axis_first(p):
        return (p[0] ** 2 + p[1] ** 2, sum(q * q for q in p), p)
    chosen = sorted(pts[core:core + shell], key=axis_first)[:valence]
    rep = list(pts[:core]) + chosen
    compact = list(pts[:core + valence])
    mx, my, mz = _moments(rep)
    cx, cy, cz = _moments(compact)
    n = len(rep)
    q_rep = EVEN * mz - mx - my
    q_compact = EVEN * cz - cx - cy
    D = (q_rep - q_compact) / (EVEN * n)
    S = (mx + my + mz) / n
    delta = 3 * D / (EVEN * S + D)
    beta = EVEN * math.sqrt(5 * alphabet.half_turn()) / 5 * D / S     # sqrt(5 pi), pi the half turn
    I_perp = EVEN * (mz + (mx + my) / EVEN)
    return freeze(dict(valence=valence, shell=shell, D=D, S=S, delta=delta, beta=beta, I_perp=I_perp))


# ---------------------------------------------------------------- E(2+) and R42 by candidate

def _rigid(A: int) -> float:
    return R.rigid_two_plus(A)


def two_plus(Z: int, N: int, candidate: str) -> float:
    """E(2+_1) in MeV; math.inf where the candidate's moment is nought."""
    A = Z + N
    if candidate in ("a_rigid", "a_irrotational"):
        sh = shape(Z, N)
        e = _rigid(A) * R.pile_moment(A) / sh["I_perp"]
        if candidate == "a_rigid":
            return e
        return e / sh["delta"] ** EVEN if sh["delta"] else math.inf
    Xl = lifted(Z, N)
    if candidate == "b":
        d = Xl * shape(Z, N, half=True)["delta"]
        share = d ** EVEN + Xl * (1 - d ** EVEN)
        return _rigid(A) / share if share else math.inf
    if candidate == "c":
        return _rigid(A) / Xl if Xl else math.inf
    raise KeyError(candidate)


def r42(Z: int, N: int, candidate: str) -> Fraction:
    if candidate == "c":
        return r42_interpolated(Fraction(impurity(Z, N)).limit_denominator())
    return R.law_ratio("rotor")


# ---------------------------------------------------------------- against the measured

class Row(NamedTuple):
    e_pred: float
    e_meas: float
    r_pred: float
    r_meas: float | None


@alphabet.turn_cache(maxsize=None)
def table(candidate: str) -> Mapping[tuple[int, int], Row]:
    """Every even-even nuclide with a 0+ ground state and a measured 2+ (tentative J-pi counted, as run 2572)."""
    t42 = R.r42_table()
    out = {}
    for Z, N in R.even_even():
        two = iaea.first_level(Z, N, R.YRAST[0], +1)
        if two is None or two.energy <= 0:
            continue
        out[(Z, N)] = Row(two_plus(Z, N, candidate), two.energy, float(r42(Z, N, candidate)), t42.get((Z, N)))
    return freeze(out)


def score(rows: Iterable[Row], factors: tuple[float, ...]) -> dict:
    """n, how many predicted infinite; over the finite: rms and median of ln(E_pred/E_meas), the share within each
    factor; over those with a measured R42: the rms of R42_pred - R42_meas."""
    rows = list(rows)
    logs = [math.log(r.e_pred / r.e_meas) for r in rows if math.isfinite(r.e_pred)]
    dr = [r.r_pred - r.r_meas for r in rows if r.r_meas is not None]
    out = dict(n=len(rows), infinite=len(rows) - len(logs))
    if logs:
        out.update(rms_log=math.sqrt(sum(v * v for v in logs) / len(logs)), median_log=statistics.median(logs),
                   within={f: sum(1 for v in logs if abs(v) <= math.log(f)) / len(rows) for f in factors})
    if dr:
        out.update(r42_rms=math.sqrt(sum(v * v for v in dr) / len(dr)), r42_n=len(dr))
    return out

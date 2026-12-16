"""E(4+)/E(2+) of the even-even nuclides against the three textbook laws and the chart's closures (run 2572).

The laws (each a law on the yrast line J = 0, 2, 4 of an even-even nuclide):
    rotor        E_J proportional to J(J + 1), the Casimir of an su(2) (modem.translation.angular_momentum.rotor_ratio): 10/3
    vibrator     E_J = phonons x hbar w, J = 2 x phonons on the yrast line: 2
    gamma-soft   E proportional to tau(tau + 3), tau = J/2 (the O(5) seniority of a gamma-soft rotor): 5/2

    law_ratio(name), nearest_law(r)      the three R42 = E(4+_1)/E(2+_1) and the one nearest a measured r
    even_even(), r42(Z, N), r42_table()  the measured ratio (data.iaea.first_level, tentative J-pi counted unless
                                         firm=True) for every even-even nuclide with a 0+ ground state, a 2+ and a 4+
    r42_summary()                        counts, quartiles, shares by the nearest law, what lies above the rotor
    closure_distance(n), layer_impurity(n)   the chart's structure for a kind: the distance to the nearest closure of
                                         config.chart_closures, and the open layer's impurity x = 4 f (s - f)/s^2
                                         (observer.nuclei.chart._seats; 0 at a closure, 1 half full)
    closure_statistics()                 R42 at and away from the closures: medians, Spearman's rho against
                                         d(Z) + d(N) and against x(Z) x(N)
    closure_chains()                     {closure c: (lower, pairs)}: along each chain (Z fixed or N fixed) the member
                                         at c against its neighbours two away, how often the member at c is the lower

The moment of inertia, a guide:
    pile_moment(A)       sum over the A nucleons of the squared distance from an axis through the pile's centre, in
                         the raster's unit squared, averaged over the three axes: two nucleons a pixel at the A/2 pixels
                         of the raster with twelve neighbours nearest a centre (the chart's pile, observer.nuclei.chart.spread)
    rigid_two_plus(A)    E(2+) of that pile as a rigid rotor, 3 hbar^2 / I, with u = 3 sqrt5 hbar/(m c)
                         (modem.modulation.tick_laws.walk_scale) and m c^2 the nucleon's (observer.nuclei.few_body.nucleon_rest_energy)
    rigid_guide()        measured E(2+) / pile-rigid E(2+) over the nuclides nearest the rotor: its quartiles

Nothing here is put in: the closures are the chart's (config), the laws are the textbook's, the data the IAEA's.
"""
from __future__ import annotations

import itertools
import math
import statistics
from fractions import Fraction
from collections.abc import Mapping

from scipy import stats

from physics import config
from physics.cache import disk_cache, freeze
from physics.modem.translation import angular_momentum as AM
from physics.observer.nuclei import chart
from physics.data import iaea

EVEN = 2
YRAST = (2, 4)                 # the first excited J of the even band and the next
EDGE_TOL = 1e-2                # how far above the rotor's ratio a measured one counts as above it


def law_ratio(name: str) -> Fraction:
    """R42 of one of the three textbook laws."""
    lo, hi = YRAST
    if name == "rotor":
        return AM.rotor_ratio(hi, lo)
    if name == "vibrator":
        return Fraction(hi // EVEN, lo // EVEN)                         # phonons
    if name == "gamma-soft":
        def tau_term(J: int) -> int:
            tau = J // EVEN
            return tau * (tau + 3)
        return Fraction(tau_term(hi), tau_term(lo))
    raise KeyError(name)


LAWS = ("vibrator", "gamma-soft", "rotor")


def nearest_law(r: float) -> str:
    return min(LAWS, key=lambda n: abs(r - float(law_ratio(n))))


# ---------------------------------------------------------------- the measured ratio

@disk_cache
def even_even() -> tuple[tuple[int, int], ...]:
    """Every even-even (Z, N), Z and N above nought, whose lowest measured level is a 0+ at zero."""
    out = []
    for Z, N in iaea.nuclides_with_levels():
        if Z == 0 or N == 0 or Z % EVEN or N % EVEN:
            continue
        lv = iaea.levels(Z, N)
        if lv and lv[0].energy == 0 and lv[0].J == 0 and lv[0].parity == +1:
            out.append((Z, N))
    return tuple(out)


def r42(Z: int, N: int, firm: bool = False) -> float | None:
    """E(4+_1)/E(2+_1) as measured, or None."""
    two, four = (iaea.first_level(Z, N, J, +1, firm=firm) for J in YRAST)
    if two is None or four is None or two.energy <= 0:
        return None
    return four.energy / two.energy


@disk_cache
def r42_table(firm: bool = False) -> Mapping[tuple[int, int], float]:
    out = {}
    for k in even_even():
        r = r42(*k, firm=firm)
        if r is not None:
            out[k] = r
    return freeze(out)


def r42_summary(firm: bool = False) -> dict:
    t = r42_table(firm)
    v = sorted(t.values())
    q1, med, q3 = statistics.quantiles(v, n=4)
    top = float(law_ratio("rotor")) + EDGE_TOL
    by_law = {n: sum(1 for r in v if nearest_law(r) == n) for n in LAWS}
    return dict(n=len(v), q1=q1, median=med, q3=q3, min=v[0], max=v[-1],
                below_vibrator=sum(1 for r in v if r < law_ratio("vibrator")),
                by_law=by_law,
                above_rotor=sorted((k, r) for k, r in t.items() if r > top))


# ---------------------------------------------------------------- the chart's structure

def closure_distance(n: int) -> int:
    return min(abs(n - c) for c in config.get("chart_closures"))


def layer_impurity(n: int) -> float:
    s, f = chart._seats(n)
    return EVEN * EVEN * f * (s - f) / s ** 2


def closure_statistics(firm: bool = False) -> dict:
    t = r42_table(firm)
    keys = sorted(t)
    r = [t[k] for k in keys]
    D = [closure_distance(Z) + closure_distance(N) for Z, N in keys]
    X = [layer_impurity(Z) * layer_impurity(N) for Z, N in keys]
    at = [t[k] for k in keys if closure_distance(k[0]) == 0 or closure_distance(k[1]) == 0]
    mid = [t[k] for k, x in zip(keys, X) if x >= Fraction(1, 2)]
    near = [k for k in keys if nearest_law(t[k]) == "rotor"]
    return dict(n=len(keys), n_at_closure=len(at), median_at_closure=statistics.median(at),
                n_mid=len(mid), median_mid=statistics.median(mid),
                rho_distance=float(stats.spearmanr(r, D)[0]), rho_impurity=float(stats.spearmanr(r, X)[0]),
                near_rotor=len(near),
                near_rotor_at_closure=sum(1 for Z, N in near if closure_distance(Z) == 0 or closure_distance(N) == 0),
                near_rotor_min_distance=sorted(min(closure_distance(Z), closure_distance(N)) for Z, N in near))


def closure_chains(firm: bool = False) -> dict[int, tuple[int, int]]:
    t = r42_table(firm)
    out = {}
    for c in config.get("chart_closures"):
        lower = pairs = 0
        for (Z, N), r in t.items():
            for at, step in ((N == c, (0, EVEN)), (Z == c, (EVEN, 0))):
                if not at:
                    continue
                for sign in (-1, 1):
                    k = (Z + sign * step[0], N + sign * step[1])
                    if k in t:
                        pairs += 1
                        lower += r < t[k]
        out[c] = (lower, pairs)
    return out


# ---------------------------------------------------------------- the moment of inertia of the pile (a guide)

@disk_cache
def _pixels_by_distance() -> tuple[tuple[int, int, int], ...]:
    """The raster's pixels (whole coordinates of even sum) by distance from a pixel at the origin."""
    reach = EVEN * EVEN * EVEN                                    # far enough for the heaviest nuclides' A/2 pixels
    pts = [p for p in itertools.product(range(-reach, reach + 1), repeat=3) if sum(p) % EVEN == 0]
    return tuple(sorted(pts, key=lambda p: (p[0] ** 2 + p[1] ** 2 + p[2] ** 2, p)))


def pile_moment(A: int) -> float:
    """sum over nucleons of r_perp^2 about the pile's centre, units u^2, averaged over the three axes."""
    k = A // EVEN
    pts = _pixels_by_distance()[:k]
    c = [sum(p[i] for p in pts) / k for i in range(3)]
    r2 = sum(sum((p[i] - c[i]) ** 2 for i in range(3)) for p in pts)
    return EVEN * r2 * EVEN / 3                                   # two nucleons a pixel; x^2 + y^2 is 2/3 of r^2


def rigid_two_plus(A: int) -> float:
    """E(2+) in MeV of the pile as a rigid rotor: J(J+1)/2 hbar^2/I at J = 2, I = m u^2 pile_moment(A)."""
    from physics.observer.nuclei.few_body import nucleon_rest_energy
    from physics.modem.modulation.tick_laws import walk_scale
    mc2 = nucleon_rest_energy()
    _, u_over_compton = walk_scale(mc2)
    J = YRAST[0]
    return J * (J + 1) / EVEN * mc2 / (u_over_compton ** 2 * pile_moment(A))


def rigid_guide(firm: bool = False) -> dict:
    """measured E(2+_1) / rigid_two_plus(A) over the even-even nuclides whose R42 is nearest the rotor."""
    t = r42_table(firm)
    ratios = []
    for (Z, N), r in t.items():
        if nearest_law(r) != "rotor":
            continue
        two = iaea.first_level(Z, N, YRAST[0], +1, firm=firm)
        ratios.append(two.energy / rigid_two_plus(Z + N))
    q1, med, q3 = statistics.quantiles(ratios, n=4)
    return dict(n=len(ratios), ratio_q1=q1, ratio_median=med, ratio_q3=q3, ratio_min=min(ratios), ratio_max=max(ratios))

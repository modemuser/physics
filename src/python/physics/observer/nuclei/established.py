"""The hollow nuclear established results computed with the package as it is (run 2567): no new setting, no refit.

The chart is observer.nuclei.chart's cluster chart, B(Z, N) its binding (no nucleon held at a loss) and P(Z, N) its
payout_less_cost (the formula before that rule); the closures are config's chart_closures; the measured values are
IAEA's (data.iaea).

    closure_gaps()           H-106: at every closure c with measured lines, D(c) = S2(c) - S2(c + 2), the two nucleons
                             after c worth less than the two before, averaged over the measured lines of the other kind:
                             {(kind, c): (measured, chart, lines)} (observer.nuclei.chart_shake.closure_drop)
    closure_peaks()          {(kind, c): (measured peak, chart peak)}: D(c) above D(c - 2) and D(c + 2), each where
                             measured and not a closure itself
    two_neutron_gap(Z, N)    the chart's D for one element, [B(N) - B(N - 2)] - [B(N + 2) - B(N)]
    next_neutron_closure()   H-105: the first chart closure above the measured neutron edge
    e8_place_closures()      the running closures of E8's place rule (observer.nuclei.slots.carrier_closures), ending at the roots
    superheavy_gap_peaks()   {Z: (N where D peaks, D there, the next largest D)} for the even elements from the heaviest
                             measured to the next proton closure, N between the chart closures around next_neutron_closure,
                             each nuclide held on its own (B = P)
    held(Z, N)               H-110: the chart holds a nuclide that pays more than its lighter neighbour, P(Z, N) > B(Z, N - 1)
    chart_border(Z)          the heaviest held N
    measured_bound(Z, N)     the masses' S_n > 0 and S_2n > 0 (None where neither lighter neighbour is measured)
    drip_table()             {Z: (chart border, heaviest measured bound N, measured edge, drip shown by the masses)}
    lambda_hyperon()         H-117: the Lambda as u, d and the d of another ring place (observer.particles.hadrons)
    even_even_spins()        H-118: {(Z, N): (S, degeneracy)} of the even-even nuclei the touching slots hold
                             (observer.nuclei.spin_isospin.touching, A at most four touching pixels of a deuteron each)

H-119 (first 2+ energies and B(E2)) and H-123 (no single photon between two 0+ states) have no route here: the package
has no nuclear excitation with an angular momentum and no photon operator on a cluster (sims/run2567/lab_notes.md).
"""
from __future__ import annotations

import itertools
import warnings
from collections.abc import Mapping
from typing import Any

from physics import config
from physics.math import e8
from physics.cache import disk_cache, freeze
from physics.observer.nuclei import chart as nu
from physics.observer.nuclei import chart_shake as CS
from physics.observer.nuclei import slots, spin_isospin
from physics.data.iaea import binding as measured_binding
from physics.data.iaea import ground_states
from physics.observer.particles import hadrons as H

BORROWED_LAWS: tuple[str, ...] = ()

KINDS: tuple[str, str] = ("n", "p")
TOUCHING_PIXELS: int = 4          # at most four mutually touching pixels (observer.nuclei.spin_isospin.touching)
PIXEL_HOLDS: int = 2              # a pixel holds at most a deuteron


def _closures() -> tuple[int, ...]:
    return tuple(c for c in config.get("chart_closures") if c > 0)


# ---------------------------------------------------------------- H-106: the gaps at the closures

@disk_cache
def _drop(kind: str, c: int) -> tuple[float, float, int]:
    """closure_drop at c; (nan, nan, 0) where no measured line has the three nuclides"""
    with warnings.catch_warnings():
        warnings.simplefilter("ignore", RuntimeWarning)          # the mean of no lines
        return CS.closure_drop(kind, c)


def closure_gaps() -> dict[tuple[str, int], tuple[float, float, int]]:
    """{(kind, c): (measured, chart, lines)} at every chart closure with measured lines."""
    out = {}
    for kind in KINDS:
        for c in _closures():
            m, f, n = _drop(kind, c)
            if n:
                out[(kind, c)] = (m, f, n)
    return out


def closure_peaks() -> dict[tuple[str, int], tuple[bool, bool]]:
    """{(kind, c): (measured peak, chart peak)}: the drop at c above the drop at each neighbour c - 2, c + 2 that has
    measured lines and is not a closure itself (two closures side by side share the drop between them)."""
    closures = set(_closures())
    out = {}
    for (kind, c), (m, f, _n) in closure_gaps().items():
        beside = [_drop(kind, c + d) for d in (-2, 2) if c + d not in closures]
        beside = [(mb, fb) for mb, fb, nb in beside if nb]
        out[(kind, c)] = (all(m > mb for mb, _fb in beside), all(f > fb for _mb, fb in beside))
    return out


# ---------------------------------------------------------------- H-105: a closure at 184

def two_neutron_gap(Z: int, N: int) -> float:
    """D(N) = [B(N) - B(N - 2)] - [B(N + 2) - B(N)] on the chart, MeV."""
    lo, mid, hi = (nu.binding(Z, N + d) for d in (-2, 0, 2))
    return (mid - lo) - (hi - mid)


def measured_neutron_edge() -> int:
    return max(n for _z, n in ground_states())


def measured_proton_edge() -> int:
    return max(z for z, _n in ground_states())


def next_neutron_closure() -> int:
    """The first chart closure above the measured neutron edge."""
    return min(c for c in _closures() if c > measured_neutron_edge())


def root_count() -> int:
    return len(e8.ROOTS)


def e8_place_closures() -> list[int]:
    """The running closures when a root's level counts its links carried by a place (run 2351), on the first set of
    eight places."""
    return slots.carrier_closures(slots.eight_places()[0], ("place",))


def _own(Z: int, N: int, tol: float = 1e-9) -> bool:
    """the chart holds the nuclide on its own: no nucleon falls off"""
    return abs(nu.binding(Z, N) - nu.payout_less_cost(Z, N)) < tol


def superheavy_gap_peaks() -> dict[int, tuple[int, float, float]]:
    """{Z: (N of the largest D, that D, the next largest D)} for the even Z from the heaviest measured element up to the
    next chart closure of protons; N even, strictly between the chart closures on either side of next_neutron_closure(),
    the three nuclides of D held on their own."""
    closures = _closures()
    target = next_neutron_closure()
    lo = max(c for c in closures if c < target)
    hi = min(c for c in closures if c > target)
    z_lo = measured_proton_edge() + measured_proton_edge() % 2
    z_hi = min(c for c in closures if c > z_lo)
    out = {}
    for Z in range(z_lo, z_hi, 2):
        ds = sorted(((two_neutron_gap(Z, N), N) for N in range(lo + 2, hi, 2)
                     if all(_own(Z, N + d) for d in (-2, 0, 2))), reverse=True)
        out[Z] = (ds[0][1], ds[0][0], ds[1][0])
    return out


# ---------------------------------------------------------------- H-110: the drip line

def held(Z: int, N: int) -> bool:
    """S_n > 0 on the chart: the nuclide pays more than its lighter neighbour as the chart holds it."""
    return nu.payout_less_cost(Z, N) > nu.binding(Z, N - 1)


def chart_border(Z: int) -> int:
    """The heaviest N the chart holds for Z protons (a search over N up to four a proton and a dozen more; the chart's
    border lies well inside it for every element)."""
    return max(N for N in range(2, 4 * Z + 12) if held(Z, N))


def _measured(Z: int, N: int) -> float | None:
    try:
        return measured_binding(Z, N)
    except KeyError:
        return None


def measured_bound(Z: int, N: int) -> bool | None:
    """B(Z, N) above both B(Z, N - 1) and B(Z, N - 2) where measured: S_n > 0 and S_2n > 0. None when B(Z, N) or both
    lighter neighbours are not measured."""
    b = _measured(Z, N)
    lower = [x for x in (_measured(Z, N - 1), _measured(Z, N - 2)) if x is not None]
    if b is None or not lower:
        return None
    return all(b > x for x in lower)


@disk_cache
def drip_table() -> Mapping[int, tuple[int, int, int, bool]]:
    """{Z: (chart border, heaviest measured bound N, measured edge, drip shown)} for every element with a measured bound
    nuclide; the drip is shown by the masses when a measured isotope beyond the heaviest bound one is unbound."""
    M = ground_states()
    out = {}
    for Z in sorted({z for z, _n in M}):
        Ns = sorted(n for z, n in M if z == Z)
        bound = [N for N in Ns if measured_bound(Z, N)]
        if not bound:
            continue
        last = max(bound)
        shown = any(measured_bound(Z, N) is False for N in Ns if N > last)
        out[Z] = (chart_border(Z), last, Ns[-1], shown)
    return freeze(out)


# ---------------------------------------------------------------- H-117: the Lambda

def lambda_hyperon() -> dict[str, Any]:
    """The Lambda (u, d, s with s the d of another ring place) against the nucleons, as colourless three-quark sets:
    charge, strange quarks, and whether its quark roots are the neutron's or the proton's for any order of colours."""
    flavours = (H.UP, H.DOWN, H.STRANGE)
    lam = H.baryon(*flavours)

    def roots(fl: tuple) -> set[frozenset]:
        return {frozenset(p.root for p in H.baryon(*order)) for order in itertools.permutations(fl)}

    mine = {frozenset(p.root for p in lam)}
    return {"charge": H.baryon_charge(*flavours), "strange": sum(f == H.STRANGE for f in flavours), "quarks": lam,
            "same_as_neutron": bool(mine & roots((H.UP, H.DOWN, H.DOWN))),
            "same_as_proton": bool(mine & roots((H.UP, H.UP, H.DOWN)))}


# ---------------------------------------------------------------- H-118: 0+

def even_even_spins() -> dict[tuple[int, int], tuple[float, int]]:
    """{(Z, N): (S, degeneracy)} of the ground state for every even Z, N >= 2 with Z + N at most what the touching
    pixels hold (four pixels of a deuteron each). Uses exact proton-neutron exchange symmetry (Z <= N)."""
    most = TOUCHING_PIXELS * PIXEL_HOLDS
    out: dict[tuple[int, int], tuple[float, int]] = {}
    for Z in range(PIXEL_HOLDS, most, 2):
        for N in range(Z, most - Z + 1, 2):
            r = spin_isospin.touching(Z + N, Z)
            val = (r["spin"], r["degeneracy"])
            out[(Z, N)] = val
            if Z != N:
                out[(N, Z)] = val
    return out


if __name__ == "__main__":
    for k, v in closure_gaps().items():
        print("gap", k, [round(x, 2) for x in v[:2]], v[2], closure_peaks()[k], flush=True)
    print("next neutron closure", next_neutron_closure(), "E8 place rule", e8_place_closures(), flush=True)
    for Z, v in superheavy_gap_peaks().items():
        print("Z", Z, v[0], round(v[1], 2), round(v[2], 2), flush=True)
    for Z, v in drip_table().items():
        print("drip", Z, v, flush=True)
    print(lambda_hyperon())
    print(even_even_spins())

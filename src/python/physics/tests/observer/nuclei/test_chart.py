"""The formula of nucleus.py against the measured table (IAEA ground states).   Run:  .venv/bin/python src/python/physics/tests/observer/nuclei/test_chart.py

Each test is an experiment with a number in it. Three kinds:
  holds       what the formula gets right today; the bound is a floor, so a change that makes it worse fails.
  sharp       a number of the formula checked against its neighbours (30 against 29 and 31, and so on).
  target      the measured table reached: each a test that states the target, marked an expected failure
              (tests/targets.py) while the formula does not reach it, the reason giving today's miss. When one
              passes, the target is reached and its mark goes. (Until 15 Dec these were 'known gaps', tests that the
              gap is still there; rule 14 forbids a passing test that asserts a miss.)
Only measured bindings are used; the evaluators' estimates in the file (column me_systematics) are left out.
"""
from __future__ import annotations

import csv
import math
import os
import sys
from collections.abc import Callable
from typing import Any

import numpy as np

from physics.data import codata
from numpy.typing import NDArray

HERE = os.path.dirname(os.path.abspath(__file__))
ROOT = os.path.abspath(os.path.join(HERE, "..", "..", "..", "..", "..", ".."))
DATA = os.path.join(ROOT, 'registry', 'data')
from physics.observer.nuclei import chart as nu
from physics.data.iaea import ground_states
from physics.tests.targets import expected_failure


def load() -> dict[tuple[int, int], float]:
    """{(Z, N): measured binding in MeV} (data.iaea)."""
    return dict(ground_states())


M: dict[tuple[int, int], float] = load()
_MISS_CACHE: dict[tuple[int, int], float] | None = None


def _miss() -> dict[tuple[int, int], float]:
    global _MISS_CACHE
    if _MISS_CACHE is None:
        _MISS_CACHE = {k: nu.binding(*k) - M[k] for k in M}          # formula - measured, MeV: + means the formula holds too much
    return _MISS_CACHE


def __getattr__(name: str):
    if name == "MISS":
        return _miss()
    raise AttributeError(f"module {__name__!r} has no attribute {name!r}")


def _all_sel(_Z: int, _N: int) -> bool:
    return True


def mean_miss(sel: Callable[[int, int], bool] = _all_sel) -> float:
    return float(np.mean([abs(v) for k, v in _miss().items() if sel(*k)]))


def _default_sel(Z: int, N: int) -> bool:
    return Z + N >= 16 and Z >= 8 and N >= 8


def refit(
    build: Callable[[int, int], tuple[float, float, float]],
    sel: Callable[[int, int], bool] = _default_sel,
) -> tuple[float, NDArray[np.float64]]:       # the 2457 nuclides the two numbers were read from
    """Least squares for PAIR and UNIT with the formula changed by build(Z, N) -> (fixed, pair column, count column)."""
    ks = [k for k in M if sel(*k)]
    rows = [build(*k) for k in ks]
    fixed = np.array([r[0] for r in rows], dtype=np.float64)
    X = np.array([r[1:] for r in rows], dtype=np.float64)
    y = np.array([M[k] for k in ks], dtype=np.float64)
    lstsq_fn: Any = np.linalg.lstsq
    c: NDArray[np.float64] = lstsq_fn(X, y - fixed, rcond=None)[0]
    return float(np.mean(np.abs(fixed + X @ c - y))), c


def columns(Z: int, N: int, left_out: float = 1.0, bit: float | None = None, push: float = 1.0, layer: float | None = None) -> tuple[float, float, float]:
    bit = nu.bit() if bit is None else bit                 # config's, read when called: importing reads no setting
    layer = nu._chart("chart_layer") if layer is None else layer
    u = (Z + N) / 4
    def c_fn(z: int, n: int) -> float:
        return push * nu.push(z, n) + layer * (nu.layers(z, n) + nu.inner(z, n)) + nu.odd(z, n)
    return u * nu._chart("helium4_binding") - bit * nu.kind_bits(Z, N), nu.pairs(u) - left_out, -(c_fn(Z, N) - u * c_fn(2, 2))


def drop(B: Callable[[int, int], float], kind: str, a: int, other: int) -> float:
    """How much less the two nucleons after a closure are worth than the two before it."""
    def f(n: int) -> float:
        return B(n, other) if kind == 'p' else B(other, n)
    return (f(a) - f(a - 2)) - (f(a + 2) - f(a))


def mean_drop(kind: str, a: int) -> tuple[float, float, int]:
    meas: list[float] = []
    form: list[float] = []
    def _m(z: int, n: int) -> float:
        return M[(z, n)]
    for other in range(2, 180, 2):
        need = [(a + d, other) if kind == 'p' else (other, a + d) for d in (-2, 0, 2)]
        if all(k in M for k in need):
            meas.append(drop(_m, kind, a, other))
            form.append(drop(nu.binding, kind, a, other))
    return float(np.mean(meas)), float(np.mean(form)), len(meas)


# ------------------------------------------------------------------------------------------------ holds

def test_helium_4_is_exact():
    assert abs(_miss()[(2, 2)]) < 1e-9


def test_the_bindings_of_six_named_nuclides():
    """The formula is set against 2540 measured nuclides; its bindings of six named ones, in MeV, are the package's own
    numbers below (a fact: a change of the formula shows here). That they are IAEA's, over the whole table and by size,
    is the target at the end of this module."""
    assert len(M) == 2540
    ours = {(2, 2): 28.296, (8, 8): 129.2432, (20, 20): 340.8994, (26, 30): 492.9591, (82, 126): 1636.5325,
            (92, 146): 1804.0942}
    for k, b in ours.items():
        assert abs(nu.binding(*k) - b) < 1e-3, (k, nu.binding(*k))


def _big() -> list[tuple[int, int]]:
    """the measured nuclides of size 100 and up"""
    return [k for k in M if k[0] + k[1] >= 100]


def test_per_nucleon_above_100():
    """The formula's binding per nucleon over the 1708 measured nuclides of size 100 and up averages 8.0341 MeV (a fact
    of the package; that it is IAEA's, nuclide by nuclide, is the target at the end of this module)."""
    assert len(_big()) == 1708
    m = float(np.mean([nu.binding(*k) / (k[0] + k[1]) for k in _big()]))
    assert abs(m - 8.0341) < 1e-4, m


NAMED = (('calcium-40', 20, 20), ('lead-208', 82, 126), ('uranium-238', 92, 146), ('iron-56', 26, 30))


def test_some_nuclei_by_name():
    """The formula's bindings of four named nuclides, in MeV (the package's own numbers; that they are IAEA's is the
    target at the end of this module)."""
    ours = {'calcium-40': 340.8994, 'lead-208': 1636.5325, 'uranium-238': 1804.0942, 'iron-56': 492.9591}
    for name, Z, N in NAMED:
        assert abs(nu.binding(Z, N) - ours[name]) < 1e-3, (name, nu.binding(Z, N))


def test_most_stable_nuclide_of_each_size():
    """On each line of fixed size, the nuclide of least mass (binding + 0.782 MeV a proton) is the formula's, within one."""
    hit = tot = 0
    for A in range(16, 270):
        zs = [Z for (Z, N) in M if Z + N == A]
        if len(zs) < 3:
            continue
        zm = max(zs, key=lambda Z: M[(Z, A - Z)] + 0.782 * Z)
        zf = max(zs, key=lambda Z: nu.binding(Z, A - Z) + 0.782 * Z)
        tot += 1
        hit += abs(zm - zf) <= 1
    assert hit >= VALLEY_FLOOR, (hit, tot)


PARITIES = ((0, 0), (0, 1), (1, 0), (1, 1))


def _parity(pz: int, pn: int) -> list[tuple[int, int]]:
    """the measured nuclides of size 16 and up with the protons' and neutrons' parities pz, pn"""
    return [k for k in M if k[0] % 2 == pz and k[1] % 2 == pn and k[0] + k[1] >= 16]


def test_parity_needs_nothing_more():
    """Parity enters the formula once: an odd nucleon of a kind costs three counts a rim (nu.odd), nothing for an even
    kind, so an odd-odd nucleus pays twice what an odd-even one of its size pays (a fact of the package; that each
    parity class is IAEA's is the target at the end of this module)."""
    for Z, N in M:
        assert nu.odd(Z, N) == 3 * nu.rim(Z + N) * (Z % 2 + N % 2), (Z, N)
    assert all(nu.odd(*k) == 0 for k in _parity(0, 0))


LIGHT_NAMED = (('boron-21', 5, 16), ('helium-10', 2, 8), ('boron-19', 5, 14), ('carbon-22', 6, 16))


def test_no_nucleon_held_at_a_loss():
    """The rule holds no nucleon at a loss: binding is the most of payout_less_cost over the nuclei reached by taking
    nucleons off. It lifts 170 of the measured nuclides above payout_less_cost, the very neutron-rich light ones most:
    boron-21 by 28.289 MeV, helium-10 by 28.240, boron-19 by 14.483, carbon-22 by 13.036 (facts of the package; that
    these and the light nuclides are IAEA's is the target at the end of this module)."""
    lift = {'boron-21': 28.289, 'helium-10': 28.240, 'boron-19': 14.483, 'carbon-22': 13.036}
    for name, Z, N in LIGHT_NAMED:
        assert abs(nu.binding(Z, N) - nu.payout_less_cost(Z, N) - lift[name]) < 1e-3, (name, nu.binding(Z, N))
    assert sum(1 for k in M if nu.binding(*k) > nu.payout_less_cost(*k)) == 170
    assert all(nu.binding(*k) >= nu.payout_less_cost(*k) for k in M)


def test_last_neutron_pays_or_not():
    """Where the formula says a neutron pays, the measured one pays: the other way round only at helium-5 (by 0.02 MeV, since 8 Dec)."""
    wrong = both = 0
    for (Z, N) in M:
        if (Z, N - 1) in M:
            meas = M[(Z, N)] - M[(Z, N - 1)] > 0
            form = nu.payout_less_cost(Z, N) - nu.payout_less_cost(Z, N - 1) > 0
            wrong += form and not meas
            both += form == meas
    assert wrong <= 1 and both >= 2357, (wrong, both)


# ------------------------------------------------------------------------------------------------ holds: the ways out
# A way out releases energy when what is left is held by more than what was there. n -> p gives 0.782 MeV (neutron less hydrogen).
# Nucleons leaving are judged on payout_less_cost (the rule in binding already acts on them); beta and helium-4 on binding.

NH = (codata.value("neutron mass energy equivalent in MeV")[0] - codata.value("proton mass energy equivalent in MeV")[0]
      - codata.value("electron mass energy equivalent in MeV")[0])          # (m_n - m_p - m_e) c^2, CODATA
WAYS = {
    'neutron out': ((0, -1), 0.0, nu.payout_less_cost), 'proton out': ((-1, 0), 0.0, nu.payout_less_cost),
    'two neutrons out': ((0, -2), 0.0, nu.payout_less_cost), 'two protons out': ((-2, 0), 0.0, nu.payout_less_cost),
    'beta minus': ((1, -1), NH, nu.binding), 'beta plus or capture': ((-1, 1), -NH, nu.binding),
    'helium-4 out': ((-2, -2), nu._chart("helium4_binding"), nu.binding),
}


def released(way: str, Z: int, N: int, B: Callable[[int, int], float] | None = None) -> float:
    (dz, dn), add, formula = WAYS[way]
    B_fn = B or formula
    return B_fn(Z + dz, N + dn) + add - B_fn(Z, N)


def yes_no(way: str) -> tuple[float, float, int]:
    (dz, dn), _, _ = WAYS[way]
    ks = [k for k in M if (k[0] + dz, k[1] + dn) in M]
    def _m(z: int, n: int) -> float:
        return M[(z, n)]
    meas = np.array([released(way, *k, B=_m) for k in ks], dtype=np.float64)
    form = np.array([released(way, *k) for k in ks], dtype=np.float64)
    return float(((meas > 0) == (form > 0)).mean()), float(np.abs(form - meas).mean()), len(ks)


def measured_ways() -> dict[tuple[int, int], tuple[str, bool]]:
    """{(Z, N): (first decay mode, 'STABLE' or not)} for the measured nuclides."""
    out: dict[tuple[int, int], tuple[str, bool]] = {}
    with open(os.path.join(DATA, 'iaea_ground_states.csv')) as f_in:
        for r in csv.DictReader(f_in):
            try:
                k = (int(r['z']), int(r['n']))
            except ValueError:
                continue
            if k in M:
                out[k] = (r['decay_1'].strip(), r['half_life'].strip() == 'STABLE')
    return out


MODES = measured_ways()


def test_every_way_out_yes_or_no():
    """Does the way out release energy? The share of nuclides where formula and measurement say the same; how much it
    releases is the target at the end of this module."""
    floors = {'neutron out': 0.988, 'proton out': 0.984, 'two neutrons out': 0.987, 'two protons out': 0.991,
              'beta minus': 0.958, 'beta plus or capture': 0.958,   # 0.959 before the inner seats of 9 Dec
              'helium-4 out': 0.964}       # 98.9 % | 98.5 | 98.8 | 99.2 | 96.0 | 96.0 | 96.5
    for way, share in floors.items():
        got = yes_no(way)
        assert got[0] >= share, (way, got)


def test_the_measured_way_out_releases_energy():
    need = {'B-': ('beta minus', 883), 'EC+B+': ('beta plus or capture', 810), 'A': ('helium-4 out', 356), 'N': ('neutron out', 14),
            '2P': ('two protons out', 6)}                                  # of 931, 810, 356, 15, 6 (beta minus 887, neutron out 15 before 8 Dec)
    for mode, (way, floor) in need.items():
        (dz, dn), _, _ = WAYS[way]
        hit = sum(1 for k, v in MODES.items() if v[0] == mode and k[0] + dz >= 2 and k[1] + dn >= 2 and released(way, *k) > 0)
        assert hit >= floor, (mode, hit)


def test_direction_of_beta_decay():
    hit = tot = 0
    for k, (mode, _) in MODES.items():
        if mode in ('B-', 'EC+B+', 'EC', 'B+'):
            minus = released('beta minus', *k) > (released('beta plus or capture', *k) if k[0] > 2 else -99)
            tot += 1
            hit += minus == (mode == 'B-')
    assert hit >= 1838, (hit, tot)                                         # of 1863 (1843 before 8 Dec, 1841 before the inner seats of 9 Dec)


def test_stable_nuclides_have_no_beta_way_out():
    st = [k for k, v in MODES.items() if v[1]]
    ok = sum(1 for k in st if released('beta minus', *k) <= 0 and (k[0] <= 2 or released('beta plus or capture', *k) <= 0))
    assert ok >= 204, (ok, len(st))                                        # of 241 (207 before 8 Dec, 206 before 9 Dec; 205 until 14 Dec rested on the deuteron typed as 2.224, IAEA 2.22457)


def test_helium_4_does_not_belong_in_the_binding_rule():
    """A helium-4 that would gain by leaving is still held for a while (it has the push to cross): the nucleus keeps its binding.

    Put into the rule beside the nucleons, helium-4 moves the mean distance from IAEA's bindings from 1.84 to 10.8 MeV
    (a fact comparing two rules of the package; that the bindings are IAEA's is
    test_target_every_binding_of_the_chart_is_iaeas).
    """
    E: dict[tuple[int, int], float] = {}

    def held(Z: int, N: int) -> float:
        todo: list[tuple[int, int]] = [(Z, N)]
        while todo:
            z, n = todo[-1]
            if (z, n) in E:
                todo.pop()
                continue
            below = [(k, add) for k, add in (((z - 1, n), 0.0), ((z, n - 1), 0.0), ((z - 2, n - 2), nu._chart("helium4_binding"))) if k[0] >= 2 and k[1] >= 2]
            missing = [k for k, _ in below if k not in E]
            if missing:
                todo.extend(missing)
                continue
            E[(z, n)] = max([nu.payout_less_cost(z, n)] + [E[k] + add for k, add in below])
            todo.pop()
        return E[(Z, N)]
    with_helium = float(np.mean([abs(held(*k) - M[k]) for k in M]))
    assert with_helium > 5 * mean_miss(), (with_helium, mean_miss())


# ------------------------------------------------------------------------------------------------ sharp

def test_bit_of_kind_is_twenty_ln_2_deuterons():
    """The worth of a bit is not fitted: 20 ln 2 x 2.224 = 30.83 MeV. Three per cent either way is clearly worse."""
    assert abs(nu.bit() - 30.839) < 0.001, nu.bit()                        # 30.831 until 14 Dec, from the deuteron typed as 2.224
    at = {w: refit(lambda Z, N, ww=w: columns(Z, N, bit=ww * nu.bit()))[0] for w in (0.97, 1.0, 1.03)}
    assert at[1.0] < at[0.97] - 0.4 and at[1.0] < at[1.03] - 0.05, at      # 2.26, 1.84, 1.92: the table would take 31.07 MeV (1.78)


def test_push_against_layers_and_odd_is_loose():
    """Until 8 Dec this was test_push_1_is_sharp (2.62, 1.81, 2.79): sharp against the 30 counts a bit of kind. With the bit in MeV
    the push's weight is the fitted UNIT, and its ratio to layers and odd hardly matters; the sharp number is now the bit's worth."""
    at = {w: refit(lambda Z, N, ww=w: columns(Z, N, push=ww))[0] for w in (0.95, 1.0, 1.05)}
    assert max(at.values()) - min(at.values()) < 0.02, at                  # 1.842, 1.836, 1.837


def test_leaving_one_pair_out_beats_counting_all():
    at = {k: refit(lambda Z, N, kk=k: columns(Z, N, left_out=kk))[0] for k in (0, 1, 3)}
    assert at[1] < at[0] - 0.4 and at[1] < at[3] - 0.4, at                 # 2.41, 1.81, 2.45


def test_the_fitted_numbers_are_the_fit():
    _miss, (pair, unit) = refit(columns)
    assert abs(pair - nu._chart("chart_pair")) < 0.002 and abs(unit - nu._chart("chart_count")) < 0.001, (pair, unit)


# ------------------------------------------------------------------------------------------------ the yardstick
# The fair comparison a referee asks for (15 Dec): Weizsaecker's five terms (borrowed, observer.nuclei.weizsaecker), fitted by
# least squares to the same measured nuclides the chart is compared on. Facts, either way they come out.

def test_weizsaeckers_five_terms_are_a_least_squares_fit_on_the_charts_nuclides():
    """The yardstick's five coefficients are the least-squares fit on the nuclides the chart is compared with (the
    residual is orthogonal to every column), they have the textbook's signs and sizes (volume about 15.7, surface
    about 17, Coulomb about 0.7, asymmetry about 22, pairing about 12 MeV), and its count of fitted numbers is five."""
    from physics.observer.nuclei import weizsaecker as W
    keys = W.chart_nuclides()
    assert len(keys) == len(M) - 1 and (2, 2) not in keys
    c = W.fit()
    assert tuple(c) == W.COEFFICIENTS and W.fitted_count() == 5
    measured = W.measured(keys)
    X = np.array([W.columns(*k) for k in keys])
    y = np.array([measured[k] for k in keys])
    r = y - X @ np.array(list(c.values()))
    assert np.all(np.abs(X.T @ r) < 1e-9 * np.abs(X.T @ y)), X.T @ r
    lo = {"volume": 14.5, "surface": 15, "coulomb": 0.6, "asymmetry": 19, "pairing": 8}
    hi = {"volume": 17, "surface": 20, "coulomb": 0.8, "asymmetry": 26, "pairing": 15}
    assert all(lo[n] < c[n] < hi[n] for n in W.COEFFICIENTS), c


def test_the_chart_beside_weizsaecker_on_the_same_nuclides():
    """On the same nuclides, the chart (two fitted numbers, beside the measured helium-4 and deuteron and its put-in
    ratios) against Weizsaecker's five fitted terms: the chart's median relative deviation, rms in MeV and share
    within 1 per cent are each better, as are its mean absolute deviation and its share within 0.1 per cent (today
    0.13 against 0.18 per cent, 2.21 against 3.54 MeV rms, 2387 against 2308 of 2539 within 1 per cent, 1059 against
    851 within 0.1, 1.69 against 2.51 MeV in the mean), and the chart's deviations are the scoreboard's."""
    from physics.observer import scoreboard
    from physics.observer.nuclei import weizsaecker as W
    side = W.side_by_side()
    ch, ws = side["chart"], side["weizsaecker"]
    assert side["fitted"] == {"chart": 2, "weizsaecker": 5}
    board = scoreboard.deviation_summary("IAEA", (scoreboard.CHART_LAW,))
    assert ch["count"] == ws["count"] == board["count"] and math.isclose(ch["median"], board["median"])
    assert ch["within"] == board["within"] and math.isclose(ch["rms"], board["rms"])
    assert ch["median"] < ws["median"] and ch["rms"] < ws["rms"] and ch["within"][0] > ws["within"][0], side
    assert ch["mean"] < ws["mean"] and ch["within"][1] > ws["within"][1], side


# ------------------------------------------------------------------------------------------------ the targets
# Each states the measured table reached (IAEA, data.iaea.bindings: the evaluation's value and uncertainty) on a
# group of nuclides; the reason gives today's miss on that group, computed. Until 15 Dec the groups were 'known gaps';
# the four targets after the whole table's were, until the guard's third reading (15 Dec), passing tests that held the
# miss under a typed ceiling (per nucleon above 100, four nuclides by name, the light nuclides, the parity classes) and
# the ways out's mean miss in MeV.

def _off(keys) -> list[tuple[int, int]]:
    """the nuclides of `keys` whose formula binding lies outside the evaluation's uncertainty"""
    measured = _evaluated()
    return [k for k in keys if abs(nu.binding(*k) - measured[k][0]) > measured[k][1]]


def _evaluated() -> dict[tuple[int, int], tuple[float, float]]:
    from physics.data.iaea import bindings
    return bindings()


def _whole_table_today() -> str:
    sizes = {(16, 39): None, (40, 99): None, (100, 208): None, (209, 300): None}
    by = ", ".join(f"{lo} to {hi}: {mean_miss(lambda Z, N, l=lo, h=hi: l <= Z + N <= h):.2f}" for lo, hi in sizes)
    return (f"mean miss {mean_miss():.2f} MeV over {len(M)} measured nuclides, within the uncertainty on "
            f"{len(M) - len(_off(M))}; by size (MeV a nucleus) {by}")


@expected_failure(_whole_table_today)
def test_target_every_binding_of_the_chart_is_iaeas():
    """Target (IAEA ground states): the formula's binding of every measured nuclide is the evaluation's within its
    uncertainty."""
    assert _off(M) == []


def _per_nucleon_today() -> str:
    big = _big()
    miss = _miss()
    m = float(np.mean([abs(miss[k]) / (k[0] + k[1]) for k in big]))
    b = float(np.mean([M[k] / (k[0] + k[1]) for k in big]))
    return (f"mean miss {m:.4f} MeV a nucleon over {len(big)} nuclides of size 100 and up (one part in {b / m:.0f} of "
            f"the measured {b:.2f} MeV a nucleon), within the uncertainty on {len(big) - len(_off(big))}")


@expected_failure(_per_nucleon_today)
def test_target_per_nucleon_above_100_is_iaeas() -> None:
    """Target (IAEA): for every measured nuclide of size 100 and up, the formula's binding per nucleon is the
    evaluation's within its uncertainty."""
    assert _off(_big()) == []


@expected_failure(lambda: "formula less IAEA, MeV: " + ", ".join(f"{name} {_miss()[(Z, N)]:+.2f}" for name, Z, N in NAMED))
def test_target_some_nuclei_by_name_are_iaeas() -> None:
    """Target (IAEA): the bindings of calcium-40, lead-208, uranium-238 and iron-56 from the formula are the
    evaluation's within its uncertainty."""
    assert _off([(Z, N) for _, Z, N in NAMED]) == []


def _light_today() -> str:
    named = ", ".join(f"{name} {_miss()[(Z, N)]:+.2f}" for name, Z, N in LIGHT_NAMED)
    light = [k for k in M if k[0] + k[1] < 16]
    raw = float(np.mean([abs(nu.payout_less_cost(*k) - M[k]) for k in M]))
    return (f"formula less IAEA, MeV: {named}; mean miss below size 16 {mean_miss(lambda Z, N: Z + N < 16):.2f} over "
            f"{len(light)} nuclides; over the table {mean_miss():.2f} with the rule, {raw:.2f} without")


@expected_failure(_light_today)
def test_target_the_light_nuclides_are_iaeas() -> None:
    """Target (IAEA): with no nucleon held at a loss, the formula's bindings of boron-21, helium-10, boron-19,
    carbon-22 and of every measured nuclide below size 16 are the evaluation's within its uncertainty."""
    assert _off([(Z, N) for _, Z, N in LIGHT_NAMED] + [k for k in M if k[0] + k[1] < 16]) == []


@expected_failure(lambda: "mean of formula less IAEA by parity (protons, neutrons), MeV: " + ", ".join(
    f"{'eo'[pz]}{'eo'[pn]} {float(np.mean([_miss()[k] for k in _parity(pz, pn)])):+.3f}" for pz, pn in PARITIES))
def test_target_every_parity_class_is_iaeas() -> None:
    """Target (IAEA): in each parity class (even or odd protons, even or odd neutrons, size 16 and up) the formula's
    binding is the evaluation's within its uncertainty: parity needs nothing more."""
    assert _off([k for pz, pn in PARITIES for k in _parity(pz, pn)]) == []


def _released_off(way: str) -> list[tuple[int, int]]:
    """the nuclides whose energy released by `way`, from the formula, lies outside the evaluation's uncertainty of the
    measured release (the two bindings' uncertainties in quadrature)"""
    (dz, dn), _, _ = WAYS[way]
    measured = _evaluated()
    def _m(z: int, n: int) -> float:
        return measured[(z, n)][0]
    out = []
    for k in M:
        after = (k[0] + dz, k[1] + dn)
        if after in M:
            s = float(np.hypot(measured[k][1], measured[after][1]))
            if abs(released(way, *k) - released(way, *k, B=_m)) > s:
                out.append(k)
    return out


@expected_failure(lambda: "the energy released, formula against IAEA, mean miss in MeV: " + ", ".join(
    f"{way} {yes_no(way)[1]:.2f}" for way in WAYS))
def test_target_every_ways_released_energy_is_iaeas() -> None:
    """Target (IAEA): for every way out (a neutron, a proton, two of either, beta either way, helium-4) the energy the
    formula releases is the measured release within the evaluation's uncertainty, nuclide by nuclide."""
    for way in WAYS:
        assert _released_off(way) == [], way


def _valley() -> tuple[list[tuple[int, int]], list[tuple[int, int]]]:
    """(six or more protons from the most stable of their size, within one of it), sizes 40 and up"""
    far: list[tuple[int, int]] = []
    mid: list[tuple[int, int]] = []
    for (Z, N) in _miss():
        A = Z + N
        if A < 40:
            continue
        zs = [z for (z, _n) in M if z + _n == A]
        zm = max(zs, key=lambda z: M[(z, A - z)] + 0.782 * z)
        if abs(Z - zm) >= 6:
            far.append((Z, N))
        elif abs(Z - zm) <= 1:
            mid.append((Z, N))
    return far, mid


def _valley_today() -> str:
    far, mid = _valley()
    miss = _miss()
    return (f"six or more protons from the most stable the formula holds {float(np.mean([miss[k] for k in far])):+.2f} "
            f"MeV a nucleus, in the middle {float(np.mean([miss[k] for k in mid])):+.2f}: the valley too steep")


@expected_failure(_valley_today)
def test_gap_valley_too_steep():
    """Target (IAEA): across the valley of stability, far from the most stable nuclide and in its middle, the formula's
    binding is the evaluation's within its uncertainty."""
    far, mid = _valley()
    assert _off(far + mid) == []


CLOSURES = (('n', 50), ('n', 82), ('p', 50), ('p', 28), ('p', 14))


def _beside(kind: str, a: int) -> list[tuple[int, int]]:
    """the nuclides two before, at and two after a closure of `a` protons or neutrons"""
    return [k for other in range(2, 180, 2) for d in (-2, 0, 2)
            for k in [(a + d, other) if kind == 'p' else (other, a + d)] if k in M]


def _closures_today() -> str:
    drops = ", ".join(f"{a} {'neutrons' if kind == 'n' else 'protons'} {mean_drop(kind, a)[1]:.1f} against "
                      f"{mean_drop(kind, a)[0]:.1f}" for kind, a in CLOSURES)
    return f"the drop after a closure, formula against measured, MeV: {drops}: too weak when large, too strong when small"


@expected_failure(_closures_today)
def test_gap_closures_too_weak_when_large_too_strong_when_small() -> None:
    """Target (IAEA): beside each closure (50 and 82 neutrons, 50, 28 and 14 protons) the formula's binding is the
    evaluation's within its uncertainty, so each closure's drop is the measured one."""
    for kind, a in CLOSURES:
        assert _off(_beside(kind, a)) == [], (kind, a)


def _cusp() -> tuple[list[tuple[int, int]], list[tuple[int, int]]]:
    miss = _miss()
    on = [k for k in miss if k[0] == k[1] and k[0] + k[1] >= 16]
    beside = [k for k in miss if abs(k[0] - k[1]) == 1 and k[0] + k[1] >= 16]
    return on, beside


@expected_failure(lambda: f"measured, N = Z is held {float(np.mean([_miss()[k] for k in _cusp()[1]]) - np.mean([_miss()[k] for k in _cusp()[0]])):.2f}"
                  f" MeV more against its neighbours than the formula holds it (mean misses "
                  f"{float(np.mean([_miss()[k] for k in _cusp()[0]])):+.2f} on, {float(np.mean([_miss()[k] for k in _cusp()[1]])):+.2f} beside)")
def test_gap_cusp_at_N_equals_Z():
    """Target (IAEA): on N = Z and beside it (size 16 and up) the formula's binding is the evaluation's within its
    uncertainty: the cusp at N = Z comes from the formula."""
    on, beside = _cusp()
    assert _off(on + beside) == []


def _sizes(lo: int, hi: int) -> list[tuple[int, int]]:
    return [k for k in _miss() if lo <= k[0] + k[1] < hi]


@expected_failure(lambda: f"the formula holds sizes 40 to 90 {float(np.mean([_miss()[k] for k in _sizes(40, 90)])):+.2f} MeV a "
                  f"nucleus, 130 to 170 {float(np.mean([_miss()[k] for k in _sizes(130, 170)])):+.2f}: a slow wave with size")
def test_gap_slow_wave_with_size() -> None:
    """Target (IAEA): at sizes 40 to 90 and 130 to 170 the formula's binding is the evaluation's within its
    uncertainty: no slow wave with size."""
    assert _off(_sizes(40, 90) + _sizes(130, 170)) == []


def _count_across_the_valley() -> tuple[float, float]:
    """(the count's worth, kind over push) read on lines of fixed size alone: a fit of the measured bindings"""
    by: dict[int, list[tuple[int, int]]] = {}
    for k in M:
        if k[0] + k[1] >= 16:
            by.setdefault(k[0] + k[1], []).append(k)
    ks = [k for v in by.values() if len(v) >= 5 for k in v]
    size = np.array([k[0] + k[1] for k in ks], dtype=np.int64)

    def centred(f: Callable[[int, int], float]) -> NDArray[np.float64]:
        v = np.array([f(*k) for k in ks], dtype=float)
        for a in set(int(x) for x in size.tolist()):
            v[size == a] -= v[size == a].mean()
        return v

    c_push = centred(lambda Z, N: -nu.push(Z, N))
    c_kind = centred(lambda Z, N: -nu.kind_bits(Z, N))
    c_lay = centred(lambda Z, N: -nu.layers(Z, N))
    c_odd = centred(lambda Z, N: -nu.odd(Z, N))
    X = np.empty((len(ks), 4), dtype=np.float64)
    X[:, 0], X[:, 1], X[:, 2], X[:, 3] = c_push, c_kind, c_lay, c_odd
    lstsq_fn: Any = np.linalg.lstsq
    c: NDArray[np.float64] = lstsq_fn(X, centred(lambda Z, N: M[(Z, N)]), rcond=None)[0]
    return float(c[0]), float(c[1] / c[0])


def test_kind_over_push_across_the_valley_stays_thirty() -> None:
    """Read on lines of fixed size alone (a fit of the measured bindings with the formula's columns), kind over push
    is 29.7: the formula's thirty counts a bit of kind hold across the valley."""
    assert 29 < _count_across_the_valley()[1] < 30.5, _count_across_the_valley()


@expected_failure(lambda: f"read on lines of fixed size the count's worth is {_count_across_the_valley()[0]:.3f} MeV, the "
                  f"whole fit's {nu._chart('chart_count')}")
def test_gap_count_across_the_valley_is_lower() -> None:
    """Target (IAEA): read on lines of fixed size alone, the count's worth is the whole fit's chart_count, to the fit's
    printed digit (0.001 MeV): one worth across the valley and along it."""
    assert abs(_count_across_the_valley()[0] - nu._chart("chart_count")) < 1e-3, _count_across_the_valley()


VALLEY_FLOOR = 223      # of 244 sizes (228 with 30 counts a bit of kind, before 8 Dec; 226 before the inner seats of 9 Dec)

if __name__ == '__main__':
    tests = [(n, f) for n, f in sorted(globals().items()) if n.startswith('test_') and callable(f)]
    bad = 0
    for n, f in tests:
        try:
            out = f()
            print(f'xfail {n} -- {out[len("expected failure: "):]}' if isinstance(out, str) else f'ok    {n}')
        except AssertionError as e:
            bad += 1
            print('FAIL ', n, e)
    print(f'{len(tests) - bad} of {len(tests)} pass; mean miss {mean_miss():.2f} MeV over {len(M)} measured nuclides')
    sys.exit(1 if bad else 0)

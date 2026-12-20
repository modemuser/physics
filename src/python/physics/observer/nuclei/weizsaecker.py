"""Weizsaecker's semi-empirical mass formula: BORROWED, a yardstick beside the cluster chart, not our physics (15 Dec).

    B(Z, N) = a_V A - a_S A^(2/3) - a_C Z (Z - 1) / A^(1/3) - a_A (N - Z)^2 / A + a_P delta / A^(1/2),
    delta = +1 (Z, N even), -1 (Z, N odd), 0 (A odd)

(von Weizsaecker 1935; Bethe and Bacher 1936.) Its five coefficients are fitted here by least squares to the measured
bindings (data.iaea, IAEA) of the same nuclides the scoreboard compares the cluster chart with, so the chart's
deviations can be set beside the textbook's on equal terms: same nuclides, same measured values, same statistics
(scoreboard.deviations). Nothing in the package uses this formula; it is the fair benchmark a referee asks for.

    chart_nuclides()   the nuclides the chart is compared with: IAEA ground states of Z, N >= 2, helium-4 left out
    columns(Z, N)      the five terms' columns, so B = columns . coefficients
    fit(keys)          {name: MeV} of the five, least squares on keys (default chart_nuclides())
    binding(Z, N)      the fitted formula's binding in MeV
    fitted_count()     how many numbers it fits: five; the chart's count is its settings the ledger calls fitted
    side_by_side()     deviations of the chart and of this formula on the same nuclides, with their fitted counts
"""
from __future__ import annotations

from functools import lru_cache

import numpy as np

COEFFICIENTS = ("volume", "surface", "coulomb", "asymmetry", "pairing")


def chart_nuclides() -> list[tuple[int, int]]:
    """the nuclides the scoreboard compares the cluster chart with: every IAEA ground state with Z, N >= 2 and a
    measured binding, less helium-4 (the chart's unit, an input)"""
    from physics.data import iaea as NM
    from physics.observer.scoreboard import IAEA_INPUTS
    return sorted(k for k in NM.ground_states() if k not in IAEA_INPUTS)


def measured(keys: list[tuple[int, int]]) -> dict[tuple[int, int], float]:
    """the IAEA's measured binding of each, in MeV, unrounded (data.iaea.bindings, as the scoreboard reads it)"""
    from physics.data import iaea as NM
    b = NM.bindings()
    return {k: b[k][0] for k in keys}


def columns(Z: int, N: int) -> tuple[float, float, float, float, float]:
    """the five terms at unit coefficient: A, -A^(2/3), -Z (Z - 1)/A^(1/3), -(N - Z)^2/A, delta/A^(1/2)"""
    A = Z + N
    delta = (Z % 2 == 0) - (Z % 2 == 1) if A % 2 == 0 else 0      # +1 even-even, -1 odd-odd, 0 odd A
    return (float(A), -float(np.cbrt(A)) ** 2, -Z * (Z - 1) / float(np.cbrt(A)), -(N - Z) ** 2 / A,
            delta / float(np.sqrt(A)))


@lru_cache(maxsize=4)
def _fit(keys: tuple[tuple[int, int], ...]) -> tuple[float, ...]:
    y = measured(list(keys))
    X = np.array([columns(*k) for k in keys])
    c, *_ = np.linalg.lstsq(X, np.array([y[k] for k in keys]), rcond=None)
    return tuple(float(v) for v in c)


def fit(keys: list[tuple[int, int]] | None = None) -> dict[str, float]:
    """the five coefficients in MeV, least squares on the measured bindings of keys (default chart_nuclides())"""
    return dict(zip(COEFFICIENTS, _fit(tuple(chart_nuclides() if keys is None else keys))))


def binding(Z: int, N: int, coefficients: dict[str, float] | None = None) -> float:
    """the formula's binding in MeV with the given coefficients (default the fit on chart_nuclides())"""
    c = fit() if coefficients is None else coefficients
    return float(np.dot(columns(Z, N), [c[n] for n in COEFFICIENTS]))


def fitted_count() -> int:
    return len(COEFFICIENTS)


def chart_fitted_count() -> int:
    """the cluster chart's settings that the ledger prices as fitted to the measured table (chart_pair, chart_count);
    helium-4's and the deuteron's bindings are measured inputs, its ratios put in"""
    from physics import config
    from physics.observer.nuclei import chart
    return sum("fitted" in config.PRICES[n].form for n in chart.CHART_SETTINGS)


def side_by_side() -> dict:
    """{'chart': deviations, 'weizsaecker': deviations, 'fitted': {'chart': n, 'weizsaecker': 5}} on chart_nuclides(),
    each by scoreboard.deviations (count, median and largest relative deviation, rms in MeV, counts within 1 and 0.1
    per cent)"""
    from physics.observer import scoreboard
    from physics.observer.nuclei import chart
    keys = chart_nuclides()
    y = measured(keys)
    c = fit(keys)
    return {"chart": scoreboard.deviations([(chart.binding(*k), y[k]) for k in keys], "MeV"),
            "weizsaecker": scoreboard.deviations([(binding(*k, c), y[k]) for k in keys], "MeV"),
            "fitted": {"chart": chart_fitted_count(), "weizsaecker": fitted_count()}}

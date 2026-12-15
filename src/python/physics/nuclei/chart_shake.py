"""The cluster chart shaken (run 2558): each of its numbers taken out in turn, and its two fitted energies put at the day's
fractions of the nucleon.

    B(Z, N) = u B(He-4) + PAIR (P(u) - 1) - UNIT [push + 1/4 (layers + inner) + odd] - BIT x kind,   u = A/4

    take_out_table()      the chart with one number or term at its neutral value (0 for an energy or a ratio, no pair
                          left out, no closures, the rule of no loss switched off), nothing refitted, measured on the IAEA
                          table: rms, max, rms by region, five nuclei singly, where B/A tops
    day_fractions()       PAIR = kappa/6 and UNIT = kappa/DAY with kappa = m_N c^2/DAY, the walk's scale (CRY-NEW-174):
                          DAY is the alphabet's daleth, 6 is half the raster's twelve neighbours, the touching pairs a unit
                          holds in the bulk (the chart's own pile has 6u pairs less the rim)
    day_fraction_result() the chart at the day's fractions against the two-number least-squares fit and against a
                          one-number fit of the scale s in PAIR = s kappa/6, UNIT = s kappa/DAY

Every number comes from config (nuclei.chart's CHART_SETTINGS) or from the package's counts; config.override does the
taking out, and the chart's own cache restarts when a number changes.
"""
from __future__ import annotations

from typing import Any

import numpy as np
from numpy.typing import NDArray

from physics import alphabet, config, counts
from physics.nuclei import chart as nu
from physics.nuclei import few_body
from physics.nuclei.measured import ground_states

BORROWED_LAWS: tuple[str, ...] = ()

DAY: int = counts.DAY               # ℸ, thirty ticks

NAMED: dict[str, tuple[int, int]] = {"helium-4": (2, 2), "carbon-12": (6, 6), "oxygen-16": (8, 8), "iron-56": (26, 30),  # number: iron-56's 30 neutrons
                                     "lead-208": (82, 126)}
REGIONS: dict[str, tuple[int, int]] = {"A < 56": (0, 56), "56 <= A < 120": (56, 120), "A >= 120": (120, 10 ** 6)}  # number: mass number 120: a region boundary of the chart


def raster_neighbours() -> int:
    """The neighbours of a pixel on the chart's raster (points with an even sum of coordinates), counted: those at the
    least distance from the origin."""
    pts = [(a, b, c) for a in range(-2, 3) for b in range(-2, 3) for c in range(-2, 3) if (a + b + c) % 2 == 0 and (a, b, c) != (0, 0, 0)]
    d2 = min(a * a + b * b + c * c for a, b, c in pts)
    n = sum(1 for a, b, c in pts if a * a + b * b + c * c == d2)
    assert n == len(few_body.NB)
    return n


PAIRS_A_UNIT: int = raster_neighbours() // 2       # each touching pair shared by its two units: 12/2 = 6


def kappa() -> float:
    """kappa = m_N c^2/DAY in MeV, the walk's scale (few_body.walk_scale; m_N c^2 from CODATA)."""
    return few_body.walk_scale(few_body.nucleon_rest_energy())[0]


def day_fractions() -> tuple[float, float]:
    """(PAIR, UNIT) = (kappa/6, kappa/DAY) in MeV."""
    k = kappa()
    return k / PAIRS_A_UNIT, k / DAY


# ---------------------------------------------------------------- measuring the chart

def measure(rule: bool = True, **overrides: Any) -> dict[str, Any]:
    """The chart with config overridden, nothing refitted, against the measured table (formula - measured, MeV).

    rule: False reads payout_less_cost, the chart before the rule that no nucleon is held at a loss.
    """
    M = ground_states()
    with config.override(**overrides):
        f = nu.binding if rule else nu.payout_less_cost
        B = {k: f(*k) for k in sorted(M)}
    ks = list(B)
    A: NDArray[np.float64] = np.array([z + n for z, n in ks], dtype=np.float64)
    meas: NDArray[np.float64] = np.array([M[k] for k in ks], dtype=np.float64)
    form: NDArray[np.float64] = np.array([B[k] for k in ks], dtype=np.float64)
    miss: NDArray[np.float64] = form - meas
    big = A >= 16
    rel: NDArray[np.float64] = miss[big] / meas[big]
    absmiss: list[float] = np.abs(miss).tolist()
    i_max = max(range(len(ks)), key=lambda i: absmiss[i])
    per: list[float] = (form / A).tolist()
    top = ks[max(range(len(ks)), key=lambda i: per[i])] if max(per) - min(per) > 1e-9 else None   # None: B/A alike everywhere
    return {
        "n": len(ks),
        "mean": float(np.mean(np.abs(miss))),
        "rms": float(np.sqrt(np.mean(miss ** 2))),
        "max": float(abs(miss[i_max])),
        "max_at": ks[i_max],
        "region": {name: float(np.sqrt(np.mean(miss[(A >= lo) & (A < hi)] ** 2))) for name, (lo, hi) in REGIONS.items()},
        "rms_16": float(np.sqrt(np.mean(miss[big] ** 2))),
        "rel_rms_16": float(np.sqrt(np.mean(rel ** 2))),
        "rel_max_16": float(np.max(np.abs(rel))),
        "within_1pc_16": float(np.mean(np.abs(rel) <= 0.01)),
        "single": {name: B[k] - M[k] for name, k in NAMED.items()},
        "peak": top,
    }


def take_outs() -> dict[str, tuple[bool, dict[str, Any]]]:
    """{row: (rule, overrides)}: each number or term of the chart at its neutral value, one at a time; then all at once."""
    neutral: dict[str, Any] = {"chart_pair": 0.0, "chart_count": 0.0, "chart_bit_positions": 0, "chart_push": 0,
                               "chart_layer": 0, "chart_inner": 0, "chart_odd": 0, "chart_left_out": 0, "chart_closures": (0,)}
    return {
        "shipped": (True, {}),
        "units (B(He-4) = 0)": (True, {"helium4_binding": 0.0}),
        "pairs (PAIR = 0)": (True, {"chart_pair": 0.0}),
        "counts (UNIT = 0)": (True, {"chart_count": 0.0}),
        "bits of kind (BIT = 0)": (True, {"chart_bit_positions": 0}),
        "push (ratio 0)": (True, {"chart_push": 0}),
        "layers (ratio 0)": (True, {"chart_layer": 0}),
        "inner (ratio 0)": (True, {"chart_inner": 0}),
        "odd (ratio 0)": (True, {"chart_odd": 0}),
        "no pair left out": (True, {"chart_left_out": 0}),
        "no closures": (True, {"chart_closures": (0,)}),
        "no nucleon rule": (False, {}),
        "all out": (True, neutral),
    }


def take_out_table(log: bool = False) -> dict[str, dict[str, Any]]:
    out: dict[str, dict[str, Any]] = {}
    for name, (rule, ov) in take_outs().items():
        out[name] = measure(rule=rule, **ov)
        if log:
            print(f"  {name:26s} rms {out[name]['rms']:9.2f} MeV", flush=True)
    return out


# ---------------------------------------------------------------- fits, for comparison only

def _fit_rows() -> tuple[list[tuple[int, int]], NDArray[np.float64], NDArray[np.float64], NDArray[np.float64]]:
    """The 2457 nuclides PAIR and UNIT were read from (A >= 16, Z >= 8, N >= 8), with the chart's columns before the rule:
    (keys, fixed, pair column, count column)."""
    M = ground_states()
    ks = [k for k in sorted(M) if k[0] + k[1] >= 16 and k[0] >= 8 and k[1] >= 8]
    he4, left = float(config.get("helium4_binding")), float(config.get("chart_left_out"))
    own = nu.cost(2, 2)
    fixed = np.array([(z + n) / 4 * he4 - nu.bit() * nu.kind_bits(z, n) for z, n in ks], dtype=np.float64)
    cp = np.array([nu.pairs((z + n) / 4) - left for z, n in ks], dtype=np.float64)
    cc = np.array([-(nu.cost(z, n) - (z + n) / 4 * own) for z, n in ks], dtype=np.float64)
    return ks, fixed, cp, cc


def refit() -> tuple[float, float]:
    """(PAIR, UNIT) by least squares, as the shipped chart was fitted."""
    ks, fixed, cp, cc = _fit_rows()
    y = np.array([ground_states()[k] for k in ks], dtype=np.float64)
    X: NDArray[np.float64] = np.array([cp, cc], dtype=np.float64).T
    c = np.linalg.lstsq(X, y - fixed, rcond=None)[0]
    return float(c[0]), float(c[1])


def scale_fit() -> float:
    """s in PAIR = s kappa/6, UNIT = s kappa/DAY by least squares: one number, the day's ratio of the two kept."""
    ks, fixed, cp, cc = _fit_rows()
    y = np.array([ground_states()[k] for k in ks], dtype=np.float64)
    p, u = day_fractions()
    col = p * cp + u * cc
    return float(col @ (y - fixed) / (col @ col))


def day_fraction_result() -> dict[str, dict[str, Any]]:
    p, u = day_fractions()
    pair_fit, unit_fit = refit()
    s = scale_fit()
    out = {
        "kappa": {**measure(chart_pair=p, chart_count=u), "pair": p, "unit": u},
        "fit": {**measure(chart_pair=pair_fit, chart_count=unit_fit), "pair": pair_fit, "unit": unit_fit},
        "kappa/6 only": {**measure(chart_pair=p, chart_count=unit_fit), "pair": p, "unit": unit_fit},
        "kappa/DAY only": {**measure(chart_pair=pair_fit, chart_count=u), "pair": pair_fit, "unit": u},
        "scale": {**measure(chart_pair=s * p, chart_count=s * u), "s": s, "pair": s * p, "unit": s * u},
    }
    out["kappa"]["kappa"] = kappa()
    return out


def closure_drop(kind: str, a: int, **overrides: Any) -> tuple[float, float, int]:
    """How much less the two nucleons after a closure at a are worth than the two before it, averaged over the measured
    lines of the other kind (even counts): (measured, chart, lines). As test_chart.mean_drop, with config overridden."""
    M = ground_states()
    meas: list[float] = []
    form: list[float] = []
    with config.override(**overrides):
        for other in range(2, 180, 2):
            need = [(a + d, other) if kind == "p" else (other, a + d) for d in (-2, 0, 2)]
            if all(k in M for k in need):
                m = [M[k] for k in need]
                f = [nu.binding(*k) for k in need]
                meas.append((m[1] - m[0]) - (m[2] - m[1]))
                form.append((f[1] - f[0]) - (f[2] - f[1]))
    return float(np.mean(meas)), float(np.mean(form)), len(meas)


DROPS: tuple[tuple[str, int], ...] = (("p", 28), ("n", 28), ("p", 50), ("n", 50), ("n", 82), ("p", 82), ("n", 126))


def _print_row(name: str, r: dict[str, Any]) -> None:
    reg = "  ".join(f"{v:8.2f}" for v in r["region"].values())
    one = "  ".join(f"{v:8.2f}" for v in r["single"].values())
    print(f"{name:26s} {r['mean']:8.2f} {r['rms']:9.2f} {r['max']:9.2f} {str(r['max_at']):11s} {reg}  {one}  "
          f"{r['rel_rms_16'] * 100:6.2f}% {r['within_1pc_16'] * 100:6.1f}%  {r['peak']}", flush=True)


if __name__ == "__main__":
    import time
    t0 = time.time()
    print(f"kappa = m_N c^2/{DAY} = {kappa():.4f} MeV; PAIR/kappa = {config.get('chart_pair') / kappa():.4f}, "
          f"UNIT/kappa = {config.get('chart_count') / kappa():.4f}; raster neighbours {raster_neighbours()}", flush=True)
    head = ("row", "mean", "rms", "max", "at", *REGIONS, *NAMED, "rel16", "<=1%", "B/A top")
    print(" ".join(head), flush=True)
    for name, r in take_out_table().items():
        _print_row(name, r)
    print(f"... {time.time() - t0:.1f} s", flush=True)
    pk, uk = day_fractions()
    for kind, a in DROPS:
        m, f0, n = closure_drop(kind, a)
        _, fk, _ = closure_drop(kind, a, chart_pair=pk, chart_count=uk)
        _, fz, _ = closure_drop(kind, a, **take_outs()["all out"][1])
        print(f"drop at {kind} {a:3d}: measured {m:5.2f}  shipped {f0:5.2f}  kappa {fk:5.2f}  all out {fz:5.2f}  ({n} lines)", flush=True)
    res = day_fraction_result()
    for name, r in res.items():
        print(f"{name}: PAIR {r['pair']:.4f}  UNIT {r['unit']:.4f}" + (f"  s {r['s']:.5f}" if "s" in r else ""), flush=True)
        _print_row(name, r)
    print(f"... {time.time() - t0:.1f} s", flush=True)

"""Pin and sweep (run 2393): the light nuclei from tabulated binding curves, and the allow-list in a window.

Every light nucleus depends on the pull only through x_A = pull_A w/kappa, pull_A = DAY (1 - s) + s X_A (seesaws), so
each nucleus is one curve B_A(x) (few_body.gain, in units of kappa) and one curve <1/r>_A(x) for its light. Tabulated
once, a sweep interpolates. Then a setting is swept only over the values the allow-list holds inside its window
(fractions with small denominators, and a few closed forms), and every survivor is set against the number a list of
the same density would leave by chance.

Nothing measured is held here: the curves, the observed values and their errors are arguments.
"""
from __future__ import annotations

from dataclasses import dataclass
from fractions import Fraction
import math
from typing import Callable, Iterable, Sequence

from scipy.interpolate import CubicSpline

from physics.machine.tick import DAY


@dataclass(frozen=True)
class Curves:
    """B_A(x) and <1/r>_A(x) for A = 2, 3, 4 as splines over tabulated points (x, gain, mean inverse distance)"""
    gain: dict
    inverse: dict

    @classmethod
    def from_rows(cls, rows: dict) -> "Curves":
        g, i = {}, {}
        for A, pts in rows.items():
            xs = [p[0] for p in pts]
            g[int(A)] = CubicSpline(xs, [p[1] for p in pts])
            i[int(A)] = CubicSpline(xs, [p[2] for p in pts])
        return cls(g, i)


def pull(s: float, X: float) -> float:
    """the pull a pair carries, in units of w: DAY (1 - s) + s X"""
    return DAY * (1 - s) + s * X


def nuclei(c: Curves, w_over_kappa: float, s: float, kappa: float, light: float,
           X2: float = 54.0, X3: float = 30.524) -> dict[str, float]:
    """bindings in the units of kappa: d, t, He-3 (t less its one proton pair's light), He-4 (less its light);
    light is e^2/(u kappa) times kappa, the light of two protons one unit apart; X_A the ground pull of seesaws"""
    x2, x3 = pull(s, X2) * w_over_kappa, pull(s, X3) * w_over_kappa
    t = float(c.gain[3](x3)) * kappa
    return {"d": float(c.gain[2](x2)) * kappa, "t": t,
            "He-3": t - light * float(c.inverse[3](x3)),
            "He-4": float(c.gain[4](x3)) * kappa - light * float(c.inverse[4](x3))}


def chi2(pred: dict[str, float], observed: dict[str, float], sigma: dict[str, float]) -> float:
    """sum of ((pred - obs)/sigma)^2 over the observed names"""
    return sum(((pred[k] - observed[k]) / sigma[k]) ** 2 for k in observed)


def allowed(lo: float, hi: float, max_den: int = 12, forms: Iterable[tuple[str, float]] = ()) -> list[tuple[str, float]]:
    """the allow-list inside [lo, hi]: fractions p/q with q <= max_den (each once, in lowest terms), and the named forms"""
    out = {}
    for q in range(1, max_den + 1):
        for p in range(math.ceil(lo * q), math.floor(hi * q) + 1):
            f = Fraction(p, q)
            out[str(f)] = float(f)
    for name, v in forms:
        if lo <= v <= hi:
            out[name] = v
    return sorted(out.items(), key=lambda kv: kv[1])


def density(lo: float, hi: float, max_den: int = 12) -> float:
    """how many allow-list fractions fall in a window of unit width near [lo, hi] (counted, not estimated)"""
    return len(allowed(lo, hi, max_den)) / (hi - lo)


def window(f: Callable[[float], float], target: float, err: float, lo: float, hi: float, n: int = 2001) -> tuple[float, float]:
    """the interval of a setting v in [lo, hi] for which |f(v) - target| <= err (f monotone there; scanned, then the ends)"""
    vs = [lo + (hi - lo) * i / (n - 1) for i in range(n)]
    ok = [v for v in vs if abs(f(v) - target) <= err]
    if not ok:
        return (math.nan, math.nan)
    return (min(ok), max(ok))

"""The down quark's way to the up and back (run 2904).

The up's Higgs (ONE-623) moved by the W is its charged partner C, unit length as the Higgs is. C takes the left-handed
down to the right-handed up; with the up's wheel on it and the way back, D = (C w_up)^dagger (C w_up) on the down's left
states, a table of second order. The down's join with it is M = E_h w_down (1 + s D), s = +-1 at E8's strength. C and
both wheels commute with the generation cycle, so D is one number a mode. The same C on the left-handed electron has no
wheel of its own built; it is taken bare. Put in: nothing; that the trip multiplies the join is the textbook's form
of a second-order correction.
"""
from __future__ import annotations

import math

import numpy as np

from physics.observer.particles.mass_choices import mass_cache

PUT_IN: tuple[str, ...] = ()
BORROWED_LAWS: tuple[str, ...] = ("law_second_order_join",)
TOL = 1e-8
ZERO = 1e-24     # number: a mass (a square of amplitudes) this far below the heaviest is rounding, not a mass
SENSES = ("the up's wheel in the down's sense", "in the opposite sense", "no wheel")
SUMS = {"1 + x D": lambda y: 1 + y, "exp(x D)": lambda y: np.exp(np.clip(y, -300, 300)),      # number: no overflow
        "1/(1 - x D)": lambda y: 1 / (1 - y + 1e-300)}


@mass_cache()
def _partner() -> tuple[np.ndarray, int]:
    """(the up's Higgs moved by the W, the charge it carries)"""
    from physics.math import counts, e8
    from physics.modem import kind as P
    from physics.observer import dictionary as D
    from physics.observer.particles import second_join as S
    h = S._higgs("up")
    found = []
    for i, r in enumerate(e8.ROOTS):
        if D.name(P.particle(r)) == "W":
            w = np.zeros(counts.DIMENSION)
            w[i] = 1
            c = S._ad_of(w) @ h
            if np.linalg.norm(c) > TOL:
                (q,) = {P.particle(e8.ROOTS[j]).charge for j in np.flatnonzero(np.abs(c) > TOL)}
                found.append((c, int(q)))
    (one,) = found
    return one


def is_unit() -> bool:
    return bool(abs(np.linalg.norm(_partner()[0]) - 1) < TOL)


def charge_moved() -> int:
    return _partner()[1]


def _landing(name: str) -> np.ndarray:
    """C on the three left modes of the name (one colour)"""
    from physics.observer.particles import mode_apart as M
    from physics.observer.particles import second_join as S
    V = M._modes(next(iter(M._by_colour(name).values())))
    return S._ad_of(_partner()[0]) @ V


def lands_on(name: str) -> set[str]:
    from physics.math import e8
    from physics.modem import kind as P
    from physics.observer import dictionary as D
    rows = np.flatnonzero(np.abs(_landing(name)).max(axis=1) > TOL)
    return {D.name(P.particle(e8.ROOTS[i])) if i < len(e8.ROOTS) else "Cartan" for i in rows}


def way_back(name: str) -> np.ndarray:
    X = _landing(name)
    return X.conj().T @ X


def way_back_is_diagonal(name: str) -> bool:
    G = way_back(name)
    return bool(np.allclose(G, np.diag(np.diag(G)), atol=TOL))


def _wheel(sector: str) -> np.ndarray:
    from physics.observer.particles import extended_koide as EK
    from physics.observer.particles import one_formula as F
    return np.array(EK.lam(float(F.phase(sector))))


def factors(sense: str) -> np.ndarray:
    """D on the kept, the lightest and the middle mode of the down's wheel"""
    w = {SENSES[0]: _wheel("up"), SENSES[1]: _wheel("up")[[0, 2, 1]], SENSES[2]: np.ones(3)}[sense]
    return np.diag(way_back("Q_down")).real * w ** 2


def _ratios(m) -> tuple[float, float]:
    """middle over lightest, heaviest over middle; a mass that is zero (to rounding, against the heaviest) gives no
    finite ratio: infinite over it, and none (nan) between two such"""
    a, b, c = sorted(float(x) for x in m)
    a, b = (0.0 if x < ZERO * c else x for x in (a, b))
    return (b / a if a else math.inf if b else math.nan), (c / b if b else math.inf)


def _show(r: tuple[float, float]) -> str:
    return "two without mass" if math.isnan(r[0]) else f"{r[0]:.4g}, {r[1]:.4g}"


def _masses(factor: np.ndarray) -> np.ndarray:
    return (_wheel("down") * factor) ** 2


def ratios(sign: int, sense: str = SENSES[0]) -> tuple[float, float]:
    return _ratios(_masses(1 + sign * factors(sense)))


def hits(r: tuple[float, float], widen: float = 1.0) -> bool:
    from physics.observer.particles import phase_power as PP
    return all(lo / widen <= x <= hi * widen for x, (lo, hi) in zip(r, PP.window("down")))


@mass_cache()
def nearest_any() -> tuple[float, str]:
    """a check of the form, not a fit: the smallest factor by which the windows must be widened for some strength x, of
    either sign, in any sense and any of the sums"""
    from physics.observer.particles import phase_power as PP
    x = np.concatenate([s * np.geomspace(1e-3, 1e5, 60001) for s in (1, -1)])      # number: a grid
    best = (math.inf, "")
    for sense in SENSES:
        a = factors(sense)
        for name, f in SUMS.items():
            m = np.sort((_wheel("down")[None] * f(x[:, None] * a[None])) ** 2, axis=1)
            with np.errstate(all="ignore"):
                miss = np.zeros(len(x))
                for i, (lo, hi) in enumerate(PP.window("down")):
                    r = np.log(m[:, i + 1] / m[:, i])
                    miss = np.maximum(miss, np.maximum(math.log(lo) - r, r - math.log(hi)))
            k = int(np.nanargmin(miss))
            if miss[k] < best[0]:
                best = (float(miss[k]), f"{name}, {sense}, x = {x[k]:.3g}")
    return math.exp(max(best[0], 0.0)), best[1]


def report() -> str:
    return "; ".join(f"{s}: plus {_show(ratios(1, s))}, minus {_show(ratios(-1, s))}" for s in SENSES) + \
        " against 19.1-20.4, 44.4-49.7"


def report_any() -> str:
    w, how = nearest_any()
    return (f"at any strength the nearest misses by a factor {w:.3g} ({how}); a strength within a thousandth of the pole, "
            f"where the lightest mode is blown up past the heaviest")


def lepton_ratios(sign: int) -> tuple[float, float]:
    """the electron's join with the bare trip: E_h's unit strength, the wheel, then 1 + s D"""
    M = np.diag(_wheel("leptons")) @ (np.eye(3) + sign * way_back("L"))
    return _ratios(np.linalg.svd(M, compute_uv=False) ** 2)


def lepton_change() -> float:
    old = _ratios(_wheel("leptons") ** 2)
    return min(max(abs(a / b - 1) for a, b in zip(lepton_ratios(s), old)) for s in (1, -1))


def report_leptons() -> str:
    return (f"C takes the left-handed electron to {', '.join(sorted(lands_on('L')))}; ratios plus {_show(lepton_ratios(1))}, "
            f"minus {_show(lepton_ratios(-1))} against 206.8, 16.82")

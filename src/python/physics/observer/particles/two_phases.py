"""Two phases, and what separates up from down (run 2885).

The polynomial of runs 2882 and 2884, m_k = A (lambda_k(delta_2)^2 + kappa lambda_k(delta_3)^3), lambda_k(delta) =
1 + r sqrt2 cos(delta + k turn/3), r = 1 (the half share), kappa = triality^2, with the square's and the cube's
phases apart. A negative value is a Dirac mass with a sign, which rotates away: the mass is |m_k|.

What separates the quark sectors in the structure (ONE-614, observer.dictionary.generations): in the generation
basis the down quarks join their left partners one to one (I), the up quarks every other generation (J - I). Both
are wheels (circulants), with values on the modes v_k = (1, w^k, w^2k): I gives (1, 1, 1), J - I gives (2, -1, -1),
2 on the democratic mode k = 0. Products of wheels are wheels, so a sector's wheel is the electron's times its
joining's values, mode by mode: unchanged for the down quarks, the democratic mode doubled and the others turned
over for the up quarks.

Targets: the quark triples of quark_angle, the windows of observer.particles.phase_power (at one scale, two
errors). Put in: nothing.
"""
from __future__ import annotations

import math

import numpy as np
from scipy.optimize import least_squares

from physics.cache import tick_cache
from physics.math import alphabet

PUT_IN: tuple[str, ...] = ()
BORROWED_LAWS: tuple[str, ...] = ("law_koide_form",)
RIGHT = {"down": "d", "up": "u"}
SCAN = 13  # number: starts per phase for the two-phase scan


def joining(sector: str) -> tuple:
    from physics.observer.dictionary import generations as G
    return G.joining_matrix(RIGHT[sector], "Q")


def mode_values(sector: str) -> tuple[int, ...]:
    """the joining's values on the modes v_k = (1, w^k, w^2k), k = 0, 1, 2 (it is a wheel: checked)"""
    from physics.math import alphabet
    M = np.array(joining(sector), dtype=float)
    out = []
    for k in range(3):
        v = np.array([alphabet.spiral(k * n / 3) for n in range(3)])
        mv = M @ v
        mu = mv[0] / v[0]
        assert np.allclose(mv, mu * v), "the joining is not a wheel"
        out.append(int(round(mu.real)))
    return tuple(out)


def _lam(delta: float, r: float = 1.0) -> list[float]:
    return [1 + r * math.sqrt(2) * math.cos(delta + alphabet.turn() * k / 3) for k in range(3)]


def masses(d2: float, d3: float, kappa: float = 1.0, modes=(1, 1, 1)) -> list[float]:
    """|m_k| of the polynomial, the wheel's values times the joining's mode values"""
    a = [x * j for x, j in zip(_lam(d2), modes)]
    b = [x * j for x, j in zip(_lam(d3), modes)]
    return sorted(abs(x * x + kappa * y ** 3) for x, y in zip(a, b))


def ratios(ms) -> tuple[float, float]:
    return ms[1] / ms[0], ms[2] / ms[1]


def _in(sector: str, ms) -> bool:
    from physics.observer.particles import phase_power as PP
    return ms[0] > 0 and all(lo <= x <= hi for x, (lo, hi) in zip(ratios(ms), PP.window(sector)))


def _own(sector: str) -> float:
    from physics.observer.particles import phase_power as PP
    return PP.square_phase(sector, "own")


def down_masses() -> list[float]:
    """the counted two phases: the square the down switch's side product, the cube none"""
    return masses(_own("down"), 0.0)


def down_hits() -> bool:
    return _in("down", down_masses())


@tick_cache()
def two_phase_solutions(sector: str, modes: tuple = (1, 1, 1)) -> tuple:
    """(delta_2, delta_3) meeting both measured ratios' window middles at r = 1, kappa = 1, from a scan of starts
    (a reading, not a prediction: two phases for two ratios); each pair folded into (-turn/6, turn/6] when the modes
    are equal, else into (-turn/2, turn/2]"""
    from physics.observer.particles import phase_power as PP
    t = [math.log(math.sqrt(lo * hi)) for lo, hi in PP.window(sector)]

    def f(p):
        ms = masses(*p, modes=modes)
        if ms[0] <= 0:
            return [50.0, 50.0]  # number: far off, a stop
        a, b = ratios(ms)
        return [math.log(a) - t[0], math.log(b) - t[1]]
    out = set()
    for a in np.linspace(-alphabet.half_turn(), alphabet.half_turn(), SCAN):
        for b in np.linspace(-alphabet.half_turn(), alphabet.half_turn(), SCAN):
            s = least_squares(f, [a, b], xtol=1e-14, ftol=1e-14)
            if max(abs(x) for x in s.fun) < 1e-9:
                span = alphabet.turn() / 3 if len(set(modes)) == 1 else alphabet.turn()   # a third of a turn renames k
                fold = lambda x: round(((x + span / 2) % span) - span / 2, 4)          # only when the modes are equal
                out.add((fold(s.x[0]), fold(s.x[1])))
    return tuple(sorted(out))


@tick_cache()
def best_two_phase(sector: str) -> tuple[float, float, float, float]:
    """the two phases on a grid that bring the ratios nearest the window middles (log miss), and the ratios there"""
    from physics.observer.particles import phase_power as PP
    t = [math.sqrt(lo * hi) for lo, hi in PP.window(sector)]
    best = None
    for a in np.linspace(-alphabet.half_turn() / 3, alphabet.half_turn() / 3, 241):  # number: a grid
        for b in np.linspace(-alphabet.half_turn(), alphabet.half_turn(), 721):  # number: a grid
            ms = masses(a, b)
            if ms[0] <= 0:
                continue
            x, y = ratios(ms)
            miss = max(abs(math.log(x / t[0])), abs(math.log(y / t[1])))
            if best is None or miss < best[0]:
                best = (miss, float(a), float(b), x, y)
    return best[1:]


def up_two_phase_hits() -> bool:
    return bool(two_phase_solutions("up"))


def up_variants() -> dict[str, list[float]]:
    """the up joining's values on the wheel: the electron's phase or the up's own, the square alone or with the cube
    (the cube's phase the square's)"""
    from physics.observer.particles import compound_masses as CM
    modes = mode_values("up")
    out = {}
    for pname, d in (("the electron's phase", float(CM.side_product())), ("the up's own phase", _own("up"))):
        for cname, k in (("square", 0.0), ("square and cube", 1.0)):
            out[f"{pname}, {cname}"] = masses(d, d, k, modes)
    return out


def up_joining_hits() -> bool:
    return any(_in("up", ms) for ms in up_variants().values())


def report(which: str) -> str:
    from physics.observer.particles import phase_power as PP
    w = lambda s: "m2/m1 {:.1f}-{:.1f}, m3/m2 {:.1f}-{:.1f}".format(*PP.window(s)[0], *PP.window(s)[1])
    if which == "down":
        a, b = ratios(down_masses())
        sols = ", ".join(f"({x:+.4f}, {y:+.4f})" for x, y in two_phase_solutions("down"))
        return (f"square {_own('down'):.4f}, cube 0: {a:.1f}, {b:.1f} against {w('down')}; the pairs that meet the "
                f"window middles (a reading): {sols}")
    if which == "up phases":
        _, _, x, y = best_two_phase("up")
        a, b, _, _ = best_two_phase("up")
        return (f"no pair of phases meets the up window at r = 1 ({len(two_phase_solutions('up'))} found); nearest on a "
                f"grid ({a:+.3f}, {b:+.3f}): {x:.1f}, {y:.1f} against {w('up')}")
    rows = "; ".join(f"{k}: {ratios(v)[0]:.1f}, {ratios(v)[1]:.1f}" for k, v in up_variants().items())
    return f"the up joining's values {mode_values('up')} on the wheel: {rows}; against {w('up')}"

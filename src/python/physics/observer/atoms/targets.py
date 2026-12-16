"""The targets of the electron shells: dimensionless measured numbers, each with its error bar, that the structure must
reach (part 3; data.nist has the measured shells, observer.atoms.on_the_net the atom on the net). Today none is reached: no
target has a prediction, and the tests say so.
"""
from __future__ import annotations

import math
from dataclasses import dataclass
from typing import Callable, Optional, Sequence

import numpy as np

from physics.data.nist import Value, binding, closed_shells, ionization_energies, level, limit
from physics.observer.atoms.on_the_net import net_atom, net_atom_raw


BORROWED_LAWS: tuple[str, ...] = ()





# ---------------------------------------------------------------------------------------------------- 3. the targets

@dataclass
class Target:
    id: str
    name: str
    value: Callable[[], Value]                 # the measured number, dimensionless where possible, with its error bar
    reached_by: str                            # what in the package must produce it
    predict: Optional[Callable[[], float]] = None


def _ratio(a: Value, b: Value) -> Value:
    x = a.x / b.x
    return Value(x, abs(x) * math.hypot(a.s / a.x, b.s / b.x), a.measured and b.measured)


def _split(sp: str, c1: str, J1: str, c2: str, J2: str) -> Value:
    """(level c1 J1 - level c2 J2) over the ground's binding: a splitting in units of the atom's own Rydberg."""
    a, b = level(sp, c1, J1), level(sp, c2, J2)
    return _ratio(Value(a.x - b.x, math.hypot(a.s, b.s), a.measured and b.measured), limit(sp))


def _ie_hydrogen() -> Value:
    return ionization_energies(0)[1][1]


def _expand_levels(levels: Sequence[tuple[float, int]]) -> list[float]:
    return [e for e, c in levels for _ in range(c)]


def _predict_for_potential(potential: str) -> dict[str, float]:
    evs1 = _expand_levels(net_atom_raw(k=14, potential=potential, Z=1))
    ev2 = _expand_levels(net_atom_raw(k=4, potential=potential, Z=2))
    return {
        "A-01": float(-np.mean(evs1[1:5]) / (-evs1[0])),
        "A-02": float(-np.mean(evs1[5:14]) / (-evs1[0])),
        "A-04": float((evs1[1] - np.mean(evs1[2:5])) / (-evs1[0])),
        "A-05": float((-ev2[0]) / (-evs1[0])),
    }


_LEVELS: dict[tuple[int, int], list[tuple[float, int]]] | None = None      # one solve per (k, Z) within one score()


def _entropic_levels(k: int, Z: int) -> list[tuple[float, int]]:
    """net_atom_raw(k, 'entropic', Z). Within one score() the config is fixed, so each (k, Z) is solved once and read by
    every target that needs it (the disk cache is bypassed under a config override, where A-01 alone asked twice)."""
    if _LEVELS is None:
        return net_atom_raw(k=k, potential="entropic", Z=Z)
    if (k, Z) not in _LEVELS:
        _LEVELS[(k, Z)] = net_atom_raw(k=k, potential="entropic", Z=Z)
    return _LEVELS[(k, Z)]


def _predict_A01() -> float:
    return float(-np.mean(_expand_levels(_entropic_levels(14, 1))[1:5]) / (-_entropic_levels(14, 1)[0][0]))


def _predict_A02() -> float:
    evs = _expand_levels(_entropic_levels(14, 1))
    return float(-np.mean(evs[5:14]) / (-evs[0]))


def _predict_A04() -> float:
    evs = _expand_levels(_entropic_levels(14, 1))
    return float((evs[1] - np.mean(evs[2:5])) / (-evs[0]))


def _predict_A05() -> float:
    ev1 = _expand_levels(_entropic_levels(4, 1))
    ev2 = _expand_levels(_entropic_levels(4, 2))
    return float((-ev2[0]) / (-ev1[0]))


TARGETS: list[Target] = [
    Target('A-01', "hydrogen: shell 2 against shell 1, B_2/B_1 (Bohr: 1/4)",
           lambda: _ratio(binding('H I', 2), binding('H I', 1)), "the screen's attraction (the way back)",
           predict=_predict_A01),
    Target('A-02', "hydrogen: shell 3 against shell 1, B_3/B_1 (Bohr: 1/9)",
           lambda: _ratio(binding('H I', 3), binding('H I', 1)), "the screen's attraction (the way back)",
           predict=_predict_A02),
    Target('A-03', "hydrogen: fine structure, (2p 3/2 - 2p 1/2)/B_1 (Dirac: alpha^2/16)",
           lambda: _split('H I', '2p', '3/2', '2p', '1/2'), "alpha from the structure; the odd half D = w - w^-1 (the hand)"),
    Target('A-04', "hydrogen: Lamb shift, (2s 1/2 - 2p 1/2)/B_1",
           lambda: _split('H I', '2s', '1/2', '2p', '1/2'), "the screen's phases felt by a bound walker",
           predict=_predict_A04),
    Target('A-05', "ionized helium against hydrogen, B_1(He+)/B_1(H) (Bohr: Z^2 = 4, with reduced masses)",
           lambda: _ratio(limit('He II'), limit('H I')), "charge 2 on the screen",
           predict=_predict_A05),
    Target('A-06', "deuterium against hydrogen, B_1(D)/B_1(H) (the reduced mass: where the shell meets the nucleus)",
           lambda: _ratio(limit('D I'), limit('H I')), "the nucleus as connected E8s (nucleus.py) seen from the shell"),
    Target('A-07', "hydrogen's ionization energy, eV (the scale)", _ie_hydrogen, "the scale: powers of phi in links"),
]

MEASURED_CLOSURES = (2, 10, 18, 36, 54, 86)      # the noble gases; closed_shells() reads them from the data


def predicted_closures() -> list[int]:
    """The atomic numbers at which the structure closes a shell. Open."""
    raise NotImplementedError('A-08: the shells 2, 8, 8, 18, 18, 32 (closures 2, 10, 18, 36, 54, 86) from the screen')


def score(potential: str | None = None) -> list[tuple[str, str, float, float, float | None, float | None]]:
    """One row a target: (id, name, measured, sigma, predicted or None, pull or None)."""
    global _LEVELS
    out: list[tuple[str, str, float, float, float | None, float | None]] = []
    cached = _predict_for_potential(potential) if potential is not None else None
    outer, _LEVELS = _LEVELS, ({} if _LEVELS is None else _LEVELS)
    try:
        for t in TARGETS:
            v = t.value()
            try:
                if cached is not None:
                    p = cached.get(t.id)
                else:
                    p = t.predict() if t.predict else None
            except NotImplementedError:
                p = None
            out.append((t.id, t.name, v.x, v.s, p, None if p is None else v.pull(p)))
    finally:
        _LEVELS = outer
    return out


if __name__ == '__main__':
    for row in score():
        i, nm, x, s, p, pl = row
        print(f"{i}  {x:.12g} +- {s:.2g}   {'open' if p is None else f'{p:.9g} ({pl:+.1f} sigma)'}   {nm}")
    print('closures in the data:', closed_shells())
    print('net atom, L = 64, a_B = 4:', [(round(e, 4), c) for e, c in net_atom()])

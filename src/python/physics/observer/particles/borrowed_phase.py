"""Where a fused pair's phase comes from, and which join brings the up quarks' to the down (run 2903).

A pair (l, r) that a Higgs root s joins has r = l + s, and its body is l + r, phase delta = m^2/(4 E^2) (ONE-637). s is
neutral, so l and r carry one electric charge q; Y + T3 = 2 q and T3 = +-1/2 fix the charges, <l, r> = 1 fixes the length:
one phase for each charge and colour, whichever neutral Higgs joins. The up's Higgs is a weak doublet: its charged half
joins the left-handed down with the right-handed up, T3 -> -T3, and E and p^2 do not see that sign. Put in: nothing.
"""
from __future__ import annotations

import cmath
import math
from fractions import Fraction

import numpy as np

from physics.math import alphabet
from physics.observer.particles.mass_choices import mass_cache

PUT_IN: tuple[str, ...] = ()
BORROWED_LAWS: tuple[str, ...] = ()
TOL = 1e-8


def _root(r) -> tuple[int, ...]:
    return tuple(int(x) for x in r)


@mass_cache()
def _roots() -> frozenset:
    from physics.math import e8
    return frozenset(_root(r) for r in e8.ROOTS)


def _all(name: str) -> list[tuple[int, ...]]:
    """every root of the name and charge, the three generations and beyond"""
    from physics.math import e8
    from physics.modem import kind as P
    from physics.observer import dictionary as D
    from physics.observer.particles import lifted_wheel as LW
    base, q = name.split("_")[0], Fraction(LW.CHARGE[name])
    return [_root(r) for r in e8.ROOTS if D.name(P.particle(r)) == base and P.particle(r).charge == q]


def _phase(v) -> Fraction:
    from physics.observer.particles import one_formula as F
    E, p = F.energy(v), F.momentum(v)
    return Fraction(E * E - p * p, 4 * E * E)


def _add(a, b, k: int = 1) -> tuple[int, ...]:
    return tuple(x + k * y for x, y in zip(a, b))


def higgs_roots(join: str) -> list[tuple[int, ...]]:
    from physics.math import e8
    from physics.observer.particles import second_join as S
    return [_root(e8.ROOTS[i]) for i in np.flatnonzero(np.abs(S.join(join)) > TOL)]


def phases_through(join: str, name: str) -> set[Fraction]:
    """the phases of the pairs the join fuses for the name's roots"""
    return {_phase(_add(l, _add(l, s))) for l in _all(name) for s in higgs_roots(join) if _add(l, s) in _roots()}


def up_pairs(left: str) -> set[Fraction]:
    """a generation's left root with its right-handed ups, where E8 joins them by the sum (ONE-624)"""
    from physics.observer.particles import lifted_wheel as LW
    return {_phase(_add(l, r)) for ls, rs in zip(LW.generation_roots(left), LW.generation_roots("u"))
            for l in ls for r in rs if _add(l, r) in _roots()}


def neutrino_pairs() -> set[Fraction]:
    """the left-handed charged leptons with every neutral singlet root, joined by the sum or by the difference"""
    from physics.math import e8
    from physics.modem import kind as P
    singlets = [_root(r) for r in e8.ROOTS
                if P.particle(r).Y == 0 and P.particle(r).T3 == 0 and not any(P.particle(r).colour)]
    return {_phase(_add(l, r)) for l in _all("L") for r in singlets if _add(l, r) in _roots() or _add(l, r, -1) in _roots()}


@mass_cache()
def _landings() -> tuple[np.ndarray, np.ndarray]:
    """E_h and S on the down's three modes of one colour, each at unit strength where it is not nought"""
    from physics.observer.particles import mode_apart as M
    from physics.observer.particles import second_join as S
    V = M._modes(next(iter(M._by_colour("Q_down").values())))
    out = []
    for j in ("higgs", "second"):
        A = S._ad_of(S.join(j)) @ V
        out.append(A / np.linalg.norm(A, axis=0).max())
    return out[0], out[1]


def down_ratios(b: float) -> tuple[float, float]:
    """(m_2/m_1, m_3/m_2) of (E_h + b S)(1 + c P + conj(c) P^-1) at the down's own phase"""
    from physics.math import alphabet
    from physics.observer.particles import one_formula as F
    d = float(F.body_phase("down"))
    lam = np.array([1 + 2 * (cmath.exp(alphabet.i() * d) / math.sqrt(2) * cmath.exp(alphabet.i() * alphabet.turn() * k / 3)).real
                    for k in range(3)])
    A, B = _landings()
    m = np.sort(np.linalg.svd((A + b * B) * lam, compute_uv=False)[:3] ** 2)
    return float(m[1] / m[0]), float(m[2] / m[1])


def report() -> str:
    show = lambda s: ", ".join(f"{x} = {float(x):.4f}" for x in sorted(s))
    return (f"the pair the second Higgs fuses for the down has {show(phases_through('second', 'Q_down'))}, its own Higgs' "
            f"{show(phases_through('higgs', 'Q_down'))}; 2/9 needed; the left-handed down has {show(up_pairs('Q_down'))} "
            f"with the right-handed up")

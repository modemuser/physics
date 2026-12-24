"""The neutrinos under the Higgs's mirrors (run 2914).

A mirror reverses the root it stands in and no other. The Higgs's four roots are neutral, so no charged state is ever
turned into its antiparticle. The three of the up quarks stand in the three generations' neutrino roots: mirror g turns
neutrino g into its antineutrino, a step of two Higgs roots, and takes the other two neutrinos to their partners, the
roots without charge of the generations' triangle. So one rule serves every state of matter,

    m^2 = sum over the Higgs's mirrors S of |C S C x|^2 onto what is the state's own: its other half, its antiparticle,

and the neutrinos need no term by themselves. The partners are reversed by the triangle's mirrors alone, so the N of
ONE-645, a partner's mass from its charges, is not in it, and nothing here makes a partner heavy. Put in beyond
higgs_mirror: a neutrino's antiparticle counts as its own, once. (On a root it reverses a mirror makes 0^2 and 2^2
quarter turns on the two mixtures, two in the mean; on every other root the two counts agree.)
"""
from __future__ import annotations

from fractions import Fraction

import numpy as np

from physics.math import alphabet
from physics.observer.particles.mass_choices import mass_cache

PUT_IN: tuple[str, ...] = ("a reversal counts as one step onto the state's own",)
BORROWED_LAWS: tuple[str, ...] = ()


def _opp(r) -> tuple[int, ...]:
    return tuple(-x for x in r)


def _reflect(r, h) -> tuple[int, ...]:
    from physics.observer.particles import higgs_mirror as HM
    from physics.observer.particles import lifted_wheel as LW
    return HM._root(LW._reflect(r, h))


def _mirrors(which: str = "all") -> tuple[tuple[int, ...], ...]:
    from physics.observer.particles import higgs_mirror as HM
    return HM.mirrors(which)


def _all_roots() -> frozenset:
    from physics.observer.particles import borrowed_phase as B
    return B._roots()


def _reversed_by(mirrors) -> frozenset:
    return frozenset(r for r in _all_roots() for h in mirrors if _reflect(r, h) == _opp(r))


def reversed_by_the_higgs() -> frozenset:
    return _reversed_by(_mirrors())


def higgs_roots_and_opposites() -> frozenset:
    return frozenset(_mirrors()) | frozenset(map(_opp, _mirrors()))


def charges_of(roots) -> set[Fraction]:
    from physics.modem import kind as P
    return {P.particle(r).charge for r in roots}


@mass_cache()
def neutrinos() -> tuple[tuple[int, ...], ...]:
    """the neutral member of L, one root a generation"""
    from physics.modem import kind as P
    from physics.observer.particles import borrowed_phase as B
    from physics.observer.particles import higgs_mirror as HM
    (w,) = [r for r in _all_roots() for p in (P.particle(r),) if p.Y == 0 and p.T3 == 1 and not any(p.colour)]
    return tuple(B._add(l, w) for l in HM._generations("leptons")[0])


def steps_of_reversal() -> list[tuple[Fraction, Fraction, Fraction]]:
    """|change of charge|, of T3 and of Y when the up mirror in a neutrino's own root turns it round, that change being
    two of the mirror's roots"""
    from physics.modem import kind as P
    out = []
    for n in neutrinos():
        (h,) = [h for h in _mirrors("up") if _reflect(n, h) == _opp(n)]
        assert tuple(abs(a - b) for a, b in zip(n, _opp(n))) == tuple(2 * abs(x) for x in h)
        a, b = P.particle(n), P.particle(_opp(n))
        out.append((abs(a.charge - b.charge), abs(a.T3 - b.T3), abs(a.Y - b.Y)))
    return out


def partners() -> frozenset:
    """where the up mirrors take the neutrinos, their antineutrinos aside, with the opposites"""
    to = {_reflect(n, h) for n in neutrinos() for h in _mirrors("up")} - {_opp(n) for n in neutrinos()}
    return frozenset(to) | frozenset(map(_opp, to))


def _triangle() -> frozenset:
    from physics.observer.particles import neutral_triangle as NT
    return NT.triangle_roots()


def reversed_by_the_triangle() -> frozenset:
    return _reversed_by(_triangle())


def closed_set() -> tuple[int, int]:
    """(how many roots, how many dimensions they span) of neutrinos, antineutrinos and partners, which the up mirrors
    and the triangle's keep as a set"""
    s = frozenset(neutrinos()) | frozenset(map(_opp, neutrinos())) | partners()
    assert all(_reflect(r, h) in s for r in s for h in (*_mirrors("up"), *_triangle()))
    return len(s), int(np.linalg.matrix_rank(np.array(sorted(s))))


def ways() -> tuple[tuple[int, int], ...]:
    """for each neutrino: how many of the four mirrors take it to a partner, how many to its antiparticle"""
    return tuple((sum(_reflect(n, h) in partners() for h in _mirrors()), sum(_reflect(n, h) == _opp(n) for h in _mirrors()))
                 for n in neutrinos())


def _columns(roots) -> np.ndarray:
    from physics.math import counts
    from physics.observer.particles import lifted_wheel as LW
    return np.eye(counts.DIMENSION)[:, [LW._idx(r) for r in roots]]


def _table(V: np.ndarray, own: np.ndarray, delta: float) -> np.ndarray:
    from physics.observer.particles import higgs_mirror as HM
    from physics.observer.particles import there_and_back as TB
    C = TB.generations(delta)
    ways_ = [own.T @ (C @ (HM._lift(h) @ (C @ V))) for h in _mirrors()]
    return sum(m.conj().T @ m for m in ways_)


@mass_cache()
def masses_squared(delta: float, opposite: bool = False) -> tuple[float, ...]:
    """m^2 of the three neutrinos, or of the antineutrinos, at A = 1"""
    n = [_opp(r) for r in neutrinos()] if opposite else list(neutrinos())
    own = [_opp(r) for r in n] + sorted(partners())
    return tuple(np.sort(np.linalg.eigvalsh(_table(_columns(n), _columns(own), delta))))


def own_antiparticle_part(sector: str) -> float:
    """the share of m^2 a charged sector's left half has from its own antiparticle"""
    from physics.observer.particles import higgs_mirror as HM
    V = HM._generations(sector)[0]
    return float(np.abs(_table(_columns(V), _columns([_opp(r) for r in V]), 0.2)).max())     # number: any angle


def _own_mirror(n) -> tuple[int, ...]:
    (h,) = [h for h in _mirrors() if _reflect(n, h) == _opp(n)]
    return h


def reversal_counts() -> tuple[int, int]:
    """(the step onto the antiparticle squared, the mean quarter turns squared) of a neutrino under its own mirror"""
    from physics.observer.particles import higgs_mirror as HM
    got = set()
    for n in neutrinos():
        h, x, y = _own_mirror(n), _columns([n]), _columns([_opp(n)])
        got.add((round(float(((y.T @ HM._lift(h) @ x) ** 2).item())), round(float((x.T @ HM._count(h) @ x).item()))))
    (one,) = got
    return one


def quarter_turns_of_the_mixtures() -> tuple[int, int]:
    """quarter turns of the two mixtures of neutrino and antineutrino under the neutrino's own mirror"""
    from physics.observer.particles import higgs_mirror as HM
    got = set()
    for n in neutrinos():
        V = _columns([n, _opp(n)])
        got.add(tuple(round(float(np.sqrt(abs(x)))) for x in np.linalg.eigvalsh(V.T @ HM._count(_own_mirror(n)) @ V)))
    (one,) = got
    return one


def partner_ways() -> tuple[tuple[int, int], ...]:
    """for each partner: how many of the four mirrors take it to a neutrino or antineutrino, how many to its opposite"""
    light = set(neutrinos()) | set(map(_opp, neutrinos()))
    return tuple((sum(_reflect(p, h) in light for h in _mirrors()), sum(_reflect(p, h) == _opp(p) for h in _mirrors()))
                 for p in sorted(partners()))


def _heaviest_and_electron() -> tuple[float, float]:
    """m^2 at one A: the heaviest neutrino at the angle that makes it lightest, and the electron"""
    from physics.observer.particles import half_mirror as H
    from physics.observer.particles import one_formula as F
    angles = np.linspace(0, alphabet.turn(), 121)                                 # number: a grid over the full turn
    return min(H.neutrinos_squared(float(d))[-1] for d in angles), F.masses("leptons")[0] ** 2


def lighter_than_the_electron() -> bool:
    heaviest, electron = _heaviest_and_electron()
    return heaviest < electron


def report_light() -> str:
    heaviest, electron = _heaviest_and_electron()
    return f"at one A the heaviest neutrino has m^2 at least {heaviest:.3g} at any angle, the electron {electron:.3g}"

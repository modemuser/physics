"""Every mirror at once (run 2915).

E8 has one mirror for each root and its opposite. A mirror in a root with charge moves the photon, one in a root with
colour moves gluons; so the mirrors that may act stand in the roots without charge and without colour. These are a D5,
five of E8's eight dimensions; the three left are charge's and colour's. The central equation has seven of them, the
Higgs's four and the three of the generations' triangle, which are closed under one another (an A3 and an A1).

With all twenty acting the masses of the charged matter are the central equation's: only the Higgs's four take a charged
state to its own other half, so which roots the Higgs stands in need not be put in. What the twenty leave is the D5's
commutant, an SU(4): the gluons, the photon and six coloured carriers of charge 4/3. No mirror can move those six and
spare the photon; the one motion left that spares photon and gluons is a turn about the photon's own direction, by the
charge. Put in: every mirror that spares photon and gluons acts, and the counts add.
"""
from __future__ import annotations

import collections
import functools
from fractions import Fraction

import numpy as np

PUT_IN: tuple[str, ...] = ("every mirror that spares photon and gluons acts, and the counts add",)
BORROWED_LAWS: tuple[str, ...] = ()
TOL = 1e-8
Vec = tuple[int, ...]


def _opp(r: Vec) -> Vec:
    return tuple(-x for x in r)


def _roots() -> list[Vec]:
    from physics.math import e8
    return [tuple(int(x) for x in r) for r in e8.ROOTS]


def _half(roots) -> tuple[Vec, ...]:
    """one root of each pair of opposites"""
    return tuple(sorted(r for r in roots if r > _opp(r)))


def _particle(r: Vec):
    from physics.modem import kind as P
    return P.particle(r)


def _reflect(r: Vec, h: Vec) -> Vec:
    from physics.observer.particles import higgs_mirror as HM
    from physics.observer.particles import lifted_wheel as LW
    return HM._root(LW._reflect(r, h))


@functools.lru_cache(maxsize=None)
def every() -> tuple[Vec, ...]:
    return _half(_roots())


@functools.lru_cache(maxsize=None)
def allowed() -> tuple[Vec, ...]:
    """the mirrors that leave the photon and every gluon"""
    from physics.observer.particles import massless as ML
    gluons = ML._named("gluon")
    return tuple(h for h in every() if _particle(h).charge == 0 and all(_reflect(g, h) == g for g in gluons))


@functools.lru_cache(maxsize=None)
def in_the_equation() -> tuple[Vec, ...]:
    from physics.observer.particles import higgs_mirror as HM
    from physics.observer.particles import neutral_triangle as NT
    both = {HM._root(h) for h in (*HM.mirrors("all"), *NT.triangle_roots())}
    return _half(both | set(map(_opp, both)))


def shape(mirrors) -> tuple[int, int]:
    """(roots, dimensions they span)"""
    return 2 * len(mirrors), int(np.linalg.matrix_rank(np.array(mirrors)))


def closed(mirrors) -> bool:
    s = set(mirrors) | set(map(_opp, mirrors))
    return all(_reflect(r, h) in s for r in s for h in mirrors)


def is_d5() -> bool:
    """closed, in one piece, forty roots in five dimensions: D5 is the only simply laced system with these"""
    s = set(allowed()) | set(map(_opp, allowed()))
    piece, new = set(), {allowed()[0]}
    while new:
        piece |= new
        new = {r for r in s for p in new if _reflect(r, p) != r} - piece
    return closed(allowed()) and piece == s and shape(allowed()) == (40, 5)                 # number: D5's


@functools.lru_cache(maxsize=None)
def _gram(mirrors: tuple[Vec, ...]) -> np.ndarray:
    """sum over the mirrors of (S - 1)^T (S - 1): nought exactly on what none of them moves"""
    from physics.observer.particles import higgs_mirror as HM
    out = 0.0
    for h in mirrors:
        d = HM._lift(h) - np.eye(len(HM._lift(h)))
        out = out + d.T @ d
    return out


def unmoved(mirrors) -> int:
    return int(np.sum(np.linalg.eigvalsh(_gram(tuple(mirrors))) < TOL))


def unmoved_roots(mirrors=None) -> dict[tuple[bool, Fraction], int]:
    """(not a gluon, size of the charge) -> how many roots none of the mirrors moves"""
    from physics.observer.particles import massless as ML
    ms, gluons = mirrors or allowed(), {tuple(g) for g in ML._named("gluon")}
    kept = [r for r in _roots() if all(_reflect(r, h) == r for h in ms)]
    return dict(collections.Counter((r not in gluons, abs(Fraction(_particle(r).charge))) for r in kept))


def carriers_squared() -> dict[str, Fraction]:
    """quarter turns squared of each carrier, added over the allowed mirrors"""
    from physics.observer.particles import higgs_mirror as HM
    each = [HM.carriers_squared(h) for h in allowed()]
    return {n: sum((c[n] for c in each), Fraction(0)) for n in each[0]}


def counts() -> dict[str, set[int]]:
    """how many of the allowed mirrors move a state, over both halves, all generations and colours"""
    from physics.observer.particles import lifted_wheel as LW
    from physics.observer.particles import massless as ML
    halves = {"electron": LW.SECTORS["leptons"], "down": LW.SECTORS["down"], "up": LW.SECTORS["up"]}
    roots = {k: [r for n in v for g in LW.generation_roots(n) for r in g] for k, v in halves.items()}
    roots["W"] = ML._named("W")
    return {k: {sum(_reflect(tuple(r), h) != tuple(r) for h in allowed()) for r in v} for k, v in roots.items()}


def matter_error(sector: str, delta: float) -> float:
    """m^2 on the left half's three modes, all allowed mirrors against the Higgs's four"""
    from physics.observer.particles import higgs_mirror as HM
    from physics.observer.particles import mode_apart as M
    from physics.observer.particles import there_and_back as TB
    V, R = (M._modes(rs) for rs in HM._generations(sector))
    C = TB.generations(delta)
    ways = [TB._onto(R, C @ (HM._lift(h) @ (C @ V))) for h in allowed()]
    return float(np.abs(sum(m.conj().T @ m for m in ways) - HM.table(sector, delta)).max())


def joining_own_halves() -> set[Vec]:
    """the allowed mirrors that take some charged state's left half to its own right half"""
    from physics.observer.particles import higgs_mirror as HM
    from physics.observer.particles import lifted_wheel as LW
    pairs = [HM._generations(s) for s in LW.SECTORS]
    return {h for h in allowed() for V, R in pairs for v in V if _reflect(v, h) in set(R)}


def the_higgs_mirrors() -> set[Vec]:
    from physics.observer.particles import higgs_mirror as HM
    return set(_half({x for h in HM.mirrors("all") for x in (tuple(h), _opp(h))}))


def neutral_counts() -> dict[str, set[tuple[int, int]]]:
    """(how many allowed mirrors move it, how many reverse it) of the neutrinos and of their partners"""
    from physics.observer.particles import neutrino_mirror as N
    return {k: {(sum(_reflect(r, h) != r for h in allowed()), sum(_reflect(r, h) == _opp(r) for h in allowed()))
                for r in rs} for k, rs in (("neutrino", N.neutrinos()), ("partner", N.partners()))}


def commuting_with_photon_and_gluons() -> int:
    """the roots without charge and colour, and the still directions across the gluons"""
    from physics.math import counts as C
    from physics.observer.particles import massless as ML
    return 2 * len(allowed()) + C.RANK - int(np.linalg.matrix_rank(np.array(ML._named("gluon"))))


def report() -> str:
    left = {k[1]: n for k, n in unmoved_roots().items() if k[0]}
    return (f"unmoved: {unmoved(in_the_equation())} by the equation's {len(in_the_equation())} mirrors, "
            f"{unmoved(allowed())} by all {len(allowed())} allowed; besides photon and gluons "
            + ", ".join(f"{n} of charge +-{q}" for q, n in left.items()))

"""Only turns act (run 2921).

E8's bracket has whole numbers only. Without an i its 248 directions are of two kinds: a turn, k = E_h + E_-h, whose
square is negative (tr k^2 < 0), or a stretch, E_h - E_-h and the still directions (tr > 0). The turns are 120, one for
each of E8's mirrors, and close, so(16); the stretches are 128. So the equation need not name its mirrors: of all sums of
turns, those that commute with the charge and the gluons are twenty dimensions, and they are the twenty mirrors'. D5's
other twenty-five directions are stretches, and with the charge's own they make the twenty-six that would spoil
m_W^2/m_Z^2 = 5/8.

The whole turn by the charge, T, is colour's centre: a charge is, up to whole numbers, colour's threefold count. It is
the order of two colour turns, S taking the three colours round and C giving each its own third,

    S C S^-1 C^-1 = T.

T has an i and is none of the 120. It is not made as the generations' delta is (shift_order): there the shifts are
shares, so the turn is a fraction in radians, and no fraction but nought is a third of a full turn, pi being no
fraction. It is made by the second loop on E9, whose axis is C (second_screw.py, run 2923).

A mirror's strength over all ring places is counted on the ring of five: a left lepton or a right down quark sits on a
pair of places, the others on one, and a pair joins the places outside it.
"""
from __future__ import annotations

import functools
import math
from fractions import Fraction

import numpy as np

PUT_IN: tuple[str, ...] = ()
BORROWED_LAWS: tuple[str, ...] = ()
Vec = tuple[int, ...]
TOL = 1e-8


# ------------------------------------------------------------------------------------------------ turns and stretches

@functools.lru_cache(maxsize=None)
def _pairs() -> tuple[tuple[np.ndarray, np.ndarray], ...]:
    """(ad E_h, ad E_-h) for each of the 120 mirrors"""
    from physics.observer.particles import all_mirrors as AM
    from physics.observer.particles import fewer_put_ins as FP
    return tuple((FP._ad(h), FP._ad(FP._opp(h))) for h in AM.every())


def whole_numbers() -> bool:
    return all(np.array_equal(x, np.round(x)) for pair in _pairs() for x in pair)


@functools.lru_cache(maxsize=None)
def _turns() -> np.ndarray:
    return np.array([a + b for a, b in _pairs()])


def _still() -> np.ndarray:
    """the eight still directions, H_i for the simple roots, as columns"""
    from physics.math import counts
    from physics.math import e8
    from physics.observer.particles import lifted_wheel as LW
    left = sorted(set(range(counts.DIMENSION)) - {LW._idx(r) for r in e8.ROOTS})
    return np.eye(counts.DIMENSION)[:, left]


def _still_form() -> np.ndarray:
    from physics.math import counts
    from physics.observer.particles import shift_order as SO
    G = np.zeros((counts.RANK,) * 2)
    for (i, j), g in SO._gram().items():
        G[i, j] = g
    return G


def turns_and_stretches() -> tuple[int, int]:
    """by the sign of the trace of the square; the still directions by E8's own form on them"""
    square = [float(np.sum(k * k.T)) for a, b in _pairs() for k in (a + b, a - b)]
    square += list(np.linalg.eigvalsh(_still_form()))
    return sum(bool(x < -TOL) for x in square), sum(bool(x > TOL) for x in square)


def turns_close(trials: int = 6) -> bool:
    """the bracket of two random sums of turns is a sum of turns"""
    K, rng = _turns(), np.random.default_rng(0)
    flat, worst = K.reshape(len(K), -1), 0.0
    form = flat @ flat.T
    for _ in range(trials):
        a, b = (np.tensordot(rng.normal(size=len(K)), K, 1) for _ in range(2))
        c = (a @ b - b @ a).ravel()
        worst = max(worst, float(np.abs(c - np.linalg.solve(form, flat @ c) @ flat).max() / np.abs(c).max()))
    return worst < TOL


# ------------------------------------------------------------------------------------------------ what is spared

@functools.lru_cache(maxsize=None)
def _photon_and_gluons() -> np.ndarray:
    """the charge's still direction and the gluons' roots, as columns of the 248"""
    from physics.math import counts
    from physics.observer.particles import all_mirrors as AM
    from physics.observer.particles import massless as ML
    from physics.observer.particles import neutrino_mirror as N
    unit = np.eye(counts.RANK, dtype=int)
    charge = [float(AM._particle(tuple(int(x) for x in u)).charge) for u in unit]
    photon = _still() @ np.linalg.solve(_still_form(), charge)
    return np.column_stack([photon, N._columns([tuple(int(x) for x in r) for r in ML._named("gluon")])])


def _sparing(directions: np.ndarray) -> np.ndarray:
    """the sums of the given directions (tables on the 248) that take photon and gluons to nought, as rows"""
    moved = np.array([(k @ _photon_and_gluons()).ravel() for k in directions])
    u, size, _ = np.linalg.svd(moved, full_matrices=True)
    return u[:, int((size > TOL).sum()):].T


@functools.lru_cache(maxsize=None)
def _sparing_turns() -> np.ndarray:
    return _sparing(_turns())


def sparing_turns() -> int:
    return len(_sparing_turns())


def sparing_turns_are_the_mirrors() -> bool:
    """the space found is the one the twenty mirrors' turns span"""
    from physics.observer.particles import all_mirrors as AM
    named = np.array([float(h in set(AM.allowed())) for h in AM.every()])
    x = _sparing_turns()
    return bool(np.abs(x.T @ x - np.diag(named)).max() < TOL)


def sparing_stretches() -> int:
    from physics.math import counts
    from physics.math import e8
    from physics.observer.particles import lifted_wheel as LW
    tables = [a - b for a, b in _pairs()]
    G = _still_form()
    for i in range(counts.RANK):
        d = np.zeros(counts.DIMENSION)
        for r in e8.ROOTS:
            d[LW._idx(r)] = float(np.dot(G[i], [int(x) for x in r]))
        tables.append(np.diag(d))
    return len(_sparing(np.array(tables)))


def w_to_z_of_the_sparing_turns() -> Fraction:
    """from the space of sparing turns alone: minus the sum of the squares of any even basis of it"""
    from physics.observer.particles import lifted_wheel as LW
    from physics.observer.particles import massless as ML
    basis = np.tensordot(_sparing_turns(), _turns(), 1)
    c = -sum(k @ k for k in basis)
    i = LW._idx(tuple(int(x) for x in next(iter(ML._named("W")))))
    return Fraction(float(c[i, i] / np.linalg.eigvals(c).real.max())).limit_denominator(100)      # number: small ones


# ------------------------------------------------------------------------------------------------ colour's centre

def _colour_pair() -> tuple[Vec, Vec]:
    """two gluon roots a third of a turn apart, colour's simple roots"""
    from physics.observer.particles import massless as ML
    from physics.observer.particles import shift_order as SO
    g = sorted(tuple(int(x) for x in r) for r in ML._named("gluon"))
    return next((a, b) for a in g for b in g if SO._inner(a, b) == -1)


def _still_turn(v, whole: int = 1) -> np.ndarray:
    """the turn of every root by its product with v, over whole, in whole turns, as a diagonal"""
    from physics.math import alphabet
    from physics.math import counts
    from physics.math import e8
    from physics.observer.particles import lifted_wheel as LW
    from physics.observer.particles import shift_order as SO
    out = np.ones(counts.DIMENSION, dtype=complex)
    for r in e8.ROOTS:
        part = float(SO._inner(tuple(int(x) for x in r), v) / whole)
        out[LW._idx(r)] = np.exp(alphabet.i() * alphabet.turn() * part)
    return out


def _by_the_charge() -> np.ndarray:
    from physics.observer.particles import charge_turn as CT
    return CT._diagonal(CT.ONE_TURN, CT._phase)


def order_of_two_colour_turns_error() -> float:
    """S C S^-1 C^-1 against T, and the other way round against T^-1; S is two colour mirrors, C the thirds"""
    from physics.observer.particles import higgs_mirror as HM
    a, b = _colour_pair()
    S, C = HM._lift(a) @ HM._lift(b), _still_turn(tuple(x + y for x, y in zip(a, b)), whole=3)   # number: colours
    order = (S * C) @ np.linalg.inv(S) / C
    T = _by_the_charge()
    one, other = (float(np.abs(order - np.diag(t)).max()) for t in (T, T.conj()))
    back = (np.linalg.inv(S) * C) @ S / C
    return max(min(one, other), float(np.abs(back - np.diag(T.conj() if one < other else T)).max()))


def spares_photon_and_gluons() -> bool:
    X = _photon_and_gluons()
    return bool(np.abs(_by_the_charge()[:, None] * X - X).max() < TOL)


def keeps_whole_numbers() -> bool:
    return bool(np.abs(_by_the_charge().imag).max() < TOL)


def charge_is_colours_count() -> bool:
    """charge up to whole numbers and colour's count up to three fix each other: none, a third, two thirds"""
    from physics.observer.particles import all_mirrors as AM
    pairs = set()
    for r in AM._roots():
        p = AM._particle(r)
        pairs.add((Fraction(p.charge) % 1, sum(int(x) for x in p.colour) % 3))                   # number: colours
    return len(pairs) == 3 and (Fraction(0), 0) in pairs                                         # number: colours


# ------------------------------------------------------------------------------------------------ the ring of five


@functools.lru_cache(maxsize=None)
def _joins(sector: str, half: int) -> dict[Vec, frozenset]:
    """for each root of one colour of a half, at every ring place, the roots of the other half the mirrors join it to"""
    from physics.observer.particles import all_mirrors as AM
    from physics.observer.particles import fewer_put_ins as FP
    first = FP._halves(sector)[half][0]
    p = AM._particle(first)
    like = [r for r in FP._matter() for q in (AM._particle(r),)
            if (q.charge, q.colour, q.hand, q.Y, q.T3) == (p.charge, p.colour, p.hand, p.Y, p.T3)]
    return {r: frozenset(FP._joined(r, FP._matter())) for r in like}


def on_the_ring() -> dict[str, tuple[str, str]]:
    """a pair of places (ten of them) or a place (five), for the left and the right half; checked: no two
    pairs have the same three partners, no two places the same four or six"""
    kinds = {10: "pair", 5: "place"}                                        # number: pairs of five places, places
    out = {}
    for s in ("leptons", "down", "up"):
        kind = tuple(kinds[len(_joins(s, h))] for h in (0, 1))
        for h in (0, 1):
            assert len(set(_joins(s, h).values())) == len(_joins(s, h))
        out[s] = kind
    return out


def strengths_from_the_ring() -> dict[str, tuple[int, int]]:
    places = 5                                                              # number: the ring's places
    count = {("pair", "place"): places - 2, ("place", "pair"): math.comb(places - 1, 2), ("place", "place"): places - 1}
    return {s: (count[a, b], count[b, a]) for s, (a, b) in on_the_ring().items()}


def strengths() -> dict[str, tuple[int, int]]:
    from physics.observer.particles import fewer_put_ins as FP
    return {s: (FP.strength(s, 0, "five"), FP.strength(s, 1, "five")) for s in ("leptons", "down", "up")}


def joins() -> dict[str, int]:
    """all joins between the two halves of one colour, the same counted from either"""
    out = {}
    for s in ("leptons", "down", "up"):
        a, b = (sum(map(len, _joins(s, h).values())) for h in (0, 1))
        assert a == b
        out[s] = a
    return out

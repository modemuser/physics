"""The generations, defined by joining (run 2879).

A left root a and a right root b join when b - a is a root with no colour (the colourless doublet roots between the
hands, ONE-607: 16 + 10 -> 16). The names keep their places on the ring of five: Q, u, e on one place, L, d on a pair.
A left electron L(p) joins exactly the right electrons e(k) with k outside p. A generation is a place g whose left
electron joins e(g) and no other generation's right electron; then the generation places are a set G with L_g = L(G
minus {g}), a pair, so at most three places, and at three the left electron is unique. The set-aside is the remaining
pair: the dictionary's place k0 (numbers.ring_place_set_aside, the one setting) and the place before it in the tick's
order (k0 + 4), as observer.particles.mixing and modem.translation.trinification already set aside {0, 4}.

Not chosen by the structure: which three of the ring's places (ten triples; the five of three neighbours in the tick's
order, all alike under the tick, are taken). Put in: nothing beyond ring_place_set_aside.
"""
from __future__ import annotations

from functools import lru_cache
from itertools import combinations

PUT_IN: tuple[str, ...] = ()
BORROWED_LAWS: tuple[str, ...] = ()

Root = tuple[int, ...]
PLACES = range(5)
# the left and right name of each joining (right, left): its charge
_CHARGE = {("e", "L"): -1, ("d", "Q"): "-1/3", ("u", "Q"): "2/3"}


def _t(r) -> Root:
    return tuple(int(x) for x in r)


@lru_cache(maxsize=None)
def _by_name() -> dict:
    from physics.math import kind as P
    from physics.observer import dictionary as D
    out: dict = {}
    for p in P.all_particles():
        out.setdefault((D.name(p), str(p.charge)), []).append(p)
    return out


@lru_cache(maxsize=None)
def _roots() -> frozenset:
    from physics.math.e8 import ROOTS
    return frozenset(_t(r) for r in ROOTS)


def _colourless_root(d: Root) -> bool:
    from physics.math import kind as P
    return d in _roots() and not any(P.particle(d).colour)


def joins(a, b) -> bool:
    return _colourless_root(tuple(y - x for x, y in zip(a, b)))


def _members(name: str, charge) -> list:
    return _by_name()[(name, str(charge))]


def _right_electron(k: int) -> Root:
    (p,) = [p for p in _members("e", -1) if p.places == (k,)]
    return p.root


def _left_electrons() -> list:
    return _members("L", -1)


def left_electrons_joining_only_their_own(G) -> dict:
    """for each g in G, the left electrons that join e(g) and no e(h), h in G other than g"""
    out = {}
    for g in G:
        out[g] = [a.places for a in _left_electrons()
                  if joins(a.root, _right_electron(g)) and not any(joins(a.root, _right_electron(h)) for h in G if h != g)]
    return out


def _all_have_one(G) -> bool:
    return all(v for v in left_electrons_joining_only_their_own(G).values())


def most_places_joining_only_their_own() -> int:
    return max(n for n in range(1, 6) for G in combinations(PLACES, n) if _all_have_one(G))


def three_place_sets() -> list:
    return [G for G in combinations(PLACES, 3) if _all_have_one(G)]


def places() -> tuple[int, ...]:
    from physics.observer.dictionary import numbers as N
    k0 = N.ring_place_set_aside()
    return tuple((k0 + i) % 5 for i in (1, 2, 3))


def set_aside() -> frozenset:
    return frozenset(PLACES) - frozenset(places())


def pair_of(g: int) -> tuple[int, int]:
    return tuple(sorted(set(places()) - {g}))


def member(name: str, charge, g: int) -> list:
    """generation g's roots of a name: one place (Q, u, e) or the pair of the other two generations (L, d)"""
    ms = _members(name, charge)
    one = [p for p in ms if p.places == (g,)]
    return one if one else [p for p in ms if p.places == pair_of(g)]


def joining_matrix(right: str, left: str) -> tuple:
    """1 where a left root of generation i joins a right root of generation j (any colours), the generations in order"""
    c = _CHARGE[(right, left)]
    G = places()
    return tuple(tuple(int(any(joins(a.root, b.root) for a in member(left, c, i) for b in member(right, c, j)))
                       for j in G) for i in G)


def neutrinos() -> list:
    return [p for g in places() for p in member("L", 0, g)]


def light_neutrinos() -> list:
    from physics.observer.particles import neutrino_table as N
    light = {p.root for p in N.light_by_the_modem(None)}
    return [p for p in neutrinos() if p.root in light]


def other_light_neutral_doublets() -> list:
    from physics.observer.particles import neutrino_table as N
    mine = {p.root for p in neutrinos()}
    return [p for p in N.light_by_the_modem(None) if p.root not in mine]


def joining_roots(right: str, left: str) -> dict:
    """{(left generation, right generation): the set of (name, charge, places) of the colourless roots b - a}"""
    from physics.math import kind as P
    from physics.observer import dictionary as D
    c = _CHARGE[(right, left)]
    out: dict = {}
    for i in places():
        for j in places():
            for a in member(left, c, i):
                for b in member(right, c, j):
                    if joins(a.root, b.root):
                        q = P.particle(tuple(y - x for x, y in zip(a.root, b.root)))
                        out.setdefault((i, j), set()).add((D.name(q), str(q.charge), q.places))
    return out


def down_doublet() -> tuple:
    """the neutral doublet root on the set-aside pair"""
    return ("L", "0", tuple(sorted(set_aside())))

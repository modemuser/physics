"""What the order of the mirrors decides in the exchange (run 2925).

The day's loop is seven mirrors in an order. The weak one commutes with the six others and so has no place in the order;
every other one stands in a chain, colour's or the ring's. It is the one that is exchanged (one_exchange).

The ring has five places, and its four mirrors made one after the other take the places round, a walk of five; eight
orders, eight such turns. The mirror that comes in leaves colour alone, that is, commutes with colour's mirrors, and joins
two neighbours of the walk: then the loop has 24 ticks and colour's turn survives. Joining two places that are apart it
has 12 ticks and colour's turn is lost. So one_exchange's condition, that colour's turn survive, reads: leave colour
alone and join two neighbours.

The order picks the mirror, and the mirror drops out: the loop leaves the same Q still, has the same mirrors, and turns
colour alone at the same ticks, for every order and every pair of neighbours. No mass depends on it.

What the order does break: the three mirrors that join the up quarks' generations are a triangle of places, and no three
places on a walk of five are all neighbours. Noted and not followed here.
"""
from __future__ import annotations

import collections
import functools
import itertools

import numpy as np

PUT_IN: tuple[str, ...] = ()
BORROWED_LAWS: tuple[str, ...] = ()
Vec = tuple[int, ...]


def _oe():
    from physics.observer.particles import one_exchange as OE
    return OE


def _tl():
    from physics.observer.particles import two_loops as TL
    return TL


def _inner(a, b) -> int:
    return int(np.array(a) @ _tl()._form() @ np.array(b))


def _of(force: str) -> list[Vec]:
    return [r for k, r in _oe()._seven() if k == force]


# ------------------------------------------------------------------------------------------------ out: the weak mirror

def without_a_place() -> list[str]:
    seven = _oe()._seven()
    return [k for i, (k, r) in enumerate(seven) if all(_inner(r, s) == 0 for j, (_, s) in enumerate(seven) if j != i)]


def weak_meets_the_hub() -> bool:
    """in the nine-mirror day of the diagram the arm of one node ends at the hub, node 2 at node 4"""
    from physics.observer.particles import shift_order as SO
    return SO._gram().get((2 - 1, 4 - 1), 0) == -1                          # number: Bourbaki's node numbers


# ------------------------------------------------------------------------------------------------ the ring's places

@functools.lru_cache(maxsize=None)
def _ring_roots() -> frozenset[Vec]:
    return frozenset(_oe()._vec(r) for r in _tl()._named("ring"))


def _share(a: Vec, b: Vec) -> bool:
    """two pairs of places have one in common: their sum or difference takes one place to another"""
    return any(tuple(x + s * y for x, y in zip(a, b)) in _ring_roots() for s in (1, -1))


@functools.lru_cache(maxsize=None)
def _ten() -> tuple[Vec, ...]:
    """the equation's mirrors beside the ring's: the neutral doublets, one a pair of places"""
    from physics.observer.particles import all_mirrors as AM
    return tuple(h for h in AM.allowed() if h not in _ring_roots() and _oe()._vec(-np.array(h)) not in _ring_roots())


@functools.lru_cache(maxsize=None)
def _places() -> tuple[frozenset[Vec], ...]:
    """a place is the four pairs that have it in common"""
    return tuple(frozenset(q) for q in itertools.combinations(_ten(), 4)    # number: the other places
                 if all(_share(a, b) for a, b in itertools.combinations(q, 2)))


def places() -> int:
    return len(_places())


@functools.lru_cache(maxsize=None)
def _orders() -> tuple[np.ndarray, ...]:
    """the different turns that the ring's four mirrors make in all their orders"""
    turns = {m.tobytes(): m for o in itertools.permutations(_of("ring")) for m in (_oe()._product(o),)}
    return tuple(turns.values())


def orders() -> int:
    return len(_orders())


def _walk(turn: np.ndarray) -> tuple[int, ...]:
    """where the turn takes each place"""
    ten = set(_ten())

    def one(h: Vec) -> Vec:
        v = _oe()._vec(turn @ np.array(h))
        return v if v in ten else _oe()._vec(-np.array(v))
    return tuple(_places().index(frozenset(map(one, p))) for p in _places())


def every_order_is_one_walk_of_five() -> bool:
    for t in _orders():
        walk, at, seen = _walk(t), 0, []
        while at not in seen:
            seen.append(at)
            at = walk[at]
        if len(seen) != places():
            return False
    return True


@functools.lru_cache(maxsize=None)
def _sits_on(h: Vec) -> frozenset[int]:
    """the ring's places a mirror sits on, read by the ring roots it does not commute with: a ring root takes place i to
    j, and h meets it when it sits on just one of the two; of a set of places and the rest, the smaller"""
    meets = {frozenset(ij) for ij, r in _between().items() if _inner(h, r) != 0}
    n = range(places())
    for k in range(places() // 2 + 1):
        for on in itertools.combinations(n, k):
            if {frozenset((i, j)) for i in on for j in n if j not in on} == meets:
                return frozenset(on)
    raise ValueError("no set of places")


@functools.lru_cache(maxsize=None)
def _between() -> dict[tuple[int, int], Vec]:
    """(i, j) -> the ring root between two places: it meets the pairs with just one of the two"""
    out = {}
    for r in _ring_roots():
        met = {h for h in _ten() if _inner(h, r) != 0}
        for i, j in itertools.combinations(range(places()), 2):
            if met == _places()[i] ^ _places()[j]:
                out[i, j] = r
    assert len(out) == len(_ring_roots()) // 2
    return out


# ------------------------------------------------------------------------------------------------ in: two neighbours

def _leaves_colour_alone(h: Vec) -> bool:
    return all(_inner(h, g) == 0 for g in _of("colour"))


def _kind(h: Vec) -> str:
    return {0: "no place", 1: "one place", 2: "a pair"}[len(_sits_on(h))]


def colour_left_alone() -> dict[str, int]:
    return dict(collections.Counter(_kind(h) for h in _oe()._others() if _leaves_colour_alone(h)))


def _how(h: Vec, walk: tuple[int, ...]) -> str:
    on = tuple(_sits_on(h))
    if len(on) != 2:                                                        # number: a pair
        return _kind(h)
    return "neighbours" if walk[on[0]] == on[1] or walk[on[1]] == on[0] else "apart"


def _loop(h: Vec, ring: np.ndarray) -> np.ndarray:
    return _tl()._mirror(np.array(h)) @ _tl()._colours_turn() @ ring


def by_order() -> dict[tuple[str, int, bool], int]:
    """(how the mirror sits on the walk, ticks, colour's turn kept) -> how many, one answer for all orders"""
    TL = _tl()
    seen = []
    for t in _orders():
        walk = _walk(t)
        loops = [(_how(h, walk), _loop(h, t)) for h in _oe()._others() if _leaves_colour_alone(h) and _sits_on(h)]
        seen.append(collections.Counter((how, TL._ticks(M), TL._keeps_colours_turn(M)) for how, M in loops))
    assert all(s == seen[0] for s in seen)
    return dict(seen[0])


def on_a_pair_with_colour() -> tuple[int, int]:
    """(mirrors on a pair of places that touch colour, those that keep colour's turn in any order)"""
    hs = [h for h in _oe()._others() if not _leaves_colour_alone(h) and _kind(h) == "a pair"]
    return len(hs), sum(any(_tl()._keeps_colours_turn(_loop(h, t)) for t in _orders()) for h in hs)


def _made(mirrors) -> frozenset[Vec]:
    """the roots of all mirrors that these make"""
    TL, OE = _tl(), _oe()
    made, size = {OE._vec(s * np.array(r)) for r in mirrors for s in (1, -1)}, 0
    while len(made) > size:
        size = len(made)
        made |= {OE._vec(TL._mirror(np.array(a)) @ np.array(b)) for a in mirrors for b in made}
    return frozenset(made)


def loops_alike() -> tuple[int, bool]:
    """(loops tried, are they alike): every order with each neutral mirror that joins two neighbours"""
    TL, OE = _tl(), _oe()
    q = np.array([int(x) for x in TL._primitive(TL._charge())])
    S = TL._colours_turn()
    roots = {OE._vec(r) for r in TL._at_right_angles(TL._charge())}
    n, alike = 0, True
    for t in _orders():
        for h in _ten():
            if _how(h, _walk(t)) != "neighbours":
                continue
            M, n = _loop(h, t), n + 1
            alone = [k for k in range(1, TL._ticks(M) + 1)
                     if any(np.array_equal(np.linalg.matrix_power(M, k), s) for s in (S, S @ S))]
            alike = (alike and np.array_equal(M @ q, q) and TL._still(M) == 1 and alone == [8, 16]        # number: ticks
                     and _made([h, *_of("colour"), *_of("ring")]) == roots)
    return n, alike


# ------------------------------------------------------------------------------------------------ what it breaks

def _up_pairs() -> list[frozenset[int]]:
    from physics.observer.particles import higgs_mirror as HM
    return [_sits_on(_oe()._vec(h)) for h in HM.mirrors("up")]


def up_mirrors_are_a_triangle() -> bool:
    pairs = _up_pairs()
    return len(pairs) == 3 == len(frozenset().union(*pairs)) and len(set(pairs)) == 3            # number: a triangle


def up_pairs_that_are_neighbours() -> set[int]:
    """over all orders, how many of the three join neighbours"""
    return {sum(walk[i] == j or walk[j] == i for i, j in map(tuple, _up_pairs())) for walk in map(_walk, _orders())}

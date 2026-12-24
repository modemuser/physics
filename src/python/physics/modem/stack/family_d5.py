"""The family's SO(10) among E8's D5s (run 2864).

A D5 of E8 is the set of roots perpendicular to an A3 (40 roots); its span is the A3's perpendicular space. It holds the
standard model, the gluons and the W's (the eight roots meeting none of the five chronons, CRY-1675) and the hypercharge
Y = (1/6) sum chi_i (the hypercharge of math.kind), exactly when its A3 lies among the roots perpendicular to all of them. So: every
A3 in that pool, its D5, the D5's orbits on the 240 (by its reflections), the copies carried by the A3's reflections.
Put in: nothing here.
"""
from __future__ import annotations

from fractions import Fraction

from physics.cache import tick_cache
from physics.math.e8 import ROOTS, inner

PUT_IN: tuple[str, ...] = ()
BORROWED_LAWS: tuple[str, ...] = ()

Root = tuple[int, ...]


def _t(r) -> Root:
    return tuple(int(x) for x in r)


def _roots() -> list[Root]:
    return [_t(r) for r in ROOTS]


def _neg(r: Root) -> Root:
    return tuple(-x for x in r)


def _add(*rs: Root) -> Root:
    return tuple(sum(x) for x in zip(*rs))


def _reflect(r: Root, x: Root) -> Root:
    k = inner(r, x)
    return tuple(a - k * b for a, b in zip(x, r))


@tick_cache()
def standard_model_roots() -> frozenset:
    from physics.modem.screen import five_chi
    chi = [_t(c) for c in five_chi()]
    return frozenset(r for r in _roots() if all(inner(c, r) == 0 for c in chi))


@tick_cache()
def hypercharge_six() -> Root:
    """6 Y as a vector: the sum of the five chronons"""
    from physics.modem.screen import five_chi
    return _add(*[_t(c) for c in five_chi()])


@tick_cache()
def pool() -> tuple[Root, ...]:
    sm = standard_model_roots()
    y = hypercharge_six()
    return tuple(r for r in _roots() if inner(r, y) == 0 and all(inner(r, s) == 0 for s in sm))


@tick_cache()
def a3s() -> tuple[frozenset, ...]:
    """every A3 among the pool's roots, as its set of twelve roots"""
    p = pool()
    found = set()
    for a in p:
        for b in p:
            if inner(a, b) != -1:
                continue
            for c in p:
                if inner(b, c) == -1 and inner(a, c) == 0:
                    pos = [a, b, c, _add(a, b), _add(b, c), _add(a, b, c)]
                    found.add(frozenset(pos + [_neg(x) for x in pos]))
    return tuple(sorted(found, key=lambda s: sorted(s)))


def d5_of(a3: frozenset) -> frozenset:
    return frozenset(r for r in _roots() if all(inner(r, x) == 0 for x in a3))


@tick_cache()
def family_d5s() -> tuple[tuple[frozenset, frozenset], ...]:
    """(A3, D5) for every D5 holding the standard model's roots and the hypercharge"""
    out = []
    for a in a3s():
        d = d5_of(a)
        if len(d) == 40:  # number: D5 has forty roots
            out.append((a, d))
    return tuple(out)


def holds_the_standard_model(pair) -> bool:
    _, d = pair
    return standard_model_roots() <= d


def _orbits_under(gens: frozenset) -> list[frozenset]:
    seen: set = set()
    out = []
    for r in _roots():
        if r in seen:
            continue
        orbit = {r}
        todo = [r]
        while todo:
            x = todo.pop()
            for g in gens:
                y = _reflect(g, x)
                if y not in orbit:
                    orbit.add(y)
                    todo.append(y)
        seen |= orbit
        out.append(frozenset(orbit))
    return out


def sixteens(pair) -> list[frozenset]:
    _, d = pair
    return [o for o in _orbits_under(d) if len(o) == 16]  # number: a family's sixteen states


def charges(orbit) -> list[Fraction]:
    from physics.modem import kind
    return [Fraction(kind.particle(r).charge) for r in orbit]


def copy_sets(pair) -> list[list[frozenset]]:
    """the sixteens grouped into the sets the A3's reflections carry into one another"""
    a, _ = pair
    six = sixteens(pair)
    big = _orbits_under(a)
    sets = []
    seen: set = set()
    for o in six:
        if o in seen:
            continue
        r = next(iter(o))
        reach = next(b for b in big if r in b)
        group = [p for p in six if p & reach]
        seen |= set(group)
        sets.append(group)
    return sets


def copies(pair) -> tuple[int, ...]:
    return tuple(sorted(len(s) for s in copy_sets(pair)))


def _place_in_a3(pair, r: Root) -> tuple[Fraction, ...]:
    """the projection of r onto the A3's span, as its products with the A3's three simple roots (a dual basis reading)"""
    a, _ = pair
    simple = _simple(a)
    return tuple(Fraction(inner(s, r)) for s in simple)


def _simple(a3: frozenset) -> tuple[Root, Root, Root]:
    for a in sorted(a3):
        for b in sorted(a3):
            if inner(a, b) != -1:
                continue
            for c in sorted(a3):
                if inner(b, c) == -1 and inner(a, c) == 0:
                    return a, b, c
    raise AssertionError("no simple system")


def copy_places(pair) -> list[list[tuple[Fraction, ...]]]:
    """for each set of four copies, each copy's (constant) products with the A3's simple roots"""
    out = []
    for group in copy_sets(pair):
        places = []
        for o in group:
            ps = {_place_in_a3(pair, r) for r in o}
            assert len(ps) == 1
            places.append(ps.pop())
        out.append(places)
    return out


def copies_form_a_regular_tetrahedron(pair) -> bool:
    """four places, equal squared distances between any two, adding to nought (A3's form on its span)"""
    import sympy
    a, _ = pair
    s = _simple(a)
    gram = sympy.Matrix(3, 3, lambda i, j: inner(s[i], s[j]))
    ginv = gram.inv()
    for places in copy_places(pair):
        if len(places) != 4:
            return False
        vecs = [ginv * sympy.Matrix([sympy.Rational(x.numerator, x.denominator) for x in p]) for p in places]
        if any(v != sympy.zeros(3, 1) for v in [sum(vecs, sympy.zeros(3, 1))]):
            return False
        d = {sympy.simplify(((vecs[i] - vecs[j]).T * gram * (vecs[i] - vecs[j]))[0, 0])
             for i in range(4) for j in range(i + 1, 4)}
        if len(d) != 1:
            return False
    return True


def where_switches_go(pair) -> list[tuple[Root, list]]:
    """for each left electron: the index of the copy (sixteen) each partner lies in, None outside the sixteens"""
    from physics.modem.stack import both_hands as BH
    six = sixteens(pair)
    out = []
    for a in BH.left():
        idx = []
        for b in BH.partners(a):
            b = _t(b)
            idx.append(next((i for i, o in enumerate(six) if b in o), None))
        out.append((_t(a), next((i for i, o in enumerate(six) if _t(a) in o), None), idx))
    return out


def switches_in_three_copies(pair) -> bool:
    return all(None not in idx and len(set(idx)) == 3 for _, _, idx in where_switches_go(pair))


def opposite_index(pair) -> dict[int, int]:
    six = sixteens(pair)
    return {i: next(j for j, o in enumerate(six) if frozenset(_neg(r) for r in six[i]) == o) for i in range(len(six))}


def switch_reach(pair) -> list[tuple[int, tuple[int, ...]]]:
    """for each left electron inside a copy of the family: (its copy j, the copies k whose opposites hold its partners)"""
    opp = opposite_index(pair)
    return [(ia, tuple(sorted(opp[i] for i in idx))) for _, ia, idx in where_switches_go(pair) if ia is not None]


def switches_reach_the_three_other_copies(pair) -> bool:
    """a left electron in copy j switches to the right electron of each of the three other copies of its set"""
    sets = [set(sixteens(pair).index(o) for o in s) for s in copy_sets(pair)]
    for j, ks in switch_reach(pair):
        own = next(s for s in sets if j in s)
        if set(ks) != own - {j} or len(ks) != 3:
            return False
    return True


def switch_edges(pair) -> dict[frozenset, set]:
    """{copies j, k} -> the tens (of the (10, 6)) holding the neutrino frames of the switches between them"""
    from physics.modem.stack import both_hands as BH
    _, d = pair
    tens = [o for o in _orbits_under(d) if len(o) == 10]
    opp = opposite_index(pair)
    out: dict = {}
    for a, ia, idx in where_switches_go(pair):
        if ia is None:
            continue
        for b, i in zip(BH.partners(a), idx):
            nu = tuple(int(x) - int(y) for x, y in zip(b, a))
            t = next((n for n, o in enumerate(tens) if nu in o), None)
            out.setdefault(frozenset((ia, opp[i])), set()).add(t)
    return out


def neutrinos_sit_on_the_edges(pair) -> bool:
    """the six pairs of copies each use one ten, and the six tens are all different: the tetrahedron's six edges"""
    e = switch_edges(pair)
    return len(e) == 6 and all(len(v) == 1 and None not in v for v in e.values()) and len({next(iter(v)) for v in e.values()}) == 6


def left_electrons_in_copies() -> dict:
    """left electron -> in how many of the family SO(10)s it lies in a copy"""
    from collections import Counter
    c: Counter = Counter()
    for pair in family_d5s():
        for a, ia, _ in where_switches_go(pair):
            if ia is not None:
                c[a] += 1
    return dict(c)


def pool_is_the_fifth_rungs_still_a4() -> bool:
    from physics.modem.stack import resolution_ladder as RL
    return set(pool()) == {_t(r) for r in RL._kept_roots(6)}


def left_electron_pairs() -> list[tuple[int, ...]]:
    """for each left electron, the family SO(10)s (by index) in whose copies it lies"""
    out: dict = {}
    for n, pair in enumerate(family_d5s()):
        for a, ia, _ in where_switches_go(pair):
            if ia is not None:
                out.setdefault(a, []).append(n)
    return sorted(tuple(v) for v in out.values())

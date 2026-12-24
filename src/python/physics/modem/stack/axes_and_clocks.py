"""The three axes and the tick's clocks (run 2866).

The five family SO(10)s (modem.stack.family_d5, ONE-598), their four electron copies each, and an electron's three
switches (to the three other copies; on the links the three perpendicular axes, ONE-599) read under the tick w and its
powers w^p (physics.machine.tick.tick_matrix): which families w^p keeps, how it moves a kept family's copies, the left
electrons and their switches.
Put in: nothing here.
"""
from __future__ import annotations


import numpy as np

from physics.cache import tick_cache
from physics.math import counts

PUT_IN: tuple[str, ...] = ()
BORROWED_LAWS: tuple[str, ...] = ()

Root = tuple[int, ...]


def _t(r) -> Root:
    return tuple(int(x) for x in r)


@tick_cache()
def _w(p: int) -> np.ndarray:
    from physics.machine.tick import tick_matrix
    return np.linalg.matrix_power(np.asarray(tick_matrix(), dtype=np.int64), p % counts.DAY)


def move(p: int, r) -> Root:
    return _t(_w(p) @ np.array(r, dtype=np.int64))


def tick_keeps_the_standard_model() -> bool:
    from physics.modem.stack import family_d5 as F
    sm = F.standard_model_roots()
    y = F.hypercharge_six()
    return {move(1, r) for r in sm} == set(sm) and move(1, y) == y


def family_permutation(p: int) -> tuple[int, ...]:
    """where w^p sends each of the five family SO(10)s (by index), read from their A3s"""
    from physics.modem.stack import family_d5 as F
    fams = F.family_d5s()
    a3s = [a for a, _ in fams]
    return tuple(a3s.index(frozenset(move(p, r) for r in a)) for a in a3s)


def _copies(n: int) -> list[frozenset]:
    from physics.observer.spacetime import family_links as FL
    return FL.electron_copies(n)


def _all_sixteens(n: int) -> list[frozenset]:
    from physics.modem.stack import family_d5 as F
    return F.sixteens(F.family_d5s()[n])


def copy_permutation(p: int, n: int) -> tuple:
    """for a family n kept by w^p: where each electron copy goes (index among the electron copies, or 'bar k' when it
    lands on the opposite of copy k)"""
    q = _copies(n)
    out = []
    for o in q:
        img = frozenset(move(p, r) for r in o)
        if img in q:
            out.append(q.index(img))
        else:
            neg = frozenset(tuple(-x for x in r) for r in img)
            out.append(f"bar {q.index(neg)}" if neg in q else None)
    return tuple(out)


def switch_map(p: int, n: int) -> list[tuple]:
    """for each left electron a in a copy of family n: (a's copy, its partners' copies, and where w^p sends a and its
    partners: the image electron's copy in family n, the images' partner copies)"""
    from physics.modem.stack import both_hands as BH
    from physics.observer.spacetime import family_links as FL
    q = _copies(n)
    rows = []
    for j, k, nu in FL.switches(n):
        rows.append((j, k, nu))
    lefts = {_t(a) for a in BH.left()}
    out = []
    for a in BH.left():
        a = _t(a)
        if not any(a in o for o in q):
            continue
        j = next(i + 1 for i, o in enumerate(q) if a in o)
        partners = [_t(b) for b in BH.partners(a)]
        wa = move(p, a)
        wb = [move(p, b) for b in partners]
        is_left = wa in lefts
        wj = next((i + 1 for i, o in enumerate(q) if wa in o), None)
        same_switches = is_left and sorted(wb) == sorted(_t(b) for b in BH.partners(wa))
        out.append((j, wj, is_left, same_switches))
    return out


def switch_cycle(p: int, n: int) -> dict:
    """for each left electron in family n kept by w^p with its copy kept: the permutation w^p makes of its three
    switches' targets (other copies), as {target copy: image target copy}"""
    from physics.modem.stack import both_hands as BH
    q = _copies(n)
    out = {}
    perm = copy_permutation(p, n)
    for a in BH.left():
        a = _t(a)
        j = next((i for i, o in enumerate(q) if a in o), None)
        if j is None or perm[j] != j:
            continue
        others = [i for i in range(4) if i != j]
        out[j] = {i: perm[i] for i in others}
    return out


def clock_cycles_the_switches(p: int) -> bool:
    """w^p keeps some family, and in it keeps each electron's copy and cycles the three others in one cycle of three"""
    kept = [n for n, m in enumerate(family_permutation(p)) if n == m]
    for n in kept:
        cyc = switch_cycle(p, n)
        if not cyc:
            continue
        ok = True
        for j, mp in cyc.items():
            if any(isinstance(v, str) for v in mp.values()):
                ok = False
                break
            x = next(iter(mp))
            orbit = {x, mp[x], mp.get(mp[x], -1)}
            if len(orbit) != 3 or mp.get(mp[mp[x]]) != x:
                ok = False
        if ok and len(cyc) == 4:
            return True
    return False


def summary() -> str:
    lines = []
    for p in (1, 2, 3, 5, 6, 10, 15):  # number: the divisors of the day of thirty
        fp = family_permutation(p)
        kept = [n for n in range(5) if fp[n] == n]
        parts = [f"w^{p}: families {fp}"]
        for n in kept:
            parts.append(f"family {n} copies {copy_permutation(p, n)}")
        lines.append("; ".join(parts))
    return "\n".join(lines)


def clocks_keep_every_copy(p: int) -> bool:
    """w^p keeps all five families and every copy of each"""
    if family_permutation(p) != tuple(range(5)):
        return False
    return all(copy_permutation(p, n) == (0, 1, 2, 3) for n in range(5))


@tick_cache()
def pentagon() -> tuple[int, ...]:
    """the five families in the order the tick carries them round (one cycle of five)"""
    fp = family_permutation(1)
    cyc = [0]
    while len(cyc) < 5:
        cyc.append(fp[cyc[-1]])
    assert fp[cyc[-1]] == 0
    return tuple(cyc)


def _place() -> dict[int, int]:
    return {f: i for i, f in enumerate(pentagon())}


def families_of(r) -> tuple[int, ...]:
    """the families in whose sixteens r lies, by place on the pentagon"""
    from physics.modem.stack import family_d5 as F
    r = _t(r)
    pl = _place()
    return tuple(sorted(pl[n] for n, pair in enumerate(F.family_d5s()) if any(r in o for o in F.sixteens(pair))))


def electron_shape(a) -> str:
    """a left electron is two corners of the pentagon: an edge or a diagonal"""
    x, y = families_of(a)
    return "edge" if (x - y) % 5 in (1, 4) else "diagonal"


def right_corner(b) -> int:
    """a right electron lies in four families: the corner it misses"""
    fs = families_of(b)
    assert len(fs) == 4
    return next(i for i in range(5) if i not in fs)


def switch_triangle(a, b) -> tuple[tuple[int, ...], str]:
    """the switch a -> b as the triangle of the pentagon: a's two corners and b's missing corner; 'consecutive' (three
    corners in a row, two sides of the pentagon: the golden gnomon) or 'spread' (one side: the golden triangle)"""
    tri = tuple(sorted(families_of(a) + (right_corner(b),)))
    sides = sum(1 for i in range(3) for j in range(i + 1, 3) if (tri[i] - tri[j]) % 5 in (1, 4))
    return tri, ("consecutive" if sides == 2 else "spread")


def switches_are_the_triangles() -> bool:
    """the thirty switches give each of the ten triangles three times, once for each of its pairs"""
    from collections import Counter
    from physics.modem.stack import both_hands as BH
    c = Counter(switch_triangle(a, b)[0] for a, b in BH.joins())
    return len(c) == 10 and set(c.values()) == {3}


def lead_is_the_triangles_shape() -> bool:
    """mean lead 2/5 exactly for consecutive triangles, 1/5 for spread ones (ONE-584)"""
    from fractions import Fraction
    from physics.modem.stack import both_hands as BH
    return all((BH.mean_lead(a, b) == Fraction(2, 5)) == (switch_triangle(a, b)[1] == "consecutive")  # number: the lead two fifths, compared
               for a, b in BH.joins())


def rows_are_edges() -> bool:
    """row electrons are the pentagon's edges, split electrons its diagonals"""
    from physics.modem.stack import both_hands as BH
    return all((BH.role(a, BH.partners(a)[0])[0] == "row") == (electron_shape(a) == "edge") for a in BH.left())


def why_not_cycled() -> str:
    return ("the clocks of two and three (w^15, w^10, w^5) keep all five families and every copy of each: they act "
            "inside the copies (colour, weak), never on the four copies, so they cannot cycle an electron's switches; "
            f"only the clock of five moves copies, carrying the five family SO(10)s round the pentagon {pentagon()}")

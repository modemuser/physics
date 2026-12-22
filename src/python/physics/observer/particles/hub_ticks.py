"""The ticks in the central equation: 0, +-1 and +-2 (run 2927).

The root that goes round in the day, a(t) of tick_brackets, passes through the highest root, the reader of the bits, up to
its sign. The day of the equation and the package's own tick turn weak and colour alike and go through the ring's five
places in two different orders; with the places renamed they are one. So a tick's value on a state v is the package's own
bit, g(t) = <v, a(t)>, and it says what the mirror r(t) in a(t) does:

    r(t) v = v - g(t) a(t):   0 leaves the state, +-1 moves it by one a(t) onto another root, +-2 turns it over.

At every tick one root of the 240 has 2, it is a(t) itself, one has -2, 56 each have 1 and -1, and 126 have nought. Over a
day only the left quark doublets and their opposites have a 2, once each.

Energy and momentum are counted from the values,

    E = sum g(t)^2 = 1/2 sum |v - r(t) v|^2,    p = sum over even ticks - sum over odd ticks,

for a root ones and four times twos. By forces E = (6Y)^2/30 + 15 |weak|^2 + 10 |colour|^2 + 6 |ring|^2: the weights are
the distances between the ends of the forces' brackets. A body's two shares are its even and its odd ticks' sums over E,
and delta is their product.

The signs drop out of E and p; they are what makes the brackets (tick_brackets) and the mirrors' moves.

The two kinds of tick are summed first. A state shifted by all of the one kind and then by all of the other turns by
delta; shifted tick after tick, in time, the two kinds take turns and the turn is at most three tenths of that.
"""
from __future__ import annotations

import collections
import functools
from fractions import Fraction

import numpy as np

PUT_IN: tuple[str, ...] = ()
BORROWED_LAWS: tuple[str, ...] = ()
Vec = tuple[int, ...]


def _tb():
    from physics.observer.particles import tick_brackets as TB
    return TB


def _form() -> np.ndarray:
    from physics.observer.particles import two_loops as TL
    return TL._form()


@functools.lru_cache(maxsize=None)
def _going_round() -> np.ndarray:
    return np.array(_tb()._round())


def values(v) -> tuple[int, ...]:
    """g(0), g(1), ...: the value of every tick of the day on v"""
    return tuple(int(x) for x in _going_round() @ _form() @ np.array(v))


# ------------------------------------------------------------------------------------------------ the package's own bits

def _reader() -> Vec:
    from physics.math import e8
    return tuple(int(x) for x in e8.THETA)


def the_reader_is_in_the_round() -> bool:
    return _reader() in _tb()._round() or _tb()._opp(_reader()) in _tb()._round()


@functools.lru_cache(maxsize=None)
def _tick() -> np.ndarray:
    from physics.machine import tick
    return np.array(tick.tick_matrix(), dtype=int)


def _powers(M: np.ndarray) -> list[np.ndarray]:
    out = [np.eye(len(M), dtype=int)]
    for _ in range(len(_going_round()) - 1):
        out.append(M @ out[-1])
    return out


@functools.lru_cache(maxsize=None)
def _renamings() -> tuple[np.ndarray, ...]:
    """the ways to rename the ring's five places that take the equation's day to the package's tick; made of the ring's
    mirrors, so they leave weak, colour and every charge as they are"""
    from physics.observer.particles import two_loops as TL
    mirrors = [TL._mirror(np.array(r)) for k, r in _tb()._oe()._seven() if k == "ring"]
    found, new = {}, [np.eye(len(_tick()), dtype=int)]
    while new:
        found |= {x.tobytes(): x for x in new}
        new = [y for x in new for m in mirrors if (y := m @ x).tobytes() not in found]
        new = list({y.tobytes(): y for y in new}.values())
    H = _tb()._oe()._day()
    return tuple(x for x in found.values() if np.array_equal(x @ H, _tick() @ x))


def renamings() -> int:
    return len(_renamings())


def same_day_without_renaming() -> bool:
    return any(np.array_equal(_tick(), X) for X in _powers(_tb()._oe()._day()))


def same_bits_tick_by_tick() -> bool:
    """<theta, w^t v> with the package's own tick w, against the values here of v with its place renamed, for one start,
    on all 240 roots; w carries the state on where a(t) goes round, so the ticks run the other way"""
    G, n = _form(), len(_going_round())
    roots = np.array(sorted(_tb()._roots()))
    theirs = np.array([np.array(_reader()) @ G @ X @ roots.T for X in _powers(_tick())])
    for x in _renamings():
        ours = _going_round() @ G @ np.round(np.linalg.inv(x)).astype(int) @ roots.T
        if not any(np.array_equal(theirs, sign * ours[[(start - t) % n for t in range(n)]])
                   for sign in (1, -1) for start in range(n)):
            return False
    return bool(_renamings())


# ------------------------------------------------------------------------------------------------ what a value says

@functools.lru_cache(maxsize=None)
def _table() -> tuple[tuple[Vec, tuple[int, ...]], ...]:
    return tuple((r, values(r)) for r in sorted(_tb()._roots()))


def values_at_every_tick() -> dict[int, int]:
    """how many roots have each value, one answer for all ticks"""
    counts = [collections.Counter(g[t] for _, g in _table()) for t in range(len(_going_round()))]
    if any(c != counts[0] for c in counts):
        raise ValueError("the ticks differ")
    return dict(counts[0])


def _moved(v: Vec, t: int) -> Vec:
    """the mirror of the root that goes round, at tick t"""
    from physics.observer.particles import two_loops as TL
    return tuple(int(x) for x in TL._mirror(_going_round()[t]) @ np.array(v))


def what_the_mirror_does() -> dict[int, str]:
    seen: dict[int, set[str]] = collections.defaultdict(set)
    at, roots = _tb()._at, _tb()._roots()
    for r, g in _table():
        for t, x in enumerate(g):
            to = _moved(r, t)
            by = tuple(p - q for p, q in zip(r, to))
            sign = (x > 0) - (x < 0)
            if to == r:
                seen[abs(x)].add("leaves")
            elif to == _tb()._opp(r) and r == tuple(sign * y for y in at(t)):
                seen[abs(x)].add("turns over")
            elif to in roots and by == tuple(sign * y for y in at(t)):
                seen[abs(x)].add("moves by one")
            else:
                seen[abs(x)].add("another")
    return {k: " or ".join(sorted(s)) for k, s in seen.items()}


def _twos(g: tuple[int, ...]) -> int:
    return sum(abs(x) == 2 for x in g)                                      # number: the value


def twos_a_day() -> dict[int, int]:
    return dict(collections.Counter(_twos(g) for _, g in _table()))


def charges_of_the_twos() -> set[tuple[Fraction, Fraction, str]]:
    from physics.observer.particles import one_formula as F
    out = set()
    for r, g in _table():
        if _twos(g):
            Y, T3, b3, _ = F.charges(r)
            out.add((abs(Y), abs(T3), "colour" if b3 else "no colour"))
    return out


# ------------------------------------------------------------------------------------------------ counted

def _even_odd(v) -> tuple[int, int]:
    g = values(v)
    return sum(x * x for x in g[::2]), sum(x * x for x in g[1::2])


@functools.lru_cache(maxsize=None)
def _tried() -> tuple[Vec, ...]:
    """the roots and sums of two of them"""
    rs = [r for r, _ in _table()]
    return tuple(rs + [tuple(x + y for x, y in zip(a, b)) for a in rs[::7] for b in rs[::5]])     # number: every so many


def energy_is_ones_and_four_twos() -> bool:
    from physics.observer.particles import one_formula as F
    return all(F.energy(r) == sum(abs(x) == 1 for x in g) + 4 * _twos(g) for r, g in _table())


def energy_is_the_way_moved() -> bool:
    from physics.observer.particles import one_formula as F
    G = _form()
    for v in _tried():
        ways = [np.array(v) - np.array(_moved(v, t)) for t in range(len(_going_round()))]
        if not F.energy(v) == sum(_even_odd(v)) == sum(int(d @ G @ d) for d in ways) // 2:
            return False
    return True


def momentum_is_even_minus_odd() -> bool:
    """up to one sign for all, which kind of tick is called even"""
    from physics.observer.particles import one_formula as F
    pairs = [(F.momentum(v), _even_odd(v)) for v in _tried()]
    return any(all(p == s * (ev - od) for p, (ev, od) in pairs) for s in (1, -1))


@functools.lru_cache(maxsize=None)
def weights() -> dict[str, int]:
    """the shortest distance between the ends of each force's bracket"""
    return {k: min(s) for k, s in _tb().spans().items()}


def _parts(vs: np.ndarray, force: str) -> np.ndarray:
    """squared length of each row's part along a force's roots"""
    G, S = _form(), np.array([r for k, r in _tb()._oe()._seven() if k == force])
    c = vs @ G @ S.T
    return np.einsum("ij,jk,ik->i", c, np.linalg.inv(S @ G @ S.T), c)


def energy_by_forces_error() -> float:
    from physics.observer.particles import one_formula as F
    vs = np.array(_tried())
    day = len(_going_round())
    still = (vs @ _form() @ _going_round().T).sum(axis=1) ** 2 / day        # (6Y)^2 over the day's ticks
    by_forces = still + sum(w * _parts(vs, k) for k, w in weights().items())
    return float(np.abs(by_forces - [F.energy(v) for v in _tried()]).max())


# ------------------------------------------------------------------------------------------------ the shares

@functools.lru_cache(maxsize=None)
def _bodies(sector: str) -> tuple[Vec, ...]:
    """left and right of a generation where E8 joins them, fused"""
    from physics.observer.particles import lifted_wheel as LW
    left, right = (LW.generation_roots(n) for n in LW.SECTORS[sector])
    pairs = [(a, b) for ls, rs in zip(left, right) for a in ls for b in rs]
    both = [(tuple(int(x + y) for x, y in zip(a, b)), tuple(int(x - y) for x, y in zip(a, b))) for a, b in pairs]
    return tuple(s for s, d in both if s in _tb()._roots() or d in _tb()._roots())


def counted(sector: str) -> tuple[int, int]:
    """the squares on the two kinds of tick, the smaller first; one answer for all of the sector's bodies"""
    (out,) = {tuple(sorted(_even_odd(v))) for v in _bodies(sector)}
    return out


def shares(sector: str) -> tuple[Fraction, Fraction]:
    a, b = counted(sector)
    return Fraction(a, a + b), Fraction(b, a + b)


def delta(sector: str) -> Fraction:
    a, b = shares(sector)
    return a * b


def the_equations_deltas() -> dict[str, Fraction]:
    from physics.observer.particles import one_formula as F
    return {s: F.phase(s) for s in F.SECTORS}


def _shifted(r, sizes: list[tuple[int, Fraction]]) -> Fraction:
    """the turn of shifts by r one after the other, (kind, size), the one kind in q, the other in p. All are along r, so
    shift_order's rule needs only their sizes: a new shift adds half its product with what went before, times <r, r>"""
    from physics.observer.particles import shift_order as SO
    q = p = turn = Fraction(0)
    for kind, size in sizes:
        turn += (q if kind else -p) * size / 2
        q, p = (q, p + size) if kind else (q + size, p)
    return turn * SO._inner(r, r)


def _step(sector: str) -> Vec:
    from physics.observer.particles import shift_order as SO
    return sorted(SO.steps(sector, 0))[0]


def turn_kind_by_kind(sector: str) -> Fraction:
    return _shifted(_step(sector), list(enumerate(shares(sector))))


def turns_in_the_order_of_time(sector: str) -> set[Fraction]:
    """for every body and every tick to start from"""
    out, r = set(), _step(sector)
    for squares in {tuple(x * x for x in values(v)) for v in _bodies(sector)}:
        E, n = sum(squares), len(squares)
        for start in range(n):
            ticks = [(start + j) % n for j in range(n)]
            out.add(_shifted(r, [(t % 2, Fraction(squares[t], E)) for t in ticks]))
    return out

"""The 256 orders as a tick of their own (run 2776): the orders of the nine reflections walked by the structure's own move.

An order of the nine reflections is fixed by the direction of each of E9's eight joins (CRY-258): 2^8 = 256
orientations x in {0, 1}^8, one tick w_x each. The structure's own move between orders is a source made a sink: the
first mirror s of the order moved to the end, w -> s w s (CRY-258), on the stack as well as on E8.

    orientation(order), ORIENTATIONS    the 256, as the eight joins' directions (tick.all_orders' edges)
    sources, sinks, flip                 the move: a source's joins all reversed, w_x -> s w_x s
    flip_classes                         the classes the moves join (one, of 256: the diagram is a tree)
    all_sources_cycles                   flipping every source at once: its cycles
    first_to_end_cycles                  the canonical order's first mirror moved to the end: its cycles
    heights, forward_closed_walk         a forward move raises one height by 2: no forward closed walk of 256
    closed_walk                          a closed walk through all 256, one mirror's conjugation a step (a choice)
    tick_on_stack                        w_x on the stack (alpha, n): 9 x 9 integers, s_0 adds <alpha, theta> to n
    day_shift, days_of_every_order       a day of each order composed: the identity (the box's corners add to zero)
    round_on_stack, round_largest_level  one tick of each order along the walk: an affine isometry, nothing doubles

Exact integers throughout. Nothing here is named; the walk is a seeded search's first find, a choice (many exist).
"""
from __future__ import annotations

import itertools
from functools import lru_cache

import numpy as np
from numpy.typing import NDArray

from physics.cache import freeze
from physics.machine import tick
from physics.math.counts import DAY, REFLECTIONS
from physics.math.e8 import CARTAN, ROOTS, S, THETA

# E9's eight joins, in tick.all_orders' order: x[j] = 0 when the join's first node comes first.
JOINS: tuple[tuple[int, int], ...] = ((0, 8), (8, 7), (7, 6), (6, 5), (5, 4), (4, 3), (4, 2), (3, 1))
Orientation = tuple[int, ...]


def orientation(order: tuple[int, ...]) -> Orientation:
    """The eight joins' directions of an order of the nine."""
    pos = {k: i for i, k in enumerate(order)}
    return tuple(0 if pos[u] < pos[v] else 1 for u, v in JOINS)


ORIENTATIONS: list[Orientation] = sorted(itertools.product((0, 1), repeat=len(JOINS)))


def _arrows(x: Orientation) -> list[tuple[int, int]]:
    return [(u, v) if d == 0 else (v, u) for (u, v), d in zip(JOINS, x)]


def sources(x: Orientation) -> list[int]:
    """Nodes whose joins all point out: mirrors that may stand first."""
    ins = {b for _, b in _arrows(x)}
    return [k for k in range(REFLECTIONS) if k not in ins]


def sinks(x: Orientation) -> list[int]:
    """Nodes whose joins all point in: mirrors that may stand last."""
    outs = {a for a, _ in _arrows(x)}
    return [k for k in range(REFLECTIONS) if k not in outs]


def flip(x: Orientation, s: int) -> Orientation:
    """A source (or sink) s reversed: every join at s turns; on the tick w -> s w s (CRY-258)."""
    return tuple(1 - d if s in j else d for j, d in zip(JOINS, x))


def canonical_order(x: Orientation) -> tuple[int, ...]:
    """The order of x with the smallest ready mirror first (tick.all_orders' rule)."""
    succ: dict[int, list[int]] = {k: [] for k in range(REFLECTIONS)}
    indeg = {k: 0 for k in range(REFLECTIONS)}
    for a, b in _arrows(x):
        succ[a].append(b)
        indeg[b] += 1
    out: list[int] = []
    ready = sorted(k for k in indeg if indeg[k] == 0)
    while ready:
        k = ready.pop(0)
        out.append(k)
        for m in succ[k]:
            indeg[m] -= 1
            if indeg[m] == 0:
                ready.append(m)
        ready.sort()
    return tuple(out)


def flip_classes() -> list[int]:
    """Sizes of the classes the source-to-sink moves join (sorted)."""
    seen: set[Orientation] = set()
    sizes: list[int] = []
    for x in ORIENTATIONS:
        if x in seen:
            continue
        comp, stack = {x}, [x]
        while stack:
            y = stack.pop()
            for s in sources(y) + sinks(y):
                z = flip(y, s)
                if z not in comp:
                    comp.add(z)
                    stack.append(z)
        seen |= comp
        sizes.append(len(comp))
    return sorted(sizes)


def _cycles(step) -> list[list[Orientation]]:
    """The cycles of a map on the 256 (every orientation's forward orbit ends in one)."""
    cycles: list[list[Orientation]] = []
    on_cycle: set[Orientation] = set()
    for x in ORIENTATIONS:
        path: dict[Orientation, int] = {}
        y = x
        while y not in path and y not in on_cycle:
            path[y] = len(path)
            y = step(y)
        if y in path:
            cyc, z = [y], step(y)
            while z != y:
                cyc.append(z)
                z = step(z)
            cycles.append(cyc)
            on_cycle |= set(cyc)
    return cycles


def all_sources(x: Orientation) -> Orientation:
    """Every source flipped at once (sources are never joined to one another, so the flips commute)."""
    for s in sources(x):
        x = flip(x, s)
    return x


def all_sources_cycles() -> list[list[Orientation]]:
    """The cycles of the all-sources map."""
    return _cycles(all_sources)


def all_sources_basins() -> dict[int, int]:
    """How many of the 256 fall into each cycle of the all-sources map (keyed by the cycle's index)."""
    cyc = all_sources_cycles()
    where = {y: i for i, c in enumerate(cyc) for y in c}
    out: dict[int, int] = {}
    for x in ORIENTATIONS:
        y = x
        while y not in where:
            y = all_sources(y)
        out[where[y]] = out.get(where[y], 0) + 1
    return out


def first_to_end(x: Orientation) -> Orientation:
    """The canonical order's first mirror moved to the end: the smallest source made a sink."""
    return flip(x, canonical_order(x)[0])


def first_to_end_cycles() -> list[list[Orientation]]:
    """The cycles of the first-to-end map."""
    return _cycles(first_to_end)


ALL_SOURCES_CYCLE_LENGTHS: list[int] = sorted(len(c) for c in all_sources_cycles())
FIRST_TO_END_CYCLE_LENGTHS: list[int] = sorted(len(c) for c in first_to_end_cycles())


# ---- closed walks through the 256 ----------------------------------------------------------------------------------

def heights(x: Orientation) -> tuple[int, ...]:
    """The orientation as heights on the nine nodes: h(v) = h(u) + 1 along every join u -> v, h(0) = 0. A source s
    made a sink raises h(s) by 2 against the rest (a sink made a source lowers it by 2)."""
    h = {0: 0}
    arrows = _arrows(x)
    while len(h) < REFLECTIONS:
        for a, b in arrows:
            if a in h and b not in h:
                h[b] = h[a] + 1
            elif b in h and a not in h:
                h[a] = h[b] - 1
    return tuple(h[k] for k in range(REFLECTIONS))


def forward_closed_walk() -> list[Orientation]:
    """A closed walk through all 256 orders, every step a first mirror moved to the end (source to sink). None exists:
    each such step raises one mirror's height by 2 (heights), so a walk that closes raises every height alike, every
    mirror moved equally often, and its length is a multiple of nine; 256 = 9 x 28 + 4 (by hand, run 2776)."""
    if len(ORIENTATIONS) % REFLECTIONS:
        raise ValueError(f"a forward closed walk is a multiple of {REFLECTIONS} long; {len(ORIENTATIONS)} is not")
    raise NotImplementedError


def _neighbours(x: Orientation) -> list[Orientation]:
    return sorted({flip(x, s) for s in sources(x) + sinks(x)})


def _closed_walk_from(seed: int, start: Orientation, tries: int = 200_000) -> tuple[Orientation, ...] | None:  # number: a search budget, not physics
    """A closed walk through all 256, one single-mirror conjugation a step (a source made a sink or a sink a
    source), by Posa's rotations and extensions from start; None if tries run out."""
    import random
    rng = random.Random(seed)
    nb = {x: _neighbours(x) for x in ORIENTATIONS}
    n = len(ORIENTATIONS)
    path, on = [start], {start}
    for _ in range(tries):
        end = path[-1]
        free = [y for y in nb[end] if y not in on]
        if free:
            y = rng.choice(free)
            path.append(y)
            on.add(y)
            continue
        if len(path) == n and start in nb[end]:
            return tuple(path)
        y = rng.choice(nb[end])                 # rotate: end -> y, reverse the part after y
        i = path.index(y)
        if i == len(path) - 2:
            continue
        path[i + 1:] = path[i + 1:][::-1]
    return None


@lru_cache(maxsize=None)
def _first_walk() -> tuple[Orientation, ...]:
    start = orientation(tick.STANDARD_ORDER)
    for seed in range(100):
        w = _closed_walk_from(seed, start)
        if w is not None:
            return w
    raise ValueError("no closed walk found")


def closed_walk() -> list[Orientation]:
    """A closed walk through all 256 orders from the standard order, every step one mirror's conjugation w -> s w s (a
    source made a sink, or a sink a source): the search's first find (seeded). Many exist (closed_walks_found), so
    the walk is chosen: a choice inside a lead, used only by the round, which reaches no target (so not an ansatz)."""
    return list(_first_walk())


def _canonical_cycle(w: tuple[Orientation, ...]) -> tuple[Orientation, ...]:
    i = w.index(min(w))
    a = w[i:] + w[:i]
    b = tuple(reversed(a))
    b = b[-1:] + b[:-1]
    return min(a, b)


def closed_walks_found(limit: int = 2) -> int:
    """How many distinct closed walks (up to start and direction) the seeded search finds, up to limit."""
    start = orientation(tick.STANDARD_ORDER)
    found: set[tuple[Orientation, ...]] = set()
    for seed in range(100):
        w = _closed_walk_from(seed, start)
        if w is not None:
            found.add(_canonical_cycle(w))
            if len(found) >= limit:
                break
    return len(found)


# ---- the ticks on the stack ----------------------------------------------------------------------------------------

def _affine(k: int) -> NDArray[np.int64]:
    m = np.zeros((9, 9), dtype=np.int64)
    m[:8, :8] = S[k]
    m[8, 8] = 1
    if k == 0:
        m[8, :8] = np.array(THETA, dtype=np.int64) @ CARTAN      # n -> n + <alpha, theta>
    return m


AFFINE: tuple[NDArray[np.int64], ...] = freeze(tuple(_affine(k) for k in range(REFLECTIONS)))


@lru_cache(maxsize=None)
def _tick_on_stack(x: Orientation) -> NDArray[np.int64]:
    m = np.eye(9, dtype=np.int64)
    for k in canonical_order(x):
        m = AFFINE[k] @ m
    return freeze(m)


def tick_on_stack(x: Orientation) -> NDArray[np.int64]:
    """w_x on the stack (alpha, n): the nine in x's order, the first applied first (machine.tick's convention)."""
    return _tick_on_stack(tuple(x))


def day_shift(x: Orientation) -> tuple[int, ...]:
    """The shift of the stack by a day (thirty ticks) of order x, in root coordinates: w_x^30 (alpha, n) =
    (alpha, n + <alpha, day_shift(x)>). The 256 are the corners of CRY-246's box, centred on zero. machine.tick's
    day_vector (theta read at the start of a tick) is this up to sign, the sign the direction of the join (0, 8)."""
    m = np.linalg.matrix_power(tick_on_stack(x), DAY)
    v = np.linalg.solve(CARTAN.T.astype(float), m[8, :8].astype(float))
    return tuple(int(round(t)) for t in v)


def days_of_every_order() -> NDArray[np.int64]:
    """A day (thirty ticks) of each of the 256 orders, composed in the walk's order."""
    m = np.eye(9, dtype=np.int64)
    for x in closed_walk():
        m = np.linalg.matrix_power(tick_on_stack(x), DAY) @ m
    return m


def round_on_stack() -> NDArray[np.int64]:
    """One tick of each order along the walk, composed: an element of the affine Weyl group on the stack."""
    m = np.eye(9, dtype=np.int64)
    for x in closed_walk():
        m = tick_on_stack(x) @ m
    return m


@lru_cache(maxsize=None)
def round_largest_level() -> int:
    """The largest |level| any root reaches during one round (one tick of each order along the walk)."""
    states = np.array([list(r) + [0] for r in ROOTS], dtype=np.int64).T
    top = 0
    for x in closed_walk():
        states = tick_on_stack(x) @ states
        top = max(top, int(np.abs(states[8]).max()))
    return top


def round_count() -> int:
    """The machine's count after a round of the orders: the largest level reached (round_largest_level)."""
    return round_largest_level()

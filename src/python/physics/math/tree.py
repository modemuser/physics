"""The tree of the tick and the bit (run 2778): the quantities grown from the tick, generation by generation.

The owner, 16 Dec: "You start with a tick and it creates a bit. And then you have a tick and a bit, and then you can combine
them again and again and again, and out pops all of physics."

    generation 0     the tick                  tick^1 bit^0
    generation 1     the bit it creates        tick^0 bit^1     (a tick is an empty bit: alpha + omega = 1)
    generation n     x y and x / y for every two nodes x, y of earlier generations, where the cell is new

A node is a cell tick^a bit^k (cube.over_tick_and_bit: c and hbar counts), with its generation (the depth at which it is
first made), the two parents and the operation that first made it, and its names: the quantities of cube.QUANTITIES,
the cell's law (cube.CELL_LAWS) and the laws of cube.LAWS whose groups, read in bits, land there (a law with several
groups is named at the latest of them).

With k_B a count too (cube.over_the_tick), the tree is the line tick^a: the tick, then tick/tick = tick^0 (where the
bit lands: the bit is the tick's first branch), then bit/tick = tick^-1 (energy, mass: flips per tick) and tick^2.
"""
from __future__ import annotations

from dataclasses import dataclass

from physics.math import cube as C

TICK = (1, 0)
BIT = (0, 1)


@dataclass(frozen=True)
class Node:
    cell: tuple[int, ...]                                   # (a, k): tick^a bit^k; (a,) on the line
    generation: int
    parents: tuple[tuple[int, ...], tuple[int, ...], str] | None    # (left, right, "times" or "over"); None for 0, 1
    quantities: tuple[str, ...] = ()
    laws: tuple[str, ...] = ()
    cell_law: str = ""


def _grow(seeds: list[tuple[tuple[int, ...], int]], depth: int, named=lambda cell: True
          ) -> list[tuple[tuple[int, ...], int, tuple | None]]:
    """the cells made by products and quotients, generation by generation, from the seeds (cell, generation); of the
    pairs that first make a cell, the parents kept are named ones if there are, then the earliest, then the first in
    order (a cell has many parentages; the generation does not depend on the choice)"""
    made: dict[tuple[int, ...], tuple[int, tuple | None]] = {c: (g, None) for c, g in seeds}
    start = max(g for _, g in seeds) + 1
    for n in range(start, depth + 1):
        earlier = sorted(made, key=lambda c: (made[c][0], c))
        new: dict[tuple[int, ...], tuple] = {}
        for x in earlier:
            for y in earlier:
                for op, z in (("times", tuple(p + q for p, q in zip(x, y))), ("over", tuple(p - q for p, q in zip(x, y)))):
                    if z in made:
                        continue
                    key = (not named(x)) + (not named(y)), made[x][0] + made[y][0]
                    if z not in new or key < new[z][0]:
                        new[z] = (key, (x, y, op))
        for z, (_, par) in new.items():
            made[z] = (n, par)
    return [(c, g, p) for c, (g, p) in sorted(made.items(), key=lambda kv: (kv[1][0], kv[0]))]


def _laws_at() -> dict[tuple[int, int], tuple[str, ...]]:
    """each law of cube.LAWS at the cell of its groups read in bits; a law of several groups at its farthest group"""
    out: dict[tuple[int, int], list[str]] = {}
    for name in C.LAWS:
        cells = C.law_over_tick_and_bit(name, bits=True)
        far = max(cells, key=lambda c: (abs(c[0]) + abs(c[1]), c))
        out.setdefault(far, []).append(name)
    return {c: tuple(v) for c, v in out.items()}


def law_cells(name: str) -> tuple[tuple[int, int], ...]:
    """the cells of a law's groups, read in bits"""
    return C.law_over_tick_and_bit(name, bits=True)


def tick_and_bit_tree(depth: int) -> tuple[Node, ...]:
    """the tree to the given generation: the tick at 0, the bit at 1, products and quotients after; each node named"""
    laws = _laws_at()
    out = []
    def named(cell):
        return any(C.over_tick_and_bit(q) == cell for q in C.QUANTITIES)
    for cell, g, par in _grow([(TICK, 0), (BIT, 1)], depth, named):
        qs = tuple(q for q in C.QUANTITIES if C.over_tick_and_bit(q) == cell)
        out.append(Node(cell, g, par, qs, laws.get(cell, ()), C.CELL_LAWS.get(cell, "") if qs else ""))
    return tuple(out)


def first_generation_of_quantities(depth: int) -> dict[str, int]:
    """the generation at which each quantity of cube.QUANTITIES first appears"""
    return {q: n.generation for n in tick_and_bit_tree(depth) for q in n.quantities}


def first_generation_of_laws(depth: int) -> dict[str, int]:
    """the generation at which each law of cube.LAWS is whole: the latest of its groups' cells (read in bits)"""
    gen = {n.cell: n.generation for n in tick_and_bit_tree(depth)}
    return {name: max(gen[c] for c in law_cells(name)) for name in C.LAWS}


def on_the_line(cell: tuple[int, int]) -> tuple[int]:
    """a cell of the two-axis tree on the line, k_B a count: tick^a bit^k -> tick^a"""
    return (cell[0],)


def tick_tree(depth: int) -> tuple[Node, ...]:
    """the tree with k_B a count (one unit, the tick): the tick at 0; at 1 the tick's first branch, tick/tick = tick^0,
    where the bit lands; products and quotients after. Named by the quantities whose tick exponent (cube.over_the_tick)
    is the node's."""
    out = []
    for cell, g, par in _grow([((1,), 0), ((0,), 1)], depth):
        if cell == (0,):
            par = ((1,), (1,), "over")                      # the bit's place: the tick over itself
        qs = tuple(q for q in C.QUANTITIES if C.over_the_tick(q) == cell[0])
        out.append(Node(cell, g, par, qs))
    return tuple(out)


def by_generation(depth: int) -> list[tuple[int, list[tuple[tuple[int, ...], str]]]]:
    """the tree printed by generation: [(generation, [(cell, first name)])], the first name a quantity, else a law"""
    rows: dict[int, list] = {}
    for n in tick_and_bit_tree(depth):
        name = (n.quantities or n.laws or ("",))[0]
        rows.setdefault(n.generation, []).append((n.cell, name))
    return sorted(rows.items())

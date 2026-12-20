"""The tree of the tick and the bit (run 2778): the quantities grown from 0 and 1, generation by generation.

The owner, 16 Dec: "You start with a tick and it creates a bit. And then you have a tick and a bit, and then you can combine
them again and again and again, and out pops all of physics."

The owner, 18 Dec: "the root is actually a 0. And then the first distinction is the 1. And we have a whole box for 1. But I
don't know the contents of the box. So first 0, and then the first distinction is a 1. And with 0 and 1, we have both the
bit and the tick at the same time. So these are the roots of our universe based on 0 and 1."

    generation 0     the 0, nothing             no cell
    generation 1     the 1, the first distinction   tick^0 bit^0: the pure number, and with it action and velocity
                                                    (hbar and c counts) and every law that is a pure number in bits
    generation 2     the tick and the bit, together, both branches of the 1   (a tick is an empty bit: alpha + omega = 1)
    generation n     x y and x / y for every two nodes x, y of earlier generations, where the cell is new

A node is a cell tick^a bit^k (cube.over_tick_and_bit: c and hbar counts), with its generation (the depth at which it is
first made), the two parents and the operation that first made it, and its names: the quantities of cube.QUANTITIES,
the cell's law (cube.CELL_LAWS) and the laws of cube.LAWS whose groups, read in bits, land there (a law with several
groups is named at the latest of them).

With k_B a count too (cube.over_the_tick), the tree is the line tick^a: the 0, then the 1, tick^0 (where the bit lands:
with k_B a count the bit is a pure number), then the tick, then 1/tick (energy, mass: bits per tick, flips per tick) and
tick^2.
"""
from __future__ import annotations

from dataclasses import dataclass

from physics.math import cube as C

ZERO = ()                          # the root: nothing, no cell
ONE = (0, 0)                       # the first distinction: tick^0 bit^0, the pure number
TICK = (1, 0)
BIT = (0, 1)


@dataclass(frozen=True)
class Node:
    cell: tuple[int, ...]                                   # (a, k): tick^a bit^k; (a,) on the line; () the 0
    generation: int
    parents: tuple[tuple[int, ...], tuple[int, ...], str] | None    # (left, right, "times" or "over"); None for the roots
    quantities: tuple[str, ...] = ()
    laws: tuple[str, ...] = ()
    cell_law: str = ""
    branch_of: tuple[int, ...] | None = None                # a root's branch: the 1 of the 0, the tick and the bit of the 1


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
    """the tree to the given generation: the 0 at 0 (no cell), the 1 at 1 (the first distinction, tick^0 bit^0, its box
    holding the pure number's quantities and laws), the tick and the bit together at 2, products and quotients after;
    each node named"""
    laws = _laws_at()
    out = [Node(ZERO, 0, None)]
    branch = {ONE: ZERO, TICK: ONE, BIT: ONE}
    def named(cell):
        return any(C.over_tick_and_bit(q) == cell for q in C.QUANTITIES)
    for cell, g, par in _grow([(ONE, 1), (TICK, 2), (BIT, 2)], depth, named):
        if g > depth:
            continue
        qs = tuple(q for q in C.QUANTITIES if C.over_tick_and_bit(q) == cell)
        out.append(Node(cell, g, par, qs, laws.get(cell, ()), C.CELL_LAWS.get(cell, "") if qs else "",
                        branch.get(cell)))
    return tuple(out)


def first_generation_of_quantities(depth: int) -> dict[str, int]:
    """the generation at which each quantity of cube.QUANTITIES first appears"""
    return {q: n.generation for n in tick_and_bit_tree(depth) for q in n.quantities}


def box_of_one(depth: int = 1) -> Node:
    """the 1's box (the owner, 18 Dec: "we have a whole box for 1. But I don't know the contents of the box"): the node of
    the cell tick^0 bit^0, with what sits there: the pure number, action and velocity, and the laws that are pure
    numbers in bits"""
    return next(n for n in tick_and_bit_tree(depth) if n.cell == ONE)


def first_generation_of_laws(depth: int) -> dict[str, int]:
    """the generation at which each law of cube.LAWS is whole: the latest of its groups' cells (read in bits)"""
    gen = {n.cell: n.generation for n in tick_and_bit_tree(depth)}
    return {name: max(gen[c] for c in law_cells(name)) for name in C.LAWS}


def on_the_line(cell: tuple[int, int]) -> tuple[int]:
    """a cell of the two-axis tree on the line, k_B a count: tick^a bit^k -> tick^a; the 0 stays the 0"""
    return tuple(cell[:1])


def tick_tree(depth: int) -> tuple[Node, ...]:
    """the tree with k_B a count (one unit, the tick): the 0 at 0; at 1 the 1, tick^0, where the bit lands (with k_B a
    count the bit is a pure number); the tick at 2; products and quotients after. Named by the quantities whose tick
    exponent (cube.over_the_tick) is the node's."""
    out = [Node(ZERO, 0, None)]
    branch = {(0,): ZERO, (1,): (0,)}
    for cell, g, par in _grow([((0,), 1), ((1,), 2)], depth):
        if g > depth:
            continue
        qs = tuple(q for q in C.QUANTITIES if C.over_the_tick(q) == cell[0])
        out.append(Node(cell, g, par, qs, branch_of=branch.get(cell)))
    return tuple(out)


def by_generation(depth: int) -> list[tuple[int, list[tuple[tuple[int, ...], str]]]]:
    """the tree printed by generation: [(generation, [(cell, first name)])], the first name a quantity, else a law;
    the 0 is named "nothing" """
    rows: dict[int, list] = {}
    for n in tick_and_bit_tree(depth):
        name = "nothing" if n.cell == ZERO else (n.quantities or n.laws or ("",))[0]
        rows.setdefault(n.generation, []).append((n.cell, name))
    return sorted(rows.items())

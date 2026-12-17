"""The tree of the tick and the bit (run 2778, the owner, 16 Dec: "it's more like a tree. You start with a tick and it creates a
bit. And then you have a tick and a bit, and then you can combine them again and again and again, and out pops all of
physics"). LEVEL 1 (laws and guards, fast; nothing measured).

The tree: the root is the tick, tick^1 bit^0; generation 1 is the bit the tick creates (a tick is an empty bit,
alpha + omega = 1); generation n holds every product and quotient of two nodes of earlier generations that is new. A node
is a cell tick^a bit^k (cube.over_tick_and_bit), named by the quantities (cube.QUANTITIES), the cell's law
(cube.CELL_LAWS) and the laws of cube.LAWS, read in bits, that land on it.

Targets (the list comes first; a miss stays an expected failure stating the target):
  1  every quantity of QUANTITIES and every law of LAWS appears in the tree by a stated, small generation
  2  no cell with bit^2 or bit^-2 is ever named; whether the tree's rule forbids them or only no law sits there
  3  the generation at which each named quantity first appears; history's order (time, length, energy and mass,
     temperature) as a guide
  4  with k_B a count the tree is the line tick^a and the bit its first branch; which picture the package forces
"""
from __future__ import annotations

from fractions import Fraction

from physics.math import cube as C
from physics.tests.targets import expected_failure, run_module


def _tree():
    from physics.math import tree
    return tree.tick_and_bit_tree(4)


def _generation_of(cell):
    return {n.cell: n.generation for n in _tree()}[cell]


# ---------------------------------------------------------------- the tree's growth

def test_the_tree_grows_from_the_tick_and_the_bit_it_creates() -> None:
    """Target (the owner, 16 Dec): the root is the tick alone; generation 1 is the bit alone; generation 2 is every product and
    quotient of the two: tick^2 (area), bit^2, tick bit (inverse temperature), tick/bit, bit/tick (entropy rate) and
    tick/tick (the pure number). Every later node has two parents of earlier generations and the operation that made it."""
    nodes = _tree()
    by_gen = {}
    for n in nodes:
        by_gen.setdefault(n.generation, set()).add(n.cell)
    assert by_gen[0] == {(1, 0)} and by_gen[1] == {(0, 1)}
    assert by_gen[2] == {(2, 0), (0, 2), (1, 1), (1, -1), (-1, 1), (0, 0)}
    for n in nodes:
        if n.generation < 2:
            assert n.parents is None
            continue
        left, right, op = n.parents
        g = {m.cell: m.generation for m in nodes}
        assert g[left] < n.generation and g[right] < n.generation
        assert op in ("times", "over")
        assert n.cell == tuple(x + y if op == "times" else x - y for x, y in zip(left, right))


# ---------------------------------------------------------------- 1: every quantity and every law, by a small generation

def test_every_quantity_and_every_law_appears_by_generation_four() -> None:
    """Target: every quantity of cube.QUANTITIES and every law of cube.LAWS (each group read in bits, S in bits and
    eps = k_B T ln 2) lands on a node of the tree by generation 4. Time and length at 0 (c a count), entropy 1, area 2,
    energy, mass, momentum, frequency, temperature, force and curvature 3, energy density 4; of the laws, Hawking's
    luminosity (tick^-4) is the last, at 4."""
    nodes = _tree()
    named_q = {q for n in nodes for q in n.quantities}
    named_l = {law for n in nodes for law in n.laws}
    assert named_q == set(C.QUANTITIES)
    assert named_l == set(C.LAWS)
    from physics.math import tree
    q = tree.first_generation_of_quantities(4)
    assert {k: q[k] for k in ("time", "length", "entropy", "area", "energy", "mass", "momentum", "frequency",
                               "temperature", "force", "curvature", "energy density")} == {
        "time": 0, "length": 0, "entropy": 1, "area": 2, "energy": 3, "mass": 3, "momentum": 3, "frequency": 3,
        "temperature": 3, "force": 3, "curvature": 3, "energy density": 4}
    laws = tree.first_generation_of_laws(4)
    assert max(laws.values()) == 4 and {k for k, v in laws.items() if v == 4} == {"Hawking luminosity"}
    assert laws["Newton"] == laws["Planck length"] == 2 and laws["Compton"] == laws["Dirac"] == 2
    assert laws["Einstein"] == 2 and laws["Hawking temperature"] == laws["Hawking lifetime"] == 3


# ---------------------------------------------------------------- 2: no cell with two bits is named

def test_no_cell_with_two_bits_is_named() -> None:
    """Target (run 2777's empty cells): no quantity, no cell law and no law in bits sits at bit^2 or bit^-2. The tree's
    rule does not forbid them: bit times bit makes bit^2 at generation 2 and the pure number over it bit^-2 at
    generation 3. Only no law sits there: a bit counts by adding (S = log2 W, two systems W1 W2, bits S1 + S2), so a law
    multiplies a bit by a count, never by a bit. With k_B kept as a unit (not in bits), the one law group off bit^-1..1
    is Stefan-Boltzmann's k_B^4, at bit^4, whose T^4 carries bit^-4 back."""
    nodes = {n.cell: n for n in _tree()}
    assert nodes[(0, 2)].generation == 2 and nodes[(0, -2)].generation == 3
    for cell, n in nodes.items():
        if abs(cell[1]) == 2:
            assert not n.quantities and not n.laws and not n.cell_law, cell
    off = {name for name in C.LAWS for (_, k) in C.law_over_tick_and_bit(name) if abs(k) > 1}
    assert off == {"Stefan-Boltzmann"}
    assert C.law_over_tick_and_bit("Stefan-Boltzmann") == ((0, 4),)
    assert all(abs(k) <= 1 for q in C.QUANTITIES for k in [C.over_tick_and_bit(q)[1]])


# ---------------------------------------------------------------- 3: the generations against history

def test_the_quantities_first_appear_by_generation_as_tabulated() -> None:
    """Target: the generation of every quantity, stated in full. Velocity and action are counts (c and hbar, tick^0), so
    they come with the pure number at 2, not with time."""
    from physics.math import tree
    q = tree.first_generation_of_quantities(4)
    assert q == {
        "time": 0, "length": 0,
        "entropy": 1, "information": 1, "heat capacity": 1,
        "pure number": 2, "action": 2, "velocity": 2, "area": 2, "time squared": 2,
        "inverse temperature": 2, "entropy per energy": 2, "entropy rate": 2,
        "energy": 3, "mass": 3, "momentum": 3, "frequency": 3, "acceleration": 3, "temperature": 3,
        "energy per bit": 3, "force": 3, "power": 3, "curvature": 3, "mass squared": 3, "volume": 3, "entropy flux": 3,
        "inverse entropy": 3,
        "energy density": 4,
    }


@expected_failure("time and length come together at generation 0 (c is a count, one link a tick) and energy and "
                  "temperature together at 3; entropy, the latest of history's four (1865), is at 1: the tree's order "
                  "is not history's")
def test_the_tree_grows_in_historys_order() -> None:
    """Target (a guide, the owner's brief): time first, then length, then energy and mass, then temperature: each a later
    generation than the one before."""
    from physics.math import tree
    q = tree.first_generation_of_quantities(4)
    assert q["time"] < q["length"] < q["energy"] == q["mass"] < q["temperature"]


# ---------------------------------------------------------------- 4: the one-step move

def test_with_the_bit_a_count_the_tree_is_the_line_and_the_bit_its_first_branch() -> None:
    """Target (run 2777 item 7: k_B a count, the base one unit): the tree collapses onto the line tick^a. Its root is the
    tick, its generation 1 is tick/tick, tick^0, where the bit lands (the bit is the tick's first branch), and energy,
    mass, frequency at tick^-1 come at generation 2 as bit/tick: bits per tick, the walk's flips per tick
    (m = (pi/2) flips a tick, hand_flip), one generation before the two-axis tree has them. Every node of the
    two-axis tree projects onto a node of the line no later."""
    from physics.math import tree
    line = {n.cell: n.generation for n in tree.tick_tree(4)}
    assert line[(1,)] == 0 and line[(0,)] == 1 and line[(-1,)] == 2 and line[(2,)] == 2
    assert {c for c, g in line.items() if g == 2} == {(2,), (-1,)}
    two = {n.cell: n.generation for n in _tree()}
    assert all(line[(a,)] <= g for (a, _), g in two.items())
    assert two[(-1, 0)] == 3 and two[(-1, 1)] == 2                          # bit/tick: entropy rate with k_B a unit
    assert C.over_the_tick("k_B") == 0 and C.over_the_tick("energy") == -1


def test_the_package_forces_the_line() -> None:
    """Target (rule: the machine only ticks): the package's bits are counts of ticks, so the bit is not a second unit.
    Every root's day reads E empty ticks and Q ticks with a bit, E + Q = 30, and omega = Q/30 is a pure fraction; c,
    hbar and k_B span the kernel of the projection onto the tick with index 1 (cube.kernel_index_of_the_counts); the
    walk's mass is (pi/2) flips per tick, a count per tick. The two-axis tree is the line with the bit's place
    labelled (entropy against number), the SI's k_B; the bit lands on the line's first branch, tick/tick."""
    from physics.math.counts import DAY
    from physics.math.e8 import ROOTS
    from physics.math import tree
    from physics.modem import readout
    for r in ROOTS:
        e, q = readout.counts(r)
        assert e + q == DAY and isinstance(Fraction(q, DAY), Fraction)
    assert C.kernel_index_of_the_counts() == 1
    assert {n.cell: n.generation for n in tree.tick_tree(1)}[tree.on_the_line((0, 1))] == 1


def main() -> int:
    return run_module(globals())


if __name__ == "__main__":
    raise SystemExit(main())

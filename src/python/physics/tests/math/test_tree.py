"""The tree of the tick and the bit (run 2778, the owner, 16 Dec: "it's more like a tree. You start with a tick and it creates a
bit. And then you have a tick and a bit, and then you can combine them again and again and again, and out pops all of
physics"; 18 Dec: "the root is actually a 0. And then the first distinction is the 1. ... with 0 and 1, we have both the
bit and the tick at the same time. So these are the roots of our universe based on 0 and 1"). LEVEL 1 (laws and guards,
fast; nothing measured).

The tree: the root is the 0, nothing, no cell; generation 1 is the 1, the first distinction, the cell tick^0 bit^0 that
holds the pure number; generation 2 is the tick and the bit together, both branches of the 1; generation n holds every
product and quotient of two nodes of earlier generations that is new. A node is a cell tick^a bit^k
(cube.over_tick_and_bit), named by the quantities (cube.QUANTITIES), the cell's law (cube.CELL_LAWS) and the laws of
cube.LAWS, read in bits, that land on it.

Targets (the list comes first; a miss stays an expected failure stating the target):
  0  the roots: the 0 at generation 0, the 1 at 1, the tick and the bit together at 2; the 1's box holds its contents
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
    return tree.tick_and_bit_tree(5)


def _generation_of(cell):
    return {n.cell: n.generation for n in _tree()}[cell]


# ---------------------------------------------------------------- the tree's growth

def test_the_tree_grows_from_0_and_1() -> None:
    """Target (the owner, 18 Dec: "the root is actually a 0. And then the first distinction is the 1. ... So first 0, and then
    the first distinction is a 1. And with 0 and 1, we have both the bit and the tick at the same time"): generation 0 is
    the 0 alone, nothing, no cell; generation 1 is the 1 alone, the first distinction, the cell tick^0 bit^0, a branch of
    the 0; generation 2 is the tick and the bit together, both branches of the 1; generation 3 is every product and
    quotient of the 1, the tick and the bit that is new: tick^2 (area), bit^2, tick.bit (inverse temperature),
    tick/bit, bit/tick (entropy rate), 1/tick (energy, mass) and 1/bit. Every later node has two parents of earlier
    generations and the operation that made it."""
    from physics.math import tree
    nodes = _tree()
    by_gen = {}
    for n in nodes:
        by_gen.setdefault(n.generation, set()).add(n.cell)
    assert by_gen[0] == {()} and tree.ZERO == ()
    assert by_gen[1] == {(0, 0)} and tree.ONE == (0, 0)
    assert by_gen[2] == {(1, 0), (0, 1)}
    assert by_gen[3] == {(2, 0), (0, 2), (1, 1), (1, -1), (-1, 1), (-1, 0), (0, -1)}
    at = {n.cell: n for n in nodes}
    assert not at[()].quantities and not at[()].laws and at[()].branch_of is None
    assert at[(0, 0)].branch_of == () and at[(1, 0)].branch_of == at[(0, 1)].branch_of == (0, 0)
    g = {m.cell: m.generation for m in nodes}
    for n in nodes:
        if n.generation < 3:
            assert n.parents is None
            continue
        assert n.branch_of is None
        left, right, op = n.parents
        assert g[left] < n.generation and g[right] < n.generation
        assert op in ("times", "over")
        assert n.cell == tuple(x + y if op == "times" else x - y for x, y in zip(left, right))


def test_the_box_of_1_holds_the_pure_number_and_its_laws() -> None:
    """Target (the owner, 18 Dec: "we have a whole box for 1. But I don't know the contents of the box"): the 1 is the cell
    tick^0 bit^0, and its box holds what sits there: the pure number, action (hbar) and velocity (c), the cell's law
    (hbar and c are counts) and every law of cube.LAWS whose groups, read in bits, are all pure numbers, eighteen of
    them, Dirac's, Schroedinger's, Heisenberg's, Coulomb's and Planck's law among them."""
    from physics.math import tree
    one = {n.cell: n for n in _tree()}[tree.ONE]
    assert tree.box_of_one() == one
    assert one.quantities == ("pure number", "action", "velocity")
    assert one.cell_law == C.CELL_LAWS[(0, 0)]
    pure = {name for name in C.LAWS if set(tree.law_cells(name)) == {(0, 0)}}
    assert set(one.laws) == pure and len(one.laws) == 18
    assert {"Dirac", "Schroedinger", "Heisenberg", "Coulomb", "Planck's law"} <= set(one.laws)
    assert all(v == 1 for k, v in tree.first_generation_of_laws(5).items() if k in pure)


# ---------------------------------------------------------------- 1: every quantity and every law, by a small generation

def test_every_quantity_and_every_law_appears_by_generation_five() -> None:
    """Target: every quantity of cube.QUANTITIES and every law of cube.LAWS (each group read in bits, S in bits and
    eps = k_B T ln 2) lands on a node of the tree by generation 5, one later than when the tick was the root (the 0 and the
    1 come first; the tick and the bit are born together). The pure number, action and velocity at 1 (c and hbar
    counts), time and length at 2 with entropy, area, energy, mass, momentum and frequency 3, temperature, force and
    curvature 4, energy density 5; of the laws, eighteen are whole at the 1, and Hawking's luminosity (1/tick^4) is the
    last, at 5."""
    nodes = _tree()
    named_q = {q for n in nodes for q in n.quantities}
    named_l = {law for n in nodes for law in n.laws}
    assert named_q == set(C.QUANTITIES)
    assert named_l == set(C.LAWS)
    from physics.math import tree
    q = tree.first_generation_of_quantities(5)
    assert {k: q[k] for k in ("pure number", "time", "length", "entropy", "area", "energy", "mass", "momentum",
                               "frequency", "temperature", "force", "curvature", "energy density")} == {
        "pure number": 1, "time": 2, "length": 2, "entropy": 2, "area": 3, "energy": 3, "mass": 3, "momentum": 3,
        "frequency": 3, "temperature": 4, "force": 4, "curvature": 4, "energy density": 5}
    laws = tree.first_generation_of_laws(5)
    assert max(laws.values()) == 5 and {k for k, v in laws.items() if v == 5} == {"Hawking luminosity"}
    assert laws["Newton"] == laws["Planck length"] == laws["Einstein"] == 3
    assert laws["Compton"] == laws["Dirac"] == 1
    assert laws["Hawking temperature"] == laws["Hawking lifetime"] == 4


# ---------------------------------------------------------------- 2: no cell with two bits is named

def test_no_cell_with_two_bits_is_named() -> None:
    """Target (run 2777's empty cells): no quantity, no cell law and no law in bits sits at bit^2 or bit^-2. The tree's
    rule does not forbid them: bit times bit makes bit^2 at generation 2 and the pure number over it bit^-2 at
    generation 4. Only no law sits there: a bit counts by adding (S = log2 W, two systems W1 W2, bits S1 + S2), so a law
    multiplies a bit by a count, never by a bit. With k_B kept as a unit (not in bits), the one law group off bit^-1..1
    is Stefan-Boltzmann's k_B^4, at bit^4, whose T^4 carries bit^-4 back."""
    nodes = {n.cell: n for n in _tree()}
    assert nodes[(0, 2)].generation == 3 and nodes[(0, -2)].generation == 4
    for cell, n in nodes.items():
        if cell and abs(cell[1]) == 2:
            assert not n.quantities and not n.laws and not n.cell_law, cell
    off = {name for name in C.LAWS for (_, k) in C.law_over_tick_and_bit(name) if abs(k) > 1}
    assert off == {"Stefan-Boltzmann"}
    assert C.law_over_tick_and_bit("Stefan-Boltzmann") == ((0, 4),)
    assert all(abs(k) <= 1 for q in C.QUANTITIES for k in [C.over_tick_and_bit(q)[1]])


# ---------------------------------------------------------------- 3: the generations against history

def test_the_quantities_first_appear_by_generation_as_tabulated() -> None:
    """Target: the generation of every quantity, stated in full. Velocity and action are counts (c and hbar, tick^0
    bit^0), so they sit in the 1's box with the pure number, before the tick and the bit."""
    from physics.math import tree
    q = tree.first_generation_of_quantities(5)
    assert q == {
        "pure number": 1, "action": 1, "velocity": 1,
        "time": 2, "length": 2, "entropy": 2, "information": 2, "heat capacity": 2,
        "energy": 3, "mass": 3, "momentum": 3, "frequency": 3, "acceleration": 3, "area": 3, "time squared": 3,
        "inverse temperature": 3, "entropy per energy": 3, "entropy rate": 3, "inverse entropy": 3,
        "force": 4, "power": 4, "curvature": 4, "mass squared": 4, "volume": 4, "temperature": 4, "energy per bit": 4,
        "entropy flux": 4,
        "energy density": 5,
    }


@expected_failure("time and length come together at generation 2 (c is a count, one link a tick), with entropy, "
                  "the latest of history's four (1865); energy and mass at 3, temperature at 4: the tree's order is "
                  "not history's")
def test_the_tree_grows_in_historys_order() -> None:
    """Target (a guide, the owner's brief): time first, then length, then energy and mass, then temperature: each a later
    generation than the one before."""
    from physics.math import tree
    q = tree.first_generation_of_quantities(5)
    assert q["time"] < q["length"] < q["energy"] == q["mass"] < q["temperature"]


# ---------------------------------------------------------------- 4: the one-step move

def test_with_the_bit_a_count_the_tree_is_the_line_and_the_bit_lands_on_the_1() -> None:
    """Target (run 2777 item 7: k_B a count, the base one unit; the owner, 18 Dec: first 0, then 1): the tree collapses onto
    the line tick^a. Its root is the 0, no cell; its generation 1 is the 1, tick^0, where the bit lands (with k_B a count
    the bit is a pure number); generation 2 is the tick; energy, mass and frequency at 1/tick come at generation 3 with
    tick^2, as in the two-axis tree. Every node of the two-axis tree projects onto a node of the line no later."""
    from physics.math import tree
    line = {n.cell: n.generation for n in tree.tick_tree(5)}
    assert line[()] == 0 and line[(0,)] == 1 and line[(1,)] == 2 and line[(-1,)] == 3 and line[(2,)] == 3
    assert {c for c, g in line.items() if g == 3} == {(2,), (-1,)}
    at = {n.cell: n for n in tree.tick_tree(5)}
    assert at[(0,)].branch_of == () and at[(1,)].branch_of == (0,)
    two = {n.cell: n.generation for n in _tree()}
    assert all(line[tree.on_the_line(c)] <= g for c, g in two.items())
    assert two[(-1, 0)] == 3 and two[(-1, 1)] == 3                          # bit/tick: entropy rate with k_B a unit
    assert C.over_the_tick("k_B") == 0 and C.over_the_tick("energy") == -1


def test_the_package_forces_the_line() -> None:
    """Target (rule: the machine only ticks): the package's bits are counts of ticks, so the bit is not a second unit.
    Every root's day reads E empty ticks and Q ticks with a bit, E + Q = 30, and omega = Q/30 is a pure fraction; c,
    hbar and k_B span the kernel of the projection onto the tick with index 1 (cube.kernel_index_of_the_counts); the
    walk's mass is (pi/2) flips per tick, a count per tick. The two-axis tree is the line with the bit's place
    labelled (entropy against number), the SI's k_B; the bit lands on the line's 1, tick^0."""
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

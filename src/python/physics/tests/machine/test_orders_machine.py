"""The order of the nine reflections: the obvious or all (run 2775; physics.math.e8.orders). Level 1.

The machine's part of tests/math/e8/test_orders.py (18 Dec: math reads nothing of physics, and a test that reads the
machine stands under tests/machine); the math stays in tests/math/e8/test_orders.py."""
from __future__ import annotations

import sys
from collections import Counter

import numpy as np

from physics.machine import tick
from physics.math.e8 import coxeter
from physics.math.e8 import THETA, inner
from physics.math.e8 import orders as O
from physics.tests.targets import expected_failure, run_module
from physics.tests.math.e8.test_orders import _ALL


_STD = tick.STANDARD_ORDER


# ---------------------------------------------------------------- the orders

def test_the_orders_are_the_orientations_of_e9s_diagram() -> None:
    """The 256 application orders are the orientations of E9's eight joins, read off the diagram (node 0 joins the
    node theta pairs with); the same list as machine.tick.all_orders, and each gives the tick of the machine."""
    assert len(O.JOINS) == 8 and (0, 8) in O.JOINS
    assert _ALL == coxeter.all_orders() and len(_ALL) == 2 ** 8
    for o in _ALL[::17] + [_STD, tick.LITERAL_ORDER]:
        assert (O.tick(o) == tick.tick_matrix(o)).all()
    assert len({O.join_signs(o) for o in _ALL}) == 256


# ---------------------------------------------------------------- target 1: all, label-free

def test_target_all_every_label_free_fact_holds_in_all_256_orders() -> None:
    """Target "all": every label-free fact (counts, rings, bits; 20 or more, each tested in the standard order where
    orders.label_free_facts says) is the same in all 256 orders of the nine reflections."""
    std = O.label_free_facts(_STD)
    assert len(std) >= 20
    for o in _ALL:
        got = O.label_free_facts(o)
        assert got == std, (o, {k for k in std if got[k] != std[k]})


# ---------------------------------------------------------------- target 2: all, names

def test_every_tick_is_the_standard_one_turned_by_an_element_fixing_theta() -> None:
    """w_o = g w g^-1 with g theta = theta and g keeping E8's form; then bits_o(a) = bits(g^-1 a) on all 240 roots
    and every tick, and the day vector is carried: b_o = g b."""
    w = O.tick(_STD)
    C = O.CARTAN
    for o in _ALL:
        g = O.conjugator(o)
        gi = O.inverse(g)
        assert tuple(g @ np.array(THETA)) == THETA
        assert (g.T @ C @ g == C).all()
        assert (g @ w @ gi == O.tick(o)).all()
        bo, bs = O.bits_table(o), O.bits_table(_STD)
        idx = O.carried_index(o)
        assert (bo == bs[idx]).all()
        assert O.day_vector(o) == tuple(int(x) for x in g @ np.array(O.day_vector(_STD)))


# ---------------------------------------------------------------- target 3: obvious

def test_the_obvious_orders_are_named_by_the_diagram_alone() -> None:
    """The diagram names, by its shape alone: the bipartite element (its two classes of commuting nodes, each
    class's product an involution; every node a source or a sink: exactly 2 orders, inverse to each other) and, for
    each node v, the one order with v the only source ("out from v") and the one with v the only sink ("in to v").
    The order in use is out from the hub (the one node of E9's tree with three joins); the paper's literal
    s_0 s_1 ... s_8 as a matrix is out from node 8; the storeys' own numbering 1 .. 8, 0 is in to the closing node."""
    A, B = O.CLASSES
    assert sorted(A + B) == list(range(9)) and all((u in A) != (v in A) for u, v in O.JOINS)
    bip = [o for o in _ALL if O.is_bipartite(o)]
    assert len(bip) == 2 and O.same_tick(bip[0], O.reverse(bip[1]))
    assert O.hub() == 4
    assert O.same_tick(_STD, O.out_from(4))
    assert O.same_tick(tick.LITERAL_ORDER, O.out_from(8))
    assert O.same_tick(tuple(range(1, 9)) + (0,), O.in_to(0))
    for v in range(9):
        assert sum(1 for o in _ALL if O.sources(o) == (v,)) == 1
        assert O.same_tick(O.in_to(v), O.reverse(O.out_from(v)))


def test_what_each_obvious_order_changes() -> None:
    """Against the order in use: each obvious order's classes of counts (as sets of roots), day vector, the names
    the written dictionary gets wrong, and whether its tick keeps the written hypercharge. Predicted before the run:
    every one moves the classes and fails the written dictionary; none moves a label-free fact."""
    table = O.obvious_table(_STD)
    assert set(table) == {"bipartite", "literal (out from node 8)", "in to the closing node", "out from the hub"}
    hub = table["out from the hub"]
    assert hub["same classes"] and hub["written names wrong"] == 0
    for name, row in table.items():
        if name == "out from the hub":
            continue
        assert not row["same classes"], name
        assert row["written names wrong"] > 0, name
        assert row["label-free facts as standard"], name


@expected_failure("the order in use is out from the hub, not the bipartite element the theory calls canonical "
                  "(Steinberg 1959, Kostant 1959): the two give different classes and the written names fail under "
                  "the bipartite one (run 2775)")
def test_target_obvious_the_order_in_use_is_the_bipartite_element() -> None:
    """Target "obvious", the canonical one: the order in use is the bipartite Coxeter element (one class of commuting
    nodes, then the other; no order inside a class), the one Steinberg and Kostant use."""
    assert O.is_bipartite(_STD)


def test_obvious_the_order_in_use_has_a_reason_no_other_order_has() -> None:
    """Target "obvious", the reason: out from the hub is the only one of the 256 whose single source is the one node
    of E9's tree with three joins, and the only one in which the tick is the hub's reflection, then the three arms'
    Coxeter elements (which commute), then the closing node: w = s_0 (c_A4 c_A2 c_A1) s_4 (CRY-1634)."""
    hubs = [o for o in _ALL if O.sources(o) == (O.hub(),)]
    assert hubs == [o for o in _ALL if O.same_tick(o, _STD)] and len(hubs) == 1
    arms = [o for o in _ALL if O.is_hub_then_arms(o)]
    assert len(arms) == 1 and O.same_tick(arms[0], _STD)


def test_reversing_the_order_runs_the_stack_the_other_way_and_keeps_the_names() -> None:
    """The reverse order is the inverse tick: the same rings, the same classes, the same day vector b (with
    <b, theta> = +1 in every order) and so the same charges; on the stack the level moves by -f in one and +f in
    the other (128 and 128). Particle and antiparticle (a and -a) are not swapped by the order; they would be only
    if the charge were read off the stack's level instead of off the bits."""
    signs = Counter(O.stack_sign(o) for o in _ALL)
    assert signs == Counter({1: 128, -1: 128})
    for o in _ALL:
        r = O.reverse(o)
        assert (O.tick(r) == O.inverse(O.tick(o))).all()
        assert O.stack_sign(r) == -O.stack_sign(o)
        assert O.day_vector(r) == O.day_vector(o) and inner(O.day_vector(o), THETA) == 1
    assert O.stack_sign(_STD) == 1


def main() -> int:
    return run_module(globals())


if __name__ == "__main__":
    sys.exit(main())

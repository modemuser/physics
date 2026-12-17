"""The order of the nine reflections: the obvious or all (run 2775; physics.math.e8.orders). Level 1.

The owner (16 Dec): "the order of 9 reflections. Why did we pick that one? One of our main tenets, how we build this
structure in the framework, is either the obvious or all."

The tick is w = the nine reflections of E9's diagram once each. Orders that agree on the direction of each of the
diagram's eight joins give the same w (CRY-258), so there are 2^8 = 256 ticks, one per orientation of E9's tree. The
package uses "out from the hub", machine.tick.STANDARD_ORDER = (4, 2, 3, 5, 1, 6, 7, 8, 0) as applied.

The chapter, as targets first:
  1. "All": every label-free fact the package tests in the standard order holds in all 256 orders (a sample of the
     machine's and the modem's facts that read only counts, rings or bits; orders.label_free_facts says where each
     one is tested in the standard order).
  2. "All", for names: every tick is the standard one turned by an element g that fixes theta and keeps the form,
         w_o = g w g^-1,   g theta = theta,   bits_o(a) = bits(g^-1 a),
     so the dictionary carried with g (the name of a in order o is the standard name of g^-1 a) holds in every order
     against the charges the order's own tick reads (Y = -(E + O)/6, T3 = (E - O)/30, Q = T3 + Y, colour on the
     carrier of three). The dictionary AS WRITTEN reads its names off fixed directions (math.kind's CS5, CSB5), not
     off w: where it does not move with g is where the order is put in.
  3. "Obvious": the orders the diagram names by its shape alone (the bipartite element of Steinberg and Kostant;
     a single source or a single sink at one node: out from the hub, in to the closing node, the literal
     s_0 ... s_8 which is out from node 8), and what each changes against the standard order.
  4. The bit of size two: the 60 roots on theta's rings are Q and Qbar; under the order the name follows g; the
     reversed order inverts the tick, keeps the rings and the names, and runs the stack's level the other way.

Run: python -m physics.tests.math.e8.test_orders
"""
from __future__ import annotations

import sys
from collections import Counter

import numpy as np

from physics.machine import tick
from physics.math import e8
from physics.math.e8 import coxeter
from physics.modem import day_sums, readout
from physics.math import kind
from physics.math.e8 import ROOTS, THETA, Root, inner
from physics.math.e8 import orders as O
from physics.observer import dictionary as D
from physics.tests.targets import expected_failure, run_module

_ALL = list(O.orientations())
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


def test_the_label_free_facts_are_the_packages_in_the_standard_order() -> None:
    """The facts read here are the package's own numbers in the standard order (machine.tick, modem.modulation)."""
    f = O.label_free_facts(_STD)
    assert f["order"] == tick.tick_order() == 30
    assert f["rings"] == len(e8.orbits(tick.tick_matrix())) == 23
    assert f["mean square bit"] == readout.mean_square_bit()
    assert O.day_vector(_STD) == day_sums.day_vector()
    assert f["count classes"] == tuple(sorted(Counter(readout.counts(r) for r in ROOTS).items()))
    assert f["ring of nine"] == tuple(sorted(coxeter.ring_lengths_of_nine().items()))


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


def _check(o: tuple[int, ...], carried: bool) -> list:
    """dictionary.check with the order's own readings: names carried with g, or as written."""
    name_of = (lambda r: D.KIND_NAMES[O.carried_kind(r, o)]) if carried else None
    return D.check(name_of=name_of, read=lambda r: O.reading(r, o))


def test_the_orders_reading_is_the_dictionarys_in_the_standard_order() -> None:
    """In the standard order the order's own reading (bits and the carrier of three of w_o) is dictionary.reading."""
    for r in ROOTS:
        x, y = D.reading(r), O.reading(r, _STD)
        assert (x.hypercharge, x.weak_isospin, x.charge, x.colour, x.hand) == (
            y.hypercharge, y.weak_isospin, y.charge, y.colour, y.hand)
    assert _check(_STD, carried=False) == [] and _check(_STD, carried=True) == []


def test_target_all_the_dictionary_carried_with_g_holds_in_every_order() -> None:
    """Target "all", for names: with the names carried by g, every root's textbook row agrees with the charges its
    order's tick reads, in all 256 orders."""
    for o in _ALL:
        assert _check(o, carried=True) == [], o


def _written_ok(o: tuple[int, ...]) -> bool:
    return _check(o, carried=False) == []


@expected_failure(lambda: f"the dictionary reads its names off fixed directions (math.kind CS5, CSB5), set in the "
                          f"standard order: it holds in {sum(map(_written_ok, _ALL))} of 256 orders "
                          f"(the order in use and its reverse); in the rest hypercharge alone fails on "
                          f"{O.hypercharge_misses_range()} roots (run 2775)")
def test_target_all_the_dictionary_as_written_holds_in_every_order() -> None:
    """Target "all": the dictionary as written (names off math.kind) agrees with the readings of every order's tick."""
    for o in _ALL:
        assert _written_ok(o), o


def test_the_written_names_move_exactly_where_the_day_vector_moves() -> None:
    """Where the order is put in: the written hypercharge direction is the standard day vector's,
    Y(a) = -<a, b>/6; the order's tick reads Y_o(a) = -<a, b_o>/6. They agree on all 240 roots iff b_o = b, which
    is the order in use and its reverse only (128 day vectors, an order and its reverse sharing one)."""
    b = O.day_vector(_STD)
    assert all(kind.particle(r).Y * -6 == inner(r, b) for r in ROOTS)
    same = [o for o in _ALL if O.day_vector(o) == b]
    assert sorted(same) == sorted([O.canonical(_STD), O.reverse(_STD)])
    assert len({O.day_vector(o) for o in _ALL}) == 128
    assert sorted(o for o in _ALL if _written_ok(o)) == sorted(same)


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


# ---------------------------------------------------------------- target 4: the bit of size two

def test_the_size_two_roots_are_q_and_qbar_in_the_order_in_use() -> None:
    """In the order in use the 60 roots with a bit of size two are theta's ring (f = +1) and -theta's (f = -1): Q and
    Qbar, 30 each (run 2767)."""
    ring_p, ring_m = O.theta_rings(_STD)
    assert len(ring_p) == len(ring_m) == 30
    assert {D.name(r) for r in ring_p} | {D.name(r) for r in ring_m} == {"Q", "Qbar"}
    assert Counter(D.name(r) for r in ring_p + ring_m) == Counter({"Q": 30, "Qbar": 30})


def test_the_size_two_names_follow_g() -> None:
    """In every order the 60 are theta's rings of that order; with the names carried by g they are Q and Qbar
    (theta fixed, so theta's ring keeps its name); and an order and its reverse have the same 60 and the same names."""
    sp, sm = O.theta_rings(_STD)
    name_p = {D.name(r) for r in sp}
    for o in _ALL:
        p, m = O.theta_rings(o)
        assert {D.KIND_NAMES[O.carried_kind(r, o)] for r in p} == name_p
        assert set(p) == set(O.theta_rings(O.reverse(o))[0])


def _written_q(o: tuple[int, ...]) -> bool:
    p, m = O.theta_rings(o)
    return Counter(D.name(r) for r in p + m) == Counter({"Q": 30, "Qbar": 30})


@expected_failure(lambda: f"with the names as written the 60 roots of size two are Q and Qbar in "
                          f"{sum(map(_written_q, _ALL))} of 256 orders (run 2775)")
def test_target_all_the_size_two_roots_are_q_and_qbar_with_the_written_names() -> None:
    """Target "all": with the dictionary as written, the 60 roots with a bit of size two are Q and Qbar in every
    order."""
    for o in _ALL:
        assert _written_q(o), o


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


def test_the_split_by_the_sign_of_the_signed_day_vector() -> None:
    """Batch 12's 96 / 160 (CRY-1100) is the sign of b_T against an orientation of the tick's objects; the split the
    order itself carries is the stack's sign, 128 / 128, an order against its reverse. Under either sign the names
    carried by g do not change: theta and its ring keep their names in all 256."""
    assert Counter(O.stack_sign(o) for o in _ALL)[1] == 128
    for o in _ALL:
        assert O.carried_kind(Root(THETA), o) == kind.particle(Root(THETA)).kind


# ---------------------------------------------------------------- the owner's scan: every order names its own roots

def test_the_scan_every_order_names_its_roots_by_its_own_tick() -> None:
    """The owner (16 Dec): "scan all 256 and see how the labels change". Every order names every root by what its own tick
    reads (Y, |T3|, colour; orders.order_kinds), no carrying by g. Predicted before the scan: (a) no name changes its
    count in any order; (b) a name keeps its standard roots only in the order in use and its reverse, except names the
    day vector does not see; (c) no order hands a name its conjugate's roots (particle and antiparticle never swap);
    (d) the order-own names are the names carried by g, root by root."""
    scan = O.label_scan(_STD)
    for k, c in scan["per kind"].items():
        assert c["other count"] == 0, D.KIND_NAMES[k]
        assert c["conjugate's roots"] == 0, D.KIND_NAMES[k]
        assert c["same"] >= 2, D.KIND_NAMES[k]
    assert scan["partitions"] == 128
    for o in _ALL[::15]:
        assert O.order_kinds(o) == tuple(O.carried_kind(r, o) for r in ROOTS)


def main() -> int:
    return run_module(globals())


if __name__ == "__main__":
    sys.exit(main())

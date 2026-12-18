"""The order of the nine reflections: the obvious or all (run 2775; physics.math.e8.orders). Level 1.

The observer's part of tests/math/e8/test_orders.py (18 Dec: math reads nothing of physics, and a test that reads the
observer stands under tests/observer); the math stays in tests/math/e8/test_orders.py."""
from __future__ import annotations

import sys
from collections import Counter

from physics.math import kind
from physics.math.e8 import ROOTS, inner
from physics.math.e8 import orders as O
from physics.observer import dictionary as D
from physics.tests.targets import expected_failure, run_module
from physics.tests.machine.test_orders_machine import _STD
from physics.tests.math.e8.test_orders import _ALL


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


# ---------------------------------------------------------------- the dictionary under the live order (run 2796)

def test_the_dictionary_names_agree_with_its_readings_under_the_live_order() -> None:
    """Run 2796: under config reflection_order = o the dictionary's names (math.kind's frames of the order the
    dictionary passes) agree with the charges the dictionary reads off the same order's tick: every root's hypercharge,
    weak isospin and charge, in the order in use, in (0, 1, .., 8) and in (8, 7, .., 0)"""
    from physics import config
    for o in (_STD, (0, 1, 2, 3, 4, 5, 6, 7, 8), (8, 7, 6, 5, 4, 3, 2, 1, 0)):
        with config.override(reflection_order=o):
            for r in ROOTS:
                p, x, y = kind.particle(r, D.reflection_order()), D.reading(r), O.reading(r, o)
                assert D.name(r) == D.KIND_NAMES[p.kind]
                assert (p.Y, p.T3, p.charge) == (x.hypercharge, x.weak_isospin, x.charge) == (
                    y.hypercharge, y.weak_isospin, y.charge), (o, r)
                assert x.hand == p.hand


def main() -> int:
    return run_module(globals())


if __name__ == "__main__":
    sys.exit(main())

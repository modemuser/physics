"""The 256 orders as a tick of their own (run 2776; modem.stack.order_tick). Level 1.

The owner (16 Dec): "I have a feeling that the 256 orders are kind of like a new kind of 'tick', that it goes through all of
them. And that's why we are close to 2^256 somewhere."

The 256 orders of the nine reflections are the 2^8 orientations of E9's eight joins (CRY-258); the structure's own move
between them is a source made a sink, w -> s w s (the first mirror moved to the end, CRY-258).

The targets first:
  1. a tick through the orders: a closed walk through all 256, each step one source-to-sink move, every order once;
     and that walk is the structure's (one walk), not a choice;
  2. a round of the orders doubles a count each step: after one round the count is 2^256;
  3. the big numbers (CODATA, Planck 2018, from physics.data): the count after one round of the orders is Dirac's
     (1/alpha_G)^2 = 2^254, or the baryons of the Hubble sphere, 2^260.54.
Guards beside them: the moves' orbits (one class of 256; the all-sources map; the first-to-end map), a day of each
order composes to nothing on the stack.
"""
from __future__ import annotations

import math
import sys

import numpy as np

from physics.data import codata
from physics.data import planck as C
from physics.machine import tick
from physics.math.counts import REFLECTIONS
from physics.math.e8 import coxeter
from physics.modem import day_sums
from physics.modem.stack import order_tick as O
from physics.math.e8 import THETA, inner
from physics.observer import si
from physics.tests.targets import expected_failure, refused, run_module


def _dirac_log2() -> tuple[float, float]:
    """(value, standard uncertainty) of log2((1/alpha_G)^2) from CODATA G/(hbar c) and m_p."""
    g_over, s_g_over, _ = codata.value("Newtonian constant of gravitation over h-bar c")
    mp_mev, s_mp_mev, _ = codata.value("proton mass energy equivalent in MeV")
    alpha_G = g_over * si.convert(mp_mev, "MeV", "GeV") ** 2
    err = (2 / math.log(2)) * math.hypot(s_g_over / g_over, 2 * s_mp_mev / mp_mev)
    return 2 * math.log2(1 / alpha_G), err


def _log2_dirac() -> float:
    """log2 of Dirac's (1/alpha_G)^2, alpha_G = G m_p^2/(hbar c) from CODATA."""
    return _dirac_log2()[0]


def _baryons_log2() -> tuple[float, float]:
    """(value, standard uncertainty) of log2 of the baryons in a flat universe's Hubble sphere, Omega_b c^3/(2 G H0 m_p),
    propagating Planck 2018 (omega_b, H0) and CODATA (G, m_p) uncertainties."""
    G, s_G, _ = codata.value("Newtonian constant of gravitation")
    c = codata.value("speed of light in vacuum")[0]
    mp, s_mp, _ = codata.value("proton mass")
    ob, ob_p, ob_m = C.table2("omega_b")
    h0, h0_p, h0_m = C.table2("H0")
    val = math.log2(C.value("Ob0")[0] * c ** 3 / (2 * G * C.hubble() * mp))
    err = math.hypot(max(ob_p, ob_m) / ob, 3 * max(h0_p, h0_m) / h0, s_G / G, s_mp / mp) / math.log(2)
    return val, err


def _log2_baryons() -> float:
    """log2 of the baryons in a flat universe's Hubble sphere, Omega_b c^3/(2 G H0 m_p), Planck 2018 and CODATA."""
    return _baryons_log2()[0]


# ---- guards: the orders and the structure's own move ---------------------------------------------------------------

def test_the_256_orientations_are_the_256_orders() -> None:
    """Each of the 2^8 orientations of the eight joins is one order of the nine (one tick matrix), and back."""
    assert len(O.ORIENTATIONS) == 256 == 2 ** 8
    assert {O.orientation(o) for o in coxeter.all_orders()} == set(O.ORIENTATIONS)
    mats = {O.tick_on_stack(x).tobytes() for x in O.ORIENTATIONS}
    assert len(mats) == 256


def test_a_source_to_sink_move_is_a_conjugation() -> None:
    """w -> s w s: flipping a source s of the orientation is conjugating its tick by s_s (CRY-258), on the stack."""
    for x in O.ORIENTATIONS:
        for s in O.sources(x) + O.sinks(x):
            A = O.AFFINE[s]
            assert np.array_equal(O.tick_on_stack(O.flip(x, s)), A @ O.tick_on_stack(x) @ A)


def test_the_moves_join_all_256_in_one_class() -> None:
    """One class: E9's diagram is a tree, T(1, 0) = 1 (Eriksson and Eriksson 2009; Shi 2001)."""
    assert O.flip_classes() == [256]


def test_flipping_all_sources_at_once_ends_in_the_bipartite_two_cycle() -> None:
    """The all-sources map: every one of the 256 orders falls into the one bipartite 2-cycle (every node a source or
    a sink, all joins reversed each step) (computed, run 2776)."""
    cyc = O.all_sources_cycles()
    assert [len(c) for c in cyc] == [2]
    assert O.all_sources_basins() == {0: len(O.ORIENTATIONS)}
    c0, c1 = cyc[0]
    assert set(O.sources(c0)) | set(O.sinks(c0)) == set(range(REFLECTIONS))
    assert c1 == tuple(1 - d for d in c0) and O.all_sources(c0) == c1 and O.all_sources(c1) == c0


def test_moving_the_first_mirror_to_the_end_has_its_cycles() -> None:
    """The first-to-end map on the canonical order (smallest source first): all 256 fall into one 9-cycle, the nine
    rotations of one order (computed, run 2776)."""
    cyc = O.first_to_end_cycles()
    assert [len(c) for c in cyc] == [REFLECTIONS]
    in_cyc = set(cyc[0])
    for x in cyc[0]:
        nxt = O.first_to_end(x)
        assert O.canonical_order(nxt) == O.canonical_order(x)[1:] + O.canonical_order(x)[:1]
    for x in O.ORIENTATIONS:
        y = x
        for _ in range(len(O.ORIENTATIONS)):
            if y in in_cyc:
                break
            y = O.first_to_end(y)
        assert y in in_cyc, x


def test_a_day_of_each_order_composes_to_nothing() -> None:
    """A day of order o shifts the stack by its day vector b_o (CRY-246); the 256 corners of the box add to zero, so a
    day of each order, in any sequence, is the identity on the stack. machine.tick's day vectors (theta read at the
    start of the tick) are the same corners up to the sign of the join (0, 8): they fold the box to 128, sum 128 theta."""
    shifts = [O.day_shift(x) for x in O.ORIENTATIONS]
    assert len(set(shifts)) == 256 and sum(np.array(v) for v in shifts).tolist() == [0] * 8
    assert all(inner(v, v) == 30 for v in shifts)
    for x, v in zip(O.ORIENTATIONS, shifts):
        sign = 1 if x[0] == 0 else -1
        assert day_sums.day_vector(O.canonical_order(x)) == tuple(sign * t for t in v)
    assert sum(np.array(day_sums.day_vector(o)) for o in coxeter.all_orders()).tolist() == [128 * t for t in THETA]
    assert np.array_equal(O.days_of_every_order(), np.eye(9, dtype=np.int64))


# ---- target 1: a tick through the orders ---------------------------------------------------------------------------

@expected_failure("no forward closed walk through all 256 exists: each first-to-end move raises one mirror's height by 2, "
                  "so a closed one moves every mirror equally often and is 9m long; 256 = 9 x 28 + 4 (run 2776, by hand)")
def test_a_tick_walks_forward_through_all_256_orders_and_closes() -> None:
    """Target: a closed walk through all 256 orders, every step a first mirror moved to the end, every order once."""
    with refused(ValueError):                                   # "a forward closed walk is a multiple of 9 long"
        walk = O.forward_closed_walk()
    assert len(walk) == 256 and set(walk) == set(O.ORIENTATIONS)
    for a, b in zip(walk, walk[1:] + walk[:1]):
        assert any(O.flip(a, s) == b for s in O.sources(a))


def test_a_tick_walks_through_all_256_orders_by_single_mirror_conjugations_and_closes() -> None:
    """Target: a closed walk through all 256 orders, each step one mirror's conjugation w -> s w s (a source made a
    sink or a sink a source), every order once."""
    walk = O.closed_walk()
    assert len(walk) == 256 and set(walk) == set(O.ORIENTATIONS)
    for a, b in zip(walk, walk[1:] + walk[:1]):
        assert any(O.flip(a, s) == b for s in O.sources(a) + O.sinks(a))
        assert any(np.array_equal(O.tick_on_stack(b), O.AFFINE[s] @ O.tick_on_stack(a) @ O.AFFINE[s])
                   for s in range(9))


def test_a_first_to_end_move_raises_one_height_by_two() -> None:
    """The lemma behind the forward walk: a source s made a sink raises h(s) by 2 against every other node."""
    for x in O.ORIENTATIONS:
        h = O.heights(x)
        for s in O.sources(x):
            d = [a - b for a, b in zip(O.heights(O.flip(x, s)), h)]
            assert all(d[k] - d[s] == -2 for k in range(9) if k != s)


@expected_failure("many closed walks through the 256 exist (run 2776): the walk is a choice, an ansatz, not forced")
def test_the_walk_through_the_orders_is_the_structures_own() -> None:
    """Target: the closed walk through the 256 orders is one (up to where it starts): the structure's, not chosen."""
    assert O.closed_walks_found(limit=2) == 1


# ---- target 2: what a round does -----------------------------------------------------------------------------------

@expected_failure(lambda: f"a round of the 256 ticks is an affine isometry: the largest level after a round is "
                          f"{O.round_largest_level()}, 2^{math.log2(max(O.round_largest_level(), 1)):.2f}; "
                          f"nothing doubles (run 2776)")
def test_a_round_of_the_orders_doubles_a_count_each_step() -> None:
    """Target: one tick of each order along the walk doubles a count each step: 2^256 after the round."""
    assert O.round_largest_level() == 2 ** 256


# ---- target 3: the big numbers -------------------------------------------------------------------------------------

@expected_failure(lambda: f"a round's own count is 2^{math.log2(max(O.round_largest_level(), 1)):.2f}; one bit an "
                          f"order is 2^256, Dirac's (1/alpha_G)^2 is 2^{_log2_dirac():.3f} (CODATA): 2^"
                          f"{256 - _log2_dirac():.2f} apart (run 2776)")
def test_the_count_after_a_round_of_the_orders_is_diracs_number() -> None:
    """Target: the package's count after one round of the orders is Dirac's (1/alpha_G)^2 (CODATA), within CODATA's
    propagated uncertainty."""
    want, err = _dirac_log2()
    assert abs(math.log2(O.round_count()) - want) <= err


@expected_failure(lambda: f"a round's own count is 2^{math.log2(max(O.round_largest_level(), 1)):.2f}; one bit an "
                          f"order is 2^256, the Hubble sphere's baryons are 2^{_log2_baryons():.2f} (Planck 2018): 2^"
                          f"{_log2_baryons() - 256:.2f} apart (run 2776)")
def test_the_count_after_a_round_of_the_orders_is_the_baryons_of_the_hubble_sphere() -> None:
    """Target: the package's count after one round of the orders is the Hubble sphere's baryons (Planck 2018), within
    Planck 2018 and CODATA propagated uncertainties."""
    want, err = _baryons_log2()
    assert abs(math.log2(O.round_count()) - want) <= err


def main() -> int:
    return run_module(globals())


if __name__ == "__main__":
    sys.exit(main())

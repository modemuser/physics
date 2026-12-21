"""Which pairs of halves carry the direction that reads charge (run 2837).

Light's two halves are a root at one level of the stack and its opposite at another (CRY-1930); as a sum they are
nothing (run 2836). As a direction a pair {a, -a} pushes on a root r by the product <a, r>. Here the pairs are
sorted by the sort of their root (the nine kinds, the lepton doublets split into left-handed charged leptons and
neutrinos), and put to the target: light pushes on electric charge alone (established observation, no number).
Two ways of counting a pair are tested: by squares, where a pair has no sense, and as a direction, where each pair
is taken in one sense with a whole weight.
"""
from __future__ import annotations

import sys
from collections import Counter
from fractions import Fraction as Fr

from physics.modem.stack import halves_charge as HC
from physics.modem.stack import still_five
from physics.modem.stack import two_fives as TF
from physics.tests.targets import expected_failure, run_module

ER, EL, NU, QD, DR, UR, G, W, RING, X = HC.SORTS

# the places of a root r: (its sort, the size of three times its charge), in this order
PLACES = ((ER, 3), (EL, 3), (NU, 0), (QD, 1), (QD, 2), (DR, 1), (UR, 2), (G, 0), (W, 3), (RING, 0), (X, 1), (X, 4))
SQUARES = {                 # F_K(r), K the row, r the place
    ER:   (8, 3, 3, 1, 1, 2, 4, 0, 0, 2, 5, 5),
    EL:   (6, 10, 4, 4, 6, 4, 4, 0, 10, 6, 0, 10),
    NU:   (6, 4, 10, 6, 4, 4, 4, 0, 10, 6, 10, 0),
    QD:   (6, 15, 15, 19, 19, 14, 12, 20, 30, 12, 15, 15),
    DR:   (12, 12, 12, 14, 14, 18, 16, 20, 0, 18, 10, 10),
    UR:   (12, 6, 6, 6, 6, 8, 10, 10, 0, 6, 10, 10),
    G:    (0, 0, 0, 2, 2, 2, 2, 6, 0, 0, 2, 2),
    W:    (0, 1, 1, 1, 1, 0, 0, 0, 4, 0, 1, 1),
    RING: (4, 6, 6, 4, 4, 6, 4, 0, 0, 10, 0, 0),
    X:    (6, 3, 3, 3, 3, 2, 4, 4, 6, 0, 7, 7),
}


def test_the_ten_sorts_of_pairs() -> None:
    """The 240 roots are 120 pairs of a root and its opposite, in ten sorts: 5 right-handed charged leptons, 10
    left-handed charged leptons, 10 neutrinos, 30 quark doublets, 30 down-type and 15 up-type right-handed quarks,
    3 gluons, the W's one, 10 neutral ring roots, 6 of the X-like twelve."""
    assert {k: len(HC.pairs(k)) for k in HC.SORTS} == {ER: 5, EL: 10, NU: 10, QD: 30, DR: 30, UR: 15, G: 3, W: 1,
                                                        RING: 10, X: 6}
    assert all(len(HC.of_sorts(k)) == 2 * len(HC.pairs(k)) for k in HC.SORTS)
    assert sum(len(HC.pairs(k)) for k in HC.SORTS) == 120


def test_the_squares_of_every_sort_on_every_root() -> None:
    """F_K(r), the sum over the pairs of the sort K of <a, r>^2, is one whole number on each sort of r (the quark
    doublets and the twelve split by the size of their charge): the table. All ten together are 60 on every root.
    The left-handed charged leptons and the neutrinos differ only where r is a lepton doublet, a quark doublet or
    one of the twelve; on the twelve one of them is nothing and the other 10."""
    assert HC.table() == {k: dict(zip(PLACES, row)) for k, row in SQUARES.items()}
    assert all(sum(HC.push_squared(k)[r] for k in HC.SORTS) == 60 for r in HC.roots())
    apart = {p for p, a, b in zip(PLACES, SQUARES[EL], SQUARES[NU]) if a != b}
    assert apart == {(EL, 3), (NU, 0), (QD, 1), (QD, 2), (X, 1), (X, 4)}


def test_the_charge_squared_is_among_the_squares_only_when_the_doublet_is_split() -> None:
    """The ten forms are five independent ones, and the charge squared is a combination of them. With the lepton
    doublet kept whole (the nine kinds) there are four, and the charge squared is not among them: the squares read
    charge only through the difference between the left-handed charged leptons and the neutrinos."""
    ten = [[k] for k in HC.SORTS]
    nine = [[k] for k in HC.SORTS if k not in HC.HALF_LIGHTS] + [list(HC.HALF_LIGHTS)]
    nine_q = HC.charge_squared_nine()
    assert HC.rank_of_squares(ten) == 5 and HC.in_span_of_squares(ten, nine_q)
    assert HC.rank_of_squares(nine) == 4 and not HC.in_span_of_squares(nine, nine_q)


def test_four_sorts_at_least_and_always_one_set_against_another() -> None:
    """No one, two or three sorts have squares that combine to the charge squared. Eight sets of four do, each
    with one set of weights (written for (3Q)^2); in every one some sort is taken away, not added. The set with
    the leptons and the ring alone: 10 (3Q)^2 = 8 F(right) + 12 F(left) - 3 F(neutrino) - 7 F(ring)."""
    half, three_halves = Fr(1, 2), Fr(3, 2)
    assert HC.least_sets_for_charge_squared() == {
        (ER, EL, NU, W): (three_halves, half, Fr(-1), Fr(7, 2)),
        (ER, EL, NU, RING): (Fr(4, 5), Fr(6, 5), Fr(-3, 10), Fr(-7, 10)),
        (ER, EL, W, RING): (half, three_halves, -three_halves, Fr(-1)),
        (ER, NU, W, RING): (Fr(2), -three_halves, Fr(6), half),
        (EL, NU, W, RING): (Fr(2), half, Fr(-4), -three_halves),
        (EL, NU, G, X): (Fr(3, 4), Fr(-3, 4), Fr(-1), three_halves),
        (EL, QD, UR, RING): (three_halves, Fr(-1, 5), Fr(2, 5), Fr(-9, 10)),
        (NU, UR, G, W): (-three_halves, three_halves, Fr(-5, 2), Fr(6)),
    }
    assert all(min(w) < 0 for w in HC.least_sets_for_charge_squared().values())
    assert all(EL in ks or NU in ks for ks in HC.least_sets_for_charge_squared())


def test_the_half_of_a_sort_with_one_sign_is_the_day_vector_and_the_w() -> None:
    """Summed over the half with one sign, every sort gives a direction made of two: the day vector b and the W's
    root u. Right-handed charged leptons, quark doublets and the twelve: -b; down-type and up-type right-handed
    quarks: 2b; left-handed charged leptons: -b + 5u; neutrinos: -b - 5u; gluons and ring roots have no sign. None
    of them is along the charge, 6q = -b + 3u."""
    b = tuple(int(x) for x in still_five.day_vector())
    (u,) = HC.one_sense(W)
    q = HC.charge_thrice()
    mix = lambda m, n: tuple(m * x + n * y for x, y in zip(b, u))
    assert tuple(2 * x for x in q) == mix(-1, 3)
    assert {k: HC.total(HC.one_sense(k)) for k in HC.SORTS} == {
        ER: mix(-1, 0), QD: mix(-1, 0), X: mix(-1, 0), DR: mix(2, 0), UR: mix(2, 0), EL: mix(-1, 5),
        NU: mix(-1, -5), W: mix(0, 1), G: mix(0, 0), RING: mix(0, 0)}
    assert all(HC.reads_charge(HC.total(HC.one_sense(k))) == 0 for k in HC.SORTS)


def test_which_sorts_alone_hold_the_charge_direction() -> None:
    """3q as a whole-number combination of roots of one sort: only the twelve and the quark doublets. Not the
    left-handed charged leptons alone, not the neutrinos alone (they have no charge), not the right-handed charged
    leptons alone; no multiple of 3q either. Right-handed charged leptons with the W hold 6q and not 3q (ONE-064).
    The two half-lights together hold 3q."""
    alone = {k: HC.least_multiple_in_whole_span(k) for k in HC.SORTS}
    assert alone == {ER: None, EL: None, NU: None, QD: 1, DR: None, UR: None, G: None, W: None, RING: None, X: 1}
    assert HC.least_multiple_in_whole_span(ER, W) == 2
    assert HC.least_multiple_in_whole_span(*HC.HALF_LIGHTS) == 1
    assert HC.least_multiple_in_whole_span(EL, ER) == 1


def test_the_least_number_of_pairs() -> None:
    """The least number of frames adding to 3q: three of the twelve (the one way of run 2834); four charged
    leptons (three left-handed, one right-handed); five half-lights (four left-handed charged leptons and one
    neutrino), in 100 ways, 70 of them with five different pairs, ten ways for each of ten neutrinos; fifteen
    quark doublets and no fewer (six of charge -1/3 and nine of charge +2/3 is the only count that the charge, the
    links and the corners' total allow)."""
    q = HC.charge_thrice()
    three = HC.least_frames(X)
    assert (three,) == tuple(TF.frames_adding_to(q, 3)) and HC.least_frames(*HC.SORTS, upto=3) == three
    four = HC.least_frames(EL, ER)
    assert Counter(HC.sort_of(a) for a in four) == {EL: 3, ER: 1}
    five = HC.least_frames(*HC.HALF_LIGHTS)
    assert Counter(HC.sort_of(a) for a in five) == {EL: 4, NU: 1}
    fives = HC.half_light_fives()
    assert all(HC.total(f) == q for f in fives)
    assert len(fives) == 100 and sum(len(set(f)) == 5 for f in fives) == 70
    assert set(Counter(f[-1] for f in fives).values()) == {10} and len({f[-1] for f in fives}) == 10

    low, high = (-1, -2, 1, -1), (2, 1, -1, -1)
    assert {HC.four_numbers(r) for r in HC.of_sorts(QD)} == {low, high, tuple(-x for x in low),
                                                              tuple(-x for x in high)}
    counts = [(m, n) for m in range(-40, 41) for n in range(-40, 41)
              if tuple(m * x + n * y for x, y in zip(low, high)) == HC.four_numbers(q)]
    assert counts == [(6, 9)]
    fifteen = HC.fifteen_quark_doublets()
    assert len(fifteen) == 15 and HC.total(fifteen) == q and {HC.sort_of(a) for a in fifteen} == {QD}


def test_target_pairs_of_halves_each_in_one_sense_push_on_charge_alone() -> None:
    """Target (established: light couples to electric charge and to nothing else): a set of pairs of halves, each
    pair in one sense with a whole weight, whose push on every root is a fixed multiple of its charge, not zero.
    Reached by: the three of the twelve (3q); four left-handed charged leptons and a neutrino (3q); every pair of
    the half-lights, the charged ones four times and the neutrinos once (10 times 3q, no pair singled out); the
    five right-handed charged leptons and the W three times (twice 3q, ONE-064)."""
    scaled = lambda m, v: tuple(m * x for x in v)
    assert HC.reads_charge(HC.total(HC.least_frames(X))) == 1
    assert HC.reads_charge(HC.total(HC.least_frames(*HC.HALF_LIGHTS))) == 1
    every = HC.total([scaled(4, HC.total(HC.one_sense(EL))), HC.total(HC.one_sense(NU))])
    assert HC.reads_charge(every) == 10
    assert HC.reads_charge(HC.total([HC.total(HC.one_sense(ER)), scaled(3, HC.total(HC.one_sense(W)))])) == 2


def _no_single_pair() -> str:
    return ("no root lies along the charge direction (3q has length squared 12, a root 2): every single pair of "
            "halves pushes on some root without charge and misses some root with charge; the least is three pairs "
            "(the twelve), five for the half-lights; nothing in the map gives a pair its sense or picks the set")


@expected_failure(_no_single_pair)
def test_target_one_pair_of_halves_pushes_on_charge_alone() -> None:
    """Target (established: light couples to electric charge and to nothing else; light is one pair of halves,
    CRY-1930): some single pair {a, -a} pushes on every root in proportion to its charge."""
    q = HC.charge_thrice()
    along = [a for a in HC.roots() if HC.product(a, q) ** 2 == HC.product(a, a) * HC.product(q, q)]
    assert along, _no_single_pair()


def _no_count_without_a_sense() -> str:
    return ("counted by squares, where a pair has no sense, the charge squared needs four sorts and one of them "
            "taken away; with weights that are not negative no sort can enter, since the pairs of every sort push "
            "on some root without charge")


@expected_failure(_no_count_without_a_sense)
def test_target_pairs_without_a_sense_push_on_charge_alone() -> None:
    """Target (established: light couples to electric charge and to nothing else): pairs counted by their squares
    with weights that are not negative, pushing on every root by its charge squared. Only a sort whose pairs leave
    every chargeless root alone could enter."""
    assert HC.sorts_that_leave_the_chargeless_alone(), _no_count_without_a_sense()


def main() -> int:
    return run_module(globals())


if __name__ == "__main__":
    sys.exit(main())

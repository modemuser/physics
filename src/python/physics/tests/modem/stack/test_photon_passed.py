"""A photon passed from one body to another (run 2844; modem.stack.photon_passed).

A body here is one frame: a root at a level of the stack. It gives off a photon's halves pair by pair (a frame, then
its opposite, k levels on) and another body takes them in. Targets are established: both bodies keep their kind;
what one loses the other gains; only charged bodies take part, with strength the product of their charges (like
charges one sign, unlike the other); the bodies' states of excitation change.
"""
from __future__ import annotations

import sys
from collections import Counter

from physics.observer.dictionary import sorts
from physics.modem.stack import halves_apart as HA
from physics.modem.stack import halves_charge as HC
from physics.modem.stack import photon as PH
from physics.modem.stack import photon_passed as PP
from physics.modem.stack import ring_five as RF
from physics.tests.targets import expected_failure, run_module

ROOTS = HC.roots()
HAVE = set(ROOTS)


def _thrice_charge(r) -> int:
    return HC.product(HC.charge_thrice(), r)


def test_target_a_pair_given_off_leaves_the_kind_and_takes_k_levels() -> None:
    """Target: a body that gives off light stays what it is. A body (a, n) gives off a half f of the photon and,
    k levels on, its opposite. When <a, f> = 1 it can give f first, when -1 the opposite first; either way what
    is between is a frame of the stack (a root), and what is left is (a, n - k). With <a, f> = 0 it can give
    neither first: that half does not leave it."""
    seen = Counter()
    for a in ROOTS[::11]:
        for f, opposite in PH.pairs(1)[::13]:
            p = HC.product(a, f)
            steps = PP.gives_off(a, 0, f, 5)
            if p == 0:
                assert steps is None
            elif abs(p) == 1:
                between, after = steps
                assert between[0] in HAVE and after == (a, -5)
            seen[abs(p)] += 1
    assert seen[0] and seen[1]


def test_target_what_one_body_loses_the_other_gains() -> None:
    """Target: the quantum is kept. A photon of k levels passed from (a, n) to (b, m) leaves (a, n - k) and
    (b, m + k): the two levels' total is the same before and after, for every k."""
    a = next(r for r in ROOTS if HC.sort_of(r) == sorts.sort("right-handed charged lepton"))
    b = next(r for r in ROOTS if HC.sort_of(r) == sorts.sort("left-handed charged lepton"))
    for k in (1, 4, 60):
        after_a, after_b = PP.passed((a, 7), (b, -2), k)
        assert after_a == (a, 7 - k) and after_b == (b, -2 + k)


def test_target_only_charged_bodies_take_part_with_their_charge() -> None:
    """Target: light couples to charge alone, with the charge as its strength. Of the five halves of any of the
    photon's sets a body can give off some with the frame first (+1) and some with the opposite first (-1); the
    two counts differ by three times its charge. For a body without charge they are equal, in every set: a
    neutrino, a gluon, a ring root gives off as much one way round as the other."""
    for hand in (1, -1):
        for s in PH.photon(hand)[::3]:
            for a in ROOTS:
                first, opposite_first = PP.ways(a, s)
                assert first - opposite_first == _thrice_charge(a) == PP.strength(a)
    for a in HC.of_sorts(sorts.sort("neutrino")):
        assert PP.strength(a) == 0


def test_target_like_charges_one_sign_unlike_the_other() -> None:
    """Target (Coulomb: the force between two charges goes as the product of the charges): the weight of a photon
    passed between two bodies is the product of their strengths, nine times Q Q'. Two electrons 9, an electron
    and a positron -9, an up and a down quark -2, a neutrino and anything 0."""
    def one(sort, sign):
        return next(r for r in HC.of_sorts(sorts.sort(sort)) if _thrice_charge(r) == sign)
    electron, positron = one("right-handed charged lepton", -3), one("right-handed charged lepton", 3)
    assert PP.weight(electron, electron) == 9 and PP.weight(electron, positron) == -9
    up = next(r for r in ROOTS if _thrice_charge(r) == 2 and len(set(RF.address(r)[:3])) > 1)
    down = next(r for r in ROOTS if _thrice_charge(r) == -1 and len(set(RF.address(r)[:3])) > 1)
    assert PP.weight(up, down) == -2
    for nu in HC.of_sorts(sorts.sort("neutrino"))[:4]:
        assert all(PP.weight(nu, r) == 0 for r in ROOTS[::7])


def test_the_quantum_is_a_shift_along_the_stack() -> None:
    """What the k levels are to the body: a body with time part T goes T levels a day; k levels less is where it
    will be k / T days on (when T divides k). The one that gave off is put on by that much, the one that took in
    put back: the same frame, the same day, at another level."""
    a = next(r for r in ROOTS if HC.sort_of(r) == sorts.sort("right-handed charged lepton") and _thrice_charge(r) == -3)
    a_day = HA.frame_after(a, 0, 30)[1]
    assert abs(a_day) == 6
    k = 2 * abs(a_day)
    after, _ = PP.passed((a, 0), (a, 100), k)
    days = 2
    assert after[1] in (HA.frame_after(a, 0, 30 * days)[1], -HA.frame_after(a, 0, 30 * days)[1])
    from physics.modem.readout import bits
    assert bits(after[0]) == bits(a)


def _rungs_do_not_move() -> str:
    return ("the quantum a photon carries is k levels of the stack: both bodies keep their root, and the rung (the "
            "spread on the pentagon, run 2830) is read from the root alone, so it does not change; the ring roots "
            "that do change a rung (run 2835) push on neutrinos too, and summed over a photon's sets they still do")


@expected_failure(_rungs_do_not_move)
def test_target_the_one_drops_a_rung_and_the_other_rises_one() -> None:
    """Target (established: an atom that gives off light drops to a lower state, one that takes it in rises):
    passing a photon lowers the giver's rung and raises the taker's."""
    a = next(r for r in ROOTS if HC.sort_of(r) == sorts.sort("right-handed charged lepton"))
    (after_a, _), (after_b, _) = PP.passed((a, 0), (a, 50), 6)
    assert RF.rung(after_a) != RF.rung(a) or RF.rung(after_b) != RF.rung(a), _rungs_do_not_move()


def main() -> int:
    return run_module(globals())


if __name__ == "__main__":
    sys.exit(main())

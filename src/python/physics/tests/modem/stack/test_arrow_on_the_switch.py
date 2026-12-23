"""The one arrow at an electron's switch (run 2852; modem.stack.both_hands).

Run 2719 (ONE-447): on the screen fusion and passing the bit break time reversal; passing reflects two roots in theta
when their bits are opposite, <a, theta> = -<b, theta> = +-1; fusion makes a + b when <a, b> = -1 and a + b is pure (a
root of the clocks the tick turns: the W pair, the gluons, the ring; CRY-973). Run 2849 (ONE-582): three mirrors fix a
left electron and swap two of its partners; the mirrors read the day backwards, as a reversal does. The target is
established: three charged leptons of three masses. Here: does the arrow act at the switch, and does it split the
partners the mirrors swap?
"""
from __future__ import annotations

import sys
from collections import Counter

from physics.modem.stack import both_hands as BH
from physics.modem.stack import halves_mirror as HM
from physics.tests.targets import expected_failure, run_module

JOINS = BH.joins()


def test_the_two_hands_never_show_opposite_bits() -> None:
    """Over the day the bits of a left electron and its right partner, read on theta tick by tick, are (-1, 0),
    (0, 0), (0, 1), (1, 0) or (1, 1), never opposite: passing never acts between the two hands."""
    seen = Counter()
    for a, b in JOINS:
        seen.update(BH.bit_pairs(a, b))
    assert set(seen) == {(-1, 0), (0, 0), (0, 1), (1, 0), (1, 1)}
    assert all(BH.meetings_in_a_day(a, b, 'pass') == BH.meetings_in_a_day(a, b, 'pass_both') == 0 for a, b in JOINS)


def test_the_switch_is_a_fusion_in_shape_that_the_rule_does_not_make() -> None:
    """<a, b> = 1, so the hands do not fuse; with the joining root h = b - a, <a, h> = -1 and a + h = b: the switch
    is a fusion in shape, but b is not pure (nor a, nor h), so the fusion rule makes it at no tick."""
    for a, b in JOINS:
        h = BH.joining_frame(a, b)
        assert BH.product(a, b) == 1 and BH.product(a, h) == -1
        assert not (BH.pure(a) or BH.pure(b) or BH.pure(h))
        assert BH.meetings_in_a_day(a, h, 'fuse') == 0


def test_so_the_arrow_leaves_the_swapped_partners_alike() -> None:
    """With no meeting acting, the partners a mirror swaps have the same meetings at the switch under the forward
    rules and their reversed ones: the arrow of ONE-447, as coded, does not reach an electron's switch."""
    for a in BH.left():
        g = BH.fixing_mirrors(a)[0]
        b, c = (p for p in BH.partners(a) if HM.apply(g, p) != p)
        for rule in ('pass', 'pass_both'):
            assert BH.meetings_in_a_day(a, b, rule) == BH.meetings_in_a_day(a, c, rule)
        assert (BH.meetings_in_a_day(a, BH.joining_frame(a, b), 'fuse')
                == BH.meetings_in_a_day(a, BH.joining_frame(a, c), 'fuse'))


def _silent() -> str:
    return ("the arrow of fusion and passing acts only where a pure root (W, gluon, ring) is made or passed between "
            "opposite bits; an electron's two hands never show opposite bits and the switch makes no pure root, so "
            "no meeting acts there and the swapped partners stay alike")


@expected_failure(_silent)
def test_target_three_masses_from_the_arrow() -> None:
    """Target (established: three charged leptons of three masses): the forward meetings at the switch differ
    between the two partners a mirror swaps."""
    for a in BH.left():
        g = BH.fixing_mirrors(a)[0]
        b, c = (p for p in BH.partners(a) if HM.apply(g, p) != p)
        assert BH.meetings_in_a_day(a, BH.joining_frame(a, b), 'fuse') != \
            BH.meetings_in_a_day(a, BH.joining_frame(a, c), 'fuse'), _silent()


def main() -> int:
    return run_module(globals())


if __name__ == "__main__":
    sys.exit(main())

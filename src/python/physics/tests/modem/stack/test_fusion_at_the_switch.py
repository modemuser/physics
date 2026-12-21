"""Fusion that reaches the steady part: an electron's switch made by the one arrow (run 2852; modem.stack.both_hands).

Run 2852, first part (ONE-585): the fusion rule made only roots of one wave only, the 28 roots with no steady part (the
W pair, the gluons, the ring), so the arrow of fusion never reached an electron's switch e_L + h -> e_R, which adds
steady parts. That restriction is a put-in; config.fusion_makes = 'any root' drops it (the default keeps it). Here a
left electron and its joining frame h start alone on one pixel at each of the thirty phases of the day, on a raster
of 256 pixels a side (open: the two cannot meet again by going round it). The target is established: three charged
leptons of three masses.
"""
from __future__ import annotations

import sys
from collections import Counter

from physics import config
from physics.modem.stack import both_hands as BH
from physics.tests.targets import expected_failure, run_module

JOINS = BH.joins()


def _profile(a, b, ticks: int) -> Counter:
    return Counter(BH.first_fusion(a, b, j, ticks) for j in range(30))


def test_with_one_wave_only_the_switch_never_fuses() -> None:
    with config.override(fusion_makes="one wave only"):
        assert all(_profile(a, b, 40) == {None: 30} for a, b in JOINS[::3])


def test_with_any_root_the_switch_fuses_at_once_in_twelve_phases_into_the_right_partner() -> None:
    """In every switch, at 12 of the 30 phases the two hop alike on the first tick, meet and fuse: the one shown is the
    right partner b; at the other 18 they part and do not meet again within 150 ticks."""
    with config.override(fusion_makes="any root"):
        for a, b in JOINS:
            assert _profile(a, b, 150) == {(1, b): 12, None: 18}


def test_so_fusion_leaves_the_three_partners_alike() -> None:
    """The same profile for every partner of every left electron: the arrow made the switch but did not tell the
    partners apart (on rasters of 16 and 64 a side the parted two meet again round the raster and the late
    fusions differ by role; that is the raster's size, not the arrow)."""
    with config.override(fusion_makes="any root"):
        for a in BH.left():
            assert len({tuple(sorted(Counter(t for t, *_ in filter(None, [BH.first_fusion(a, b, j, 40)
                                                                            for j in range(30)])).items()))
                         for b in BH.partners(a)}) == 1


def _alike() -> str:
    return ("with fusion reaching the steady part an electron's switch fuses forward at 12 of the 30 phases, the same "
            "for all three partners; on an open raster nothing later tells them apart")


@expected_failure(_alike)
def test_target_three_masses_from_fusion() -> None:
    """Target (established: three charged leptons of three masses): a left electron's three switches fuse at three
    different sets of ticks over the thirty phases (the tick only: each switch fuses into its own partner)."""
    with config.override(fusion_makes="any root"):
        a = BH.left()[0]
        ticks = [tuple(sorted(Counter(f[0] if f else None for f in (BH.first_fusion(a, b, j, 150) for j in range(30))
                                      ).items(), key=str)) for b in BH.partners(a)]
        assert len(set(ticks)) == 3, _alike()


def main() -> int:
    return run_module(globals())


if __name__ == "__main__":
    sys.exit(main())

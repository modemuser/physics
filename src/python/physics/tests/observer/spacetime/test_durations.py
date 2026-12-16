"""The observer's durations against the machine's (observer.spacetime.durations, modem.demodulation.durations, run 2418): which of the machine's clocks an
observer counting in its own durations can see."""
from __future__ import annotations

import sys
from fractions import Fraction

from physics.math import e8
from physics.math.e8 import Root
from physics.modem.screen import raster as E
from physics.machine import tick
from physics.modem import day_sums
from physics.math import counts
from physics.modem import modulation
from physics.modem.demodulation import durations as D


def test_the_observers_durations_come_from_the_day_and_the_links() -> None:
    """Nothing is set but the link order: the links are E12's four null links; the four is one tick on each; under the
    default order (length 8) the period is lcm(day, 8) = 120, the machine's year, and a link's share of it is 30 ticks,
    a whole day; under 't mod 4' it was 60, two days, and 15."""
    from physics.observer.spacetime import durations as ST
    assert D.LINKS == 4 and D.FOUR == 4 and D.STEP == 1
    assert (D.SHARED, D.PERIOD, D.LINK_SHARE) == (2, 120, 30)
    assert D.PERIOD == counts.YEAR and D.LINK_SHARE == tick.DAY
    assert (ST.shared(30, "t mod 4"), ST.period(30, "t mod 4"), ST.link_share(30, "t mod 4")) == (2, 60, 15)
    assert D.MACHINE == {"tick": 1, "hour": 10, "day": 30, "year": 120}


def test_space_times_durations_know_no_machine_day_until_given_one() -> None:
    """Space-time's own counts are its four links; period, link share and shared factor are functions of a day handed
    in. Given 30 and 't mod 4' they are 60, 15, 2; given a day coprime to four (say 15 or 7) each link would get every
    tick of the day and nothing would be shared."""
    from physics.observer.spacetime import durations as ST
    assert (ST.period(30, "t mod 4"), ST.link_share(30, "t mod 4"), ST.shared(30, "t mod 4")) == (60, 15, 2)
    assert [ST.shared(d, "t mod 4") for d in (7, 15)] == [1, 1]
    assert sorted(ST.link_ticks(0, 15, order="t mod 4")) == list(range(15))


def test_in_a_year_every_link_gets_every_tick_of_the_day_once() -> None:
    """Default order: in a period (the year), from any start, link j holds every one of the day's 30 ticks exactly once.
    Under 't mod 4' a link held the 15 ticks of one parity in its period of 60; in a machine day the links held 8, 8,
    7, 7 ticks."""
    for start in (0, 7, 29):
        for j in range(4):
            assert sorted(D.link_ticks(j, D.PERIOD, start)) == list(range(tick.DAY))
            assert sorted(D.link_ticks(j, 60, start, "t mod 4")) == list(range(j % 2, tick.DAY, 2))
    assert [len(D.link_ticks(j, tick.DAY, order="t mod 4")) for j in range(4)] == [8, 8, 7, 7]


def test_only_the_period_lets_the_hours_clocks_cancel_on_the_links() -> None:
    """The machine's clocks, the carriers of period 1 (steady), 2, 3 and 5 (modem.modulation): counted over a step, a
    four, an hour or a machine day, every clock leaves something on some link. Over the default order's period (the
    year) only the steady part does: the clocks of two, three and five add to nothing on every link (time only). Under
    't mod 4', over its period of 60, the clock of two stayed (direction in space)."""
    every = {1: True, 2: True, 3: True, 5: True}
    for w in (D.STEP, D.FOUR, counts.HOUR, tick.DAY):
        assert D.clocks_seen(w) == every
    steady = {1: True, 2: False, 3: False, 5: False}
    assert D.clocks_seen(D.PERIOD) == D.clocks_seen(D.PERIOD, start=11) == steady
    assert D.clocks_seen(60, order="t mod 4") == D.clocks_seen(60, start=11, order="t mod 4") == {1: True, 2: True, 3: False, 5: False}


def test_over_a_period_time_is_the_steady_clock_and_direction_the_clock_of_two() -> None:
    """Default order, over its period (the year): every root moves its day sum f on every link, c_j = f, along time
    only. Under 't mod 4', over 60 ticks, the steady part moved 15 f / 30 on every link (time) and the clock of two
    -15 (sigma / 2) (-1)^j (direction in space): c_j = 15 (f / 30 - (sigma / 2) (-1)^j), for all 240 roots."""
    for i, a in enumerate(e8.ROOTS):
        r = Root(a)
        f, sg = Fraction(day_sums.day_sum(r)), Fraction(int(E.SIGMA[i]))
        assert D.per_link(r, D.PERIOD) == (f,) * 4
        want = tuple(15 * (f / tick.DAY - sg / 2 * (-1) ** j) for j in range(4))
        assert D.per_link(r, 60, order="t mod 4") == want
        assert D.per_link(modulation.piece(r, 1), 60, order="t mod 4") == tuple(15 * f / tick.DAY for _ in range(4))
        assert D.per_link(modulation.piece(r, 2), 60, order="t mod 4") == tuple(-15 * sg / 2 * (-1) ** j for j in range(4))



def test_a_window_moves_a_root_by_one_integer_map_and_a_year_reads_only_the_day_sum() -> None:
    """c = M a for every root, M = link_map(window), checked against the tick-by-tick fold (D.fold) on all 240 roots. Over the
    default order's period M has rank 1 and four equal rows, the day vector's (every link reads f); over 't mod 4''s
    60 ticks rank 2 (the day sum and the clock of two)."""
    import numpy as np
    for window, order in ((D.PERIOD, None), (60, "t mod 4"), (7, None)):
        kw = {} if order is None else {"order": order}
        M = D.link_map(window, **kw)
        for a in e8.ROOTS:
            assert tuple(int(x) for x in M @ np.array(a)) == D.per_link(Root(a), window, **kw) == D.fold(Root(a), window, **kw)
    M = D.link_map(D.PERIOD)
    assert np.linalg.matrix_rank(M) == 1 and all((M[j] == M[0]).all() for j in range(4))
    assert all(int(M[0] @ np.array(a)) == day_sums.day_sum(Root(a)) for a in e8.ROOTS)
    assert np.linalg.matrix_rank(D.link_map(60, order="t mod 4")) == 2


def main() -> int:
    for k, t in list(globals().items()):
        if k.startswith("test_"):
            t()
            print("ok", k)
    return 0


if __name__ == "__main__":
    sys.exit(main())

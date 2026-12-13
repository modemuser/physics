"""The observer's durations against the machine's (spacetime.durations, modem.durations, run 2418): which of the machine's clocks an
observer counting in its own durations can see."""
from __future__ import annotations

import sys
from fractions import Fraction

from physics import e8
from physics.e8 import Root
from physics.machine import plate as E, tick
from physics.modem import modulation
from physics.modem import durations as D


def test_the_observers_durations_come_from_the_day_and_the_links() -> None:
    """Nothing is set: the links are E12's four null links; the four is one tick on each; the period is
    lcm(day, links) = 60, two days, half the machine's year; a link's share of it is 15 ticks; the day and the links
    share one factor, 2."""
    assert D.LINKS == 4 and D.FOUR == 4 and D.STEP == 1
    assert (D.SHARED, D.PERIOD, D.LINK_SHARE) == (2, 60, 15)
    assert 2 * tick.DAY == D.PERIOD and 2 * D.PERIOD == tick.YEAR
    assert D.MACHINE == {"tick": 1, "hour": 10, "day": 30, "year": 120}


def test_space_times_durations_know_no_machine_day_until_given_one() -> None:
    """Space-time's own counts are its four links; period, link share and shared factor are functions of a day handed
    in. Given 30 they are 60, 15, 2; given a day coprime to four (say 15 or 7) each link would get every tick of the
    day and nothing would be shared."""
    from physics.spacetime import durations as ST
    assert (ST.period(30), ST.link_share(30), ST.shared(30)) == (60, 15, 2)
    assert [ST.shared(d) for d in (7, 15)] == [1, 1]
    assert sorted(ST.link_ticks(0, 15)) == list(range(15))


def test_a_link_gets_one_half_of_the_day_in_a_period() -> None:
    """In a period, from any start, link j holds the 15 ticks of the day of parity j, each once; in a machine day the
    links hold 8, 8, 7, 7 ticks, not a whole half each."""
    for start in (0, 7, 29):
        for j in range(4):
            got = sorted(D.link_ticks(j, D.PERIOD, start))
            assert got == list(range(j % 2, tick.DAY, 2))
    assert [len(D.link_ticks(j, tick.DAY)) for j in range(4)] == [8, 8, 7, 7]


def test_only_the_period_lets_the_hours_clocks_cancel_on_the_links() -> None:
    """The machine's clocks, the carriers of period 1 (steady), 2, 3 and 5 (modem.modulation): counted over a step, a
    four, fifteen ticks, an hour or a machine day, every clock leaves something on some link; over the observer's
    period (and so over the year, two periods) only the steady part and the clock of two do, and the clocks of three
    and five add to nothing on every link."""
    every = {1: True, 2: True, 3: True, 5: True}
    for w in (D.STEP, D.FOUR, D.LINK_SHARE, tick.HOUR, tick.DAY):
        assert D.clocks_seen(w) == every
    assert D.clocks_seen(D.PERIOD) == D.clocks_seen(tick.YEAR) == {1: True, 2: True, 3: False, 5: False}
    assert D.clocks_seen(D.PERIOD, start=11) == {1: True, 2: True, 3: False, 5: False}


def test_over_a_period_time_is_the_steady_clock_and_direction_the_clock_of_two() -> None:
    """Over a period the steady part moves a root by LINK_SHARE f / DAY on every link (time) and the clock of two by
    -LINK_SHARE (sigma / 2) (-1)^j (direction in space): c_j = LINK_SHARE (f / DAY - (sigma / 2) (-1)^j), for all
    240 roots."""
    for i, a in enumerate(e8.ROOTS):
        r = Root(a)
        f, sg = Fraction(tick.day_sum(r)), Fraction(int(E.SIGMA[i]))
        want = tuple(D.LINK_SHARE * (f / tick.DAY - sg / 2 * (-1) ** j) for j in range(4))
        assert D.per_link(r, D.PERIOD) == want
        assert D.per_link(modulation.piece(r, 1), D.PERIOD) == tuple(D.LINK_SHARE * f / tick.DAY for _ in range(4))
        assert D.per_link(modulation.piece(r, 2), D.PERIOD) == tuple(-D.LINK_SHARE * sg / 2 * (-1) ** j for j in range(4))


def main() -> int:
    for k, t in list(globals().items()):
        if k.startswith("test_"):
            t()
            print("ok", k)
    return 0


if __name__ == "__main__":
    sys.exit(main())

"""The tick against the best clock: the 27Al+ ion clock of Brewer et al. 2019 (physics.data.clocks), run 2798.

The clock reads its own line to a fractional uncertainty f = 9.4e-19; over one period that is f of a turn. Two things
are compared inside one period 1/nu of the line (nu = c/lambda from the wavelength the paper prints):

    one tick             t_P nu of a turn (the tick is the Planck time, si.tick_seconds(), no Setting)
    the phase's cost     l(f) = 3 log_4(1/f) events of two for the median target (modem.reach.letters_needed, ONE-442)

The package does not fix how many ticks an event of two takes: there is no function and no Setting for it. So the
result is a bound: the events for the clock's precision fit in one period as long as an event of two takes

    k <= N = 1/(nu t_P l)

ticks. Two candidates for k, computed both and neither adopted (candidates()): the year, what a body lives
(modem.projection.body), if an event of two is of bodies; and one, a halving a tick, as gravity's coupling is halved
once per tick of the body's year (config gravity_halvings; ONE-511).
"""
from __future__ import annotations

from physics.data import clocks
from physics.math import alphabet
from physics.modem import reach
from physics.modem.modulation import tick_laws
from physics.observer import si


def frequency() -> float:
    """nu = c/lambda, the clock line's turns a second, from the wavelength Brewer et al. print (about 267 nm)"""
    return si.value("c") / clocks.value("al27_wavelength")


def tick_in_periods() -> float:
    """t_P nu: one tick as a part of one period of the clock, a part of a turn of its line"""
    return si.tick_seconds() * frequency()


def ticks_in_a_period() -> float:
    """1/(t_P nu): the ticks one period of the clock holds"""
    return 1.0 / tick_in_periods()


def events_needed() -> int:
    """l(f): the events of two that reach the median phase to the clock's fractional uncertainty f of a turn
    (modem.reach.letters_needed with the measured median constant; 3 log_4(1/f) to leading order)"""
    return reach.letters_needed(reach.turn() * clocks.value("al27_systematic"), reach.median_constant())


def ticks_per_event_bound() -> float:
    """N = 1/(nu t_P l): the events of two for the clock's precision fit in one period of the clock as long as an
    event of two takes no more than N ticks. The ticks per event of two are not fixed by the package."""
    return ticks_in_a_period() / events_needed()


def candidates() -> dict[str, int]:
    """Two candidate numbers of ticks for one event of two, neither adopted and neither a Setting: "year", the year
    (tick_laws.year, four days, what a body lives), if an event of two is of bodies; "tick", one a tick, a halving a
    tick as in gravity's halvings over a year."""
    return {"year": tick_laws.year(), "tick": alphabet.ALEPH}


def seconds_for_the_precision(ticks_per_event: float) -> float:
    """l k t_P: the seconds the events of two for the clock's precision take at k ticks an event"""
    return events_needed() * ticks_per_event * si.tick_seconds()


def margin(ticks_per_event: float) -> float:
    """N/k = (1/nu)/(l k t_P): how many times the events for the clock's precision fit in one period at k ticks an event"""
    return ticks_per_event_bound() / ticks_per_event

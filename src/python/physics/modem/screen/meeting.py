"""Every meeting is the modem's (run 2743): the machine only ticks.

The owner, 16 Dec: the bracket [E_a, E_b] is math; finding two chronons at one place is the modem's (places are the
modem's); the event is the observer's; so the machine is the tick, the chronons and the holons, and nothing of the
machine defines or reads a meeting (tests/test_sides.py::test_the_machine_only_ticks). The meetings of the engines live
in the modem: modem.screen.meetings (the candidate pair maps and the Cartan meeting, run 2724, 2725), modem.screen.meeting_rule (the
one rule for light and bodies and the found meeting, run 2728), modem.screen.raster_meetings (the raster's meetings, on the
machine's ticking raster), modem.screen.chronon_meetings (the chronons'), modem.screen.quasicrystal_meetings (the screen's). This module holds
what the modem reads at a meeting.

A meeting's light is what the vacuum does not see. Two opposite roots meet in H_a = [E_a, E_-a], the Cartan direction
along a (simply laced). The vacuum (modem.translation.condensate, run 2744: a root's orbit under w^6, which the tick keeps) gives
the Cartan its mass matrix

    M_hk = sum_i |c_i|^2 <h, v_i><k, v_i>,

and H_a splits, orthogonally in E8's one form, into
    light   the part on the directions no root of the vacuum sees (<h, v_i> = 0 for all i): massless;
    heavy   the rest of the part on the tick's periods 1, 2, 3 (the Standard Model's Cartan): massive;
    ring    the part on the tick's ring, ker Phi_5(w): massive, and kept apart from the rest when the vacuum's ring
            parts sum to nought (an orbit of w^6).
Each part's mass is the Rayleigh quotient <h, M h>/<h, h> (exact on an eigen-direction).

The bracket's fusion: two at one place whose roots add to a root meet as [E_a, E_b] = N_(a,b) E_(a+b), N = +-1
(math.e8.bracket's structure constants); a + b not a root, nothing fuses.

This module names nothing: which root condenses is the caller's (the dictionary names the roots); the modem reads no
name. No Setting is read or added.
"""
from __future__ import annotations

from dataclasses import dataclass
from fractions import Fraction
from functools import lru_cache
from typing import Sequence

from physics.math import e8
from physics.math.counts import RANK
from physics.math.e8 import bracket
from physics.modem.translation import condensate as C

Vec = tuple[Fraction, ...]
_RING_PERIOD = 5                 # number: the tick's ring, ker Phi_5(w) (modem.translation.condensate)


def tick_vacuum(v: Sequence[int]) -> dict:
    """The vacuum the tick keeps (run 2744): the orbit of the condensing root v under w^6 (the identity on the tick's
    periods 1, 2, 3, of period 5 on the ring), equal weights."""
    return C.orbit_condensate(v, 6)


@lru_cache(maxsize=1)
def whole_cartan() -> tuple[Vec, ...]:
    """E8's eight Cartan directions as the tick splits them: periods 1, 2, 3 (the Standard Model's) and the ring."""
    return C.gauge_cartan() + C.carrier_space(_RING_PERIOD)


def project(x: Sequence, space: Sequence[Vec]) -> Vec:
    """The orthogonal projection (E8's form) of x on span(space), exact; nought for an empty space."""
    basis: list[Vec] = []
    for s in space:                                             # Gram-Schmidt, exact
        y = tuple(Fraction(t) for t in s)
        for b in basis:
            k = C.form(b, y) / C.form(b, b)
            y = tuple(p - k * q for p, q in zip(y, b))
        if any(y):
            basis.append(y)
    out = [Fraction(0)] * RANK
    for b in basis:
        k = C.form(b, x) / C.form(b, b)
        out = [p + k * q for p, q in zip(out, b)]
    return tuple(out)


def massless(vacuum: dict) -> list[Vec]:
    """A basis of the Cartan directions the vacuum does not see: <h, v_i> = 0 for every root v_i of the vacuum."""
    return C.unseen_by(vacuum, whole_cartan())


def mass2(h: Sequence, vacuum: dict) -> Fraction:
    """<h, M h>/<h, h>, M the vacuum's Cartan mass matrix (one coupling, |Phi| = 1): a direction's mass squared when h is
    an eigen-direction of M."""
    return sum((c * C.form(h, v) ** 2 for v, c in vacuum.items()), Fraction(0)) / C.form(h, h)


@dataclass(frozen=True)
class Split:
    """H_a split by the vacuum: light (massless), heavy (massive, on the tick's periods 1, 2, 3), ring (period 5)."""
    light: Vec
    heavy: Vec
    ring: Vec


def split(a: Sequence[int], vacuum: dict) -> Split:
    """The meeting of a with its opposite, H_a, read through the vacuum."""
    light = project(a, massless(vacuum))
    sm = project(a, C.gauge_cartan())
    return Split(light, tuple(p - q for p, q in zip(sm, light)), project(a, C.carrier_space(_RING_PERIOD)))


def ring_mixes_with_the_rest(vacuum: dict) -> bool:
    """Whether the vacuum's mass matrix has a block between the ring and the periods 1, 2, 3."""
    return any(x != 0 for row in C.mixing(vacuum, C.gauge_cartan(), C.carrier_space(_RING_PERIOD)) for x in row)


def ring_masses2(vacuum: dict) -> list[float]:
    """The masses squared of the ring's four directions under the vacuum (the eigenvalues of M on the ring)."""
    return sorted(float(m) for m, _ in C.neutral_masses(vacuum, C.carrier_space(_RING_PERIOD), C.carrier_space(1)))


def fuse(a: Sequence[int], b: Sequence[int]) -> tuple[int, e8.Root] | None:
    """The bracket's fusion of two roots at one place: (N, a + b) when a + b is a root, [E_a, E_b] = N E_(a+b); else
    None."""
    return bracket.bracket_of_roots(a, b)

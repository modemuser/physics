"""Is the bit a half of the One? (run 2768; modem.stack.bit_readings). Level 1.

The owner (16 Dec): "Every chronon has alpha plus omega equals 1. And this feels like you now telling me that some mysterious
Q and Q bar ... has 2. ... Where are we wrong? And if we're not wrong, what does it mean for the rest?"

Every root has <alpha, alpha> = 2, so the One of a chronon is its half-norm. Read in that unit the bit is the part of the
chronon along the reader theta, h_t = g_t/2, and the rest is across: 1 = h_t^2 + tau_t^2 on every tick (Pythagoras in E8).

The targets first:
  1. per tick, every root, every tick: a velocity reading of the bit with tau^2 + v^2 = 1 and tau real
     (whole v = g: red on the 60; cosine v = g/2: the target);
  2. the targets that use the bit as a step, under the cosine reading (the ledger's ansatz bit_reading, run 2770; passed explicitly here): one link a step,
     the light-cone count on the links, the places' meetings, the counts and the clock N = alpha/omega, the day's drift,
     alpha as the share of own time (CRY-1557), the whole action a day (modem.translation.action);
  3. where the cosine meets structure already there: the screen's step (T/2, x) of CRY-656, light at half a cube side;
  4. the One on both levels, shares of a day and per tick, for one reading.
"""
from __future__ import annotations

import sys
from collections import Counter
from fractions import Fraction

from physics.machine import tick
from physics.modem import day_sums
from physics.modem import readout
from physics.math.e8 import ROOTS, Root, inner
from physics.modem.screen.places import Places
from physics.modem.stack import bit_readings as B
from physics.modem.stack import size_two as Z
from physics.tests.targets import expected_failure, run_module

_SIXTY = sorted({r for r, _, _ in Z.size_two()})
_HALF = Fraction(1, 2)


# ---------------------------------------------------------------------------------------------------- 1. per tick

@expected_failure("read whole (v = g, CRY-1557, CRY-1651) the 60 roots of theta's and -theta's rings (Q, Qbar) have one "
                  "tick a day with tau^2 = 1 - g^2 = -3: no real own time")
def test_own_time_is_real_on_every_tick_with_the_bit_read_whole() -> None:
    """Target: for every root and tick, tau_t^2 = 1 - v_t^2 >= 0 with v_t = g_t."""
    bad = [(r, t) for r in ROOTS for t, g in enumerate(readout.bits(r)) if B.own_time_squared(g, "whole") < 0]
    assert not bad, f"{len(bad)} ticks with tau^2 < 0"


def test_own_time_is_real_on_every_tick_with_the_bit_read_as_the_cosine() -> None:
    """Target: for every root and tick, tau_t^2 + h_t^2 = 1 with tau_t^2 >= 0, h_t = g_t/2. Values tau^2 = 1 (empty tick),
    3/4 (a bit of size one), 0 (the size-two tick: light-like, the chronon is the reader +-theta)."""
    seen = Counter()
    for r in ROOTS:
        for g in readout.bits(r):
            v, tau2 = B.velocity(g, "cosine"), B.own_time_squared(g, "cosine")
            assert tau2 + v * v == 1 and tau2 >= 0
            seen[tau2] += 1
    assert seen == {1: 3780, Fraction(3, 4): 3360, 0: 60}


def test_the_own_time_of_a_tick_is_the_part_across_the_reader() -> None:
    """Why the cosine: w^t alpha = h theta + x_perp with h = <w^t alpha, theta>/<theta, theta> = g/2 (the reflection
    s_theta moves the chronon by g theta = 2 h theta, twice its distance h theta to the mirror). Computed from the vector
    itself: <x_perp, x_perp>/2 = 1 - h^2, on every tick of every root. So tau^2 is not chosen: it is the half-norm of the
    part of the chronon across the reader, and it is never negative."""
    for r in ROOTS:
        g = readout.bits(r)
        for t in range(tick.DAY):
            h, across = B.along_and_across(r, t)
            assert h == Fraction(g[t], 2) and across == 1 - h * h >= 0


def test_on_average_the_reader_takes_one_eighth_of_the_one() -> None:
    """Over all 240 roots and 30 ticks the mean of h^2 is 1/8 = 1/rank (the mean of g^2 is 1/2, CRY-1208), so the mean
    own time squared is 7/8: the One of a chronon spread evenly over E8's eight directions, one of them the reader's."""
    assert readout.mean_square_bit() == _HALF
    n = len(ROOTS) * tick.DAY
    assert sum(B.velocity(g, "cosine") ** 2 for r in ROOTS for g in readout.bits(r)) / n == Fraction(1, 8)
    assert sum(B.own_time_squared(g, "cosine") for r in ROOTS for g in readout.bits(r)) / n == Fraction(7, 8)


# ---------------------------------------------------------------------------------------------------- 2. the steps

def test_one_link_a_step_for_every_lone_chronon_read_as_the_cosine() -> None:
    """Target (run 2767's red one), read as the cosine: no chronon alone at its place moves more than one link in one tick on E12's
    four links under c -> c + h n_j: the 180 move at most 1/2 a tick, the 60 exactly 1 on their size-two tick."""
    most = {}
    for r in ROOTS:
        P = Places(reading="cosine")
        pid = P.add([r])
        P.step(tick.DAY)
        path = P.places[pid].path
        most[r] = max(sum(abs(a - b) for a, b in zip(path[t + 1], path[t])) for t in range(tick.DAY))
    assert {most[r] for r in _SIXTY} == {1}
    assert {most[r] for r in ROOTS if r not in _SIXTY} == {_HALF}


def test_one_link_a_step_on_the_links_over_any_window_read_as_the_cosine() -> None:
    """Target (run 2767's red window target), read as the cosine: over any k >= 1 consecutive ticks no lone chronon is more than k
    links from where it was; the 60's worst window (3 links in 2 ticks, 4 in 3 read whole) is 3/2 and 2."""
    assert max(Z.link_excess(r, 1, reading="cosine") for r in ROOTS) <= 0
    assert max(Z.line_excess(r, 1, reading="cosine") for r in ROOTS) <= 0


def test_the_places_read_as_the_cosine_are_the_places_read_whole_twice_as_far_apart() -> None:
    """Every place moves by its summed bit, linear in the bits, so reading the bit as the cosine is a change of scale on the
    links: started at `at`, the cosine paths are half the whole paths started at 2 at, and the meetings, the merges and
    the chronons that end are the same tick by tick. Who meets whom does not change; only how far apart is counted."""
    picks = [ROOTS[i] for i in (0, 31, 77, 120, 163, 201)] + _SIXTY[:2]
    ats = [(i % 3, (2 * i) % 3, 0, -(i % 2)) for i in range(len(picks))]
    runs = {}
    for reading, scale in (("whole", 2), ("cosine", 1)):
        P = Places(reading=reading)
        ids = [P.add([r], at=tuple(scale * x for x in a)) for r, a in zip(picks, ats)]
        P.step(3 * tick.DAY)
        runs[reading] = (P, ids)
    (Pw, iw), (Ph, ih) = runs["whole"], runs["cosine"]
    for a, b in zip(iw, ih):
        assert [tuple(Fraction(x, 2) for x in p) for p in Pw.places[a].path] == Ph.places[b].path
    assert [h[1:3] for h in Pw.history] == [h[1:3] for h in Ph.history]
    assert any(h[1] for h in Pw.history)       # at least one meeting happened


def test_the_counts_and_the_clock_do_not_depend_on_the_reading() -> None:
    """A tick is empty iff its bit is 0 in every reading (v = 0 iff g = 0), so E, Q, alpha = E/30, omega = Q/30, the clock
    N = alpha/omega and the temperature 1/T = ln(alpha/omega) are the same under all three readings; the laws that rest on
    them (Schwarzschild's clock and ruler, the perihelion, light bending, observer.spacetime.gravity with M put in) read
    no velocity of the bit and are unchanged."""
    for r in ROOTS:
        g = readout.bits(r)
        for reading in B.READINGS:
            assert sum(1 for x in g if B.velocity(x, reading) == 0) == readout.counts(r)[0]


def test_the_day_drift_stays_linear_read_as_the_cosine() -> None:
    """The day's drift sum_t v_t is linear in the root for the whole and the cosine readings: sum g = f = <alpha, b>
    (Lean, CRY-056), sum h = f/2; the sign reading breaks it on exactly the 60 (f -+ 1)."""
    b = day_sums.day_vector()
    for r in ROOTS:
        f = inner(r, b)
        assert B.drift(r, "whole") == f and B.drift(r, "cosine") == Fraction(f, 2)
        assert (B.drift(r, "sign") != f) == (r in _SIXTY)


@expected_failure(lambda: "read as the cosine the own time of a day is E + (sqrt3/2)(Q - s), s = 1 on the 60 and 0 else: "
                          "irrational for every root with a bit; alpha = E/30 stays the share of empty ticks, no longer "
                          "the share of own time (CRY-1557 holds read whole, on the 180)")
def test_alpha_is_the_share_of_own_time_read_as_the_cosine() -> None:
    """Target (CRY-1557's reading, carried to the cosine): sum_t tau_t = E for every root."""
    for r in ROOTS:
        assert B.day_own_time(r, "cosine") == (readout.counts(r)[0], 0)


def test_the_own_time_of_a_day_read_as_the_cosine() -> None:
    """The fact behind the expected failure: sum_t tau_t = E + (sqrt3/2)(Q - s) exactly (a + b sqrt3), s = 1 on the 60."""
    for r in ROOTS:
        e, q = readout.counts(r)
        s = int(r in _SIXTY)
        assert B.day_own_time(r, "cosine") == (e, Fraction(q - s, 2))


@expected_failure("read as the cosine a tick acts h^2 in {0, 1/4, 1}: the day's action S/4 is 3/2, 3, 7/2, 15/4, 19/4, 5 "
                  "or 15/2 of the One, whole only for S = 12, 20; with the quantum moved to 1/4 it is S again "
                  "(a change of unit, modem.translation.action)")
def test_the_action_of_a_day_is_whole_read_as_the_cosine() -> None:
    """Target (Bohr and Sommerfeld, modem.translation.action with hbar the One): sum_t h_t^2 is whole for every root."""
    for r in ROOTS:
        assert B.day_squares(r, "cosine")[0].denominator == 1


# ---------------------------------------------------------------------------------------------------- 3. structure met

def test_the_cosine_is_the_screen_steps_half_own_time() -> None:
    """CRY-656: for a step a on the four links, sum a^2 = |x|^2 + (T/2)^2, T = sum a (the links' own time), x = sum a_i s_i,
    |s_i|^2 = 3/4: the links are orthonormal in (T/2, x). For the step g e_j: T/2 = g/2 = h on every tick (an identity), and
    |x|^2 = 3/4 = tau^2 exactly on the ticks with a bit of size one. On the size-two tick E8 splits (tau^2, h^2) = (0, 1),
    the screen (|x|^2, (T/2)^2) = (3, 1); on an empty tick (1, 0) against (0, 0). The two splits of the One agree on the
    3360 ticks of size one only."""
    agree = Counter()
    for r in ROOTS:
        for g in readout.bits(r):
            x2, half_T2 = B.screen_step_split(g)
            assert half_T2 == B.velocity(g, "cosine") ** 2
            agree[(abs(g), x2 == B.own_time_squared(g, "cosine"))] += 1
    assert agree == {(0, False): 3780, (1, True): 3360, (2, False): 60}
    assert B.screen_step_split(2) == (3, 1) and B.screen_step_split(0) == (0, 0)


def test_the_cosine_tick_is_the_link_body_with_speed_and_own_time_swapped() -> None:
    """CRY-656: a body along an E12 null link goes at beta = sqrt3/2 of the links' cone, own time 1/gamma = 1/2. Read as
    the cosine a tick with a bit of size one goes at |v| = 1/2, own time sqrt3/2: (v^2, tau^2) = (1/4, 3/4) against the link's
    (3/4, 1/4). |v| = 1/2 is also light's speed on the walk's cone (half a cube side a step, CRY-065); read as the cosine it
    is not light (tau != 0). Numbers met, no mechanism tested."""
    v2, tau2 = B.velocity(1, "cosine") ** 2, B.own_time_squared(1, "cosine")
    assert (v2, tau2) == (Fraction(1, 4), Fraction(3, 4))
    link_beta2 = Fraction(3, 4)
    assert (tau2, v2) == (link_beta2, 1 - link_beta2)


def test_every_step_on_the_screen_is_null_and_zigzags_are_space_like_for_all() -> None:
    """On the screen (modem.point) each tick's step g n_j is null for every g (0 and 2 included): per tick the screen's
    form sees no tick faster than light. Over two ticks a zigzag u = n_a - n_b is space-like (<u, u> = 2) for 160 of
    the 180 ordinary roots as well: the space-like windows of run 2767 are not the 60's alone; every reading scales
    <u, u> on the 180 by v^2/g^2 and keeps its sign on all 240."""
    import numpy as np
    from physics.modem import modem as M
    eta = np.diag([-1.0, 1.0, 1.0, 1.0])
    for g in (-2, -1, 0, 1, 2):
        for j in range(4):
            p = M.point(tuple(g * int(k == j) for k in range(4)))
            assert abs(p @ eta @ p) < 1e-12
    whole_ivs = {}
    ordinary_space_like = 0
    for r in ROOTS:
        path = Z.link_path(r, 2 * tick.DAY, reading="whole")
        ivs = [Z.interval(tuple(a - b for a, b in zip(path[t + 2], path[t]))) for t in range(2 * tick.DAY - 1)]
        whole_ivs[r] = ivs
        if r not in _SIXTY and any(iv == 2 for iv in ivs):
            ordinary_space_like += 1
    assert ordinary_space_like == 160
    for reading in B.READINGS:
        scale = B.velocity(1, reading) ** 2
        seen_sl = set()
        for r in ROOTS:
            path = Z.link_path(r, 2 * tick.DAY, reading=reading)
            for t in range(2 * tick.DAY - 1):
                iv = Z.interval(tuple(a - b for a, b in zip(path[t + 2], path[t])))
                w = whole_ivs[r][t]
                assert (iv > 0) == (w > 0) and (iv < 0) == (w < 0)
                if r not in _SIXTY:
                    assert iv == scale * w
                    if iv > 0:
                        seen_sl.add(iv)
        assert seen_sl == {2 * scale}


# ---------------------------------------------------------------------------------------------------- 4. both levels

@expected_failure("no reading v = phi(g) of the bit alone does all three: Sum tau = E forces phi(+-1) = +-1 and "
                  "|phi(+-2)| = 1, and then the 60's drift is f -+ 1, not linear. whole fails (i) on the 60, cosine "
                  "fails (ii) on every root with a bit, sign fails (iii) on the 60 (by hand; computed)")
def test_the_one_on_both_levels_for_one_reading_of_the_bit() -> None:
    """Target: one reading v = phi(g) under which (i) per tick tau^2 + v^2 = 1, tau real, all 240 x 30; (ii) the shares
    of a day are the counts: sum_t tau_t = E, so alpha = E/30 is the share of own time and alpha + omega = 1; (iii) the
    day's drift is linear in the root, sum_t v_t = c <alpha, b>."""
    assert any(all(B.the_one_on_both_levels(reading).values()) for reading in B.READINGS)


def test_which_level_each_reading_keeps() -> None:
    """The table behind the expected failure: (per tick real, alpha the share of own time, linear drift)."""
    assert B.the_one_on_both_levels("whole") == {"per tick": False, "share of own time": False, "linear drift": True}
    assert B.the_one_on_both_levels("cosine") == {"per tick": True, "share of own time": False, "linear drift": True}
    assert B.the_one_on_both_levels("sign") == {"per tick": True, "share of own time": True, "linear drift": False}


def test_read_as_the_cosine_the_one_holds_on_both_levels_in_squares() -> None:
    """Read as the cosine the One holds per tick (h^2 + tau^2 = 1) and over a day in squares: (1/30) sum h^2 + (1/30) sum tau^2
    = 1 for all 240, with sum h^2 = (Q + 3s)/4 (CRY-1587: sum g^2 = Q + 3s). The counted shares alpha + omega = 1
    (E + Q = 30) hold beside it under every reading."""
    for r in ROOTS:
        e, q = readout.counts(r)
        s = int(r in _SIXTY)
        v2, tau2 = B.day_squares(r, "cosine")
        assert v2 + tau2 == tick.DAY and v2 == Fraction(q + 3 * s, 4) and e + q == tick.DAY


# ---------------------------------------------------------------------------------------------------- 5. the bit as a unit

# The owner (16 Dec): "we have a definition for bit, and it's not one of the ground units ... They are related to temperature
# ... Maybe we're wrong to include temperature in our base set, and we should include bit. And then the 2 disappears."

def test_a_unit_of_the_bit_in_which_every_bit_is_at_most_one_bit() -> None:
    """Target (the owner's, as he means it): a unit of the bit in which every bit of every root, every tick, has size at most
    one bit. The unit is the reader's half-norm <theta, theta>/2 = 1 measured along theta, i.e. h = g/<theta, theta>:
    h in {0, +-1/2, +-1}, and |h| = 1 only where the chronon is the reader."""
    sizes = Counter(abs(B.velocity(g, "cosine")) for r in ROOTS for g in readout.bits(r))
    assert max(sizes) == 1 and sizes == {0: 3780, _HALF: 3360, 1: 60}


@expected_failure("a change of unit scales every bit alike, so the ratio 2 : 1 between the 60 size-two ticks and the "
                  "3360 ticks of size one stays in every unit; it is E8's (no read-out of the lattice is ternary, "
                  "run 2767), not the units'")
def test_a_unit_of_the_bit_in_which_every_carrying_tick_carries_exactly_one_bit() -> None:
    """Target (the 2 disappears): one unit u > 0 in which |g|/u = 1 on every tick that carries a bit. The candidates are
    the sizes the bits take; no one of them makes all equal."""
    sizes = {abs(g) for r in ROOTS for g in readout.bits(r) if g}
    assert any({Fraction(s, u) for s in sizes} == {1} for u in sizes)


def test_temperature_for_the_bit_in_the_base_units_keeps_the_two() -> None:
    """The owner's idea on the cube of physics (math.cube): put entropy S, counted in bits (k_B T ln 2 a bit), in the base in
    place of Theta. Theta = M L^2 T^-2 S^-1 is unimodular, so the determinant of (c, hbar, G, k_B) can change only its sign:
    over the SI's (M, L, T, K) it is 2, over (M, L, T, bit), the base since run 2769, k_B is (0, 0, 0, 1) and it is -2. The 2 sits in c, hbar, G over
    (M, L, T) alone (det = -2), which hold no temperature; the bit as a base unit does not remove it."""
    from physics.math import cube, units
    assert cube.UNITS == ("M", "L", "T", "bit") and cube.CONSTANTS["k_B"] == (0, 0, 0, 1)   # the bit in the base (run 2769)
    assert cube.determinant(("c", "hbar", "G", "k_B")) == -2
    assert units.determinant(units.SI_AXES) in (2, -2)                                         # the SI's kelvin frame: |det| 2
    three = [[cube.CONSTANTS[n][u] for u in range(3)] for n in ("c", "hbar", "G")]
    det3 = sum(three[0][i] * (three[1][(i + 1) % 3] * three[2][(i + 2) % 3] - three[1][(i + 2) % 3] * three[2][(i + 1) % 3])
               for i in range(3))
    assert det3 == -2


def test_the_size_two_tick_read_whole_is_sideways_not_backwards() -> None:
    """Read whole the size-two tick has tau^2 = 1 - g^2 = -3: tau = i sqrt3, an imaginary own time, which is a space-like
    step (v^2 = 4 > 1), not a step back in time (that would be a real tau with time reversed). On E12's links the same
    three ticks (-s, 2s, -s) make u with own time T = sum u = 0 and <u, u> = 6 > 0: sideways, neither forward nor back
    (run 2767). Read as the cosine the tick is light-like (tau^2 = 0) and the window u/2 still has T = 0, <u/2, u/2> = 3/2."""
    for r in _SIXTY:
        g = readout.bits(r)
        (t,) = [s for s, x in enumerate(g) if abs(x) == 2]
        assert B.own_time_squared(g[t], "whole") == -3 and B.own_time_squared(g[t], "cosine") == 0
        T = t + tick.DAY if t < 1 else t
        for reading, form in (("whole", 6), ("cosine", Fraction(3, 2))):
            path = Z.link_path(r, T + 3, reading=reading)
            u = tuple(a - b for a, b in zip(path[T + 2], path[T - 1]))
            assert sum(u) == 0 and Z.interval(u) == form


def test_every_reading_is_odd_in_the_bit() -> None:
    """CPT guard for the switch: v(-g) = -v(g) in every reading, so charge conjugation (alpha -> -alpha, g -> -g) carries
    each reading to itself; a place read as the cosine runs back exactly (unstep)."""
    for reading in B.READINGS:
        for g in (-2, -1, 0, 1, 2):
            assert B.velocity(-g, reading) == -B.velocity(g, reading)
    P = Places(reading="cosine")
    pid = P.add([_SIXTY[0]], at=(1, 0, 0, 0))
    P.add([ROOTS[5]])
    P.step(40)
    P.unstep(40)
    assert P.places[pid].c == [1, 0, 0, 0] and P.t == 0


# ---------------------------------------------------------------------------------------------------- 6. the ledger

def test_places_and_the_readers_read_the_ledgers_setting() -> None:
    """Run 2770: the reading of the bit is one setting, bit_reading, in the ledger; Places and the readers (velocity,
    size_two's link_path and line_excess) take their default from it, so nothing hard-codes a reading. Its value is
    'whole' (an interpretation): the cosine, a candidate ansatz reaching one link a step, turned law tests red as the
    default (the CPT targets of the places and of radiation, the four holons at rest, the places' meetings)."""
    from physics import config
    s = config.setting("bit_reading")
    assert s.value in B.READINGS and "cosine" in B.READINGS
    assert Places().reading == s.value
    for g in (-2, -1, 0, 1, 2):
        assert B.velocity(g) == B.velocity(g, s.value)
    r = _SIXTY[0]
    assert Z.link_path(r, 40) == Z.link_path(r, 40, reading=s.value)
    assert Z.line_excess(r, 1) == Z.line_excess(r, 1, reading=s.value)
    with config.override(bit_reading="cosine"):
        assert Places().reading == "cosine" and B.velocity(2) == 1


def main() -> int:
    return run_module(globals())


if __name__ == "__main__":
    sys.exit(main())

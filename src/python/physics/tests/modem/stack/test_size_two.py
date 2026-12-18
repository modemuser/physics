"""The bit of size two (run 2767; modem.stack.size_two). Level 1.

The owner (16 Dec): "We have a 30-bit ternary chronon. And now I see a -2. That is broken physics in my understanding."

The targets first: (1) a chronon's tick carries at most one bit; (2) one link a step, per tick and (the owner's proposal,
probe e: "follow the bits ... if it's 2, move 2 steps") over windows of k >= 2 ticks, on one line and on the four links;
(3) every body the dictionary names moves at most one link a tick. Then the probes, each a fact of the package:
(a) the mirror level, (b) the read-out and the closing root, (c) which multiplets and which bodies, (d) the shares.
"""
from __future__ import annotations

import sys
from collections import Counter
from fractions import Fraction

from physics.machine import tick
from physics.modem import day_sums
from physics.modem import readout
from physics.math.e8 import ROOTS, THETA, Root, inner
from physics.modem.screen.places import Places
from physics.modem.stack import size_two as Z
from physics.observer import dictionary as D
from physics.tests.targets import expected_failure, run_module

_SIXTY = sorted({r for r, _, _ in Z.size_two()})


def _names(roots) -> str:
    c = Counter(D.name(r) for r in roots)
    return ", ".join(f"{k} {v}" for k, v in sorted(c.items()))


# ---------------------------------------------------------------------------------------------------- the targets

@expected_failure(lambda: "60 (root, tick) pairs carry a bit of size two, one a day on each root of theta's and "
                          f"-theta's rings ({_names(_SIXTY)}), each exceeding one unit by exactly 1; the other 180 "
                          "roots are ternary all day. E8 forces it: no lattice read-out is ternary (probe b)")
def test_a_chronons_tick_carries_at_most_one_bit() -> None:
    """Target (the owner's ternary chronon): for every root alpha and tick t, g_t(alpha) = <w^t alpha, theta> is in {-1, 0, 1}."""
    bad = [(tuple(r), t, g) for r in ROOTS for t, g in enumerate(readout.bits(r)) if abs(g) > 1]
    assert not bad, f"{len(bad)} pairs with |g| = 2, e.g. {bad[:2]}"


@expected_failure(lambda: f"a lone chronon of the 60 ({_names(_SIXTY)}) moves 2 links on its size-two tick under the "
                          "package's rule c -> c + g n_j (the owner's 'follow the bits'); the 180 others never more than 1")
def test_one_link_a_step_for_every_lone_chronon() -> None:
    """Target: no chronon's place, alone at its place, moves more than one link in one tick on E12's four links, with the
    bit read whole (v = g)."""
    bad = []
    for r in ROOTS:
        P = Places(reading="whole")
        pid = P.add([r])
        P.step(tick.DAY)
        path = P.places[pid].path
        for t in range(tick.DAY):
            d = sum(abs(a - b) for a, b in zip(path[t + 1], path[t]))
            if d > 1:
                bad.append((tuple(r), t, d))
    assert not bad, f"{len(bad)} ticks with a step of more than one link, e.g. {bad[:2]}"


def test_one_link_a_step_on_the_line_over_any_two_ticks_or_more() -> None:
    """Target, the light-cone form on one line (probe e, i): over any k >= 2 consecutive ticks the summed bit, the move
    along the stack's level, is at most k: |g_t + ... + g_(t+k-1)| <= k for all 240 roots. Only the single size-two
    tick exceeds one unit, by exactly one."""
    assert max(Z.line_excess(r, reading="whole") for r in ROOTS) == 0
    assert {Z.line_excess(r, 1, reading="whole") for r in _SIXTY} == {1}
    assert max(Z.line_excess(r, 1, reading="whole") for r in ROOTS if r not in _SIXTY) == 0


@expected_failure(lambda: "on E12's four links consecutive ticks lie on different links, so the stencil -s, 2s, -s "
                          "does not cancel: a lone chronon of the 60 travels 3 links in 2 ticks and 4 links in 3 "
                          "(u = -s n_a + 2s n_b - s n_c, sum |u_j| = 4, <u, u> = 6 space-like); from 4 ticks on it holds")
def test_one_link_a_step_on_the_links_over_any_two_ticks_or_more() -> None:
    """Target, the light-cone form on the links (probe e, i): no lone chronon's place is more than k links (sum_j |dc_j|)
    from where it was k ticks earlier, k >= 2, under the default link order."""
    assert max(Z.link_excess(r, 2, reading="whole") for r in _SIXTY) <= 0


def test_the_links_excess_is_the_window_by_window_count() -> None:
    """link_excess is the plain count, window by window: max over t0 < ticks and k_min <= k <= ticks of
    sum_j |c_j(t0 + k) - c_j(t0)| - k on the chronon's path, the same number and the same kind of number (whole for
    the whole bit, a fraction for the cosine), on roots of the 60 and outside them, both readings, three k_min."""
    def by_hand(r: Root, k_min: int, reading: str, ticks: int = 40) -> int | Fraction:
        path = Z.link_path(r, 2 * ticks, reading=reading)
        return max(sum(abs(a - b) for a, b in zip(path[t0 + k], path[t0])) - k
                   for t0 in range(ticks) for k in range(k_min, ticks + 1))
    for r in _SIXTY[:3] + [ROOTS[i] for i in (0, 77, 163)]:
        for reading in ("whole", "cosine", "sign"):
            for k_min in (1, 2, 4):
                got, want = Z.link_excess(r, k_min, ticks=40, reading=reading), by_hand(r, k_min, reading)
                assert got == want and type(got) is type(want), (r, reading, k_min, got, want)


def test_one_link_a_step_on_the_links_over_four_ticks_or_more() -> None:
    """From four ticks on every lone chronon keeps within k links of where it was k ticks earlier (all 240 roots)."""
    assert max(Z.link_excess(r, 4, reading="whole") for r in ROOTS) <= 0
    assert max(Z.link_excess(r, 1, reading="whole") for r in ROOTS if r not in _SIXTY) <= 0


def test_every_body_the_modem_is_sent_moves_one_link_a_step() -> None:
    """Target for bodies: a place moves by its summed bit, so every whole body the dictionary sends (leptons on every
    slot, the nucleons on every slot and every quark triple: 1740 triples) moves at most one link a tick, also on the
    tick one of its quarks stands on +-theta."""
    from physics.observer.nuclei import seesaws as S
    worst, at_theta = 0, 0
    for label in ("electron", "positron", "neutrino", "antineutrino"):
        for slot in range(len(S.all_slots())):
            rs = D.body_roots(label, slot)
            worst = max(worst, max(abs(sum(readout.bits(r)[t] for r in rs)) for t in range(tick.DAY)))
    for k in S.all_slots():
        for nucleon in "pn":
            for sign in (1, -1):
                for tr in S.quark_triples(k, nucleon):
                    rs = [Root(tuple(sign * x for x in r)) for r in tr]
                    bs = [readout.bits(r) for r in rs]
                    worst = max(worst, max(abs(sum(b[t] for b in bs)) for t in range(tick.DAY)))
                    at_theta += sum(1 for b in bs for x in b if abs(x) == 2)
    assert worst == 1 and at_theta > 0


@expected_failure("the dictionary's hadron labels (one root a quark, one colour each, _hadron_roots) sum to vectors "
                  "whose bit reaches 3 (proton, neutron) and 4 (Delta++, Omega-): units adding up, not the size two; "
                  "the modem's own quark triples (seesaws) keep 1")
def test_every_hadron_the_dictionary_names_moves_one_link_a_step() -> None:
    """Target: every hadron the dictionary names (HADRONS), sent as its label's roots, moves at most one link a tick."""
    for h in D.HADRONS:
        bs = [readout.bits(r) for r in D.roots(h)]
        assert max(abs(sum(b[t] for b in bs)) for t in range(tick.DAY)) <= 1, h.name


# ---------------------------------------------------------------------------------------------------- the probes

def test_the_sixty_are_the_quark_doublets() -> None:
    """Probe c: the 60 roots with a bit of size two are exactly Q (30, a -2 a day, day sum -1) and Qbar (30, a +2 a day,
    day sum +1), one tick a day each, at w^t alpha = -theta and +theta; class (E, Q) = (14, 16) [C CRY-1558]."""
    assert len(Z.size_two()) == 60 and len(_SIXTY) == 60
    by = {D.name(r): set() for r in _SIXTY}
    for r, t, g in Z.size_two():
        by[D.name(r)].add((g, day_sums.day_sum(r), readout.counts(r)))
    assert by == {"Q": {(-2, -1, (14, 16))}, "Qbar": {(2, 1, (14, 16))}}
    w = tick.tick_matrix()
    for r, t, g in Z.size_two():
        x = r
        for _ in range(t):
            x = tuple(int(v) for v in w @ list(x))
        assert x == tuple((g // 2) * v for v in THETA)


def test_the_size_two_tick_is_a_second_difference() -> None:
    """Probe e: around the size-two tick the bits are (0, -s, 2s, -s, 0), s = g/2: the second-difference stencil, so on
    one line the place moves -s, 2s, -s and is back where it was after three ticks (<w^(+-1) theta, theta> = -1)."""
    assert Counter(Z.stencil(r) for r in _SIXTY) == {(0, 1, -2, 1, 0): 30, (0, -1, 2, -1, 0): 30}
    for r in _SIXTY:
        assert sum(Z.stencil(r, 1)) == 0


def test_on_the_links_the_jiggle_is_space_like() -> None:
    """Probe e on E12: the three ticks of the stencil lie on three different links (default order), so the jiggle is the
    displacement u = -s n_a + 2s n_b - s n_c: no own time (sum u = 0), <u, u> = 6, space-like, 4 links in 3 ticks."""
    for r in _SIXTY:
        g = readout.bits(r)
        (t,) = [s for s, x in enumerate(g) if abs(x) == 2]
        for year_day in range(4):
            T = t + tick.DAY * year_day
            path = Z.link_path(r, T + 3, reading="whole")
            u = tuple(a - b for a, b in zip(path[T + 2], path[T - 1])) if T >= 1 else None
            if u is None:
                continue
            assert sum(u) == 0 and Z.interval(u) == 6 and sum(abs(x) for x in u) == 4


def test_the_mirror_level_moves_at_most_one_in_halves() -> None:
    """Probe a: l = n + <alpha, theta>/2 is the stack level read from the mirror of s_0 (s_0 leaves it unchanged); its
    step a tick is -(g_t + g_(t+1))/2, never more than one, in halves: on the size-two tick the two units are shared out
    as two half steps. The modem's link is the stack's delta (e12_tick.G_MODEM), so there is no second place for an
    'extra unit' to go: the step on the link and the jump of the level are one number."""
    steps = Counter(x for r in ROOTS for x in Z.mirror_level_steps(r))
    assert set(steps) == {Fraction(k, 2) for k in (-2, -1, 0, 1, 2)}
    for r in ROOTS:
        g = readout.bits(r)
        assert Z.mirror_level_steps(r) == tuple(Fraction(-(g[t] + g[(t + 1) % tick.DAY]), 2) for t in range(tick.DAY))
    from physics.modem.stack import e12_tick
    assert not e12_tick.G_MODEM[8:, 8:].any()


def test_no_read_out_of_e8_is_ternary() -> None:
    """Probe b: no nonzero vector v of E8's lattice reads all 240 roots in {-1, 0, 1}: a dominant v != 0 has
    <v, theta> = sum m_i a_i >= min mark = 2 (E8 has no minuscule weight; by hand). Computed on norms 2 and 4: max 2;
    a root v has the fewest roots of size two, exactly 2 (+-v); a norm-4 v has at least 28. So theta, read off the
    ninth reflection's root, is a best read-out: two bits of size two at any tick, not fewer for any read-out."""
    assert Z.dominant_floor() == 2
    assert Z.read_out_floor() == (2, 2, 2, 28)


def test_the_two_bits_with_the_closing_root() -> None:
    """Probe b: with gamma (w gamma = -gamma, <gamma, theta> = 1) the pair (<., theta>, <., gamma>) on the size-two tick
    is (2s, s): no ternary pair; the gamma bit has its own size two on +-gamma (the W's ring of two) every tick."""
    gam = Z.closing_root()
    assert inner(gam, THETA) == 1
    assert Counter(Z.pair_bits(r)[t] for r, t, _ in Z.size_two()) == {(2, 1): 30, (-2, -1): 30}
    assert {D.name(r) for r in ROOTS if any(abs(b) == 2 for _, b in Z.pair_bits(r))} == {"W"}


def test_the_shares_add_to_one_with_a_tick_a_tick() -> None:
    """Probe d: alpha + omega = 1 for every root with omega the share of ticks that carry a bit (E + Q = 30). Counting
    the size-two tick as two bits would give the 60 E + sum |g| = 31 a day (alpha + omega = 31/30); clipping it to one
    would break the day sum f = <alpha, b> on exactly the 60 (f would be 0, not +-1) and move the mean square of the
    bit from 1/2 to 19/40."""
    b = day_sums.day_vector()
    for r in ROOTS:
        e, q = readout.counts(r)
        g = readout.bits(r)
        assert e + q == tick.DAY and sum(g) == inner(r, b)
        assert (e + sum(abs(x) for x in g) == 31) == (r in _SIXTY)
        clipped = sum(max(-1, min(1, x)) for x in g)
        assert (clipped != sum(g)) == (r in _SIXTY)
    assert readout.mean_square_bit() == Fraction(1, 2)
    clipped_sq = sum(min(1, x * x) for r in ROOTS for x in readout.bits(r))
    assert Fraction(clipped_sq, len(ROOTS) * tick.DAY) == Fraction(19, 40)


def main() -> int:
    return run_module(globals())


if __name__ == "__main__":
    sys.exit(main())

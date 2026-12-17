"""Guards for a proton collision (run 2715): what the raster's fuse and wake, and the package's colour, keep today.

A collision will be built on the raster (modem.screen.raster, meet = 'fuse'): two chronons on one pixel whose roots add to a
root of one wave (<a, b> = -1, the sum a W, a gluon or a ring root) become one; the partner goes back to the empty
pixel, hidden, with what both were (raster.hid, in the tick-0 frame), and a step back wakes it (raster._unfuse). These
tests pin that, so a change to the raster that breaks it is caught:

    the count       visible plus hidden is every chronon added, at every tick both ways, and the hidden are the
                    fusions made and not yet woken
    the root sum    the visible roots, read in the tick-0 frame, add to the same root at every tick: a fusion makes
                    a + b from a and b, so every linear label (charge, day sum, colour) is kept
    the vertex      a hidden pair and the opposite of what it made add to nothing, a + b + (-c) = 0, as each seesaw
                    r + (-r) = 0 does (observer.nuclei.seesaws: p + e, n + nu); the seesaws' own pairs never fuse
    hidden whole    a hidden chronon does not move; a fused pair wakes as it went in, at any tick, not only at the start;
                    a chronon that fuses again keeps each fusion's hidden roots, and the wakes give them back in
                    reverse order: the gas forward and back is the raster it started as (roots, places, hid, on)
    colour          every hadron the package names is a whole turn of the clock of three: its colour weight a multiple
                    of (1, 1, 1) (math.kind.invariants) and its hour pair (labels.hour_pair, the carrier of three) zero;
                    a set with a third of a turn left over is never read as one body (check_confined refuses it);
                    the visible colour of a fusing raster is kept

Already guarded elsewhere, not repeated here: annihilation to light and back, an electron and a late positron fusing
and splitting again back to t = 0, hydrogen fusing at the first tick or leaving (tests/modem/screen/test_raster.py); the
chronons' total root, charge and colour at every meeting, its ledger of chronons, baryon and lepton number
(tests/machine/test_conservation.py, modem.screen.chronons); hadrons built one quark per colour with their charges
(tests/math/kind/test_particles.py, tests/laws/test_established.py H_115, H_116).

The target of the machine running both ways, test_target_every_fusion_on_the_raster_wakes_whole, was an expected failure
until the raster kept a stack of hidden roots a chronon (run 2715, The fix): a chronon that fused a second time lost the
hidden root of its first fusion.
"""
from __future__ import annotations

import itertools
import sys
from fractions import Fraction
from typing import Any, Iterable

import numpy as np
from numpy.typing import NDArray

from physics.math import e8, kind as P
from physics.observer import dictionary as L
from physics.observer import properties
from physics.modem.screen import raster as E
from physics.observer.nuclei import seesaws as S
from physics.observer.particles import hadrons as H
from physics.math.kind import invariants as I
from physics.tests.targets import run_module
from physics.modem.screen import raster_meetings as MP

SLOW = ["test_every_slots_quark_triples_are_whole_turns"]       # about 7 s: seesaws.quark_triples on ten slots

HOUR = [properties.hour_pair(e8.ROOTS[i]) for i in range(len(e8.ROOTS))]


def _gas(seed: int = 3, n: int = 1500, side: int = 32) -> MP.Raster:
    """a dense gas of random roots with meet = 'fuse': many fusions, some of a chronon that already holds one"""
    p = MP.Raster(side, 'ii')
    p.meet = 'fuse'
    p.add_gas(n, seed=seed)
    return p


def _pairs(side: int = 64, radius: int = 4) -> MP.Raster:
    """an electron and a late positron on every pixel of a disc (as test_raster's fusing test): each fuses once"""
    p = MP.Raster(side, 'ii')
    p.meet = 'fuse'
    e = E.roots_of('e', (0,))[0]
    for root in (e, int(E.NEG[E.TICK_PERM[e]])):
        k0 = len(p.root)
        p.add_disc((side // 2, side // 2), radius, per_pixel=1)
        p.root[k0:] = root
    return p


def _visible(p: MP.Raster) -> NDArray[np.bool_]:
    return np.ones(len(p.root), dtype=bool) if p.on is None else p.on


def _root_sum(p: MP.Raster) -> tuple[int, ...]:
    return tuple(int(v) for v in E.R[E.at_tick_zero_arr(p.root[_visible(p)], p.t)].sum(0))


def _colour(roots: Iterable[Any]) -> tuple[Fraction, Fraction]:
    mu = xi = Fraction(0)
    for i in roots:
        a, b = HOUR[int(i)]
        mu, xi = mu + a, xi + b
    return mu, xi


def _visible_colour(p: MP.Raster) -> tuple[Fraction, Fraction]:
    return _colour(E.at_tick_zero_arr(p.root[_visible(p)], p.t))


# ------------------------------------------------------------------------------------------------ the count

def test_the_count_with_the_hidden_is_kept_through_fuse_and_wake() -> None:
    """A gas of 1500 on 32 x 32, 60 ticks forward and back: at every tick the chronons are all there (visible plus
    hidden = 1500), and the hidden are exactly the fusions made and not woken (the ticks' fusions summed forward, the
    wakes taken off going back); at the tick of each fusion the partner's mate is visible (later it may fuse again
    and hide in its turn)."""
    p = _gas()
    n, made = len(p.root), 0
    for _ in range(60):
        p.step()
        assert p.on is not None and p.mate is not None and p.off_t is not None
        made += p.met[0]
        assert len(p.root) == n and int(p.on.sum()) + int((~p.on).sum()) == n and int((~p.on).sum()) == made
        assert bool(p.on[p.mate[p.off_t == p.t]].all())
    assert made > 200
    for _ in range(60):
        p.unstep()
        assert p.on is not None
        made -= p.met[0]
        assert int((~p.on).sum()) == made
    assert made == 0 and bool(p.on.all())


def test_the_visible_roots_add_to_one_root_at_every_tick() -> None:
    """The visible roots in the tick-0 frame add to the same root at every tick (a fusion shows a + b and hides b);
    with it every linear label of the raster is kept: the gas of 1500 forward 60 ticks, and electrons with late
    positrons, each fusing once, forward 40 and back to the start. (Back through the gas, second fusions included:
    test_target_every_fusion_on_the_raster_wakes_whole.)"""
    p = _gas()
    total = _root_sum(p)
    for _ in range(60):
        p.step()
        assert _root_sum(p) == total
    q = _pairs()
    total = _root_sum(q)
    for _ in range(40):
        q.step()
        assert _root_sum(q) == total
    for _ in range(40):
        q.unstep()
        assert _root_sum(q) == total


# ------------------------------------------------------------------------------------------------ the vertex

def test_a_hidden_pair_and_the_opposite_of_what_it_made_add_to_nothing() -> None:
    """At every tick of the gas, for every hidden chronon j and its mate i fused at that tick: the two hidden roots
    (tick-0 frame) and minus the root i shows add to the zero vector, a + b + (-c) = 0, the closed vertex; the root
    made is of one wave (a W, a gluon or a ring root). A seesaw closes the same way, r + (-r) = 0: p + e and n + nu
    on every slot."""
    p = _gas()
    fused = 0
    for _ in range(60):
        p.step()
        assert p.off_t is not None and p.mate is not None and p.hid is not None
        j = np.nonzero(p.off_t == p.t)[0]
        i = p.mate[j]
        c0 = E.at_tick_zero_arr(p.root[i], p.t)
        assert bool((E.R[p.hid[i]] + E.R[p.hid[j]] - E.R[c0] == 0).all())
        assert {L.name(P.particle(e8.ROOTS[int(c)])) for c in c0} <= {"W", "gluon", "ring"}
        fused += len(j)
    assert fused > 200
    for k in S.all_slots():
        assert S.proton(k) + S.electron(k) == e8.Root((0,) * len(e8.ROOTS[0]))
        assert S.neutron(k) + S.neutrino(k) == e8.Root((0,) * len(e8.ROOTS[0]))


def test_the_seesaws_own_pairs_never_fuse() -> None:
    """The nucleus's seesaw pairs on one pixel: p and e (and n and nu) are opposite, product -2, and make no root; the
    deuteron's pair (proton(k), neutron(l)) has product -1 and makes the place, an e^c root, which carries more than
    one wave: none of them fuses, whatever the tick. Started on one pixel and stepped a day of thirty, the raster shows
    no fusion."""
    G = np.array(e8.CARTAN)
    idx = e8.INDEX
    pairs = [(S.proton(k), S.electron(k)) for k in S.all_slots()] + [(S.neutron(k), S.neutrino(k)) for k in S.all_slots()]
    deuterons = [S.deuteron(k, l) for k, l in S.deuterons()]
    for a, b in pairs:
        assert int(np.array(a) @ G @ np.array(b)) == -2
    for a, b in deuterons:
        assert int(np.array(a) @ G @ np.array(b)) == -1 and E.PURE[idx[a + b]] == 0
        assert L.name(P.particle(a + b)) == "e^c"
    p = MP.Raster(256, 'ii')
    p.meet = 'fuse'
    for a, b in pairs + deuterons:
        p.add([(128, 128), (128, 128)], [idx[a], idx[b]])
    for _ in range(len(E.TICK_POW)):
        p.step()
        assert p.met[0] == 0


# ------------------------------------------------------------------------------------------------ hidden whole

def test_a_hidden_chronon_does_not_move_and_a_single_fusion_wakes_whole_at_any_tick() -> None:
    """Electrons and late positrons, each fusing once: while hidden a chronon keeps its place; stepped 40 ticks and
    back to any tick k, the raster is the raster it was at k (roots, places, which are visible), not only at k = 0."""
    p = _pairs()
    snaps = {0: (p.root.copy(), p.c.copy(), np.ones(len(p.root), dtype=bool))}
    held: dict[int, NDArray[np.int32]] = {}
    for _ in range(40):
        p.step()
        assert p.on is not None
        hidden = np.nonzero(~p.on)[0]
        for j in hidden:
            if int(j) in held:
                assert bool((p.c[j] == held[int(j)]).all())
            held[int(j)] = p.c[j].copy()
        snaps[p.t] = (p.root.copy(), p.c.copy(), p.on.copy())
    assert len(held) > 20
    for k in (37, 21, 8, 1, 0):
        p.unstep(p.t - k)
        assert p.on is not None
        r, c, on = snaps[k]
        assert bool((p.root == r).all()) and bool((p.c == c).all()) and bool((p.on == on).all()), k


def _second_fusions(p: MP.Raster, ticks: int) -> int:
    """how many fusions in `ticks` steps are made by a chronon that already holds a fusion"""
    again = 0
    for _ in range(ticks):
        p.step()
        assert p.off_t is not None and p.mate is not None
        holding = set(p.mate[(p.off_t >= 0) & (p.off_t < p.t)].tolist())
        again += len(set(p.mate[p.off_t == p.t].tolist()) & holding)
    return again


def test_target_every_fusion_on_the_raster_wakes_whole() -> None:
    """Target (the machine runs both ways, as the chronons' meetings do: tests/observer/test_universe.py): every fusion on the
    raster wakes as it went in, a chronon that fuses a second time included. The gas of 1500 on 32 x 32, 60 ticks
    forward and 60 back, keeps its visible root sum and colour at every tick and is the raster it started as."""
    p = _gas()
    r0, c0, total, colour = p.root.copy(), p.c.copy(), _root_sum(p), _visible_colour(p)
    assert _second_fusions(p, 60) > 0
    for _ in range(60):
        p.unstep()
        assert _root_sum(p) == total and _visible_colour(p) == colour
    assert bool((p.root == r0).all()) and bool((p.c == c0).all())


def test_the_fusing_gas_forward_and_back_is_the_start_exactly() -> None:
    """Guard: the gas of 1500 on 32 x 32 (seed 3: 26 second fusions in 60 ticks) and a second gas (seed 5), 60 ticks
    forward and 60 back: the whole state is the start's, every root, every place on the four links, every hidden root
    (raster.hid as the fuse rule set it up at the first tick, the roots then, before any fusion), every chronon
    visible, no tick of hiding and no mate left. Going back, at every tick the hidden are exactly those whose fusion
    tick is behind."""
    for seed in (3, 5):
        p = _gas(seed)
        r0, c0 = p.root.copy(), p.c.copy()
        assert _second_fusions(p, 60) > 0
        for _ in range(60):
            p.unstep()
            assert p.on is not None and p.off_t is not None
            assert bool((p.on == (p.off_t < 0)).all()) and bool((p.off_t[p.off_t >= 0] <= p.t).all())
        assert p.t == 0 and bool((p.root == r0).all()) and bool((p.c == c0).all())
        assert p.hid is not None and p.on is not None and p.off_t is not None and p.mate is not None
        assert bool((p.hid == E.TICK_PERM[r0]).all())
        assert bool(p.on.all()) and bool((p.off_t == -1).all()) and bool((p.mate == -1).all())


# ------------------------------------------------------------------------------------------------ colour

def _colour_turn_is_the_colour_weight(roots: list[e8.Root]) -> bool:
    """a set's hour pair is zero exactly when its colour weight is a multiple of (1, 1, 1), and whole exactly when the
    weight's sum is a multiple of three (no third of a turn left over)"""
    ps = [P.particle(r) for r in roots]
    mu, xi = _colour(e8.INDEX[r] for r in roots)
    singlet, whole = (mu, xi) == (0, 0), mu.denominator == 1 and xi.denominator == 1
    return singlet == I.is_colourless(ps) and whole == (sum(I.colour(ps)) % 3 == 0)


def test_the_hour_pair_reads_the_colour_weight_on_every_root_and_every_pair() -> None:
    """The two readings of colour agree: on each of the 240 roots and on each of the 28 680 unordered pairs, the hour
    pair (labels.hour_pair) is zero exactly when the colour weight (math.kind.invariants.colour) is a multiple of
    (1, 1, 1), and whole exactly when no third of a turn is left over."""
    roots = [e8.Root(r) for r in e8.ROOTS]
    assert all(_colour_turn_is_the_colour_weight([r]) for r in roots)
    assert all(_colour_turn_is_the_colour_weight([a, b]) for a, b in itertools.combinations(roots, 2))


def test_every_hadron_the_package_names_is_a_whole_turn_of_the_clock_of_three() -> None:
    """Every baryon of three flavours (u, d and the d of each other ring place, with repetition) and every meson of a
    flavour and an antiflavour, as hadrons.baryon and hadrons.meson build them, and every triple of quark roots the
    seesaws give the proton and the neutron root on the first slot (seesaws.quark_triples; all ten slots in
    test_every_slots_quark_triples_are_whole_turns): colour weight a multiple of (1, 1, 1) and hour pair zero."""
    flavours = [H.UP, H.DOWN] + [("d", k) for k in range(1, 5)] + [("u", k) for k in range(1, 5)]
    named = [H.baryon(*t) for t in H.symmetric_threes(flavours)]
    named += [H.meson(q, qb, c) for q in flavours for qb in flavours for c in P.COLOUR]
    named += [[P.particle(r) for r in t] for which in ("p", "n") for t in S.quark_triples(S.all_slots()[0], which)]
    assert len(named) > 400
    for ps in named:
        assert I.is_colourless(ps) and _colour(e8.INDEX[p.root] for p in ps) == (0, 0), [L.name(p) for p in ps]


def test_every_slots_quark_triples_are_whole_turns() -> None:
    """The 1740 triples of quark roots the seesaws give the proton and the neutron root on all ten slots: each a whole
    turn of the clock of three and a singlet (slow: seesaws.quark_triples searches three quark lists a slot)."""
    for k in S.all_slots():
        for which in ("p", "n"):
            for t in S.quark_triples(k, which):
                ps = [P.particle(r) for r in t]
                assert I.is_colourless(ps) and _colour(e8.INDEX[p.root] for p in ps) == (0, 0)


def test_a_third_of_a_turn_left_over_is_never_read_as_one_body() -> None:
    """Every set of one, two or three quark roots of the first family (Q, Qbar, u, u^c, d, d^c at ring place 0) that
    is not a whole turn of the clock of three is refused by check_confined; every one that is a whole turn and a
    singlet passes. A single quark is always a third of a turn."""
    quarks = [p for p in P.all_particles() if L.name(p) in ("Q", "Qbar", "u", "u^c", "d", "d^c") and 0 in p.places]
    refused = passed = 0
    for n in (1, 2, 3):
        for ps in itertools.combinations(quarks, n):
            mu, xi = _colour(e8.INDEX[p.root] for p in ps)
            try:
                I.check_confined(ps)
                assert (mu, xi) == (0, 0), [L.name(p) for p in ps]
                passed += 1
            except AssertionError as err:
                if "confinement" not in str(err):
                    raise
                refused += 1
                assert n > 1 or (mu.denominator, xi.denominator) != (1, 1)
    assert refused > 0 and passed > 0


def test_the_visible_colour_of_a_fusing_raster_is_kept() -> None:
    """The gas of 1500, 60 ticks forward: the hour pair of the visible roots in the tick-0 frame never changes (a
    fusion shows a + b and hides b). Read over every chronon, hidden ones included (as labels.raster_colour sums them,
    in the current frame), it is not kept: the hidden partner is counted again. Back through the gas:
    test_target_every_fusion_on_the_raster_wakes_whole."""
    p = _gas()
    start = _visible_colour(p)
    for _ in range(60):
        p.step()
        assert _visible_colour(p) == start
    assert _colour(E.at_tick_zero_arr(p.root, p.t)) != start


def main() -> int:
    return run_module(globals())


if __name__ == "__main__":
    sys.exit(main())

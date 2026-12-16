"""What the CPT debugger found (run 2750; the sweep is run 2720, tests/machine/test_cpt_sweep.py).

Targets (Lueders 1954, Pauli 1955, Jost 1957: CPT is a reversal of every local rule of motion; and no rule of motion
reads a label of bookkeeping): for a rule `step` and a map X of its state, the reversal is step^n X step^n = X.

1. Radiation's headings (modem.screen.places, chronons meeting 'reflect'): the two lights of an electron and its positron take
   their headings from the pair's roots, not from which place was added first. The chronons, which reads roots, lists
   first the one positive in the positive system the tick fixes (the hop reads theta, the highest root of exactly one
   of the two systems; modem.stack.signs); the modem gives it e_j and the other P e_j.
2. CP of radiation, by hand and pinned: the charge move of a light is g d (g C-odd, the place P-odd, the heading kept),
   so the CP image of a radiating pair (a at A, -a at B) is (-a at -A, a at -B): the same two roots, bits and arrival
   steps at the mirrored point, the members' roles swapped. A rule local in the pair that gives the two lights
   distinct headings therefore breaks CP; one heading for both would keep it, and its two energy moves would add to
   a null vector, not to the pair at rest. So radiation into two back-to-back lights tells a from -a: CP is broken by
   the roots (no longer by the order of adding).
3. The modem's merge (config `place_merge`): 'for ever' (the put-in the package ran with: two places at one point
   become one for ever) breaks T and CPT; 'splits' (forced by the reversal, symmetric in the two): two places alone at
   a point become one, moving by the summed bit, each keeping its own track out of sight (as the raster's hidden
   partner, run 2719); the merged place splits back into the two when it is alone at its point and both tracks are
   there with it. The step is an involution at the tick's boundary (merge <-> split), carried to itself by Theta.
4. Fusion: with places the chronons' fusion and the modem's merge are one map (machine.meetings: Pi(a, b) = (a + b,
   nothing)); the merge that splits is fusion run both ways on E12's tick.
5. Annihilation (chronons meeting 'annihilate') and fusion ('fuse') stay one-way put-ins, priced by config
   chronons_meeting, their CPT breaks stated by run 2720's expected failures; their reversible versions are the found
   meeting (run 2731) and the merge that splits.

Run:  PYTHONPATH=src/python python src/python/physics/tests/machine/test_cpt_findings.py
"""
from __future__ import annotations

import sys
from functools import lru_cache
from typing import Any, Callable, Sequence

import numpy as np

from physics import config
from physics.math import e8
from physics.math.e8 import Root
from physics.modem.screen import raster as E
from physics.machine import tick
from physics.modem.screen import chronons as Wd
from physics.modem.stack import links as Lk
from physics.modem.screen import places as Pl
from physics.tests.targets import expected_failure, run_module

C0 = E.INVERTER
INVERTERS = E.inverters()
W = tick.tick_matrix()
ROOTS = [Root(r) for r in e8.ROOTS]
N = 16                       # ticks of a run: two periods of the link order 'forward then mirror'
MEET = 7                     # the tick the gas's pairs are placed to meet at


# ---- the state across chronons and places, with the tracks inside a merged place ------------------------------------------
# A node is a leaf (the roots now of a place's living chronons, its point, its heading) or a merged place
# ('held', the two nodes it holds, each at its own track, its point, its heading). Sorted, so no id and no order of
# adding is read.

def _node(pl: Pl.Places, p: Pl.Place) -> tuple[Any, ...]:
    if p.held:
        kids = tuple(sorted((_node(pl, pl.places[k]) for k in p.held), key=repr))
        return ("held", kids, tuple(p.c), p.heading)
    roots = tuple(sorted(tuple(int(v) for v in pl.chronons.chronons[i].root) for i in pl.alive(p)))
    return (roots, tuple(p.c), p.heading)


def snapshot(pl: Pl.Places) -> tuple[Any, ...]:
    return tuple(sorted((_node(pl, p) for p in pl.live), key=repr))


def _build(pl: Pl.Places, node: tuple[Any, ...]) -> int:
    if node[0] == "held":
        a, b = (_build(pl, k) for k in node[1])
        return pl.join(a, b, at=node[2])
    return pl.add(node[0], at=node[1], heading=node[2])


def rebuild(snap: tuple[Any, ...], meeting: str = "annihilate") -> Pl.Places:
    pl = Pl.Places(Wd.Chronons(meeting=meeting))
    for node in snap:
        _build(pl, node)
    return pl


def _map(snap: tuple[Any, ...], root: Callable[[Any], Any], point: Callable[[Any], Any],
         head: Callable[[Any], Any]) -> tuple[Any, ...]:
    def one(n: tuple[Any, ...]) -> tuple[Any, ...]:
        h = None if n[2 + (n[0] == "held")] is None else head(n[2 + (n[0] == "held")])
        if n[0] == "held":
            return ("held", tuple(sorted((one(k) for k in n[1]), key=repr)), point(n[2]), h)
        return (tuple(sorted(root(r) for r in n[0])), point(n[1]), h)
    return tuple(sorted((one(n) for n in snap), key=repr))


def conjugate(s: tuple[Any, ...]) -> tuple[Any, ...]:
    """C: every root to its opposite."""
    return _map(s, lambda r: tuple(-v for v in r), lambda c: tuple(c), lambda h: h)


def invert(s: tuple[Any, ...]) -> tuple[Any, ...]:
    """P: every point (tracks included) through the centre; headings kept (run 2720's P)."""
    return _map(s, lambda r: tuple(r), lambda c: tuple(-x for x in c), lambda h: h)


def reverse(s: tuple[Any, ...], c: Any, sign: int = 1) -> tuple[Any, ...]:
    """Theta: roots by the inverter c, every point and heading relabelled by the link order read backwards (run 2720)."""
    sigma = Lk.reversed_links()
    M = np.asarray(c, dtype=np.int64)

    def mirror(v: Sequence[Any], k: int) -> tuple[Any, ...]:
        out: list[Any] = [0] * 4
        for j in range(4):
            out[sigma[j]] = k * v[j]
        return tuple(out)
    return _map(s, lambda r: tuple(int(v) for v in M @ np.array(r, dtype=np.int64)), lambda x: mirror(x, sign),
                lambda h: mirror(h, 1))


def _run(s: tuple[Any, ...], meeting: str, n: int = N) -> tuple[Any, ...]:
    p = rebuild(s, meeting)
    p.step(n)
    return snapshot(p)


def _share(a: Sequence[Any], b: Sequence[Any]) -> float:
    from collections import Counter
    ca, cb = Counter(a), Counter(b)
    return 1 - sum((ca & cb).values()) / max(1, len(a), len(b))


# The reversals of the free places among the 120 (run 2720, test_the_places_have_a_second_reversal): +-c0 and
# +-c0 w^15 with the place's sign. A reversal of a rule with meetings must reverse the free motion between them.
FREE_REVERSALS = ((0, 1), (1, -1), (30, 1), (31, -1))


def mirrors(gas: tuple[Any, ...], meeting: str, n: int = N) -> dict[str, float]:
    """The share of places by which each mirror fails (0: held); for T and CPT the best of the four reversals of the
    free places."""
    run = lambda s: _run(s, meeting, n)                                                     # noqa: E731
    out = {"C": _share(conjugate(run(gas)), run(conjugate(gas))),
           "P": _share(invert(run(gas)), run(invert(gas))),
           "CP": _share(conjugate(invert(run(gas))), run(conjugate(invert(gas))))}
    end = run(gas)
    for op, pre in (("T", lambda s: s), ("CPT", lambda s: conjugate(invert(s)))):
        best = 1.0
        for k, e in FREE_REVERSALS:
            X = lambda s, c=INVERTERS[k], e=e: pre(reverse(s, c, e))                       # noqa: E731
            best = min(best, _share(run(X(end)), X(gas)))
            if best == 0:
                break
        out[op] = best
    return out


# ---- the gases ---------------------------------------------------------------------------------------------------------

@lru_cache(maxsize=1)
def _bits() -> dict[Root, tuple[int, ...]]:
    """Each root's bits (tick-0 frame) over the first 2 N ticks: one chronons' tables, read once."""
    wd = Wd.Chronons()
    out = {}
    for a in ROOTS:
        r, row = a, []
        for _ in range(2 * N):
            row.append(wd.bit(r))
            r = wd._hop(r)                                                                  # noqa: SLF001
        out[a] = tuple(row)
    return out


def _move(a: Root, t0: int, t1: int) -> list[int]:
    """The displacement of a lone chronon of root a (tick-0 frame) from tick t0 to t1."""
    g, d = _bits()[Root(a)], [0, 0, 0, 0]
    for s in range(t0, t1):
        d[Lk.link(s)] += g[s]
    return d


@lru_cache(maxsize=1)
def _splitting_pairs() -> tuple[tuple[Root, Root, int], ...]:
    """Non-opposite pairs (a, b) placed to meet at MEET, with the tick their merge splits under 'splits' (0: not within
    N ticks): the first tick s > MEET at which both own moves since MEET are zero."""
    out = []
    for i in range(0, 240, 7):
        for j in range(3, 240, 11):
            a, b = ROOTS[i], ROOTS[j]
            if b in (a, -a):
                continue
            split = next((s for s in range(MEET + 1, N + 1)
                          if not any(_move(a, MEET, s)) and not any(_move(b, MEET, s))), 0)
            out.append((a, b, split))
    return tuple(out)


def _pair_gas(pairs: Sequence[tuple[Root, Root]]) -> tuple[Any, ...]:
    """Each pair placed far from the others to meet at MEET (b starts where a's move minus b's move puts it), none
    earlier."""
    out = []
    for k, (a, b) in enumerate(pairs):
        base = (90 * k, -40 * k, 0, 0)
        da, db = _move(a, 0, MEET), _move(b, 0, MEET)
        assert all(_move(a, s, MEET) != _move(b, s, MEET) for s in range(1, MEET))     # not at one point before MEET
        out += [((tuple(a),), base, None), ((tuple(b),), tuple(x + y - z for x, y, z in zip(base, da, db)), None)]
    return tuple(sorted(out, key=repr))


@lru_cache(maxsize=1)
def _good_pairs() -> tuple[tuple[Root, Root, int], ...]:
    """The sampled pairs that do not meet before MEET."""
    return tuple((a, b, s) for a, b, s in _splitting_pairs()
                 if all(_move(a, t, MEET) != _move(b, t, MEET) for t in range(1, MEET)))


@lru_cache(maxsize=1)
def merge_gas() -> tuple[Any, ...]:
    """Three non-opposite pairs of six distinct roots that meet at MEET: one whose merge splits at once (both bits 0
    on the next tick), one that splits later, one whose merge holds past N."""
    good = _good_pairs()
    out, used = [], set()
    for want in (MEET + 1, "later", 0):
        a, b, _ = next((a, b, s) for a, b, s in good if a not in used and b not in used
                       and (s == want if want != "later" else s > MEET + 1))
        used |= {a, b}
        out.append((a, b))
    return _pair_gas(out)


# ---------------------------------------------------------------------------------------------------- 1. radiation

def test_target_radiation_does_not_depend_on_the_order_of_adding_on_every_pair() -> None:
    """Target (rule 2): every one of the 240 roots added at one point with its opposite, in both orders, under the
    'reflect' meeting: the same run for a year (headings, points, energy moves), whichever place was added first."""
    radiated = 0
    for a in ROOTS:
        runs = []
        for first, second in ((a, -a), (-a, a)):
            m = Pl.Places(chronons=Wd.Chronons(meeting="reflect"))
            m.add([first])
            m.add([second])
            m.step(24)
            radiated += any(e[1] == "radiate" for e in m.chronons.events)
            runs.append(sorted((tuple(int(v) for v in m.chronons.chronons[i].root), tuple(p.c), p.heading,
                                tuple(p.energy)) for p in m.live for i in m.alive(p)))
        assert runs[0] == runs[1], a
    assert radiated == 2 * 144


def test_radiation_gives_the_positive_root_the_tick_s_link() -> None:
    """The heading rule, read from the roots: the light of the root positive now (in the positive system, height > 0)
    takes e_j, its opposite P e_j (j the link of the tick); back to back, e_j + P e_j = (1/2)(1, 1, 1, 1)."""
    for a in ROOTS[::5]:
        m = Pl.Places(chronons=Wd.Chronons(meeting="reflect"))
        pa, pb = m.add([a]), m.add([-a])
        m.step(1)
        if not m.chronons.events:
            continue
        j = Lk.link(0)
        now = m.chronons.chronons[0].root
        pos, neg = (pa, pb) if sum(now) > 0 else (pb, pa)
        assert m.places[pos].heading == Lk.heading(j) and m.places[neg].heading == Lk.parity(Lk.heading(j))


def test_the_cp_image_of_a_radiating_pair_is_the_pair_with_roles_swapped() -> None:
    """Why no rule local in the pair can radiate two distinct headings and keep CP (by hand, checked): up to the meeting
    CP carries the run to the run (free places, run 2720), and at every meeting point both chronons hold one opposite
    pair {a, -a}: CP maps the place of a to the place of -a, so the CP chronons meets the original's two members with
    their roles exchanged, at the mirrored point, with the same roots, bits and arrival steps."""
    from physics.tests.machine.test_cpt_sweep import _gas_meeting
    gas = tuple(((tuple(r[0]),), c, h) for (r, c, h) in _gas_meeting())
    a = _run(gas, "annihilate", MEET)
    b = _run(conjugate(invert(gas)), "annihilate", MEET)
    assert conjugate(invert(a)) == b
    with config.override(place_merge="for ever"):
        m = rebuild(gas)
        m.step(MEET)
    met = [p for p in m.places if len(p.members) == 2]
    assert len(met) == 3
    for p in met:
        x, y = (m.chronons.chronons[i].root for i in p.members)
        assert x == -y


def test_cp_of_radiation_is_broken_by_the_roots() -> None:
    """Pinned: under 'reflect' on the meeting gas C, P and CP each broken; CP now by the roots (the positive one takes
    e_j), so it fails on exactly the radiating places, the same share whichever order the gas was added in."""
    from physics.tests.machine.test_cpt_sweep import _gas_meeting
    gas = tuple(((tuple(r[0]),), c, h) for (r, c, h) in _gas_meeting())
    m = mirrors(gas, "reflect")
    m2 = mirrors(tuple(reversed(gas)), "reflect")
    assert m["CP"] > 0 and m["CP"] == m2["CP"]
    assert (m["C"], m["P"], m["CP"]) == PINNED_REFLECT


PINNED_REFLECT = (1.0, 1.0, 0.75)            # C, P, CP: shares of the 8 places; CP fails on the 6 that radiate


@expected_failure("two opposite lights that meet re-radiate (headings dealt again from the roots and the tick's link); "
                  "no put-in meeting gives the pair back, so the radiation is one-way and CPT fails on the 6 radiating "
                  "places of 8 (0.75); its inverse is the found meeting's (meeting_rules = 'found', run 2731)")
def test_target_cpt_of_radiation() -> None:
    """CPT of E12's tick with places under 'reflect' (opposites radiate): a reversal."""
    from physics.tests.machine.test_cpt_sweep import _gas_meeting
    gas = tuple(((tuple(r[0]),), c, h) for (r, c, h) in _gas_meeting())
    assert mirrors(gas, "reflect")["CPT"] == 0


# ---------------------------------------------------------------------------------------------------- 3. the merge

def test_place_merge_is_a_priced_setting() -> None:
    """The merge's rule is a put-in with its price: 'for ever' (the package's default, one-way) or 'splits'."""
    s = config.setting("place_merge")
    assert s.kind == "put in" and s.value == "for ever" and "modem.screen.places.Places" in s.used_by
    assert config.number_class("place_merge").number == "switch"


@expected_failure("the merge for ever (config place_merge = 'for ever'): two places at one point become one and never "
                  "split; run back, the merged place never parts into the two, so CPT (and T) fails on every place "
                  "of the gas (share 1.0: the three merged places); CP holds")
def test_target_cpt_of_the_merge_for_ever() -> None:
    """CPT of E12's tick with places that merge (non-opposite pairs, chronons 'annihilate', which does nothing to them):
    a reversal."""
    with config.override(place_merge="for ever"):
        assert mirrors(merge_gas(), "annihilate")["CPT"] == 0


def test_target_cpt_of_the_merge_that_splits() -> None:
    """Target: CPT of E12's tick with the merge that splits (place_merge = 'splits'): a reversal, on a gas of three
    merging pairs, two of which split back within the run and one does not."""
    with config.override(place_merge="splits"):
        assert mirrors(merge_gas(), "annihilate")["CPT"] == 0


def test_the_merge_that_splits_mirrors() -> None:
    """Pinned (C P T CP CPT): as the free places, C alone and P alone broken, CP held, T and CPT held."""
    with config.override(place_merge="splits"):
        m = mirrors(merge_gas(), "annihilate")
    assert [m[k] == 0 for k in ("C", "P", "T", "CP", "CPT")] == [False, False, True, True, True]


def test_the_merge_that_splits_is_an_involution_at_the_boundary() -> None:
    """Merged and alone on both tracks: the next boundary splits it; two alone at a point: the next merges them. In a
    run: each of the gas's splitting pairs is one place from MEET until the tick its two own moves are back to zero,
    then two places at one point, which merge at the next boundary if they stay."""
    with config.override(place_merge="splits"):
        pairs = [next(p for p in _good_pairs() if p[2] == MEET + 1), next(p for p in _good_pairs() if p[2] > MEET + 1)]
        for a, b, s in pairs:
            m = rebuild(_pair_gas([(a, b)]))
            m.step(MEET)
            assert len(m.live) == 1 and m.live[0].held
            m.step(s - MEET)
            assert len(m.live) == 2 and m.live[0].c == m.live[1].c


def test_the_merge_that_splits_runs_back_exactly() -> None:
    """Every step with merges and splits is undone exactly (points, tracks, who holds whom)."""
    with config.override(place_merge="splits"):
        m = rebuild(merge_gas())
        m.step(10)
        mid = snapshot(m)
        m.step(20)
        m.unstep(20)
        assert snapshot(m) == mid
        m.unstep(10)
        assert snapshot(m) == merge_gas() and len(m.places) == 6


def test_share_of_merges_that_split() -> None:
    """Measured (no target): of the 443 sampled non-opposite pairs that first meet at MEET, how many merges split
    within N - MEET = 9 ticks (both own moves back to zero at one tick): 175 at once (both bits 0 on the next tick:
    merged and parted in one tick, as the raster's hydrogen under 'fuse_both'), 4 later (at tick 11), 264 hold."""
    pairs = _good_pairs()
    assert (sum(s == MEET + 1 for *_, s in pairs), sum(s > MEET + 1 for *_, s in pairs), len(pairs)) == (175, 4, 443)


def test_the_merge_that_splits_is_fusion_run_both_ways() -> None:
    """Fusion and the merge are one map (machine.meetings): a fusable pair (<a, b> = -1, a + b a root of one wave)
    merged under 'splits' moves tick for tick as one chronon a + b added at the merge point, until it splits."""
    from physics.modem.screen import raster as raster
    with config.override(place_merge="splits"):
        found = 0
        for a, b, s in _good_pairs():
            if int(np.array(a) @ e8.CARTAN @ np.array(b)) != -1:
                continue
            i = e8.INDEX.get(Root(np.array(a) + np.array(b)))
            if i is None or int(raster.PURE[i]) == 0:
                continue
            found += 1
            m = rebuild(_pair_gas([(a, b)]))
            m.step(MEET)
            one = Pl.Places(Wd.Chronons())
            one.chronons.step(MEET)
            one.add([tuple(np.array(a) + np.array(b))], at=m.live[0].c)
            stop = (s or N) - MEET
            for _ in range(stop - 1):
                m.step(1)
                one.step(1)
                assert m.live[0].c == one.live[0].c
        assert found > 0


def main() -> int:
    return run_module(globals())


if __name__ == "__main__":
    sys.exit(main())

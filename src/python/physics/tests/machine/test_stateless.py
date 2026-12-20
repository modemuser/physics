"""The machine holds no state: the chronons carry it (run 2723; the owner, 16 Dec: "it's the chronons flowing through the
machine. So the chronons provide the state and it just gets reflected").

The targets (established, rule 22):
    Markov: the laws of motion take the present state to the next with no memory beyond it; the next state is a
        function of the present state alone.
    Noether 1918: a law the same at every time conserves its energy. On the machine the law may depend on the tick t
        only through the tick's own cycle, the day of thirty, t mod DAY; the energy the package names is a chronon's
        day of squared bits (modem.screen.reflect.sides): E(alpha) = sum_(s = 1..30) <w^s alpha, theta>^2 = E_even + E_odd.

Stated on the machine: the tick w, the hop along the four links and the meetings hold no state of their own; every bit
of state is carried by the chronons (on the raster, per chronon: origin and c, its place; root; hid, its hidden root;
on; age, the ticks since its fusion; mate, under_mate, under_own and, both ways, top and below, what it carries of its
partners; in the chronons, per chronon: root, birth and death, and undo, what each meeting it was in changed: its age
then, the partner's id and its root before), and the machine only reflects it. The test: a FRESH engine built from the chronons alone plus the clock, stepped n ticks
(forward, and back where the engine runs back), gives the same chronons as the engine itself. A field the fresh engine
needs that is not a chronon's and not the clock is machine state: an expected failure naming it. The raster's size L,
its layout and the rule `meet` are the stage and the law, not state that changes; they are given to the fresh raster.
The observer's record (met, log, hist, nmeet, track, and _sgn, which only signs nmeet; off_t, the tick of a fusion read
off the age; the full hop's past; the chronons' events) is allowed: it never feeds back (rule 21, a guard).

Run:  PYTHONPATH=src/python python3 src/python/physics/tests/machine/test_stateless.py
"""
from __future__ import annotations

import math
import sys
from typing import Any, Callable

import numpy as np

from physics.math import e8
from physics.bus import MeetFrame
from physics.math.counts import ROOT_COUNT
from physics.modem.modulation import loop as Lp
from physics.modem.screen import raster as E, reflect
from physics.machine import tick
from physics.modem.screen import chronons as chronon_mod
from physics.tests.targets import expected_failure, run_module
from physics.modem.screen import quasicrystal_meetings as HM, raster_meetings as MP, chronon_meetings as WM

N = 13                                                    # ticks stepped from the cut, forward and back
LINKS = len(E.LAYOUTS['ii'])                              # the four null links the hop lands on, j = t mod 4
CLOCK = math.lcm(LINKS, tick.DAY)                         # the clock the raster reads: the links' order and the day
T0 = CLOCK + tick.DAY + LINKS + 3                         # the cut: past one clock, and t mod DAY and t mod CLOCK give other links
CHRONON = ('origin', 'c', 'root', 'hid', 'on', 'age', 'mate', 'under_mate', 'under_own', 'top', 'below')
OBSERVER = ('met', 'log', 'hist', 'nmeet', 'track', '_sgn', 'off_t', 'past', 'events')

assert (T0 % tick.DAY) % LINKS != T0 % LINKS               # the cut tells the day from the raster's clock


def by_day(t: int) -> int:
    return t % tick.DAY


def by_clock(t: int) -> int:
    return t % CLOCK


# ------------------------------------------------------------------------------------------------ rasters and engines

def _gas(meet: bool | str, n: int, seed: int, cls: type = MP.Raster) -> Callable[[], MP.Raster]:
    def make() -> MP.Raster:
        p = cls(32, 'ii')
        p.meet = meet
        p.add_gas(n, seed=seed)
        return p
    return make


RULES: dict[str, Callable[[], MP.Raster]] = {
    'the hop': _gas(False, 400, 5),
    'turning': _gas(True, 400, 5),
    'passing the bit': _gas('pass', 400, 5),
    'annihilation to light': _gas('light', 3000, 5),
    'fusion': _gas('fuse', 1500, 3),
    'passing at the boundary': _gas('pass_both', 400, 5, MP.BothWaysRaster),
    'fusion both ways': _gas('fuse_both', 1500, 3, MP.BothWaysRaster),
}
INVOLUTIONS = ('the hop', 'turning', 'passing the bit', 'annihilation to light', 'passing at the boundary',
               'fusion both ways')
_CUT: dict[str, MP.Raster] = {}


def cut(name: str) -> MP.Raster:
    """The raster of a rule stepped to the cut T0 (a copy; built once)."""
    if name not in _CUT:
        p = RULES[name]()
        p.step(T0)
        _CUT[name] = p
    return E.copy_raster(_CUT[name])


def fresh(p: MP.Raster, clock: Callable[[int], int]) -> MP.Raster:
    """A new raster from the chronons alone and the clock: the per-chronon arrays copied, t = clock(p.t), nothing else."""
    q = type(p)(p.L, p.layout)
    q.meet = p.meet
    for f in CHRONON:
        v = getattr(p, f, None)
        if v is not None:
            setattr(q, f, v.copy())
    q.t = clock(p.t)
    return q


def chronons(p: MP.Raster) -> tuple[Any, ...]:
    """Every chronon's state, as the chronon carries it."""
    return tuple(None if (v := getattr(p, f, None)) is None else v.tolist() for f in CHRONON)


def _same_after(p: MP.Raster, q: MP.Raster, back: bool) -> bool:
    for x in (p, q):
        x.unstep(N) if back else x.step(N)
    return chronons(p) == chronons(q)


def _met_in_window(name: str) -> int:
    p = cut(name)
    total = 0
    for _ in range(N):
        p.step()
        total += p.met[0]
    return total


def _mirror(t: int = T0) -> E.Mirror:
    m = E.Mirror(16, bits=True)
    m.random(seed=2)
    m.step(t)
    return m


def _fresh_mirror(m: E.Mirror, clock: Callable[[int], int]) -> E.Mirror:
    q = E.Mirror(m.L, bits=m.bits)
    q.S = m.S.copy()
    q.t = clock(m.t)
    return q


def _full_hop() -> E.FullHop:
    f = E.FullHop()
    for k, r in enumerate((0, 17, 101, 200)):
        f.add(r, (k, 0, -k, 1))
    f.step(T0)
    return f


def _fresh_full_hop(f: E.FullHop, clock: Callable[[int], int]) -> E.FullHop:
    q = E.FullHop()
    q.a, q.x, q.t = f.a.copy(), f.x.copy(), clock(f.t)
    return q


def _fusing_pair() -> tuple[e8.Root, e8.Root]:
    """Two roots that fuse: <a, b> = -1 and a + b a root of one wave only (raster.PURE)."""
    for i in range(ROOT_COUNT):
        for j in range(ROOT_COUNT):
            if E.PROD[i, j] == -1 and E.PURE[E.REFL[j, i]] > 0:
                return e8.Root(e8.ROOTS[i]), e8.Root(e8.ROOTS[j])
    raise AssertionError('no fusing pair')


def _chronons() -> tuple[chronon_mod.Chronons, int]:
    """A fusing chronons: a pair that fuses at the cut and two chronons beside it, then five ticks."""
    a, b = _fusing_pair()
    w = chronon_mod.Chronons(meeting='fuse')
    w.add([a, b], tag='pair')
    w.add([e8.ROOTS[E.U2POS], e8.ROOTS[0]], tag='others')
    w.step(T0)
    ev = WM.meet(w, MeetFrame(w.t, (0, 1)))
    assert ev is not None and ev.kind == 'fuse'
    w.step(5)
    return w, 5


def _fresh_chronons(w: chronon_mod.Chronons, clock: Callable[[int], int]) -> chronon_mod.Chronons:
    """A chronons from its chronons alone and the clock; a chronon's birth and death carried as ages (shifted with t)."""
    q = chronon_mod.Chronons(meeting=w.meeting, order=w.order)
    q.t = clock(w.t)
    shift = w.t - q.t
    for c in w.chronons:
        q.chronons.append(chronon_mod.Chronon(c.root, c.tag, c.born - shift, c.id,
                                        None if c.died is None else c.died - shift, list(c.log), list(c.undo)))
    return q


def _all_chronons(w: chronon_mod.Chronons) -> list[tuple[Any, ...]]:
    return [(c.root, c.tag, c.id, w.t - c.born, None if c.died is None else w.t - c.died, list(c.undo))
            for c in w.chronons]


ENERGY = np.array([sum(reflect.sides(e8.Root(r))) for r in e8.ROOTS], dtype=np.int64)


def energy(p: MP.Raster) -> int:
    """Noether's energy of the raster: E(alpha) summed over the chronons shown."""
    shown = np.ones(len(p.root), dtype=bool) if p.on is None else p.on
    return int(ENERGY[p.root[shown]].sum())


def energy_kept(name: str) -> bool:
    p = cut(name)
    e0 = energy(p)
    for _ in range(N):
        p.step()
        if energy(p) != e0:
            return False
    return True


# ------------------------------------------------------------------------------------------------ the targets

@expected_failure("the raster reads the tick t through the link the hop lands on, j = t mod 4 (Raster.step, Mirror's "
                  "pairing, FullHop's j), as well as through the day (the hidden roots kept in the tick-0 frame, "
                  "t mod 30); lcm(4, 30) = 60, so the raster's clock is t mod 60, not the day (modem.stack.links: 't mod 4' "
                  "realigns with the day after 60 ticks). Every rule, Mirror and the full hop fail from the day alone; "
                  "all pass from t mod 60 (test_the_chronons_and_the_rasters_clock_carry_every_step)")
def test_target_the_step_depends_on_the_tick_only_through_the_day() -> None:
    """Noether's premise: a raster built from its chronons and t mod 30 alone steps as the raster itself, every rule,
    Mirror and the full hop."""
    for name in RULES:
        p = cut(name)
        assert _same_after(p, fresh(p, by_day), back=False), name
    m = _mirror()
    q = _fresh_mirror(m, by_day)
    m.step(N)
    q.step(N)
    assert (m.S == q.S).all(), 'Mirror'
    f = _full_hop()
    g = _fresh_full_hop(f, by_day)
    f.step(N)
    g.step(N)
    assert (f.a == g.a).all() and (f.x == g.x).all(), 'FullHop'


def test_target_fusion_runs_from_the_chronons_alone() -> None:
    """The chronons carry all state: a fusing raster rebuilt from its chronons as they are and t mod 60 steps N ticks
    forward, and runs back N ticks, as the raster itself. Reached in run 2726: the held chronon carries the age of its
    fusion (Raster.age, +1 a step, woken at 0 going back); off_t, the absolute tick, is now only the observer's
    reading t - age (run 2723 found it machine state)."""
    for back in (False, True):
        p = cut('fusion')
        assert _same_after(p, fresh(p, by_clock), back=back), back


def test_target_the_full_hop_runs_back_from_its_state() -> None:
    """The full hop rebuilt from its chronons (a, x) and the clock runs back N ticks as the full hop itself. Reached in
    run 2726: FullHop.unstep inverts the step from the state, <theta, theta> = 2 giving <a', theta> = 2 S - <L a, theta>
    with S = sum_(k != j) x_k, so p = <a', theta> - S, a = L^-1 (a' - p theta), x_j = x'_j - p; past is the
    observer's track (run 2723 found it machine state)."""
    f = _full_hop()
    g = _fresh_full_hop(f, by_clock)
    f.unstep(N)
    g.unstep(N)
    assert by_clock(g.t) == by_clock(f.t) and (f.a == g.a).all() and (f.x == g.x).all()


def test_target_the_chronons_runs_back_from_its_chronons() -> None:
    """The chronons (modem.screen.chronons) rebuilt from its chronons and t mod 30 runs back over a fusion as the chronons itself.
    Reached in run 2726: each chronon that meets carries, on its stack undo, its age at the meeting, the partner's id
    and its root before; Chronons.unstep pops them; events is the observer's log (run 2723 found it machine state)."""
    w, k = _chronons()
    q = _fresh_chronons(w, by_day)
    w.unstep(k + 1)
    q.unstep(k + 1)
    assert _all_chronons(w) == _all_chronons(q)
    assert [c.died for c in w.chronons[:2]] == [None, None]                  # the fusion is split again


@expected_failure("Noether's energy E = sum of a day's squared bits (modem.screen.reflect.sides; 6 to 30 a root, one value "
                  "a ring) summed over the chronons shown is kept by the hop and by turning, and by no other rule: in "
                  "the 13 ticks after the cut passing the bit moves it by -2 to +58, passing at the boundary by -58 to "
                  "-6, annihilation to light by +36 an event, fusion by -250 and fusion both ways by -276 to +10 "
                  "(a + b shown in place of two; E is quadratic, not additive). The raster's law is the same every "
                  "60 ticks, so a kept energy is owed for every rule")
def test_target_noether_every_rule_keeps_the_energy() -> None:
    """The raster's step is the same at every tick of its clock, so (Noether) its energy is kept, under every rule."""
    for name in RULES:
        assert energy_kept(name), name


# ------------------------------------------------------------------------------------------------ the guards

def test_the_window_has_meetings() -> None:
    """Every meeting rule meets in the N ticks after the cut, so the tests below test the meetings."""
    for name in RULES:
        if name != 'the hop':
            assert _met_in_window(name) > 0, name


def test_the_chronons_and_the_rasters_clock_carry_every_step() -> None:
    """Markov on the raster: rebuilt from its chronons and t mod 60 alone, the raster steps forward N ticks as itself,
    every rule (a fusion's age carried by the held chronon); so do Mirror and the full hop."""
    for name in RULES:
        p = cut(name)
        assert _same_after(p, fresh(p, by_clock), back=False), name
    m = _mirror()
    q = _fresh_mirror(m, by_clock)
    m.step(N)
    q.step(N)
    assert (m.S == q.S).all()
    f = _full_hop()
    g = _fresh_full_hop(f, by_clock)
    f.step(N)
    g.step(N)
    assert (f.a == g.a).all() and (f.x == g.x).all()


def test_the_involutions_run_back_from_the_chronons_alone() -> None:
    """The rules that are their own inverse run back from the chronons and t mod 60 alone; fusion both ways too: its
    stack is threaded by partner pointers (top, below, mate), and a chronon's index is its identity (add only
    appends). Mirror runs back from its pixels."""
    for name in INVOLUTIONS:
        p = cut(name)
        assert _same_after(p, fresh(p, by_clock), back=True), name
    m = _mirror()
    q = _fresh_mirror(m, by_clock)
    m.unstep(N)
    q.unstep(N)
    assert (m.S == q.S).all()


def test_the_cut_holds_fusions_made_before_it() -> None:
    """The fusion target tests held fusions: at the cut some chronons are held, of several ages."""
    p = cut('fusion')
    assert p.on is not None and p.age is not None and not bool(p.on.all())
    assert len(set(p.age[~p.on].tolist())) > 1


def test_a_fusing_raster_runs_back_past_its_first_tick() -> None:
    """The crash of run 2723: with the absolute tick off_t and its mark -1 for 'not fused', a fusing raster stepped 2
    ticks and run back 4 woke, at t = -1, every chronon shown (ValueError in Raster._count). With the age read only
    where a chronon is held it runs back past tick 0, every fusion woken on the way, to where the start run back 2
    ticks lies. (Forward again from there it does not retrace: the start holds pairs on one pixel that a step would
    fuse, so it is not a state the step makes; run 2726.)"""
    p, q = RULES['fusion'](), RULES['fusion']()
    p.step(2)
    assert p.on is not None and not bool(p.on.all())
    p.unstep(4)
    q.unstep(2)
    assert p.t == q.t == -2 and bool(p.on.all())
    assert (p.c == q.c).all() and (p.root == q.root).all()


def test_the_full_hop_runs_back_past_its_first_tick() -> None:
    """Found in run 2726: with the kept past, FullHop.unstep stopped silently at t = 0 (it popped at most len(past)
    ticks). From the state it runs back past 0, and forward again to the same chronons."""
    f, g = _full_hop(), _full_hop()
    f.unstep(T0 + N)
    assert f.t == -N
    f.step(T0 + N)
    assert f.t == g.t and (f.a == g.a).all() and (f.x == g.x).all()


def test_the_full_hops_past_and_the_chronons_events_never_feed_back() -> None:
    """FullHop.past and Chronons.events are the observer's: cleared, the full hop and the chronons run back the same; off_t
    is read off the age (t - age where held)."""
    f, g = _full_hop(), _full_hop()
    g.past.clear()
    f.unstep(N)
    g.unstep(N)
    assert f.t == g.t and (f.a == g.a).all() and (f.x == g.x).all()
    w, k = _chronons()
    v, _ = _chronons()
    v.events.clear()
    w.unstep(k + 1)
    v.unstep(k + 1)
    assert _all_chronons(w) == _all_chronons(v)
    p = cut('fusion')
    assert p.on is not None and p.age is not None and p.off_t is not None
    assert (p.off_t[~p.on] == p.t - p.age[~p.on]).all()


def test_the_observers_record_never_feeds_back() -> None:
    """met, log, hist, nmeet, track and _sgn are the observer's: cleared or garbled, the chronons step the same,
    forward and back, every rule."""
    for name in RULES:
        for back in (False, True):
            p = cut(name)
            q = E.copy_raster(p)
            q.met, q.log, q.hist, q.nmeet, q._sgn = (7, 7, 7), [], [], None, -q._sgn
            q.track = not p.track
            assert _same_after(p, q, back=back), (name, back)


def test_the_hop_and_turning_keep_the_energy() -> None:
    """E(alpha) is a function of alpha's ring of thirty (the tick walks a root round it) and E(-alpha) = E(alpha), so
    the free hop and the turning meeting keep the raster's energy exactly."""
    assert all(len(set(ENERGY[[e8.INDEX[tuple(r)] for r in ring]].tolist())) == 1 for ring in E.RINGS)
    assert (ENERGY[E.NEG] == ENERGY).all()
    assert energy_kept('the hop') and energy_kept('turning')


def test_target_the_holons_and_the_roots_step_the_same_at_every_tick() -> None:
    """Noether's premise and Markov reached for the engines that read no tick: the screen (modem.screen.quasicrystal) rebuilt
    from its holons and roots at t = 0, and modem.modulation.loop's Roots from its roots, step as themselves."""
    roots = [e8.ROOTS[i] for i in (0, int(E.NEG[0]), 17, 101, 200, int(E.NEG[17]))]
    for meet in (None, 'reflect', 'pass'):
        net = HM.Holons(roots, rule='bit', meet=meet)
        net.step(T0)
        q = HM.Holons(net.roots, net.x, rule='bit', meet=meet)
        net.step(N)
        q.step(N)
        assert (net.x, net.roots) == (q.x, q.roots), meet
    r = Lp.Roots(roots)
    r.step(T0)
    s = Lp.Roots(r.roots)
    r.step(N)
    s.step(N)
    assert r.roots == s.roots


def test_the_chronons_steps_from_its_chronons_alone() -> None:
    """The chronons rebuilt from its chronons (root, tag, id, birth and death as ages, its log of bits) on t mod 30 steps
    forward as itself, and a meeting handed in acts the same."""
    w, _ = _chronons()
    q = _fresh_chronons(w, by_day)
    for x in (w, q):
        x.step(N)
    assert _all_chronons(w) == _all_chronons(q)


def test_the_loops_readers_never_feed_back() -> None:
    """modem.modulation.loop: an engine run through the loop with readers on every window steps as the engine alone."""
    p, q = cut('turning'), cut('turning')
    readers = [Lp.Mean('energy', Lp.DAY, f=energy), Lp.Snapshot('roots', LINKS, f=lambda e: e.root.copy())]
    Lp.Loop(p, readers).run(N + tick.DAY)
    q.step(N + tick.DAY)
    assert chronons(p) == chronons(q) and readers[0].out


def main() -> int:
    return run_module(globals())


if __name__ == "__main__":
    sys.exit(main())

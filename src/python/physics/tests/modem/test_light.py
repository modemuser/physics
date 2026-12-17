"""Light, completely (run 2448): its heading, its reflection, its radiation, its energy; Einstein's E = m c^2 and his
box. Experiments: each asserts what holds or, named 'owed', exactly how it fails today."""
from __future__ import annotations

import sys
from fractions import Fraction
from functools import lru_cache

import numpy as np

from physics.observer import dictionary
from physics.math import e8, kind as P
from physics.math.e8 import Root
from physics.modem.screen import reflect as F
from physics.machine import tick
from physics.modem import day_sums
from physics.modem.screen.chronons import Chronons
from physics.modem.stack import links as L
from physics.modem import modulation as Mo
from physics.modem.screen.places import Places

ROOTS = [Root(r) for r in e8.ROOTS]
_W = np.array(tick.tick_matrix(), dtype=np.int64)
_ROW = np.array(e8.THETA, dtype=np.int64) @ np.array(e8.CARTAN, dtype=np.int64)


def energy(a) -> int:
    """E(a) = sum over a day of g_t^2, the squared bits (once a root: a pure function of its eight whole numbers)."""
    return _energy(tuple(int(x) for x in a))


@lru_cache(maxsize=None)
def _energy(a: tuple[int, ...]) -> int:
    v, s = np.array(a, dtype=np.int64), 0
    for _ in range(30):
        v = _W @ v
        s += int(_ROW @ v) ** 2
    return s


def m2(c) -> Fraction:
    """-c^T (1 - J) c = (sum c)^2 - |c|^2."""
    c = [Fraction(x) for x in c]
    return sum(c) ** 2 - sum(x * x for x in c)


def test_parity_keeps_time_and_negates_momentum() -> None:
    """P d = (sum d / 2)(1, 1, 1, 1) - d is an isometry of E12's link form 1 - J and an involution; it keeps the time
    part (the links' mean) and negates the space part. A light along link j, e_j, reflected heads P e_j, null again."""
    eta = np.eye(4, dtype=object) - np.ones((4, 4), dtype=object)
    P = np.array([L.parity(L.heading(j)) for j in range(4)], dtype=object).T
    assert (P.T @ eta @ P == eta).all() and (P @ P == np.eye(4, dtype=object)).all()
    for j in range(4):
        d, pd = L.heading(j), L.parity(L.heading(j))
        assert m2(d) == m2(pd) == 0 and sum(d) == sum(pd)
        assert all(x - sum(d) / 4 == -(y - sum(pd) / 4) for x, y in zip(d, pd))


def test_energy_is_the_squared_bits_c_even_with_each_clock_weighted_by_its_turns() -> None:
    """E(a) = sum_day g_t^2 is the same for a and -a (a chronon and its opposite) and is the modem's quadratic side,
    exactly: E = |P_30 a|^2 + 15 |P_2 a|^2 + 10 |P_3 a|^2 + 6 |P_5 a|^2, each clock weighted by its turns a day
    (30/30, 30/2, 30/3, 30/5). Values 6, 12, 14, 15, 19, 20, 30."""
    Q = np.zeros((8, 8), dtype=np.int64)
    for t in range(1, 31):
        r = _ROW @ np.linalg.matrix_power(_W, t)
        Q += np.outer(r, r)
    turns = {Mo.CARRIERS[0]: 1, Mo.CARRIERS[1]: 15, Mo.CARRIERS[2]: 10, Mo.CARRIERS[3]: 6}
    assert (30 * Q == sum(k * Mo.form(d).astype(np.int64) for d, k in turns.items())).all()
    Es = {energy(a) for a in ROOTS}
    assert Es == {6, 12, 14, 15, 19, 20, 30}
    assert all(energy(a) == energy(-a) for a in ROOTS)


def test_a_body_at_rest_and_a_free_light_carry_the_same_energy() -> None:
    """A lone body moves its energy along the links' time: over a year E(1, 1, 1, 1), m2 = 12 E^2. The same chronon
    as a light along link j moves 4 E e_j, along P e_j 4 E P e_j: null, with the same time part E."""
    for a in ROOTS[::9]:
        E = energy(a)
        m = Places()
        b = m.add([a])
        m.step(120)
        assert m.places[b].energy == [E] * 4 and m2(m.places[b].energy) == 12 * E * E
        for d in (L.heading(1), L.parity(L.heading(1))):
            m = Places()
            p = m.add([a], heading=d)
            m.step(120)
            e = m.places[p].energy
            assert e == [4 * E * x for x in d] and m2(e) == 0 and sum(e) / 4 == E


def _orbit_symmetry_holds() -> bool:
    """The tick w keeps every root's name and energy, E(w a) = E(a) (a day is w's period); the sign a -> -a conjugates
    the name and keeps the energy. With both isometries, a pair's elastic reflections and their energies are carried
    along its orbit (modem.screen.reflect.pair_orbits)."""
    for a in ROOTS:
        wa = Root((_W @ np.array(a, dtype=np.int64)).tolist())
        if dictionary.name(P.particle(wa)) != dictionary.name(P.particle(a)) or energy(wa) != energy(a) != energy(-a):
            return False
        if dictionary.name(P.particle(-a)) != dictionary.CONJUGATE.get(dictionary.name(P.particle(a)), dictionary.name(P.particle(a))):
            return False
    return True


def test_a_reflection_keeps_each_chronons_energy() -> None:
    """In every elastic reflection with one hand-over (14 888 ordered pairs) the light's energy and the body's are
    each kept: a perfect mirror; the light only turns. (Physics: a mirror of finite mass takes a recoil; owed.)
    The pairs (a, b), b != +-a, fall into 1434 orbits of (a, b) -> (+-w^t a, +-w^t b) (sizes 6 to 60, summing to
    240 x 238); one pair an orbit carries it, and 14 888 = sum over the orbits with one elastic hand-over of |orbit|.
    By pairs, the old loop, for every eighth light against every body."""
    assert _orbit_symmetry_holds()
    orbits = F.pair_orbits()
    assert len(orbits) == 1434 and sum(n for *_, n in orbits) == len(ROOTS) * (len(ROOTS) - 2)
    count = 0
    for a, b, n in orbits:
        w = F.elastic(a, b)
        if len(w) == 1:
            count += n
            assert energy(w[0][1]) == energy(a) and energy(w[0][2]) == energy(b)
    assert count == 14888
    for a in ROOTS[::8]:
        for b in ROOTS:
            if b in (a, -a):
                continue
            w = F.elastic(a, b)
            if len(w) == 1:
                assert energy(w[0][1]) == energy(a) and energy(w[0][2]) == energy(b)


def test_e_equals_m_c_squared_opposites_radiate_two_lights_back_to_back() -> None:
    """Einstein's E = m c^2. Under the 'reflect' meeting two opposites a, -a at one point radiate: both go on, as two
    lights, headings e_j and P e_j. Their squared bits are equal at every tick, so their momenta cancel at every tick:
    over the year the two lights together move 2 E (1, 1, 1, 1), exactly the energy and the rest mass (m2 = 12 (2E)^2)
    of the two as bodies at rest, while each leg of each light is null. Mass has become light, nothing lost."""
    n = 0
    for a in ROOTS:
        m = Places(chronons=Chronons(meeting="reflect"))
        pa, pb = m.add([a]), m.add([-a])
        m.step(1)
        if not m.chronons.events:
            continue
        n += 1
        A, B = m.places[pa], m.places[pb]
        assert m.chronons.events[0][1] == "radiate" and A.heading is not None and B.heading is not None
        assert [x + y for x, y in zip(A.heading, B.heading)] == [Fraction(1, 2)] * 4
        m.step(119)
        E = energy(a)
        tot = [x + y for x, y in zip(A.energy, B.energy)]
        assert tot == [2 * E] * 4 and m2(tot) == 12 * (2 * E) ** 2
    assert n == 126


def test_owed_einsteins_box_the_body_does_not_take_the_lights_momentum() -> None:
    """Owed: Einstein's box. A light (heading e_0) and a body at one point under 'reflect', a year. The machine keeps
    each chronon's day energy E (test above), and each reflection turns the light, d -> P d. The modem's year energy
    move, the squared bits tick by tick, is 4 (E_l + E_b) exactly when no bounce falls inside a day of a changed root;
    a bounce mid-day smears it: of the 343 bounced pairs, 221 exact, 101 short by 2 or 4, 21 over by 2 or 4 (energy is
    sharp over a day, not across an event inside one). And the body
    does not take up the light's turned momentum: its root changes in the hand-over, which shuffles its squared bits
    over the links a little, unrelated to the light's turn. Kept momentum would leave the pair, over the year, with the
    light's unbounced momentum 4 E_l (e_0 - 1/4); of the 343 bounced pairs of this sample only 25 have it. What would
    make the box work: a body whose own steps turn by the light's turn when it reflects (a recoil, a boost)."""
    def space(c):
        t = Fraction(sum(c), 4)
        return tuple(Fraction(x) - t for x in c)
    from collections import Counter
    bounced = kept = 0
    smear = Counter()
    for a in ROOTS[::8]:
        for b in ROOTS[::3]:
            if b in (a, -a) or len(F.elastic(a, b)) != 1:
                continue
            m = Places(chronons=Chronons(meeting="reflect"))
            pl, pb = m.add([a], heading=0), m.add([b])
            m.step(120)
            Ll, B = m.places[pl], m.places[pb]
            if not any(e[1] == "reflect" for e in m.chronons.events):
                assert sum(Ll.energy) + sum(B.energy) == 4 * (energy(a) + energy(b))
                continue
            bounced += 1
            smear[sum(Ll.energy) + sum(B.energy) - 4 * (energy(a) + energy(b))] += 1
            tot = [x + y for x, y in zip(Ll.energy, B.energy)]
            kept += space(tot) == space([4 * energy(a), 0, 0, 0])
    assert (bounced, kept) == (343, 25)
    assert sorted(smear.items()) == [(-4, 4), (-2, 97), (0, 221), (2, 17), (4, 4)]


def test_light_runs_back_exactly() -> None:
    """Every step with lights, reflections and radiation is undone exactly: headings, energy moves and places."""
    a = next(a for a in ROOTS if energy(a) == 12)
    m = Places(chronons=Chronons(meeting="reflect"))
    m.add([a]); m.add([-a]); m.add([ROOTS[3]], heading=2)
    m.step(40)
    after = [(tuple(p.c), p.heading, tuple(p.energy)) for p in m.places]
    m.step(20)
    m.unstep(20)
    assert [(tuple(p.c), p.heading, tuple(p.energy)) for p in m.places] == after
    m.unstep(40)
    assert all(p.energy == [0] * 4 for p in m.places)


def test_CRY_NEW_334_light_on_the_waves() -> None:
    """Holds (run 2510). On the clocks a chronon's velocity is u = f s2/(15 E) with E = b1 + 15 b2 + 10 b3 + 6 b5, where
    b1 = f^2/30 and 15 b2 = s2^2/30, so u = 2 f s2/(f^2 + s2^2 + 30(10 b3 + 6 b5)) (momentum.wave_velocity, all 240
    roots). |u| = 1 would need f = +-s2 and the clocks of 3 and 5 dark, so that all the bits fall on one parity: no
    root does it. The most any root gets is |u| = 1/3 and every root has both sides nonempty, so no chronon is a light
    on the waves. A light is a chronon with a heading: along a link j it keeps the waves' energy E (the year's energy
    move is 4 E e_j, time part E) and on the screen its move has |dx| = dt, speed exactly 1, null."""
    from physics.modem.translation import momentum as Mm
    best = Fraction(0)
    for a in ROOTS:
        f, s2 = day_sums.day_sum(a), day_sums.alternating_sum(a)
        b = Mo.brightness(a)
        assert b[1] == Fraction(f * f, 30) and 15 * b[2] == Fraction(s2 * s2, 30)
        E = b[1] + 15 * b[2] + 10 * b[3] + 6 * b[5]
        u = Mm.wave_velocity(a)
        assert u == Fraction(2 * f * s2) / (f * f + s2 * s2 + 30 * (10 * b[3] + 6 * b[5]))
        ev, od = F.sides(a)
        assert u == Fraction(ev - od, ev + od) and E == ev + od and ev > 0 and od > 0
        best = max(best, abs(u))
        assert abs(u) < 1 and not (abs(f) == abs(s2) and b[3] == 0 and b[5] == 0)
    assert best == Fraction(1, 3)
    for a in ROOTS:
        m = Places()
        p = m.add([a], heading=L.heading(0))
        m.step(120)
        e = m.places[p].energy
        assert e == [4 * energy(a), 0, 0, 0] and sum(e) / 4 == energy(a)
        assert abs(Mm.screen_speed(e) - 1.0) < 1e-12
    # the same chronon as a body over the year moves along time only: speed 0 (for the roots with a day sum)
    assert all(Mm.screen_speed(Mm.move([a], 120)) < 1e-12 for a in ROOTS if day_sums.day_sum(a) != 0)


def main() -> int:
    for k, t in list(globals().items()):
        if k.startswith("test_"):
            t()
            print("ok", k, flush=True)
    return 0


if __name__ == "__main__":
    sys.exit(main())

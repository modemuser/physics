"""Momentum, test first (run 2449): physics' shape for momentum and recoil, then where momentum lands in the modem.
Each test asserts what holds or, named 'owed', exactly how it fails today. Experiments."""
from __future__ import annotations

import sys
from collections import Counter
from fractions import Fraction

import numpy as np

from physics.math import e8
from physics.modem.screen import reflect as F
from physics.modem.screen.chronons import Chronons
from physics.modem.stack import links as L
from physics.modem.screen.places import Places
from physics.tests.modem.test_light import ROOTS, _ROW, _W, energy, m2


def space(c):
    t = Fraction(sum(c), 4)
    return tuple(Fraction(x) - t for x in c)


def test_two_lights_back_to_back_weigh_four_e1_e2() -> None:
    """Holds. Two lights back to back, E1 along e_j and E2 along P e_j, move 4 E1 e_j + 4 E2 P e_j a year and weigh
    m2 = 48 E1 E2 on E12's links: physics' m^2 = 4 E1 E2 for two photons, in the units of the radiation test
    (12 (2E)^2 at E1 = E2 = E). Equal energies are at rest; unequal energies are a mass in motion, and a boost is
    E1 -> l E1, E2 -> E2 / l, which keeps E1 E2."""
    for j in range(4):
        d, pd = L.heading(j), L.parity(L.heading(j))
        for E1 in range(1, 31):
            for E2 in range(1, 31):
                c = [4 * E1 * x + 4 * E2 * y for x, y in zip(d, pd)]
                assert m2(c) == 48 * E1 * E2 and sum(c) / 4 == E1 + E2
                assert (space(c) == (0, 0, 0, 0)) == (E1 == E2)


def test_four_momentum_is_kept_in_radiation() -> None:
    """Holds. Read each place's four-momentum as E (1, 1, 1, 1) for a body and 4 E d for a light (a year's energy
    move). Two opposites radiating: 2 E (1, 1, 1, 1) before, 4 E e_j + 4 E P e_j after: the same."""
    for a in ROOTS:
        m = Places(chronons=Chronons(meeting="reflect"))
        m.add([a]); m.add([-a])
        m.step(1)
        if not m.chronons.events:
            continue
        E = energy(a)
        after = [sum(4 * E * p.heading[k] for p in m.places) for k in range(4)]
        assert after == [2 * E] * 4


def test_owed_a_perfect_mirror_cannot_recoil() -> None:
    """Owed (recoil). A light (E_a, along e_j) off a body at rest (E_b), each energy kept (every elastic reflection,
    test_light): keeping the four-momentum would leave the body c_b' = (E_b - 2 E_a)(1, 1, 1, 1) + 8 E_a e_j, of mass
    m2 = 12 E_b^2 - 48 E_a^2: its mass must drop, and when E_b < 2 E_a no body can take the light's turn. Over the
    unique elastic reflections no body can for 14 408 of the 14 888, and in the other 480 its mass drops (the light and body here are single chronons,
    E 6 to 30): sums over the orbits of the pairs under the tick and the sign, of their sizes. Physics: the light gives the mirror energy at each turn (Compton), E' = E / (1 + 2E/M)."""
    j = 0
    d, pd = L.heading(j), L.parity(L.heading(j))

    def body_after(a, b):
        Ea, Eb = energy(a), energy(b)
        before = [Eb + 4 * Ea * x for x in d]
        cb = [x - 4 * Ea * y for x, y in zip(before, pd)]
        assert cb == [Eb - 2 * Ea + 8 * Ea * (k == j) for k in range(4)]
        assert m2(cb) == 12 * Eb * Eb - 48 * Ea * Ea
        return Eb < 2 * Ea

    # over the orbits of (a, b) -> (+-w^t a, +-w^t b): energies and elastic reflections are the orbit's (test_light)
    no_body = n = 0
    for a, b, size in F.pair_orbits():
        if len(F.elastic(a, b)) == 1:
            n += size
            no_body += size * body_after(a, b)
    assert (n, no_body, n - no_body) == (14888, 14408, 480)
    # by pairs, the old loop, for every eighth light against every body: the same reading pair by pair
    for a in ROOTS[::8]:
        for b in ROOTS:
            if b not in (a, -a) and len(F.elastic(a, b)) == 1:
                body_after(a, b)


def test_owed_no_body_carries_momentum_over_the_year() -> None:
    """Owed (a body in motion). Under the default order each link sees every tick of the day once a year, so every
    body's energy move over a year is E (1, 1, 1, 1), whatever its roots: at rest, always. A body can carry momentum
    only inside the year, or as lights of unequal energy (test above)."""
    for a in ROOTS[::7]:
        for b in ROOTS[::31]:
            m = Places()
            p = m.add([a, b])
            m.step(120)
            assert space(m.places[p].energy) == (0, 0, 0, 0)


def test_the_machine_has_a_compton_channel() -> None:
    """Holds. Besides the elastic hand-overs (each energy kept), there are inelastic hand-overs that keep the total
    energy and move energy between the two: in this sample, from the light to the body and back by the same amounts,
    symmetric, up to 13 here (up to 15 over all pairs). The meeting skips them today (several hand-overs: no choice is made)."""
    moved = Counter()
    sample = ROOTS[::3]
    for a in sample:
        for b in sample:
            if b in (a, -a):
                continue
            elastic = {(x[1], x[2]) for x in F.elastic(a, b)}
            for h, a2, b2 in F.hand_overs(a, b):
                if (a2, b2) not in elastic and energy(a2) + energy(b2) == energy(a) + energy(b):
                    moved[energy(a2) - energy(a)] += 1
    assert moved and all(moved[k] == moved[-k] for k in moved)
    assert max(moved) == 13 and moved[0] == 2306 and sum(v for k, v in moved.items() if k) == 8920


def test_through_the_modem_momentum_is_a_cross_term_of_two_clocks() -> None:
    """Holds: where momentum lands. Energy is the clocks' brightness, the diagonal (test_light: E = sum_d turns_d
    |P_d a|^2). Momentum is how two clocks hang together: under 't mod 4' over 60 ticks the energy move of every root
    has momentum exactly p = (f s2 / 30)(1, -1, 1, -1), f = sum_day g_t the steady amplitude, s2 = sum_day (-1)^t g_t
    the clock of two (0 for 126 roots, +-15 for 112, +-30 for 2). Under the default order over a year, p = 0."""
    s2s = Counter()
    for a in ROOTS:
        v, g = np.array(a, dtype=np.int64), []
        for _ in range(60):
            v = _W @ v
            g.append(int(_ROW @ v))
        f, s2 = sum(g[:30]), sum((-1) ** t * g[t] for t in range(30))
        s2s[s2] += 1
        c = [0, 0, 0, 0]
        for t in range(60):
            c[L.link(t, "t mod 4")] += g[t] ** 2
        assert space(c) == tuple(Fraction(f * s2, 30) * s for s in (1, -1, 1, -1))
    assert s2s == Counter({0: 126, 15: 56, -15: 56, 30: 1, -30: 1})


def test_energy_is_the_clocks_diagonal_and_the_parity_momentum_their_one_cross_term() -> None:
    """Holds, proven exactly. The tick acts on quadratic forms by B -> w^T B w. The forms it fixes (energies: a day's
    sum of any form is one) are 5, and every one is block-diagonal on the clocks: no cross term between two clocks.
    The forms it negates (what flips between even and odd ticks) are exactly one, A, and A lives only on the cross
    block of the steady clock and the clock of two: a^T A a = f s2 / 15 for every root. So in any order whose links
    split the ticks by parity over whole half-periods, the momentum is a multiple of A: in 't mod 4' over 60 ticks
    p = (a^T A a / 2)(1, -1, 1, -1) (test below)."""
    import sympy as sp
    from physics.modem.translation import momentum as Mm
    inv, anti = Mm.tick_forms(+1), Mm.tick_forms(-1)
    assert len(inv) == 5 and len(anti) == 1
    assert all(d == e for B in inv for d, e in Mm.clock_blocks(B))
    A = anti[0]
    assert set(Mm.clock_blocks(A)) == {(1, 2), (2, 1)}
    ratios = set()
    for a in ROOTS:
        v, g = np.array(a, dtype=np.int64), []
        for _ in range(30):
            v = _W @ v
            g.append(int(_ROW @ v))
        f, s2 = sum(g), sum((-1) ** t * g[t] for t in range(30))
        x = sp.Matrix(list(a))
        q = (x.T * A * x)[0]
        if f * s2 == 0:
            assert q == 0
        else:
            ratios.add(sp.Rational(q) / (f * s2))
    assert len(ratios) == 1 and abs(ratios.pop()) == sp.Rational(1, 15)     # A is fixed up to its scale and sign


def main() -> int:
    for k, t in list(globals().items()):
        if k.startswith("test_"):
            t()
            print("ok", k, flush=True)
    return 0


if __name__ == "__main__":
    sys.exit(main())

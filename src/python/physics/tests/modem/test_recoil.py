"""Momentum, test first (run 2449): physics' shape for momentum and recoil, and where momentum lands in the modem."""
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
from physics.tests.targets import expected_failure, run_module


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


def test_no_elastic_single_chronon_reflection_keeps_four_momentum_and_mass() -> None:
    """Result (CRY-NEW-246): Over all 240 x 238 = 57 120 ordered pairs (a, b) with b != +-a (the 1434 orbits under
    (a, b) -> (+-w^t a, +-w^t b), w the tick), 14 888 have a unique elastic reflection keeping each chronon's day
    energy (E_a, E_b in [6, 30]). Conserving four-momentum leaves the body with
    c_b' = (E_b - 2 E_a)(1, 1, 1, 1) + 8 E_a e_j and m2 = 12 E_b^2 - 48 E_a^2 < 12 E_b^2: its mass must drop in all
    14 888, and in 14 408 (E_b < 2 E_a) no body can take the light's turn (only 480 have E_b >= 2 E_a)."""
    j = 0
    d, pd = L.heading(j), L.parity(L.heading(j))

    def body_after(a, b):
        Ea, Eb = energy(a), energy(b)
        before = [Eb + 4 * Ea * x for x in d]
        cb = [x - 4 * Ea * y for x, y in zip(before, pd)]
        assert cb == [Eb - 2 * Ea + 8 * Ea * (k == j) for k in range(4)]
        assert m2(cb) == 12 * Eb * Eb - 48 * Ea * Ea < 12 * Eb * Eb
        return Eb < 2 * Ea

    no_body = n = 0
    for a, b, size in F.pair_orbits():
        if len(F.elastic(a, b)) == 1:
            n += size
            no_body += size * body_after(a, b)
    assert (n, no_body, n - no_body) == (14888, 14408, 480)


@expected_failure("every unique elastic hand-over (14 888 pairs) keeps the light's energy E_a instead of Compton's "
                  "E_a / (1 + 2 E_a / E_b), leaving the body with m2 = 12 E_b^2 - 48 E_a^2 (< 0 in 14 408 pairs)")
def test_a_reflected_light_gives_the_mirror_compton_recoil() -> None:
    """Target (Compton 1923): a light (E_a, along e_0) reflected back (P e_0) off a body at rest (E_b) leaves the
    light with E_a' = E_a / (1 + 2 E_a / E_b) so that four-momentum is conserved with the body's rest mass
    m2 = 12 E_b^2 kept."""
    for a, b, _ in F.pair_orbits():
        w = F.elastic(a, b)
        if len(w) == 1:
            Ea, Eb = energy(a), energy(b)
            assert energy(w[0][1]) == Fraction(Ea, 1 + Fraction(2 * Ea, Eb))


@expected_failure("under the default link order 'forward then mirror' each link sees every tick of the 30-tick day "
                  "once per year (120 ticks), so every body's year energy move is E (1, 1, 1, 1) with spatial momentum "
                  "(0, 0, 0, 0)")
def test_a_body_carries_momentum_over_the_year() -> None:
    """Target (relativistic four-momentum of a body in motion, Einstein 1905): in Places over a year (120 ticks), a
    body of chronons (tested on ROOTS[::7] x ROOTS[::31]) can carry nonzero spatial momentum."""
    momenta = []
    for a in ROOTS[::7]:
        for b in ROOTS[::31]:
            m = Places()
            p = m.add([a, b])
            m.step(120)
            momenta.append(space(m.places[p].energy))
    assert any(p != (0, 0, 0, 0) for p in momenta)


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
    return run_module(globals())


if __name__ == "__main__":
    sys.exit(main())

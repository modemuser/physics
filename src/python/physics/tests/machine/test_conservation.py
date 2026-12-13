"""What the world on E12's tick keeps (run 2419): conservation through the tick and through every meeting.

    the total root      sum_i W^-t alpha_i (the tick-0 frame): the tick turns every root by W; an annihilation takes
                        a and -a away (sum 0); a fusion makes a, b into a + b. Every linear label of it is kept with
                        it: electric charge, colour, day sum f = -6Y, sigma.
    the total place     summed over every chronon ever added (one that left stays where it left), it moves each tick
                        exactly as one chronon carrying the total root would: by g(sum alpha) n_j.
    the labels          what the screen names: charge and colour of the living, read before and after each meeting.
    the information     every tick and every meeting undoes exactly (tests/test_universe.py,
                        test_the_machine_runs_both_ways_through_its_meetings).
    B - L               a Cartan charge (particles.b_minus_l, run 2320), linear in the root: kept with the total root,
                        whatever the meetings.
    baryon and lepton   each alone not linear, so not carried by the total root; B kept modulo whole units by colour
    number              triality; kept exactly only because the meetings allowed make nothing but nothing (from
                        opposites), W, gluons and the ring. A meeting that made any root would break them (run 2419).
"""
from __future__ import annotations

import sys
from collections import Counter
from fractions import Fraction

import numpy as np

from physics import e8, particles as P
from physics.e8 import Root
from physics.machine import plate as E, tick, world
from physics.machine.loop import YEAR
from physics.particles import invariants as I


def _gas(meeting: str, n: int = 400, seed: int = 7, spread: int = 2) -> world.World:
    """n chronons of random roots on a small stretch of the links, so that many meet."""
    rng = np.random.default_rng(seed)
    w = world.World(meeting=meeting)
    for _ in range(n):
        w.add([e8.ROOTS[int(rng.integers(240))]], at=tuple(int(v) for v in rng.integers(-spread, spread + 1, 4)))
    return w


def _frame0(w: world.World, r: Root) -> np.ndarray:
    return np.linalg.matrix_power(w.W_inv, w.t) @ np.array(r, dtype=np.int64)


def _total(w: world.World) -> tuple[int, ...]:
    return tuple(int(v) for v in sum((_frame0(w, c.root) for c in w.alive), np.zeros(8, dtype=np.int64)))


def test_the_total_root_is_kept_through_ticks_annihilations_and_fusions() -> None:
    """Two gases, one with 'annihilate', one with 'fuse', a year each: the sum of the living roots in the tick-0 frame
    never changes, while meetings of both kinds happen. So its day sum (f = -6Y) and sigma = <., u2> are kept too."""
    u2 = np.array(E.U2) @ np.array(e8.CARTAN)
    for meeting in ("annihilate", "fuse"):
        w = _gas(meeting)
        t0 = _total(w)
        dv = np.array(tick.day_vector(), dtype=np.int64)
        for _ in range(YEAR):
            w.step()
            assert _total(w) == t0
        kinds = Counter(e[1] for e in w.events)
        assert kinds["annihilate"] > 0 and (meeting == "annihilate" or kinds["fuse"] > 0)
        f = sum(int(dv @ np.array(e8.CARTAN) @ _frame0(w, c.root)) for c in w.alive)
        assert f == int(dv @ np.array(e8.CARTAN) @ np.array(t0))
        assert sum(int(u2 @ _frame0(w, c.root)) for c in w.alive) == int(u2 @ np.array(t0))


def test_the_total_place_moves_as_one_chronon_with_the_total_root() -> None:
    """Summed over every chronon ever added (the dead stay where they died), the places move each tick by
    g(total) n_j, g(total) = <W^(t+1) total, theta>: the whole gas moves as one chronon would, meetings or none."""
    theta_row = np.array(e8.THETA) @ np.array(e8.CARTAN)
    for meeting in ("annihilate", "fuse"):
        w = _gas(meeting)
        total = np.array(_total(w))
        place = np.sum([c.c for c in w.chronons], axis=0)
        for _ in range(YEAR):
            j = w.t % 4
            g = int(theta_row @ np.linalg.matrix_power(w.W, w.t + 1) @ total)
            w.step()
            new = np.sum([c.c for c in w.chronons], axis=0)
            step = np.zeros(4, dtype=np.int64)
            step[j] = g
            assert np.array_equal(new - place, step)
            place = new


def test_every_meeting_keeps_charge_and_colour_as_the_screen_names_them() -> None:
    """Read by name, as the screen does: at every meeting of a gas with 'fuse', the charge of the two that met equals
    the charge of what is left (nothing after an annihilation, the sum after a fusion), and the colour weight is kept
    modulo (1, 1, 1)."""
    w = _gas("fuse")
    w.step(YEAR)
    seen = Counter()
    for t, kind, ids, before in w.events:
        a, b = (P.particle(Root(int(v) for v in np.linalg.matrix_power(w.W_inv, t) @ np.array(r))) for r in before)
        if kind == "annihilate":
            left: list = []
        else:
            left = [P.particle(Root(int(v) for v in np.linalg.matrix_power(w.W_inv, t) @ (np.array(before[0]) + np.array(before[1]))))]
        assert I.charge([a, b]) == I.charge(left)
        d = [x - y for x, y in zip(I.colour([a, b]), I.colour(left))]
        assert d[0] == d[1] == d[2]
        seen[kind] += 1
    assert seen["annihilate"] > 0 and seen["fuse"] > 0


def test_the_count_of_chronons_is_kept_in_the_ledger() -> None:
    """Nothing is made or lost unaccounted: the living, plus two for each annihilation, plus one for each fusion (the
    partner gone to the empty place), is the number added, at every tick."""
    w = _gas("fuse")
    for _ in range(YEAR):
        w.step()
        k = Counter(e[1] for e in w.events)
        assert len(w.alive) + 2 * k["annihilate"] + k["fuse"] == len(w.chronons)


def test_b_minus_l_is_linear_and_baryon_number_alone_is_not() -> None:
    """B - L (particles.b_minus_l, for each of the five ring places k0 left out) is a linear function of the root on
    all 240 roots, so keeping the total root keeps it (run 2320). Baryon number alone is not: no numbers on the simple
    roots give it on the quarks and leptons (the linear system has no solution). What is linear modulo 3 is the
    colour triality, and 3B = sum of colour (mod 3) on every quark and lepton: B is kept modulo whole units by the
    structure, whatever the meetings."""
    import sympy as sp
    ps = [P.particle(Root(a)) for a in e8.ROOTS]
    A = np.array([p.root for p in ps], dtype=float)
    for k0 in range(5):
        y = np.array([float(P.b_minus_l(p, k0)) for p in ps])
        assert np.abs(A @ np.linalg.lstsq(A, y, rcond=None)[0] - y).max() < 1e-9
    matter = [i for i, p in enumerate(ps) if p.name in ("Q", "Qbar", "u", "u^c", "d", "d^c", "L", "Lbar", "e", "e^c")]
    M = sp.Matrix([list(e8.ROOTS[i]) for i in matter])
    y = sp.Matrix([sp.Rational(3 * I.baryon([ps[i]]), 3) for i in matter])
    try:
        M.gauss_jordan_solve(y)
        raise AssertionError("baryon number is linear")
    except ValueError:
        pass
    for i in matter:
        assert (3 * I.baryon([ps[i]]) - sum(ps[i].colour)) % 3 == 0


def test_the_meetings_allowed_keep_baryon_and_lepton_number_and_any_sum_would_not() -> None:
    """Annihilation takes away a root and its opposite, of opposite baryon and lepton number. 'Fuse' makes only roots
    of one wave, which are W, gluons and the ring: all 784 pairs it can fuse keep both numbers. Were any two roots of
    product -1 allowed to make their sum, 2160 of the 6720 pairs would change baryon number (630 by +1, 630 by -1, the
    rest by thirds), and every one changes lepton number by the same amount: Delta B = Delta L, B - L kept, the grand
    unified pattern of proton decay. Baryon number is kept by the meeting rule; B - L by E8."""
    R = [Root(a) for a in e8.ROOTS]
    G = np.array(e8.CARTAN)
    assert {P.particle(R[i]).name for i in range(240) if E.PURE[i] > 0} == {"W", "gluon", "ring"}
    for r in R:
        p, m = P.particle(r), P.particle(-r)
        assert I.baryon([p, m]) == 0 and I.lepton([p, m]) == 0
    fused, every = Counter(), Counter()
    for i, a in enumerate(R):
        for j in range(i + 1, 240):
            c = R[j]
            if int(np.array(a) @ G @ np.array(c)) != -1:
                continue
            k = e8.INDEX[a + c]
            pa, pc, ps = P.particle(a), P.particle(c), P.particle(a + c)
            d = (I.baryon([ps]) - I.baryon([pa, pc]), I.lepton([ps]) - I.lepton([pa, pc]))
            assert P.b_minus_l(ps) == P.b_minus_l(pa) + P.b_minus_l(pc)
            every[d] += 1
            if E.PURE[k] > 0:
                fused[d] += 1
    assert fused == Counter({(0, 0): 784})
    assert every == Counter({(0, 0): 4560, (1, 1): 630, (-1, -1): 630, (Fraction(1, 3), Fraction(1, 3)): 270,
                             (Fraction(-1, 3), Fraction(-1, 3)): 270, (Fraction(2, 3), Fraction(2, 3)): 180,
                             (Fraction(-2, 3), Fraction(-2, 3)): 180})


def test_a_gas_keeps_baryon_and_lepton_number_through_its_meetings() -> None:
    """A gas with 'fuse', read by name at every tick of a year: the baryon number, the lepton number and B - L of the
    living (for each ring place k0) never change, while both kinds of meeting happen."""
    w = _gas("fuse")
    names = lambda: [P.particle(Root(int(v) for v in _frame0(w, c.root))) for c in w.alive]
    count = lambda: (I.baryon(names()), tuple(I.lepton(names(), k0) for k0 in range(5)),
                     tuple(sum(P.b_minus_l(p, k0) for p in names()) for k0 in range(5)))
    start = count()
    for _ in range(YEAR):
        w.step()
        assert count() == start
    assert {e[1] for e in w.events} == {"annihilate", "fuse"}


def main() -> int:
    for k, t in list(globals().items()):
        if k.startswith("test_"):
            t()
            print("ok", k)
    return 0


if __name__ == "__main__":
    sys.exit(main())

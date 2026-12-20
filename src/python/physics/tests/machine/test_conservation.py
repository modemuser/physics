"""What the chronons on E12's tick keeps (run 2419): conservation through the tick and through every meeting.

    the total root      sum_i w^-t alpha_i (the tick-0 frame): the tick turns every root by w; an annihilation takes
                        a and -a away (sum 0); a fusion makes a, b into a + b. Every linear label of it is kept with
                        it: electric charge, colour, day sum f = -6Y, sigma.
    the total place     summed over every chronon ever added (one that left stays where it left), it moves each tick
                        exactly as one chronon carrying the total root would: by g(sum alpha) n_j.
    the labels          what the screen names: charge and colour of the living, read before and after each meeting.
    the information     every tick and every meeting undoes exactly (tests/observer/test_universe.py,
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

from physics import config
from physics.observer import dictionary
from physics.math import e8, kind as P
from physics.math.e8 import Root
from physics.modem.screen import raster as E
from physics.machine import tick
from physics.modem import day_sums
from physics.modem.screen import chronons as chronons
from physics.modem.stack import links as L
from physics.modem.screen.places import Places
from physics.modem.modulation.loop import YEAR
from physics.math.kind import invariants as I


def _gas(meeting: str, n: int = 200, seed: int = 7, ticks: int = 7) -> Places:
    """n pairs of chronons aimed to meet: each pair a random root a and, `ticks` ticks of its steps away, either -a or
    (with 'fuse', every other pair) a root b with <a, b> = -1 whose sum is of one wave, placed where it lands on a when
    both have taken those ticks (or earlier, where their places first coincide); pairs ten thousand steps apart. Since
    run 2428 places merge and a clump of more than two never meets, so a random dense gas hardly meets at all: the
    pairs are aimed."""
    from physics.modem.screen import raster as raster
    rng = np.random.default_rng(seed)
    w = tick.tick_matrix()
    theta_row = np.array(e8.THETA) @ np.array(e8.CARTAN)
    roots = [Root(r) for r in e8.ROOTS]
    pl = Places(chronons.Chronons(meeting=meeting))

    def steps(r: Root) -> np.ndarray:
        d, x = np.zeros(4, dtype=np.int64), np.array(r, dtype=np.int64)
        for s in range(ticks):
            d[s % 4] += int(theta_row @ np.linalg.matrix_power(w, s + 1) @ x)
        return d

    for k in range(n):
        a = roots[int(rng.integers(240))]
        bs = [b for b in roots if a @ b == -1 and raster.PURE[e8.INDEX[a + b]] > 0]
        if meeting == "fuse" and k % 2 and bs:
            b = bs[int(rng.integers(len(bs)))]
        else:
            b = -a
        x = np.array([10000 * k, 0, 0, 0], dtype=np.int64)
        pl.add([a], at=tuple(int(v) for v in x))
        pl.add([b], at=tuple(int(v) for v in x + steps(a) - steps(b)))
    return pl


def _frame0(w: chronons.Chronons, r: Root) -> np.ndarray:
    return w.frame0_matrix() @ np.array(r, dtype=np.int64)


def _total(w: chronons.Chronons) -> tuple[int, ...]:
    return tuple(int(v) for v in sum((_frame0(w, c.root) for c in w.alive), np.zeros(8, dtype=np.int64)))


def test_the_total_root_is_kept_through_ticks_annihilations_and_fusions() -> None:
    """Two gases, one with 'annihilate', one with 'fuse', a year each: the sum of the living roots in the tick-0 frame
    never changes, while meetings of both kinds happen. So its day sum (f = -6Y) and sigma = <., u2> are kept too."""
    u2 = np.array(E.U2) @ np.array(e8.CARTAN)
    for meeting in ("annihilate", "fuse"):
        g = _gas(meeting)
        w = g.chronons
        t0 = _total(w)
        dv = np.array(day_sums.day_vector(), dtype=np.int64)
        for _ in range(YEAR):
            g.step()
            assert _total(w) == t0
        kinds = Counter(e[1] for e in w.events)
        assert kinds["annihilate"] > 0 and (meeting == "annihilate" or kinds["fuse"] > 0)
        f = sum(int(dv @ np.array(e8.CARTAN) @ _frame0(w, c.root)) for c in w.alive)
        assert f == int(dv @ np.array(e8.CARTAN) @ np.array(t0))
        assert sum(int(u2 @ _frame0(w, c.root)) for c in w.alive) == int(u2 @ np.array(t0))


def test_the_total_place_moves_as_one_chronon_with_the_total_root() -> None:
    """Summed over every place ever made (a place that merged stays where it merged), the places move each tick by
    g(total) n_j, g(total) = <w^(t+1) total, theta>: the whole gas moves as one chronon would, meetings or none. (Until
    run 2428 the same held summed over chronons, each with its own place.)"""
    theta_row = np.array(e8.THETA) @ np.array(e8.CARTAN)
    for meeting in ("annihilate", "fuse"):
        gas = _gas(meeting)
        w = gas.chronons
        total = np.array(_total(w))
        place = np.sum([p.c for p in gas.places], axis=0)
        for _ in range(YEAR):
            j = L.link(w.t)
            g = int(theta_row @ np.linalg.matrix_power(w.w, w.t + 1) @ total)
            gas.step()
            new = np.sum([p.c for p in gas.places], axis=0)
            step = np.zeros(4, dtype=np.int64)
            step[j] = g
            assert np.array_equal(new - place, step)
            place = new


def test_every_meeting_keeps_charge_and_colour_as_the_screen_names_them() -> None:
    """Read by name, as the screen does: at every meeting of a gas with 'fuse', the charge of the two that met equals
    the charge of what is left (nothing after an annihilation, the sum after a fusion), and the colour weight is kept
    modulo (1, 1, 1)."""
    g = _gas("fuse")
    g.step(YEAR)
    w = g.chronons
    seen = Counter()
    for t, kind, ids, before in w.events:
        a, b = (P.particle(Root(int(v) for v in np.linalg.matrix_power(w.w_inv, t) @ np.array(r))) for r in before)
        if kind == "annihilate":
            left: list = []
        else:
            left = [P.particle(Root(int(v) for v in np.linalg.matrix_power(w.w_inv, t) @ (np.array(before[0]) + np.array(before[1]))))]
        assert I.charge([a, b]) == I.charge(left)
        d = [x - y for x, y in zip(I.colour([a, b]), I.colour(left))]
        assert d[0] == d[1] == d[2]
        seen[kind] += 1
    assert seen["annihilate"] > 0 and seen["fuse"] > 0


def test_the_count_of_chronons_is_kept_in_the_ledger() -> None:
    """Nothing is made or lost unaccounted: the living, plus two for each annihilation, plus one for each fusion (the
    partner gone to the empty place), is the number added, at every tick."""
    g = _gas("fuse")
    w = g.chronons
    for _ in range(YEAR):
        g.step()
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
    matter = [i for i, p in enumerate(ps) if dictionary.name(p) in ("Q", "Qbar", "u", "u^c", "d", "d^c", "L", "Lbar", "e", "e^c")]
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
    assert {dictionary.name(P.particle(R[i])) for i in range(240) if E.PURE[i] > 0} == {"W", "gluon", "ring"}
    for r in R:
        p, m = P.particle(r), P.particle(-r)
        assert I.baryon([p, m]) == 0 and I.lepton([p, m], int(config.get("ring_place_set_aside"))) == 0
    fused, every = Counter(), Counter()
    for i, a in enumerate(R):
        for j in range(i + 1, 240):
            c = R[j]
            if int(np.array(a) @ G @ np.array(c)) != -1:
                continue
            k = e8.INDEX[a + c]
            pa, pc, ps = P.particle(a), P.particle(c), P.particle(a + c)
            k0 = int(config.get("ring_place_set_aside"))
            d = (I.baryon([ps]) - I.baryon([pa, pc]), I.lepton([ps], k0) - I.lepton([pa, pc], k0))
            assert P.b_minus_l(ps) == P.b_minus_l(pa) + P.b_minus_l(pc)
            every[d] += 1
            if E.PURE[k] > 0:
                fused[d] += 1
    assert fused == Counter({(0, 0): 784})
    assert every == Counter({(0, 0): 4560, (1, 1): 630, (-1, -1): 630, (Fraction(1, 3), Fraction(1, 3)): 270,
                             (Fraction(-1, 3), Fraction(-1, 3)): 270, (Fraction(2, 3), Fraction(2, 3)): 180,
                             (Fraction(-2, 3), Fraction(-2, 3)): 180})


def test_frame0_matrix_has_period_day() -> None:
    """The tick w has order DAY: w_inv^t equals w_inv^(t % DAY) for every tick t."""
    from physics.machine.tick import DAY
    w = chronons.Chronons()
    for t in (0, 1, 7, 29, 30, 31, 67, 120):
        assert np.array_equal(w.frame0_matrix(t), np.linalg.matrix_power(w.w_inv, t))
        assert np.array_equal(w.frame0_matrix(t), w.frame0_matrix(t % DAY))


def test_a_gas_keeps_baryon_and_lepton_number_through_its_meetings() -> None:
    """A gas with 'fuse', read by name at every tick of a year: the baryon number, the lepton number and B - L of the
    living (for each ring place k0) never change, while both kinds of meeting happen."""
    g = _gas("fuse")
    w = g.chronons
    names = lambda: [P.particle(Root(int(v) for v in _frame0(w, c.root))) for c in w.alive]
    def count() -> tuple:
        ps = names()
        return (I.baryon(ps), tuple(I.lepton(ps, k0) for k0 in range(5)),
                tuple(sum(P.b_minus_l(p, k0) for p in ps) for k0 in range(5)))
    start = count()
    for _ in range(YEAR):
        g.step()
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
